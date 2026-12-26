/// Extended binary floating point with a 64-bit significand and a 15-bit
/// exponent. Arithmetic rounds once to nearest, ties to even. This models
/// masked results only. The guest status word is outside the interface.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Extended {
    sign_exp: u16,
    significand: u64,
}

impl Extended {
    const ONE: u64 = 1 << 63;
    const QUIET: u64 = 1 << 62;
    const BIAS: i32 = 16383;
    const MIN: i32 = 1 - Self::BIAS;
    const INVALID: Self = Self {
        sign_exp: 0xffff,
        significand: Self::ONE | Self::QUIET,
    };

    fn new(negative: bool, exponent: u16, significand: u64) -> Self {
        Self {
            sign_exp: ((negative as u16) << 15) | exponent,
            significand,
        }
    }
    fn negative(self) -> bool {
        self.sign_exp & 0x8000 != 0
    }
    fn exponent(self) -> u16 {
        self.sign_exp & 0x7fff
    }
    fn special(self) -> bool {
        self.exponent() == 0x7fff
    }
    fn nan(self) -> bool {
        self.special() && self.significand != Self::ONE
    }
    fn zero(self) -> bool {
        self.significand == 0
    }
    fn infinity(negative: bool) -> Self {
        Self::new(negative, 0x7fff, Self::ONE)
    }

    pub fn from_parts(significand: u64, sign_exponent: u32) -> Self {
        Self {
            sign_exp: sign_exponent as u16,
            significand,
        }
    }
    pub fn significand(self) -> u64 {
        self.significand
    }
    pub fn sign_exponent(self) -> u32 {
        self.sign_exp.into()
    }

    /// The ten bytes FSTP m80 writes, in increasing address order.
    pub fn to_bytes(self) -> [u8; 10] {
        let mut bytes = [0; 10];
        bytes[..8].copy_from_slice(&self.significand.to_le_bytes());
        bytes[8..].copy_from_slice(&self.sign_exp.to_le_bytes());
        bytes
    }
    pub fn from_bytes(bytes: [u8; 10]) -> Self {
        let mut significand = [0; 8];
        significand.copy_from_slice(&bytes[..8]);
        Self {
            sign_exp: u16::from_le_bytes([bytes[8], bytes[9]]),
            significand: u64::from_le_bytes(significand),
        }
    }

    pub fn abs(mut self) -> Self {
        self.sign_exp &= 0x7fff;
        self
    }
    pub fn flipped(mut self) -> Self {
        self.sign_exp ^= 0x8000;
        self
    }

    pub fn quiet(mut self) -> Self {
        if self.nan() {
            self.significand |= Self::QUIET;
        }
        self
    }

    fn propagate(self, other: Self) -> Option<Self> {
        // Quiet precedes signalling, then larger payload. Keep the
        // destination's sign on ties, even for reversed operations.
        if self.nan() && (!other.nan() || self.significand >= other.significand) {
            Some(self.quiet())
        } else if other.nan() {
            Some(other.quiet())
        } else {
            None
        }
    }

    // Normalise even a subnormal operand before arithmetic.
    fn parts(self) -> (u64, i32) {
        let shift = self.significand.leading_zeros();
        (
            self.significand << shift,
            i32::from(self.exponent().max(1)) - Self::BIAS - shift as i32,
        )
    }

    // Round n / 2^shift. Tail means a non-zero fraction below bit zero.
    fn rounded(n: u128, shift: i32, tail: bool) -> u128 {
        if shift <= 0 {
            return n << -shift;
        }
        if shift > 128 {
            return 0;
        }
        let half = 1u128 << (shift - 1);
        let kept = n.checked_shr(shift as u32).unwrap_or(0);
        let up = n & half != 0 && (tail || n & (half - 1) != 0 || kept & 1 != 0);
        kept + u128::from(up)
    }

    // Magnitude n * 2^scale. Include gradual underflow in this same
    // rounding step, avoiding a second rounding at the normal boundary.
    fn pack(negative: bool, n: u128, scale: i32, tail: bool) -> Self {
        if n == 0 {
            return Self::new(negative, 0, 0);
        }
        let mut exponent = (127 - n.leading_zeros() as i32 + scale).max(Self::MIN);
        let mut sig = Self::rounded(n, exponent - 63 - scale, tail);
        if sig == 1u128 << 64 {
            sig >>= 1;
            exponent += 1;
        }
        if exponent > Self::BIAS {
            return Self::infinity(negative);
        }
        let biased = if sig < u128::from(Self::ONE) {
            0
        } else {
            (exponent + Self::BIAS) as u16
        };
        Self::new(negative, biased, sig as u64)
    }

    pub fn from_i32(bits: u32) -> Self {
        let value = bits as i32;
        Self::pack(value < 0, value.unsigned_abs().into(), 0, false)
    }

    pub fn from_i64(bits: u64) -> Self {
        let value = bits as i64;
        Self::pack(value < 0, value.unsigned_abs().into(), 0, false)
    }

    /// Retain the signalling bit until the load or arithmetic consumes it.
    pub fn from_f32(bits: u32) -> Self {
        Self::from_binary(bits.into(), 8, 23)
    }

    pub fn from_f64(bits: u64) -> Self {
        Self::from_binary(bits, 11, 52)
    }

    fn from_binary(bits: u64, exponent_bits: u32, fraction_bits: u32) -> Self {
        let negative = bits >> (exponent_bits + fraction_bits) != 0;
        let max_exp = (1u64 << exponent_bits) - 1;
        let exp = (bits >> fraction_bits) & max_exp;
        let leading = 1u64 << fraction_bits;
        let fraction = bits & (leading - 1);
        if exp == max_exp {
            return Self::new(
                negative,
                0x7fff,
                Self::ONE | (fraction << (63 - fraction_bits)),
            );
        }
        let significand = if exp == 0 {
            fraction
        } else {
            fraction | leading
        };
        let bias = (max_exp >> 1) as i32;
        let scale = exp.max(1) as i32 - bias - fraction_bits as i32;
        Self::pack(negative, significand.into(), scale, false)
    }

    pub fn to_f32(self) -> u32 {
        self.to_binary(8, 23) as u32
    }

    pub fn to_f64(self) -> u64 {
        self.to_binary(11, 52)
    }

    fn to_binary(self, exponent_bits: u32, fraction_bits: u32) -> u64 {
        let sign = u64::from(self.negative()) << (exponent_bits + fraction_bits);
        let max_exp = (1u64 << exponent_bits) - 1;
        let infinity = sign | (max_exp << fraction_bits);
        let shift = 63 - fraction_bits;
        if self.special() {
            return infinity
                | ((self.quiet().significand >> shift) & ((1u64 << fraction_bits) - 1));
        }
        if self.zero() {
            return sign;
        }
        let (sig, exp) = self.parts();
        let bias = (max_exp >> 1) as i32;
        if exp > bias {
            return infinity;
        }
        // Fold underflow into the same rounding step. Adding the explicit
        // leading bit then carries across both normal and overflow boundaries.
        let min = 1 - bias;
        let rounded = Self::rounded(sig.into(), shift as i32 + (min - exp).max(0), false);
        sign | ((((exp - min).max(0) as u64) << fraction_bits) + rounded as u64)
    }

    pub fn trunc_i32(self) -> u32 {
        self.integer(31, false) as u32
    }

    pub fn round_i32(self) -> u32 {
        self.integer(31, true) as u32
    }

    pub fn trunc_i64(self) -> u64 {
        self.integer(63, false)
    }

    pub fn round_i64(self) -> u64 {
        self.integer(63, true)
    }

    // Round before checking the signed limits. Invalid masked conversions
    // produce the integer indefinite (the sign bit alone).
    fn integer(self, sign_bit: i32, nearest: bool) -> u64 {
        if self.zero() {
            return 0;
        }
        let indefinite = 1u64 << sign_bit;
        let (sig, exp) = self.parts();
        if exp > sign_bit {
            return indefinite;
        }
        let shift = 63 - exp;
        let magnitude = if nearest {
            Self::rounded(sig.into(), shift, false) as u64
        } else {
            sig.checked_shr(shift as u32).unwrap_or(0)
        };
        let limit = indefinite - u64::from(!self.negative());
        if magnitude > limit {
            return indefinite;
        }
        if self.negative() {
            magnitude.wrapping_neg()
        } else {
            magnitude
        }
    }

    // A compact ordered witness for consumers of CF, PF and ZF. Comparing
    // this binary32 value with +0 gives the original extended relation.
    pub fn relation(self, other: Self) -> u32 {
        if self.nan() || other.nan() {
            return f32::NAN.to_bits();
        }
        if self == other || (self.zero() && other.zero()) {
            return 0;
        }
        let less = if self.negative() != other.negative() {
            self.negative()
        } else {
            ((self.exponent(), self.significand) < (other.exponent(), other.significand))
                ^ self.negative()
        };
        if less {
            (-1.0f32).to_bits()
        } else {
            1.0f32.to_bits()
        }
    }

    pub fn plus(self, other: Self) -> Self {
        if let Some(nan) = self.propagate(other) {
            return nan;
        }
        if self.special() && other.special() && self.negative() != other.negative() {
            return Self::INVALID;
        }
        if self.special() || other.zero() && !self.zero() {
            return self;
        }
        if other.special() || self.zero() && !other.zero() {
            return other;
        }
        if self.zero() {
            return Self::new(self.negative() && other.negative(), 0, 0);
        }
        let (mut a, mut b) = (self, other);
        if (a.exponent(), a.significand) < (b.exponent(), b.significand) {
            std::mem::swap(&mut a, &mut b);
        }
        let (x, ex) = a.parts();
        let (y, ey) = b.parts();
        // Keep 63 extra bits for cancellation. Jam discarded bits into
        // the low bit so subtraction can still borrow across a tie.
        let x = u128::from(x) << 63;
        let delta = ex - ey;
        let y = if delta <= 63 {
            u128::from(y) << (63 - delta)
        } else if delta < 127 {
            let dropped = delta - 63;
            u128::from(y >> dropped) | u128::from(y << (64 - dropped) != 0)
        } else {
            1
        };
        let sum = if a.negative() == b.negative() {
            x + y
        } else {
            x - y
        };
        Self::pack(sum != 0 && a.negative(), sum, ex - 126, false)
    }

    pub fn minus(self, other: Self) -> Self {
        self.propagate(other)
            .unwrap_or_else(|| self.plus(other.flipped()))
    }
    pub fn reverse_minus(self, other: Self) -> Self {
        self.propagate(other).unwrap_or_else(|| other.minus(self))
    }

    pub fn times(self, other: Self) -> Self {
        if let Some(nan) = self.propagate(other) {
            return nan;
        }
        let negative = self.negative() ^ other.negative();
        if self.special() || other.special() {
            return if self.zero() || other.zero() {
                Self::INVALID
            } else {
                Self::infinity(negative)
            };
        }
        if self.zero() || other.zero() {
            return Self::new(negative, 0, 0);
        }
        let (x, ex) = self.parts();
        let (y, ey) = other.parts();
        Self::pack(
            negative,
            u128::from(x) * u128::from(y),
            ex + ey - 126,
            false,
        )
    }

    pub fn over(self, other: Self) -> Self {
        if let Some(nan) = self.propagate(other) {
            return nan;
        }
        let negative = self.negative() ^ other.negative();
        if (self.special() && other.special()) || (self.zero() && other.zero()) {
            return Self::INVALID;
        }
        if self.special() || other.zero() {
            return Self::infinity(negative);
        }
        if self.zero() || other.special() {
            return Self::new(negative, 0, 0);
        }
        let (x, ex) = self.parts();
        let (y, ey) = other.parts();
        let numerator = u128::from(x) << 64;
        let denominator = u128::from(y);
        let rem = (numerator % denominator) << 1;
        let q = ((numerator / denominator) << 1) | u128::from(rem >= denominator);
        Self::pack(negative, q, ex - ey - 65, rem != 0 && rem != denominator)
    }

    pub fn reverse_over(self, other: Self) -> Self {
        self.propagate(other).unwrap_or_else(|| other.over(self))
    }

    pub fn sqrt(self) -> Self {
        if self.nan() {
            return self.quiet();
        }
        if self.zero() {
            return self;
        }
        if self.negative() {
            return Self::INVALID;
        }
        if self.special() {
            return self;
        }
        let (sig, exp) = self.parts();
        let square = u128::from(sig) << (63 + (exp & 1));
        let root = square.isqrt();
        // (root + 1/2)^2 has a fractional quarter, so ties are impossible.
        let rounded = root + u128::from(square - root * root > root);
        Self::pack(false, rounded, (exp >> 1) - 63, false)
    }
}
