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

    /// Retain the signalling bit until the load or arithmetic consumes it.
    pub fn from_f32(bits: u32) -> Self {
        let negative = bits >> 31 != 0;
        let exp = (bits >> 23) & 255;
        let fraction = bits & 0x007f_ffff;
        match exp {
            255 => Self::new(negative, 0x7fff, Self::ONE | (u64::from(fraction) << 40)),
            0 => Self::pack(negative, fraction.into(), -149, false),
            _ => Self::pack(
                negative,
                (fraction | (1 << 23)).into(),
                exp as i32 - 150,
                false,
            ),
        }
    }

    pub fn to_f32(self) -> u32 {
        let sign = u32::from(self.negative()) << 31;
        if self.special() {
            return sign | 0x7f80_0000 | ((self.quiet().significand >> 40) as u32 & 0x7f_ffff);
        }
        if self.zero() {
            return sign;
        }
        let (sig, exp) = self.parts();
        if exp > 127 {
            return sign | 0x7f80_0000;
        }
        let rounded = Self::rounded(sig.into(), 40 + (-126 - exp).max(0), false);
        // Add the explicit leading bit to the exponent. Rounding can
        // carry a subnormal into normal range, or a normal to infinity.
        sign | ((((exp + 126).max(0) as u32) << 23) + rounded as u32)
    }

    pub fn trunc_i32(self) -> u32 {
        if self.zero() {
            return 0;
        }
        let (sig, exp) = self.parts();
        if exp < 0 {
            return 0;
        }
        if exp >= 31 {
            return i32::MIN as u32;
        }
        let n = (sig >> (63 - exp)) as u32;
        if self.negative() { n.wrapping_neg() } else { n }
    }

    pub fn round_i32(self) -> u32 {
        if self.zero() {
            return 0;
        }
        let (sig, exp) = self.parts();
        if exp > 31 {
            return i32::MIN as u32;
        }
        let magnitude = Self::rounded(sig.into(), 63 - exp, false);
        if magnitude >= 1 << 31 {
            return i32::MIN as u32;
        }
        if self.negative() {
            (magnitude as u32).wrapping_neg()
        } else {
            magnitude as u32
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
