/// Binary32 arithmetic on guest words. Preserve the first NaN's sign and
/// payload, quiet signalling NaNs and use negative indefinite for invalid
/// operations on numbers. Ordinary Rust arithmetic leaves NaN bits unspecified.
pub enum Float32 {}

impl Float32 {
    fn result(value: f32, a: u32, b: u32) -> u32 {
        if !value.is_nan() {
            value.to_bits()
        } else if f32::from_bits(a).is_nan() {
            a | 0x0040_0000
        } else if f32::from_bits(b).is_nan() {
            b | 0x0040_0000
        } else {
            0xffc0_0000
        }
    }

    /// The bits after a load onto the x87 stack and a store.
    pub fn quiet(bits: u32) -> u32 {
        Self::result(f32::from_bits(bits), bits, bits)
    }

    /// Left fold in guest lane order. Starting at zero would lose negative zero.
    pub fn dot<const N: usize>(a: [u32; N], b: [u32; N]) -> u32 {
        assert!(N > 0);
        let mut sum = Self::mul(a[0], b[0]);
        for i in 1..N {
            sum = Self::add(sum, Self::mul(a[i], b[i]));
        }
        sum
    }

    pub fn length_squared<const N: usize>(v: [u32; N]) -> u32 {
        Self::dot(v, v)
    }

    pub fn distance_squared<const N: usize>(a: [u32; N], b: [u32; N]) -> u32 {
        Self::length_squared::<N>(std::array::from_fn(|i| Self::sub(a[i], b[i])))
    }

    pub fn add(a: u32, b: u32) -> u32 {
        Self::result(f32::from_bits(a) + f32::from_bits(b), a, b)
    }

    pub fn sub(a: u32, b: u32) -> u32 {
        Self::result(f32::from_bits(a) - f32::from_bits(b), a, b)
    }

    pub fn mul(a: u32, b: u32) -> u32 {
        Self::result(f32::from_bits(a) * f32::from_bits(b), a, b)
    }

    pub fn div(a: u32, b: u32) -> u32 {
        Self::result(f32::from_bits(a) / f32::from_bits(b), a, b)
    }

    pub fn sqrt(a: u32) -> u32 {
        Self::result(f32::from_bits(a).sqrt(), a, 0)
    }

    fn nearest_i32(value: f64) -> u32 {
        let n = value.round_ties_even();
        if (f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&n) {
            n as i32 as u32
        } else {
            i32::MIN as u32
        }
    }

    pub fn round_i32(bits: u32) -> u32 {
        Self::nearest_i32(f64::from(f32::from_bits(bits)))
    }

    pub fn round_product_i32(a: u32, b: u32) -> u32 {
        // Two binary32 significands need at most 48 bits. Both their
        // product and its full finite exponent range fit in binary64.
        Self::nearest_i32(f64::from(f32::from_bits(a)) * f64::from(f32::from_bits(b)))
    }

    pub fn trunc_i32(bits: u32) -> u32 {
        let value = f32::from_bits(bits);
        // i32::MAX rounds up to 2^31 in binary32. Exclude that endpoint.
        if (-2_147_483_648.0..2_147_483_648.0).contains(&value) {
            value as i32 as u32
        } else {
            i32::MIN as u32
        }
    }
}
