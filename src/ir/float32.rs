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
