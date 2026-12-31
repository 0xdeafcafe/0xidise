use super::{Extended, X87Function as F};

pub const CONTROL: u16 = 0x37f;
pub const MXCSR: u32 = 0x1f80;

/// What the lifted function has asked for and set so far.
#[derive(Clone, Copy)]
pub struct Processor {
    pub clock: u64,
    pub control: u16,
    pub mxcsr: u32,
}

impl Default for Processor {
    fn default() -> Self {
        Self {
            clock: 0,
            control: CONTROL,
            mxcsr: MXCSR,
        }
    }
}

pub fn timestamp(n: u64) -> u64 {
    0x12_3456_7000 + n * 977
}

pub fn reciprocal(x: u32, square_root: bool) -> u32 {
    let x = f32::from_bits(x);
    let x = if square_root { x.sqrt() } else { x };
    (1.0 / x).to_bits()
}

/// `b` is ST(1), for functions of two numbers.
pub fn function(f: F, a: Extended, b: Extended) -> Option<Extended> {
    let number = |v: Extended| f64::from_bits(v.to_f64());
    let (x, y) = (number(a), number(b));
    let v = match f {
        F::Sine => x.sin(),
        F::Cosine => x.cos(),
        F::Tangent => x.tan(),
        F::Arctangent => y.atan2(x),
        F::ScaledLog2 => y * x.log2(),
        F::ScaledLog2Plus1 => y * (x + 1.0).log2(),
        F::Exp2Minus1 => x.exp2() - 1.0,
        F::Scale => x * y.trunc().clamp(-1100.0, 1100.0).exp2(),
        F::RoundToInteger => return Some(Extended::from_i64(a.round_i64())),
        // The machine code side stops at these.
        F::Exponent | F::Significand | F::PartialRemainder | F::Examine => return None,
    };
    Some(Extended::from_f64(v.to_bits()))
}
