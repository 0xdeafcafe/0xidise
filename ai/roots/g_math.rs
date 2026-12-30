//! Maths leaves with many callers. The original computes on the x87 stack, so
//! the not-a-number results are chosen as that unit chooses them.
//! Finite intermediates use f64, which stands in for its 64-bit significand.

const QUIET: u32 = 0x0040_0000;
const MANTISSA: u32 = 0x007f_ffff;
/// What x87 gives for an operation that has no result, such as zero times infinity.
const INDEFINITE: u32 = 0xffc0_0000;

fn quiet(value: f32) -> f32 {
    if value.is_nan() {
        f32::from_bits(value.to_bits() | QUIET)
    } else {
        value
    }
}

fn rounded(value: f64) -> f32 {
    if value.is_nan() {
        f32::from_bits(INDEFINITE)
    } else {
        value as f32
    }
}

/// The product of two stored numbers. A not-a-number on the left wins.
fn product(left: f32, right: f32) -> f32 {
    if left.is_nan() {
        return quiet(left);
    }
    if right.is_nan() {
        return quiet(right);
    }
    let result = left * right;
    if result.is_nan() {
        f32::from_bits(INDEFINITE)
    } else {
        result
    }
}

/// Of two not-a-numbers, the larger mantissa wins and the left one wins a tie.
fn larger_nan(left: Option<f32>, right: f32) -> Option<f32> {
    if !right.is_nan() {
        return left;
    }
    match left {
        Some(left) if left.to_bits() & MANTISSA >= right.to_bits() & MANTISSA => Some(left),
        _ => Some(right),
    }
}

#[derive(Clone, Copy)]
pub struct RealVector3d {
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

impl RealVector3d {
    /// A vector shorter than this has no direction and is left as it is.
    const SHORTEST_DIRECTION: f32 = 0.0001;

    /// Scales the vector to length 1 and returns the length it had, or zero.
    // original 00030bf0: eax=self -> own
    pub fn normalize(&mut self) -> f32 {
        let length = self.length();
        if length < f64::from(Self::SHORTEST_DIRECTION) {
            return 0.0;
        }
        // A not-a-number length goes on, as the comparison is unordered.
        let length = if length.is_nan() {
            [self.x, self.y, self.z]
                .into_iter()
                .map(quiet)
                .fold(None, larger_nan)
                .unwrap_or(f32::from_bits(INDEFINITE))
        } else {
            length as f32
        };

        let scale = if length.is_nan() {
            length
        } else {
            1.0 / length
        };
        self.x = product(self.x, scale);
        self.y = product(scale, self.y);
        self.z = product(scale, self.z);
        length
    }

    /// The length before it is rounded.
    fn length(&self) -> f64 {
        let [x, y, z] = [self.x, self.y, self.z].map(f64::from);
        (x * x + y * y + z * z).sqrt()
    }
}

#[derive(Clone, Copy)]
pub struct RandomStream {
    pub seed: u32,
}

impl RandomStream {
    const FACTOR: u32 = 0x0019_660d;
    const INCREMENT: u32 = 0x3c6e_f35f;
    /// One part in 65535, the worth of one step of a draw.
    const FRACTION_STEP: f32 = f32::from_bits(0x3780_0080);

    fn draw(&mut self) -> u16 {
        self.seed = self
            .seed
            .wrapping_mul(Self::FACTOR)
            .wrapping_add(Self::INCREMENT);
        (self.seed >> u16::BITS) as u16
    }

    /// A number from `min` to `max`.
    // original 000259d0: ecx=self, arg_1=min, arg_2=max -> own
    pub fn real_range(&mut self, min: f32, max: f32) -> f32 {
        let fraction = f64::from(self.draw()) * f64::from(Self::FRACTION_STEP);

        // The maximum is loaded first and quieted. The minimum stays as stored,
        // so a signalling one loses to any not-a-number maximum.
        let upper = quiet(max);
        if upper.is_nan() {
            let lower_wins = min.is_nan() && min.to_bits() & MANTISSA > upper.to_bits() & MANTISSA;
            return if lower_wins { quiet(min) } else { upper };
        }
        if min.is_nan() {
            return quiet(min);
        }
        rounded(fraction * (f64::from(upper) - f64::from(min)) + f64::from(min))
    }
}

#[derive(Clone, Copy)]
pub struct RealPoint3d {
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

/// A point that may be given relative to a moving reference frame.
#[derive(Clone, Copy)]
pub struct AiPoint3d {
    pub position: RealPoint3d,
    pub reference_frame: i16,
}

impl AiPoint3d {
    const WORLD_FRAME: i16 = -1;

    /// Writes the point's world position. `transform` takes it out of its frame
    /// and says whether it could; if not, the stored position is used.
    // original 00210850: esi=self, eax=out -> out
    pub fn world_position(
        &self,
        out: &mut RealPoint3d,
        transform: impl FnOnce(i16, &RealPoint3d, &mut RealPoint3d) -> bool,
    ) {
        if self.reference_frame != Self::WORLD_FRAME
            && transform(self.reference_frame, &self.position, out)
        {
            return;
        }
        *out = self.position;
    }
}

/// The lookup table of the buffer checksum, built on first use.
pub struct CrcTable {
    pub ready: bool,
    pub entries: [u32; 256],
}

impl CrcTable {
    /// Carries the running checksum `crc` over `bytes`.
    // original 00163ba0: arg_1=crc, eax=bytes, edi=byte_count -> nothing
    pub fn checksum_buffer(
        &mut self,
        crc: &mut u32,
        bytes: &[u8],
        build: impl FnOnce(&mut [u32; 256]),
    ) {
        if !self.ready {
            build(&mut self.entries);
            self.ready = true;
        }
        *crc = bytes.iter().fold(*crc, |crc, &byte| {
            let index = usize::from(crc as u8 ^ byte);
            (crc >> u8::BITS) ^ self.entries[index]
        });
    }
}
