//! Bit fields, flag tests and partial-register results.
use super::{Names, Rows, Values};

#[derive(Clone, Copy, Debug)]
pub(super) enum Field {
    Extract { input: usize, shift: u32, mask: u32 },
    Flag { input: usize, mask: u32, zero: bool },
    SetByte { upper: usize, byte: u8 },
}
impl Field {
    pub(super) fn eval(self, v: Values) -> u32 {
        match self {
            Self::Extract { input, shift, mask } => (v[input] >> shift) & mask,
            Self::Flag { input, mask, zero } => u32::from((v[input] & mask == 0) == zero),
            Self::SetByte { upper, byte } => (v[upper] & !255) | u32::from(byte),
        }
    }
    pub(super) fn rust(self, vars: &Names) -> String {
        match self {
            Self::Extract { input, shift, mask } => {
                let x = vars[input];
                if shift == 0 {
                    format!("{x} & {mask:#x}")
                } else if mask == u32::MAX >> shift {
                    format!("{x} >> {shift}")
                } else {
                    format!("({x} >> {shift}) & {mask:#x}")
                }
            }
            Self::Flag { input, mask, zero } => format!(
                "u32::from({} & {mask:#x} {} 0)",
                vars[input],
                if zero { "==" } else { "!=" }
            ),
            Self::SetByte { upper, byte: 0 } => format!("{} & !0xff", vars[upper]),
            Self::SetByte { upper, byte } => format!("({} & !0xff) | {byte}", vars[upper]),
        }
    }
}

pub(super) fn infer(rows: &Rows<'_>, count: usize, hints: &[u32]) -> Option<Field> {
    let fits = |field: Field| rows.iter().all(|t| field.eval(t.values()) == t.output);
    let mask = rows.iter().fold(0, |mask, t| mask | t.output);
    let byte = rows[0].output as u8;
    for input in 0..count {
        let f = Field::SetByte { upper: input, byte };
        if fits(f) {
            return Some(f);
        }
        for shift in 0..=mask.leading_zeros().min(31) {
            let f = Field::Extract { input, shift, mask };
            if fits(f) {
                return Some(f);
            }
        }
        if mask == 1 {
            for mask in hints.iter().copied().chain((0..32).map(|k| 1u32 << k)) {
                for zero in [true, false] {
                    let f = Field::Flag { input, mask, zero };
                    if fits(f) {
                        return Some(f);
                    }
                }
            }
        }
    }
    None
}
