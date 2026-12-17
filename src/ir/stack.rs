//! Track exact offsets from an adapter-supplied entry stack pointer.
use super::{Binary, Op, Type, Value};
use Value::{Literal, Slot};

/// A downward-growing stack with 32-bit wrapping addresses. Offsets and
/// argument spacing are in bytes. Naming describes locations, not ownership.
#[derive(Clone, Copy, Debug)]
pub struct StackLayout {
    /// Index of the u32 input containing the entry stack pointer.
    pub pointer: usize,
    /// Offset of the first stack argument from the entry pointer.
    pub first_argument: u32,
    /// Distance between consecutive argument slots.
    pub argument_stride: u32,
}

#[derive(Clone)]
pub(super) struct Frame {
    layout: StackLayout,
    offsets: Vec<Offset>,
}

// Keep at most one variable term. Slot identity is enough to cancel it
// even across calls. Two loads of the same address have different slots.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Offset {
    Unknown,
    Fixed(i32),
    Variable { bytes: i32, slot: usize, sub: bool },
}

impl Offset {
    fn adjust(self, term: Value, subtract: bool) -> Self {
        match (self, term) {
            (Self::Fixed(bytes), Slot(slot)) => Self::Variable {
                bytes,
                slot,
                sub: subtract,
            },
            (Self::Variable { bytes, slot, sub }, Slot(i)) if i == slot && sub != subtract => {
                Self::Fixed(bytes)
            }
            (_, Literal(Type::U32, n)) => {
                let delta = if subtract {
                    (n as i32).wrapping_neg()
                } else {
                    n as i32
                };
                match self {
                    Self::Fixed(bytes) => Self::Fixed(bytes.wrapping_add(delta)),
                    Self::Variable { bytes, slot, sub } => Self::Variable {
                        bytes: bytes.wrapping_add(delta),
                        slot,
                        sub,
                    },
                    Self::Unknown => Self::Unknown,
                }
            }
            _ => Self::Unknown,
        }
    }
}

impl Frame {
    pub fn new(layout: StackLayout, inputs: &[Type]) -> Result<Self, &'static str> {
        if inputs.get(layout.pointer) != Some(&Type::U32) {
            return Err("stack pointer must be a u32 input");
        }
        if layout.argument_stride == 0 || layout.first_argument > i32::MAX as u32 {
            return Err("invalid stack argument layout");
        }
        let mut offsets = vec![Offset::Unknown; inputs.len()];
        offsets[layout.pointer] = Offset::Fixed(0);
        Ok(Self { layout, offsets })
    }

    fn expression(&self, v: Value) -> Offset {
        match v {
            Slot(i) => self.offsets[i],
            Literal(..) => Offset::Unknown,
        }
    }

    pub fn offset(&self, v: Value) -> Option<i32> {
        match self.expression(v) {
            Offset::Fixed(bytes) => Some(bytes),
            _ => None,
        }
    }

    pub fn push_unknown(&mut self) {
        self.offsets.push(Offset::Unknown);
    }

    // Called after type and scope validation. Only exact, fully cancelled
    // displacements can establish balance or produce a named address.
    pub fn push(&mut self, op: Op) {
        use Binary::{Add, Sub};
        let offset = match op {
            Op::Binary(Add, a, b) => match self.expression(a).adjust(b, false) {
                Offset::Unknown => self.expression(b).adjust(a, false),
                result => result,
            },
            Op::Binary(Sub, a, b) => self.expression(a).adjust(b, true),
            Op::Cast(_, v, Type::U32) => self.expression(v),
            Op::Select { yes, no, .. } if self.expression(yes) == self.expression(no) => {
                self.expression(yes)
            }
            _ => Offset::Unknown,
        };
        self.offsets.push(offset);
    }

    pub fn canonical(&self, slot: usize) -> Option<Op> {
        let offset = self.offset(Slot(slot))?;
        let op = if offset < 0 { Binary::Sub } else { Binary::Add };
        Some(Op::Binary(
            op,
            Slot(self.layout.pointer),
            offset.unsigned_abs().into(),
        ))
    }

    pub fn name(&self, address: Value, bytes: u32) -> Option<String> {
        let offset = self.offset(address)?;
        if offset < 0 {
            let depth = offset.unsigned_abs();
            return (depth >= bytes).then(|| format!("local_{depth}"));
        }
        let pos = (offset as u32).checked_sub(self.layout.first_argument)?;
        let stride = self.layout.argument_stride;
        (pos.is_multiple_of(stride) && bytes <= stride).then(|| format!("arg_{}", pos / stride + 1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, Exit, Function};
    use Binary::{Add, Sub};

    const LAYOUT: StackLayout = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };

    #[test]
    fn only_a_cancelled_size_restores_the_frame() {
        let mut f = Function {
            inputs: vec![("sp".into(), Type::U32), ("size".into(), Type::U32)],
            body: Block {
                ops: vec![
                    Op::Binary(Sub, Slot(0), Slot(1)),
                    Op::Binary(Sub, Slot(2), 4u32.into()),
                    Op::Load {
                        address: Slot(3),
                        ty: Type::U32,
                    },
                    Op::Binary(Add, Slot(1), Slot(3)),
                    Op::Binary(Add, Slot(5), 4u32.into()),
                ],
                exit: Exit::ReturnWithStack {
                    value: Slot(4),
                    pointer: Slot(6),
                },
            },
        };
        let code = f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(code.used_inputs, [0, 1]);
        assert!(code.reads_memory);
        assert!(!code.source.contains("local_4"));
        for bad in [
            Op::Binary(Add, Slot(4), Slot(3)), // unrelated value
            Op::Binary(Sub, Slot(3), Slot(1)), // same sign
            Op::Binary(Add, Slot(1), Slot(2)), // wrong displacement
        ] {
            f.body.ops[3] = bad;
            assert!(f.compile_with_stack(LAYOUT).is_err());
        }
    }

    #[test]
    fn a_reloaded_size_does_not_cancel_even_at_the_same_address() {
        let mut frame = Frame::new(LAYOUT, &[Type::U32]).unwrap();
        let load = Op::Load {
            address: Slot(0),
            ty: Type::U32,
        };
        frame.push(load);
        frame.push(Op::Binary(Add, Slot(0), Slot(1)));
        frame.push(load);
        frame.push(Op::Binary(Sub, Slot(2), Slot(3)));
        assert_eq!(frame.offset(Slot(4)), None);
        frame.push(Op::Binary(Sub, Slot(2), Slot(1)));
        assert_eq!(frame.offset(Slot(5)), Some(0));
    }
}
