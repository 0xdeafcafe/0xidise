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

// A second, speculative frame only decides where to try a runtime check.
// Never use its offsets for code generation or for the stack validator.
pub(crate) fn guard_returns(
    f: &mut super::Function,
    layout: StackLayout,
    preserved: impl Fn(Value, &[Value]) -> Option<(usize, Value)>,
) -> bool {
    use super::{Block, Exit};
    // A loop may pass a saved frame through several calls. Accept only the
    // same input or its corresponding call result on every back edge.
    fn carried(
        block: &Block,
        mut next: usize,
        index: usize,
        value: Value,
        preserved: &impl Fn(Value, &[Value]) -> Option<(usize, Value)>,
    ) -> bool {
        next += block.ops.iter().filter(|op| op.produces_value()).count();
        match &block.exit {
            Exit::Branch { yes, no, .. } => {
                carried(yes, next, index, value, preserved)
                    && carried(no, next, index, value, preserved)
            }
            Exit::Join { next: child, .. } | Exit::Call { next: child, .. } => carried(
                child,
                next + block.exit.child_slots(),
                index,
                value,
                preserved,
            ),
            Exit::CallMany {
                target,
                arguments,
                next: child,
                results,
            } => {
                let after = match preserved(*target, arguments) {
                    Some((reg, before)) if before == value && reg < results.len() => {
                        Slot(next + reg)
                    }
                    _ => value,
                };
                carried(child, next + results.len(), index, after, preserved)
            }
            Exit::Continue(args) => args.get(index) == Some(&value),
            _ => true,
        }
    }

    fn walk(
        block: &mut Block,
        mut exact: Frame,
        mut trial: Frame,
        preserved: &impl Fn(Value, &[Value]) -> Option<(usize, Value)>,
    ) -> bool {
        for &op in &block.ops {
            if op.produces_value() {
                exact.push(op);
                trial.push(op);
            }
        }
        let start = exact.offsets.len();
        for _ in 0..block.exit.child_slots() {
            exact.push_unknown();
            trial.push_unknown();
        }
        match &mut block.exit {
            Exit::Branch { yes, no, .. } => {
                let left = walk(yes, exact.clone(), trial.clone(), preserved);
                let right = walk(no, exact, trial, preserved);
                left || right
            }
            Exit::Loop { body, initial } => {
                for (i, &before) in initial.iter().enumerate() {
                    if let Some(offset) = trial.offset(before)
                        && carried(body, start + initial.len(), i, Slot(start + i), preserved)
                    {
                        trial.offsets[start + i] = Offset::Fixed(offset);
                    }
                }
                walk(body, exact, trial, preserved)
            }
            Exit::Join { next, .. } | Exit::Call { next, .. } => {
                walk(next, exact, trial, preserved)
            }
            Exit::CallMany {
                target,
                arguments,
                next,
                results,
            } => {
                if let Some((index, before)) = preserved(*target, arguments)
                    && index < results.len()
                    && let Some(offset) = trial.offset(before)
                {
                    trial.offsets[start + index] = Offset::Fixed(offset);
                }
                walk(next, exact, trial, preserved)
            }
            Exit::ReturnWithStack { pointer, .. }
            | Exit::ReturnMany {
                pointer: Some(pointer),
                ..
            } if exact.offset(*pointer).is_none() && trial.offset(*pointer) == Some(0) => {
                block.ops.push(Op::CheckFrame {
                    actual: *pointer,
                    expected: Slot(exact.layout.pointer),
                });
                true
            }
            _ => false,
        }
    }
    let inputs = f.inputs.iter().map(|(_, ty)| *ty).collect::<Vec<_>>();
    let Ok(frame) = Frame::new(layout, &inputs) else {
        return false;
    };
    walk(&mut f.body, frame.clone(), frame, &preserved)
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
    fn only_a_final_check_of_the_return_pointer_against_entry_can_authorize_it() {
        let mut f = Function {
            inputs: vec![("sp".into(), Type::U32), ("restored".into(), Type::U32)],
            body: Block {
                ops: vec![Op::CheckFrame {
                    actual: Slot(1),
                    expected: Slot(0),
                }],
                exit: Exit::ReturnWithStack {
                    value: 0u32.into(),
                    pointer: Slot(1),
                },
            },
        };
        let code = f.compile_with_stack(LAYOUT).unwrap();
        assert!(code.checks_frame);
        assert_eq!(code.used_inputs, [0, 1]);
        assert!(code.source.contains("FrameError"));
        f.body.ops.push(Op::StoreFence);
        assert!(f.compile_with_stack(LAYOUT).is_err());
        f.body.ops.pop();
        for (actual, expected) in [
            (Slot(0), Slot(0)),
            (Slot(1), Slot(1)),
            (Slot(1), 4u32.into()),
        ] {
            f.body.ops[0] = Op::CheckFrame { actual, expected };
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
