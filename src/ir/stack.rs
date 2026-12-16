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
    offsets: Vec<Option<i32>>,
}

impl Frame {
    pub fn new(layout: StackLayout, inputs: &[Type]) -> Result<Self, &'static str> {
        if inputs.get(layout.pointer) != Some(&Type::U32) {
            return Err("stack pointer must be a u32 input");
        }
        if layout.argument_stride == 0 || layout.first_argument > i32::MAX as u32 {
            return Err("invalid stack argument layout");
        }
        let mut offsets = vec![None; inputs.len()];
        offsets[layout.pointer] = Some(0);
        Ok(Self { layout, offsets })
    }

    pub fn offset(&self, v: Value) -> Option<i32> {
        match v {
            Slot(i) => self.offsets[i],
            Literal(..) => None,
        }
    }

    pub fn push_call_result(&mut self) {
        self.offsets.push(None);
    }

    // Called after type and scope validation. No inference through memory,
    // dynamic arithmetic or paths whose incoming displacements differ.
    pub fn push(&mut self, op: Op) {
        use Binary::{Add, Sub};
        let offset = match op {
            Op::Binary(Add, v, Literal(Type::U32, n))
            | Op::Binary(Add, Literal(Type::U32, n), v) => {
                self.offset(v).map(|d| d.wrapping_add(n as i32))
            }
            Op::Binary(Sub, v, Literal(Type::U32, n)) => {
                self.offset(v).map(|d| d.wrapping_sub(n as i32))
            }
            Op::Cast(_, v, Type::U32) => self.offset(v),
            Op::Select { yes, no, .. } if self.offset(yes) == self.offset(no) => self.offset(yes),
            _ => None,
        };
        self.offsets.push(offset);
    }

    pub fn canonical(&self, slot: usize) -> Option<Op> {
        let offset = self.offsets[slot]?;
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
