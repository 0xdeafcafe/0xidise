//! Loads of a constant that the compiler put into the image become its value.
//!
//! The address has to be given by the code and lie, with the whole width of the
//! load, in the file bytes of a section that the program cannot write. A place
//! that some instruction does write stays, whatever its section says. So does
//! a word that is an address itself, and one that the loader fills in.

use super::super::discover::Discovery;
use super::super::image::Image;
use crate::ir::{Binary, Block, Exit, Function, Op, Type, Value};
use iced_x86::{InstructionInfoFactory, OpAccess, Register};
use std::collections::BTreeSet;

pub(super) struct Fixed<'a> {
    image: &'a Image<'a>,
    /// Bytes at addresses in the code that an instruction writes.
    written: BTreeSet<u32>,
}

impl<'a> Fixed<'a> {
    pub fn new(image: &'a Image<'a>, d: &Discovery) -> Self {
        let mut info = InstructionInfoFactory::new();
        let mut written = BTreeSet::new();
        for i in d.code.values() {
            for m in info.info(i).used_memory() {
                let fixed = m.base() == Register::None && m.index() == Register::None;
                let reads = matches!(
                    m.access(),
                    OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess | OpAccess::None
                );
                if fixed && !reads {
                    let at = m.displacement() as u32;
                    let size = m.memory_size().size().max(1) as u32;
                    written.extend((0..size).map(|n| at.wrapping_add(n)));
                }
            }
        }
        Self { image, written }
    }

    /// The bytes that a load finds, if nothing in the code can change them.
    pub fn word(&self, at: u32, ty: Type) -> Option<u32> {
        let size = ty.bits() / 8;
        if !matches!(size, 1 | 2 | 4) {
            return None;
        }
        let end = at.checked_add(size)?;
        let section = self.image.section(at).filter(|s| !s.writable)?;
        let from = (at - section.base) as usize;
        let bytes = section.bytes.get(from..from + size as usize)?;
        if (at..end).any(|at| self.written.contains(&at)) {
            return None;
        }
        Some(bytes.iter().rev().fold(0, |n, &b| n << 8 | u32::from(b)))
    }

    /// Whether an instruction writes there by its address.
    pub fn is_written(&self, at: u32) -> bool {
        self.written.contains(&at)
    }

    /// The value of a load, if it can only be one.
    pub fn number(&self, at: u32, ty: Type) -> Option<u32> {
        let value = self.word(at, ty)?;
        // The loader replaces the number of a kernel function by its address.
        let import = value & 0xffff_fe00 == 0x8000_0000 && value != 0x8000_0000;
        if ty.bits() == 32 && (self.image.span(value).is_some() || import) {
            return None;
        }
        Some(value)
    }

    fn value(&self, at: u32, ty: Type) -> Option<Value> {
        Some(Value::Literal(ty, self.number(at, ty)?.into()))
    }

    /// Put the values in place of the loads. Gives how many there were.
    pub fn fold(&self, f: &mut Function) -> usize {
        let mut known = vec![None; f.inputs.len()];
        self.block(&mut f.body, &mut known)
    }

    fn block(&self, b: &mut Block, known: &mut Vec<Option<Value>>) -> usize {
        let outer = known.len();
        let mut found = 0;
        for op in &mut b.ops {
            op.map_values(&mut |v| put(known, v));
            let value = match *op {
                Op::Load {
                    address: Value::Literal(_, at),
                    ty,
                } => self.value(at as u32, ty),
                _ => None,
            };
            if let Some(value) = value {
                found += 1;
                // It keeps its number, and nothing reads it.
                *op = Op::Binary(Binary::Or, value, value);
            }
            if op.produces_value() {
                known.push(value);
            }
        }
        let extra = b.exit.child_slots();
        let mut go = |b: &mut Block, extra: usize| {
            let inner = known.len();
            known.resize(inner + extra, None);
            found += self.block(b, known);
            known.truncate(inner);
        };
        match &mut b.exit {
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                go(yes, 0);
                go(no, 0);
                go(next, extra);
                *condition = put(known, *condition);
            }
            Exit::Branch { condition, yes, no } => {
                go(yes, 0);
                go(no, 0);
                *condition = put(known, *condition);
            }
            Exit::Loop { initial, body } => {
                go(body, extra);
                initial.iter_mut().for_each(|v| *v = put(known, *v));
            }
            Exit::Call {
                target,
                arguments,
                next,
            }
            | Exit::CallMany {
                target,
                arguments,
                next,
                ..
            } => {
                go(next, extra);
                *target = put(known, *target);
                arguments.iter_mut().for_each(|v| *v = put(known, *v));
            }
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                *target = put(known, *target);
                arguments.iter_mut().for_each(|v| *v = put(known, *v));
                pointer.iter_mut().for_each(|v| *v = put(known, *v));
            }
            Exit::Yield(values) | Exit::Continue(values) => {
                values.iter_mut().for_each(|v| *v = put(known, *v));
            }
            Exit::Return(value) => *value = put(known, *value),
            Exit::ReturnMany { values, pointer } => {
                values.iter_mut().for_each(|v| *v = put(known, *v));
                pointer.iter_mut().for_each(|v| *v = put(known, *v));
            }
            Exit::ReturnWithStack { value, pointer } => {
                *value = put(known, *value);
                *pointer = put(known, *pointer);
            }
        }
        known.truncate(outer);
        found
    }
}

fn put(known: &[Option<Value>], v: Value) -> Value {
    match v {
        Value::Slot(i) => known[i].unwrap_or(v),
        v => v,
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::image::Section;
    use super::*;

    fn image(bytes: &[u8]) -> Image<'_> {
        let section = |base, code, writable| Section {
            base,
            bytes,
            code,
            size: bytes.len() as u32,
            writable,
        };
        let all = vec![
            section(0x1000, false, false),
            section(0x2000, false, true),
            section(0x9000, true, false),
        ];
        Image::new("test", all).unwrap()
    }

    fn load(at: u32, ty: Type) -> Function {
        let address = at.into();
        Function {
            inputs: Vec::new(),
            body: Block {
                ops: vec![Op::Load { address, ty }],
                exit: Exit::Return(Value::Slot(0)),
            },
        }
    }

    #[test]
    fn only_a_constant_that_nothing_can_change_is_folded() {
        // 1.0, an address in the image, a kernel import and half a word.
        let mut bytes = Vec::new();
        for word in [0x3f80_0000u32, 0x2004, 0x8000_0010] {
            bytes.extend(word.to_le_bytes());
        }
        bytes.extend([7, 8]);
        let image = image(&bytes);
        let mut fixed = Fixed {
            image: &image,
            written: BTreeSet::new(),
        };
        let fold = |fixed: &Fixed<'_>, at, ty| {
            let mut f = load(at, ty);
            (fixed.fold(&mut f) == 1).then_some(f.body.exit)
        };
        let one = Exit::Return(Value::Literal(Type::U32, 0x3f80_0000));
        assert_eq!(fold(&fixed, 0x1000, Type::U32), Some(one));
        let half = Exit::Return(Value::Literal(Type::U16, 0x807));
        assert_eq!(fold(&fixed, 0x100c, Type::U16), Some(half));
        // It can be written, is an address, is an import, or ends too soon.
        for at in [0x2000, 0x1004, 0x1008, 0x100c, 0x3000] {
            assert_eq!(fold(&fixed, at, Type::U32), None, "{at:x}");
        }
        fixed.written.insert(0x1002);
        assert_eq!(fold(&fixed, 0x1000, Type::U32), None);
        assert!(fold(&fixed, 0x1000, Type::U16).is_some());
    }
}
