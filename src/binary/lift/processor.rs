//! Instructions whose effect belongs to the memory adapter or the processor.
//! Keep them as ordered operations instead of guessing a result.
use super::*;
use crate::ir::{AtomicKind, Intrinsic, X87Function};

const NONE: Value = Value::Literal(Type::U32, 0);

/// LOCK is valid only on a memory destination. NEG, ADC and SBB have no
/// single adapter operation, so they stay unsupported.
pub(super) fn lockable(i: &Instruction) -> bool {
    i.op_count() != 0
        && i.op0_kind() == OpKind::Memory
        && matches!(
            i.mnemonic(),
            M::Add
                | M::Sub
                | M::And
                | M::Or
                | M::Xor
                | M::Inc
                | M::Dec
                | M::Not
                | M::Xadd
                | M::Xchg
                | M::Cmpxchg
        )
}

impl Builder {
    pub(super) fn intrinsic(&mut self, op: Intrinsic, operands: &[Value]) -> Value {
        let mut all = [NONE; 3];
        all[..operands.len()].copy_from_slice(operands);
        self.emit(Op::Intrinsic(op, all))
    }

    pub(super) fn effect(&mut self, op: Intrinsic, operands: &[Value]) {
        let mut all = [NONE; 3];
        all[..operands.len()].copy_from_slice(operands);
        self.ops.push(Op::Intrinsic(op, all));
    }

    /// XCHG with memory is locked with or without the prefix.
    pub(super) fn locked(&mut self, i: &Instruction) -> Result<()> {
        let m = i.mnemonic();
        // XCHG has no direction in its encoding. Take memory first.
        let (memory, other) = if i.op0_kind() == OpKind::Memory {
            (0, 1)
        } else {
            (1, 0)
        };
        let dst = self.place(i, memory)?;
        let Place::Mem { address, ty } = dst else {
            return Err("unsupported prefix");
        };
        // The register operand supplies its value before the exchange writes it.
        let input = match m {
            M::Inc | M::Dec => Value::Literal(ty, 1),
            M::Not => Value::Literal(ty, u64::MAX >> (64 - ty.bits())),
            _ => self.operand(i, other)?,
        };
        let atomic = |kind| Intrinsic::Atomic(kind, ty);
        if m == M::Cmpxchg {
            let accumulator = Place::Reg {
                index: 0,
                ty,
                shift: 0,
            };
            let expected = self.read(accumulator);
            let old = self.intrinsic(
                atomic(AtomicKind::CompareExchange),
                &[address, input, expected],
            );
            // On success the old value already equals the accumulator.
            self.write(accumulator, old);
            let result = self.bin(B::Sub, expected, old);
            self.integer_flags(B::Sub, expected, old, result, ty);
            return Ok(());
        }
        let (kind, operand) = match m {
            M::Add | M::Inc | M::Xadd => (AtomicKind::Add, input),
            M::Sub | M::Dec => {
                let negative = match input {
                    Value::Literal(_, n) => {
                        Value::Literal(ty, n.wrapping_neg() & (u64::MAX >> (64 - ty.bits())))
                    }
                    _ => self.emit(Op::Unary(Unary::Neg, input)),
                };
                (AtomicKind::Add, negative)
            }
            M::And => (AtomicKind::And, input),
            M::Or => (AtomicKind::Or, input),
            M::Xor | M::Not => (AtomicKind::Xor, input),
            M::Xchg => (AtomicKind::Exchange, input),
            _ => return Err("unsupported prefix"),
        };
        let old = self.intrinsic(atomic(kind), &[address, operand]);
        if matches!(m, M::Xchg | M::Xadd) {
            let src = self.place(i, other)?;
            self.write(src, old);
        }
        let op = match m {
            M::Xchg | M::Not => return Ok(()),
            M::Add | M::Inc | M::Xadd => B::Add,
            M::Sub | M::Dec => B::Sub,
            M::And => B::And,
            M::Or => B::Or,
            _ => B::Xor,
        };
        let result = self.bin(op, old, input);
        if matches!(m, M::Inc | M::Dec) {
            self.step_flags(op, old, input, result, ty);
        } else {
            self.integer_flags(op, old, input, result, ty);
        }
        Ok(())
    }

    pub(super) fn integer_flags(
        &mut self,
        op: B,
        left: Value,
        right: Value,
        result: Value,
        ty: Type,
    ) {
        self.state.flags = Some(Flags::Integer(IntegerFlags {
            op,
            left,
            right,
            result,
            ty,
            preserves_carry: false,
        }));
    }

    /// INC and DEC leave CF alone.
    pub(super) fn step_flags(&mut self, op: B, left: Value, right: Value, result: Value, ty: Type) {
        let flags = IntegerFlags {
            op,
            left,
            right,
            result,
            ty,
            preserves_carry: true,
        };
        self.state.flags = Some(match self.condition(C::b) {
            Ok(carry) => Flags::Increment(flags, carry),
            Err(_) => Flags::Integer(flags),
        });
    }

    pub(super) fn timestamp(&mut self) {
        let ticks = self.intrinsic(Intrinsic::Timestamp, &[]);
        let high = self.bin(B::Shr, ticks, 32u32.into());
        self.state.regs[0] = self.emit(Op::Cast(Cast::Truncate, ticks, Type::U32));
        self.state.regs[2] = self.emit(Op::Cast(Cast::Truncate, high, Type::U32));
    }

    pub(super) fn port(&mut self, i: &Instruction) -> Result<()> {
        let read = i.mnemonic() == M::In;
        let (data, port) = if read { (0, 1) } else { (1, 0) };
        let number = if i.op_kind(port) == OpKind::Register {
            let dx = self.place(i, port)?;
            self.read(dx)
        } else {
            Value::Literal(Type::U16, i.immediate8().into())
        };
        let place = self.place(i, data)?;
        if read {
            let value = self.intrinsic(Intrinsic::PortRead(place.ty()), &[number]);
            self.write(place, value);
        } else {
            let value = self.read(place);
            self.effect(Intrinsic::PortWrite, &[number, value]);
        }
        Ok(())
    }

    /// BSF and BSR define only ZF. A zero source keeps the destination on
    /// every processor that implements this image's instruction set.
    pub(super) fn bit_scan(&mut self, i: &Instruction) -> Result<()> {
        let dst = self.place(i, 0)?;
        let ty = dst.ty();
        let source = self.operand(i, 1)?;
        let old = self.read(dst);
        let zero = self.bin(B::Eq, source, Value::Literal(ty, 0));
        let found = if i.mnemonic() == M::Bsf {
            self.emit(Op::Unary(Unary::TrailingZeros, source))
        } else {
            let leading = self.emit(Op::Unary(Unary::LeadingZeros, source));
            self.bin(
                B::Sub,
                Value::Literal(ty, u64::from(ty.bits() - 1)),
                leading,
            )
        };
        let value = self.emit(Op::Select {
            condition: zero,
            yes: old,
            no: found,
        });
        self.write(dst, value);
        self.state.flags = Some(Flags::Zero(zero));
        Ok(())
    }

    /// Register forms and immediate memory forms. A register offset into
    /// memory can address another word, so compute that address too.
    pub(super) fn bit_test(&mut self, i: &Instruction) -> Result<()> {
        let mut dst = self.place(i, 0)?;
        let ty = dst.ty();
        let bits = u64::from(ty.bits());
        let offset = if i.op1_kind() == OpKind::Immediate8 {
            Value::Literal(ty, u64::from(i.immediate8()) % bits)
        } else {
            let offset = self.operand(i, 1)?;
            if let Place::Mem { address, .. } = dst {
                let wide = if ty == Type::U32 {
                    offset
                } else {
                    self.emit(Op::Cast(Cast::SignExtend, offset, Type::U32))
                };
                let word = self.bin(B::Sar, wide, ty.bits().trailing_zeros().into());
                let bytes = self.bin(B::Mul, word, (ty.bits() / 8).into());
                let address = self.bin(B::Add, address, bytes);
                dst = Place::Mem { address, ty };
            }
            self.bin(B::And, offset, Value::Literal(ty, bits - 1))
        };
        let old = self.read(dst);
        let shifted = self.bin(B::Shr, old, offset);
        let low = self.bin(B::And, shifted, Value::Literal(ty, 1));
        let carry = self.bin(B::Ne, low, Value::Literal(ty, 0));
        if i.mnemonic() != M::Bt {
            let mask = self.bin(B::Shl, Value::Literal(ty, 1), offset);
            let value = match i.mnemonic() {
                M::Bts => self.bin(B::Or, old, mask),
                M::Btc => self.bin(B::Xor, old, mask),
                _ => {
                    let keep = self.emit(Op::Unary(Unary::Not, mask));
                    self.bin(B::And, old, keep)
                }
            };
            self.write(dst, value);
        }
        self.state.flags = Some(Flags::Bit(carry));
        Ok(())
    }

    /// Transcendental functions. The host owns the approximation.
    pub(super) fn x87_function(&mut self, function: X87Function, operands: &[Value]) -> Value {
        self.intrinsic(Intrinsic::X87(function), operands)
    }

    /// Store the whole status word. Generated code knows only C0, C2 and C3.
    pub(super) fn status_word(&mut self, a: Value, b: Value) -> Value {
        let conditions = self.comparison_bits(a, b);
        let conditions = self.emit(Op::Cast(Cast::ZeroExtend, conditions, Type::U16));
        let conditions = self.bin(B::Shl, conditions, 8u32.into());
        self.intrinsic(Intrinsic::X87Status, &[conditions])
    }
}
