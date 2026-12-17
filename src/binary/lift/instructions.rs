//! Single-instruction operations whose old operands survive one or more
//! writes. Capture the effective address and all inputs before a register
//! alias (e.g. XADD [ecx],ecx) can change them.
use super::*;

impl Builder {
    // The block decoder rejects LOCK. Plain load/store cannot implement
    // locked operations, including implicitly locked XCHG with memory.
    pub(super) fn exchange(&mut self, i: &Instruction) -> Result<()> {
        let dst = self.place(i, 0)?;
        let src = self.place(i, 1)?;
        let old = self.read(dst);
        let incoming = self.read(src);
        let ty = dst.ty();
        let (op, left, right) = if i.mnemonic() == M::Xadd {
            (B::Add, old, incoming)
        } else {
            let accumulator = Place::Reg {
                index: 0,
                ty,
                shift: 0,
            };
            let expected = self.read(accumulator);
            let condition = self.bin(B::Eq, expected, old);
            let replacement = self.emit(Op::Select {
                condition,
                yes: incoming,
                no: old,
            });
            // On success old already equals the accumulator. Write it first
            // so CMPXCHG eax,ecx can still replace EAX. Even a failed
            // comparison performs the destination write and can fault.
            self.write(accumulator, old);
            self.write(dst, replacement);
            (B::Sub, expected, old)
        };
        let result = self.bin(op, left, right);
        if op == B::Add {
            self.write(src, old);
            self.write(dst, result);
        }
        self.state.flags = Some(Flags::Integer(IntegerFlags {
            op,
            left,
            right,
            result,
            ty,
            preserves_carry: false,
        }));
        Ok(())
    }

    pub(super) fn increment_condition(&mut self, f: IntegerFlags, carry: Value, cc: C) -> Value {
        let mut test = carry;
        if matches!(cc, C::be | C::a) {
            let zero = self.bin(B::Eq, f.result, Value::Literal(f.ty, 0));
            test = self.bin(B::Or, carry, zero);
        }
        if matches!(cc, C::ae | C::a) {
            test = self.emit(Op::Unary(Unary::Not, test));
        }
        test
    }

    pub(super) fn load_string(&mut self, i: &Instruction) -> Result<()> {
        if i.op1_kind() != OpKind::MemorySegESI {
            return Err("unsupported address size");
        }
        let step = match self.state.direction {
            Direction::Forward => B::Add,
            Direction::Backward => B::Sub,
            Direction::Unknown => return Err("unknown string direction"),
        };
        let dst = self.place(i, 0)?;
        let ty = dst.ty();
        let address = self.state.regs[6];
        let value = self.emit(Op::Load { address, ty });
        self.write(dst, value);
        self.state.regs[6] = self.bin(step, address, (ty.bits() / 8).into());
        Ok(())
    }
}
