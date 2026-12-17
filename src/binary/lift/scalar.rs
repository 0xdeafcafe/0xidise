//! Scalar SSE with a known low lane. The ABI does not import XMM values
//! or track FP exception state. Never narrow a packed memory access.
use super::*;

fn lane(reg: Register) -> Result<usize> {
    if !reg.is_xmm() || reg.number() >= 8 {
        return Err("unsupported XMM register");
    }
    Ok(reg.number())
}

impl Builder {
    // Both COMISS and FCOMI clear SF and OF. For unordered inputs they set
    // CF, ZF and PF together. A simple ordered '<' therefore cannot stand
    // in for JB. Emit just the predicate a later flag consumer needs.
    pub(super) fn float_condition(&mut self, cc: C, a: Value, b: Value) -> Result<Value> {
        let test = match cc {
            C::s | C::o | C::l => return Ok(Value::Literal(Type::Bool, 0)),
            C::ns | C::no | C::ge => return Ok(Value::Literal(Type::Bool, 1)),
            C::p | C::np => self.bin(B::F32Unordered, a, b),
            C::a | C::be => self.bin(B::F32Lt, b, a),
            C::ae | C::b => {
                let greater = self.bin(B::F32Lt, b, a);
                let equal = self.bin(B::F32Eq, a, b);
                self.bin(B::Or, greater, equal)
            }
            C::e | C::ne | C::le | C::g => {
                let equal = self.bin(B::F32Eq, a, b);
                let unordered = self.bin(B::F32Unordered, a, b);
                self.bin(B::Or, equal, unordered)
            }
            _ => return Err("unsupported condition"),
        };
        Ok(if matches!(cc, C::np | C::be | C::b | C::ne | C::g) {
            self.emit(Op::Unary(Unary::Not, test))
        } else {
            test
        })
    }

    fn xmm(&self, reg: Register) -> Result<Value> {
        self.state.xmm[lane(reg)?].ok_or("unknown XMM input")
    }

    pub(super) fn scalar(&mut self, i: &Instruction, mode: profile::Sse) -> Result<()> {
        let m = i.mnemonic();
        if matches!(m, M::Addss | M::Subss | M::Mulss | M::Divss | M::Sqrtss)
            && mode != profile::Sse::default()
        {
            return Err("unsupported SSE arithmetic mode");
        }
        if i.op0_kind() == OpKind::Memory {
            if m != M::Movss {
                return Err("packed memory access");
            }
            let dst = self.place(i, 0)?;
            let source = self.xmm(i.op1_register())?;
            self.write(dst, source);
            return Ok(());
        }
        if m == M::Cvtsi2ss {
            let dst = lane(i.op0_register())?;
            if mode.rounding != profile::Rounding::NearestEven
                || mode.exceptions != profile::Exceptions::Masked
            {
                return Err("unsupported SSE conversion mode");
            }
            let input = self.operand(i, 1)?;
            self.state.xmm[dst] = Some(self.emit(Op::Unary(Unary::I32ToF32, input)));
            return Ok(());
        }
        if m == M::Xorps && i.op0_register() == i.op1_register() {
            let dst = lane(i.op0_register())?;
            self.state.xmm[dst] = Some(0u32.into());
            return Ok(());
        }
        let right = if i.op1_kind() == OpKind::Register {
            self.xmm(i.op1_register())?
        } else {
            if i.memory_size().size() != 4 {
                return Err("packed memory access");
            }
            self.operand(i, 1)?
        };
        if m == M::Cvttss2si {
            // This opcode truncates regardless of the rounding control.
            // Subnormals and signed zero all truncate to zero, even with DAZ.
            if mode.exceptions != profile::Exceptions::Masked {
                return Err("unsupported SSE conversion mode");
            }
            let dst = self.place(i, 0)?;
            let result = self.emit(Op::Unary(Unary::F32TruncToI32, right));
            self.write(dst, result);
            return Ok(());
        }
        let dst = lane(i.op0_register())?;
        let result = match m {
            M::Movss | M::Movaps | M::Movups => right,
            M::Comiss | M::Ucomiss | M::Minss | M::Maxss => {
                if mode.exceptions != profile::Exceptions::Masked || mode.denormals_are_zero {
                    return Err("unsupported SSE comparison mode");
                }
                let left = self.xmm(i.op0_register())?;
                if matches!(m, M::Comiss | M::Ucomiss) {
                    self.state.flags = Some(Flags::Float(left, right));
                    return Ok(());
                }
                // MINSS and MAXSS both forward the second operand verbatim
                // on ties (including opposite zeroes) and unordered inputs.
                let condition = if m == M::Minss {
                    self.bin(B::F32Lt, left, right)
                } else {
                    self.bin(B::F32Lt, right, left)
                };
                self.emit(Op::Select {
                    condition,
                    yes: left,
                    no: right,
                })
            }
            M::Sqrtss => self.emit(Op::Unary(Unary::F32QuietSqrt, right)),
            _ => {
                let left = self.xmm(i.op0_register())?;
                let op = match m {
                    M::Xorps => B::Xor,
                    M::Addss => B::F32QuietAdd,
                    M::Subss => B::F32QuietSub,
                    M::Mulss => B::F32QuietMul,
                    M::Divss => B::F32QuietDiv,
                    _ => return Err("unsupported scalar arithmetic"),
                };
                self.bin(op, left, right)
            }
        };
        self.state.xmm[dst] = Some(result);
        Ok(())
    }
}
