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

    // Rust arithmetic doesn't specify the sign or payload of a NaN.
    // Masked SSE quiets the first NaN input, or returns the negative
    // indefinite for an invalid operation on numbers (e.g. zero / zero).
    fn scalar_result(&mut self, result: Value, first: Value, second: Option<Value>) -> Value {
        let is_nan = |builder: &mut Self, v: Value| {
            let magnitude = builder.bin(B::And, v, 0x7fff_ffffu32.into());
            builder.bin(B::Ult, 0x7f80_0000u32.into(), magnitude)
        };
        let mut nan = 0xffc0_0000u32.into();
        for input in second.into_iter().chain([first]) {
            let condition = is_nan(self, input);
            let quiet = self.bin(B::Or, input, 0x0040_0000u32.into());
            nan = self.emit(Op::Select {
                condition,
                yes: quiet,
                no: nan,
            });
        }
        let condition = is_nan(self, result);
        self.emit(Op::Select {
            condition,
            yes: nan,
            no: result,
        })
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
        let dst = lane(i.op0_register())?;
        if m == M::Cvtsi2ss {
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
            M::Sqrtss => {
                let result = self.emit(Op::Unary(Unary::F32Sqrt, right));
                self.scalar_result(result, right, None)
            }
            _ => {
                let left = self.xmm(i.op0_register())?;
                let op = match m {
                    M::Xorps => B::Xor,
                    M::Addss => B::F32Add,
                    M::Subss => B::F32Sub,
                    M::Mulss => B::F32Mul,
                    M::Divss => B::F32Div,
                    _ => return Err("unsupported scalar arithmetic"),
                };
                let result = self.bin(op, left, right);
                if op == B::Xor {
                    result
                } else {
                    self.scalar_result(result, left, Some(right))
                }
            }
        };
        self.state.xmm[dst] = Some(result);
        Ok(())
    }
}
