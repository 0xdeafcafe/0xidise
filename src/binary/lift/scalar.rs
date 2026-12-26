//! Scalar SSE updates only the low lane except for memory loads, which
//! also clear the upper 96 bits. Entry lanes can be supplied by the caller.
use super::*;

pub(super) fn lane(reg: Register) -> Result<usize> {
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

    // Legacy CMPSS and CMPPS share four predicates. Bit 2 inverts the
    // entire result, including the unordered case. Neither writes EFLAGS.
    pub(super) fn comparison_mask(&mut self, a: Value, b: Value, imm: u8) -> Value {
        let condition = match imm & 3 {
            0 => self.bin(B::F32Eq, a, b),
            1 => self.bin(B::F32Lt, a, b),
            2 => {
                let less = self.bin(B::F32Lt, a, b);
                let equal = self.bin(B::F32Eq, a, b);
                self.bin(B::Or, less, equal)
            }
            _ => self.bin(B::F32Unordered, a, b),
        };
        let mask = if imm & 4 == 0 { u32::MAX } else { 0 };
        self.emit(Op::Select {
            condition,
            yes: mask.into(),
            no: (!mask).into(),
        })
    }

    fn xmm(&self, reg: Register) -> Result<Value> {
        self.state.xmm[lane(reg)?][0].ok_or("unknown XMM input")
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
            self.state.xmm[dst][0] = Some(self.emit(Op::Unary(Unary::I32ToF32, input)));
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
            M::Movss => right,
            M::Comiss | M::Ucomiss | M::Cmpss | M::Minss | M::Maxss => {
                if mode.exceptions != profile::Exceptions::Masked || mode.denormals_are_zero {
                    return Err("unsupported SSE comparison mode");
                }
                let left = self.xmm(i.op0_register())?;
                if m == M::Cmpss {
                    self.state.xmm[dst][0] =
                        Some(self.comparison_mask(left, right, i.immediate8()));
                    return Ok(());
                }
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
            M::Rcpss | M::Rsqrtss => self.intrinsic(
                crate::ir::Intrinsic::Reciprocal {
                    square_root: m == M::Rsqrtss,
                },
                &[right],
            ),
            _ => {
                let left = self.xmm(i.op0_register())?;
                let op = match m {
                    M::Addss => B::F32QuietAdd,
                    M::Subss => B::F32QuietSub,
                    M::Mulss => B::F32QuietMul,
                    M::Divss => B::F32QuietDiv,
                    _ => return Err("unsupported scalar arithmetic"),
                };
                self.bin(op, left, right)
            }
        };
        if m == M::Movss && i.op1_kind() == OpKind::Memory {
            self.state.xmm[dst] = [Some(0u32.into()); 4];
        }
        self.state.xmm[dst][0] = Some(result);
        Ok(())
    }
}
