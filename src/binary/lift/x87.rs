//! Model only x87 values whose final binary32 projection is known. A rounded
//! projection can be stored, copied or have its sign changed. Feeding it to
//! more arithmetic could introduce an intermediate rounding that x87 never did.
use super::*;

#[derive(Clone, Copy)]
struct Float {
    bits: Value,
    exact: bool,
}

impl Float {
    fn operand(self) -> Result<Value> {
        if self.exact {
            Ok(self.bits)
        } else {
            Err("needs extended precision")
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct Stack {
    slots: [Option<Float>; 8],
}

impl Stack {
    pub(super) fn balanced(self) -> Result<()> {
        if self.slots[0].is_some() {
            Err("live x87 stack at boundary")
        } else {
            Ok(())
        }
    }

    fn get(self, n: usize) -> Result<Float> {
        self.slots[n].ok_or("unknown x87 input")
    }

    fn push(&mut self, value: Float) -> Result<()> {
        if self.slots[7].is_some() {
            return Err("x87 stack overflow");
        }
        self.slots.rotate_right(1);
        self.slots[0] = Some(value);
        Ok(())
    }

    fn pop(&mut self) {
        self.slots[0] = None;
        self.slots.rotate_left(1);
    }
}

impl Builder {
    // The host can choose its own NaN sign and payload. x87 instead
    // returns the negative indefinite for invalid arithmetic on numbers.
    // With NaN operands, unsigned magnitudes rank NaNs above infinity,
    // quiet above signalling, and larger payloads first. Ties keep ST(dst).
    fn float_result(&mut self, result: Value, dst: Value, src: Option<Value>) -> Value {
        let abs = 0x7fff_ffffu32.into();
        let inf = 0x7f80_0000u32.into();
        let magnitude = self.bin(B::And, dst, abs);
        let operand = if let Some(src) = src {
            let other = self.bin(B::And, src, abs);
            let condition = self.bin(B::Ult, magnitude, other);
            self.emit(Op::Select {
                condition,
                yes: src,
                no: dst,
            })
        } else {
            dst
        };
        let largest = self.bin(B::And, operand, abs);
        let input_nan = self.bin(B::Ult, inf, largest);
        let quiet = self.bin(B::Or, operand, 0x0040_0000u32.into());
        let nan = self.emit(Op::Select {
            condition: input_nan,
            yes: quiet,
            no: 0xffc0_0000u32.into(),
        });
        let magnitude = self.bin(B::And, result, abs);
        let condition = self.bin(B::Ult, inf, magnitude);
        self.emit(Op::Select {
            condition,
            yes: nan,
            no: result,
        })
    }

    pub(super) fn x87(&mut self, i: &Instruction, mode: profile::X87) -> Result<()> {
        use Code::*;
        // Loading binary32 and moving it through the stack are exact. Do
        // not let a host cast or arithmetic op choose the guest rounding.
        let arithmetic = || {
            if mode != profile::X87::default() {
                return Err("unsupported x87 arithmetic mode");
            }
            Ok(())
        };
        let mut stack = self.state.fp;
        match i.code() {
            Fld_m32fp | Fld1 | Fldz | Fild_m16int | Fild_m32int => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                if i.code() == Fild_m32int && mode.rounding != profile::Rounding::NearestEven {
                    return Err("unsupported x87 conversion mode");
                }
                let bits = match i.code() {
                    Fld1 => 1.0f32.to_bits().into(),
                    Fldz => 0u32.into(),
                    Fld_m32fp => {
                        // Masked FLD quiets a signalling NaN even for a plain copy.
                        let bits = self.operand(i, 0)?;
                        let abs = self.bin(B::And, bits, 0x7fff_ffffu32.into());
                        let condition = self.bin(B::Ult, 0x7f80_0000u32.into(), abs);
                        let yes = self.bin(B::Or, bits, 0x0040_0000u32.into());
                        self.emit(Op::Select {
                            condition,
                            yes,
                            no: bits,
                        })
                    }
                    _ => {
                        let mut n = self.operand(i, 0)?;
                        if i.code() == Fild_m16int {
                            n = self.emit(Op::Cast(Cast::SignExtend, n, Type::U32));
                        }
                        self.emit(Op::Unary(Unary::I32ToF32, n))
                    }
                };
                stack.push(Float {
                    bits,
                    exact: i.code() != Fild_m32int,
                })?;
            }
            Fld_sti => stack.push(stack.get(i.op0_register().number())?)?,
            Fxch_st0_sti => {
                let n = i.op1_register().number();
                stack.get(n)?;
                stack.slots.swap(0, n);
            }
            Fst_m32fp | Fstp_m32fp | Fst_sti | Fstp_sti => {
                let top = stack.get(0)?;
                if i.op0_kind() == OpKind::Memory {
                    let dst = self.place(i, 0)?;
                    self.write(dst, top.bits);
                } else {
                    let n = i.op0_register().number();
                    stack.get(n)?;
                    stack.slots[n] = Some(top);
                }
                if i.mnemonic() == M::Fstp {
                    stack.pop();
                }
            }
            Fabs | Fchs => {
                let mut top = stack.get(0)?;
                top.bits = if i.code() == Fabs {
                    self.bin(B::And, top.bits, 0x7fff_ffffu32.into())
                } else {
                    self.bin(B::Xor, top.bits, 0x8000_0000u32.into())
                };
                stack.slots[0] = Some(top);
            }
            Fsqrt => {
                arithmetic()?;
                let input = stack.get(0)?.operand()?;
                let result = self.emit(Op::Unary(Unary::F32Sqrt, input));
                let bits = self.float_result(result, input, None);
                stack.slots[0] = Some(Float { bits, exact: false });
            }
            Fadd_m32fp | Fmul_m32fp | Fsub_m32fp | Fsubr_m32fp | Fdiv_m32fp | Fdivr_m32fp
            | Fadd_st0_sti | Fmul_st0_sti | Fsub_st0_sti | Fsubr_st0_sti | Fdiv_st0_sti
            | Fdivr_st0_sti | Fadd_sti_st0 | Fmul_sti_st0 | Fsub_sti_st0 | Fsubr_sti_st0
            | Fdiv_sti_st0 | Fdivr_sti_st0 | Faddp_sti_st0 | Fmulp_sti_st0 | Fsubp_sti_st0
            | Fsubrp_sti_st0 | Fdivp_sti_st0 | Fdivrp_sti_st0 => {
                arithmetic()?;
                let (dst, mut right) = if i.op0_kind() == OpKind::Memory {
                    (0, self.operand(i, 0)?)
                } else {
                    (
                        i.op0_register().number(),
                        stack.get(i.op1_register().number())?.operand()?,
                    )
                };
                let mut left = stack.get(dst)?.operand()?;
                let operands = (left, right);
                let m = i.mnemonic();
                if matches!(m, M::Fsubr | M::Fsubrp | M::Fdivr | M::Fdivrp) {
                    std::mem::swap(&mut left, &mut right);
                }
                let op = match m {
                    M::Fadd | M::Faddp => B::F32Add,
                    M::Fmul | M::Fmulp => B::F32Mul,
                    M::Fsub | M::Fsubp | M::Fsubr | M::Fsubrp => B::F32Sub,
                    _ => B::F32Div,
                };
                let result = self.bin(op, left, right);
                let bits = self.float_result(result, operands.0, Some(operands.1));
                stack.slots[dst] = Some(Float { bits, exact: false });
                if matches!(
                    m,
                    M::Faddp | M::Fmulp | M::Fsubp | M::Fsubrp | M::Fdivp | M::Fdivrp
                ) {
                    stack.pop();
                }
            }
            _ => return Err("unsupported instruction"),
        }
        self.state.fp = stack;
        Ok(())
    }
}
