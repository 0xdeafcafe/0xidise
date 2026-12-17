//! Model only x87 values whose final binary32 projection is known. A rounded
//! projection can be stored, copied or have its sign changed. Feeding it to
//! more arithmetic could introduce an intermediate rounding that x87 never did.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Float {
    bits: Value,
    source: Source,
}

// Keep the exact source of an integer conversion separate from the
// binary32 projection used by FST. In particular FST without a pop must
// not round ST(0) for a subsequent FISTP.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Binary32,
    Integer(Value),
    Product(Value, Value),
    Projected,
}

impl Float {
    fn operand(self) -> Result<Value> {
        if matches!(self.source, Source::Binary32) {
            Ok(self.bits)
        } else {
            Err("needs extended precision")
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Stack {
    slots: [Option<Float>; 8],
    pub(super) comparison: Option<(Value, Value)>,
}

// C0, C2 and C3 appear in AH bits 0, 2 and 6. TOP, exception flags and
// the remaining status bits are not represented in the projected ABI.
pub(super) fn status_mask(i: &Instruction) -> Option<u8> {
    (i.mnemonic() == M::Test
        && i.op0_register() == Register::AH
        && i.op1_kind() == OpKind::Immediate8
        && i.immediate8() & !0x45 == 0)
        .then(|| i.immediate8())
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
    fn store_integer(&mut self, i: &Instruction, top: Float, mode: profile::X87) -> Result<()> {
        use profile::Rounding::{NearestEven, TowardZero};
        if mode.exceptions != profile::Exceptions::Masked {
            return Err("unsupported x87 exception mode");
        }
        let word = match (top.source, mode.rounding) {
            (Source::Integer(n), _) => n,
            (Source::Binary32, NearestEven) => self.emit(Op::Unary(Unary::F32RoundToI32, top.bits)),
            (Source::Binary32, TowardZero) => self.emit(Op::Unary(Unary::F32TruncToI32, top.bits)),
            (Source::Product(a, b), NearestEven) => self.bin(B::F32ProductToI32, a, b),
            (Source::Projected, _) => return Err("needs extended precision"),
            _ => return Err("unsupported x87 conversion mode"),
        };
        let dst = self.place(i, 0)?;
        let result = if dst.ty() == Type::U16 {
            // Narrow only when the rounded dword fits. Dword indefinite
            // is outside i16 too, so both failures yield word indefinite.
            let narrow = self.emit(Op::Cast(Cast::Truncate, word, Type::U16));
            let extended = self.emit(Op::Cast(Cast::SignExtend, narrow, Type::U32));
            let fits = self.bin(B::Eq, word, extended);
            self.emit(Op::Select {
                condition: fits,
                yes: narrow,
                no: Value::Literal(Type::U16, 0x8000),
            })
        } else {
            word
        };
        self.write(dst, result);
        Ok(())
    }

    // C0/C2/C3 and CF/PF/ZF occupy the same positions in the high byte
    // of the x87 status word and the low byte of EFLAGS respectively.
    pub(super) fn comparison_bits(&mut self, a: Value, b: Value) -> Value {
        let byte = |v| Value::Literal(Type::U8, v);
        let less = self.bin(B::F32Lt, a, b);
        let equal = self.bin(B::F32Eq, a, b);
        let unordered = self.bin(B::F32Unordered, a, b);
        let ordered = self.emit(Op::Select {
            condition: less,
            yes: byte(1),
            no: byte(0),
        });
        let ordered = self.emit(Op::Select {
            condition: equal,
            yes: byte(0x40),
            no: ordered,
        });
        self.emit(Op::Select {
            condition: unordered,
            yes: byte(0x45),
            no: ordered,
        })
    }

    pub(super) fn test_status(&mut self, i: &Instruction) -> Result<()> {
        let (a, b) = self.state.status_ax.ok_or("unknown x87 comparison")?;
        let mask = status_mask(i).ok_or("unavailable x87 status bits")?;
        let left = self.comparison_bits(a, b);
        let right = Value::Literal(Type::U8, u64::from(mask));
        let result = self.bin(B::And, left, right);
        self.state.flags = Some(Flags::Integer(IntegerFlags {
            op: B::And,
            left,
            right,
            result,
            ty: Type::U8,
            preserves_carry: false,
        }));
        Ok(())
    }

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
        // Never reuse condition codes across an unmodelled status update.
        if i.code() != Fnstsw_AX {
            stack.comparison = None;
        }
        match i.code() {
            Fnstsw_AX => {
                self.state.status_ax = Some(stack.comparison.ok_or("unknown x87 comparison")?);
            }
            Fcom_m32fp | Fcomp_m32fp | Fcom_st0_sti | Fcomp_st0_sti | Fucom_st0_sti
            | Fucomp_st0_sti | Fcompp | Fucompp => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let a = stack.get(0)?.operand()?;
                let b = match i.code() {
                    Fcom_m32fp | Fcomp_m32fp => self.operand(i, 0)?,
                    Fcompp | Fucompp => stack.get(1)?.operand()?,
                    _ => stack.get(i.op1_register().number())?.operand()?,
                };
                stack.comparison = Some((a, b));
                if matches!(i.mnemonic(), M::Fcomp | M::Fucomp | M::Fcompp | M::Fucompp) {
                    stack.pop();
                }
                if matches!(i.code(), Fcompp | Fucompp) {
                    stack.pop();
                }
            }
            Fld_m32fp | Fld1 | Fldz | Fild_m16int | Fild_m32int => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                if i.code() == Fild_m32int && mode.rounding != profile::Rounding::NearestEven {
                    return Err("unsupported x87 conversion mode");
                }
                let mut source = Source::Binary32;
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
                        } else {
                            source = Source::Integer(n);
                        }
                        self.emit(Op::Unary(Unary::I32ToF32, n))
                    }
                };
                stack.push(Float { bits, source })?;
            }
            Fld_sti => stack.push(stack.get(i.op0_register().number())?)?,
            Fcomi_st0_sti | Fucomi_st0_sti | Fcomip_st0_sti | Fucomip_st0_sti => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                // The comparison happens at x87 precision. Only exact
                // binary32 operands have the same ordering after projection.
                let a = stack.get(0)?.operand()?;
                let b = stack.get(i.op1_register().number())?.operand()?;
                self.state.flags = Some(Flags::Float(a, b));
                if matches!(i.code(), Fcomip_st0_sti | Fucomip_st0_sti) {
                    stack.pop();
                }
            }
            Fxch_st0_sti => {
                let n = i.op1_register().number();
                stack.get(n)?;
                stack.slots.swap(0, n);
            }
            Fist_m16int | Fist_m32int | Fistp_m16int | Fistp_m32int => {
                self.store_integer(i, stack.get(0)?, mode)?;
                if i.mnemonic() == M::Fistp {
                    stack.pop();
                }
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
                if !matches!(top.source, Source::Binary32) {
                    top.source = Source::Projected;
                }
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
                stack.slots[0] = Some(Float {
                    bits,
                    source: Source::Projected,
                });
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
                let source = if op == B::F32Mul {
                    Source::Product(left, right)
                } else {
                    Source::Projected
                };
                stack.slots[dst] = Some(Float { bits, source });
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{FLOAT32_SOURCE, MEMORY_SOURCE, StackLayout};
    use iced_x86::{Decoder, DecoderOptions};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    fn lower(bytes: &[u8], profile: &Profile) -> Result<Function> {
        let code = Decoder::with_ip(32, bytes, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        lift(
            0x1000,
            &code,
            &mut Context::new(&BTreeMap::new(), PRIMARY, profile),
        )
    }

    #[test]
    fn integer_stores_keep_ties_invalid_results_and_fault_order() {
        let mut src = format!("{MEMORY_SOURCE}\n{FLOAT32_SOURCE}\n");
        for (name, bytes) in [
            // fld [eax]; fist word [ecx]; fistp dword [ecx]
            ("convert", &[0xd9, 0, 0xdf, 0x11, 0xdb, 0x19, 0xc3][..]),
            // fld [eax]; fmul [eax+4]; fst [ecx]; fistp dword [ecx]
            (
                "product",
                &[0xd9, 0, 0xd8, 0x48, 4, 0xd9, 0x11, 0xdb, 0x19, 0xc3],
            ),
            // fild dword [eax]; fistp dword [ecx]
            ("copy_int", &[0xdb, 0, 0xdb, 0x19, 0xc3]),
        ] {
            let code = lower(bytes, &Profile::default())
                .unwrap()
                .compile_with_stack(StackLayout {
                    pointer: 4,
                    first_argument: 4,
                    argument_stride: 4,
                })
                .unwrap();
            src += &code.source.replacen("candidate", name, 1);
        }
        src += r#"
struct Bus { input: [u32;2], writes: Vec<(u8,u32)>, step: usize, fault: usize }
impl Bus {
    fn new(a:u32,b:u32,fault:usize)->Self { Self { input:[a,b], writes:vec![],step:0,fault } }
    fn check(&mut self)->Result<(),usize> {
        self.step+=1;
        if self.step==self.fault {Err(self.step)} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((a,w),(4*self.step as u32,4));
        self.check()?;
        Ok(self.input[(a/4) as usize])
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!(a,8);
        self.check()?;
        self.writes.push((w,v));
        Ok(())
    }
}
fn main(){
    for (x,n) in [
        (0.5f32,0i32),(-0.5,0),(1.5,2),(2.5,2),(-2.5,-2),(-1.5,-2),
        (32767.5,32768),(-32768.5,-32768),(65537.,65537),
        (f32::from_bits(0x4effffff),2147483520),
        (2147483648.,i32::MIN),(f32::INFINITY,i32::MIN),
        (f32::from_bits(0x7f800001),i32::MIN),(f32::NAN,i32::MIN)
    ] {
        let mut bus=Bus::new(x.to_bits(),0,0);
        assert_eq!(convert(0,8,&mut bus),Ok(0));
        let short=i16::try_from(n).unwrap_or(i16::MIN) as u16;
        assert_eq!(bus.writes,[(2,short as u32),(4,n as u32)]);
    }
    // The exact product is just above 0.5, but its f32 projection is 0.5.
    let writes = [(4,0.5f32.to_bits()),(4,1)];
    for fault in 1..=5 {
        let mut bus=Bus::new(0x3f800001,0x3effffff,fault);
        assert_eq!(product(0,8,&mut bus),if fault<=4 {Err(fault)} else {Ok(0)});
        assert_eq!(bus.step, fault.min(4));
        assert_eq!(bus.writes, &writes[..fault.saturating_sub(3)]);
    }
    let mut bus=Bus::new(0x01000001,0,0);
    assert_eq!(copy_int(0,8,&mut bus),Ok(0));
    assert_eq!(bus.writes,[(4,0x01000001)]);
}
"#;
        compile_and_run("x87-integer-stores", &src);
    }

    #[test]
    fn integer_store_requires_a_supported_exact_source_and_mode() {
        let mut p = Profile::default();
        let code = [0xd9, 0, 0xdb, 0x19, 0xc3];
        assert_eq!(
            lower(&[0xd9, 0, 0xd8, 0, 0xdb, 0x19, 0xc3], &p).unwrap_err(),
            "needs extended precision"
        );
        p.target.x87.rounding = profile::Rounding::Up;
        assert_eq!(
            lower(&code, &p).unwrap_err(),
            "unsupported x87 conversion mode"
        );
        p.target.x87.rounding = profile::Rounding::TowardZero;
        assert!(lower(&code, &p).is_ok());
    }
}
