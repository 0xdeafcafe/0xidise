//! Keep stack slots in extended precision. A store projects a copy of
//! ST(0) and leaves the original intact unless the instruction also pops.
use super::*;
use crate::ir::Wide;

// An exact copy does not depend on the rounding-control field. Track
// the smallest format guaranteed to represent every possible input.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Format {
    Single,
    Double,
    Extended,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    value: Value,
    format: Format,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Stack {
    slots: [Option<Slot>; 8],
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

    fn slot(&self, n: usize) -> Result<Slot> {
        self.slots[n].ok_or("unknown x87 input")
    }

    fn get(&self, n: usize) -> Result<Value> {
        Ok(self.slot(n)?.value)
    }

    fn push(&mut self, value: Slot) -> Result<()> {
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
    fn store_integer(&mut self, i: &Instruction, top: Value, mode: profile::X87) -> Result<()> {
        use profile::Rounding::{NearestEven, TowardZero};
        if mode.exceptions != profile::Exceptions::Masked {
            return Err("unsupported x87 exception mode");
        }
        let rounding = if i.mnemonic() == M::Fisttp {
            TowardZero
        } else {
            mode.rounding
        };
        let wide = i.memory_size().size() == 8;
        let op = match (rounding, wide) {
            (NearestEven, true) => Unary::F80RoundToI64,
            (TowardZero, true) => Unary::F80TruncToI64,
            (NearestEven, false) => Unary::F80RoundToI32,
            (TowardZero, false) => Unary::F80TruncToI32,
            _ => return Err("unsupported x87 conversion mode"),
        };
        let word = self.emit(Op::Unary(op, top));
        if wide {
            return self.store_pair(i, word);
        }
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

    fn load_pair(&mut self, i: &Instruction) -> Result<Value> {
        // Keep the pair adjacent. One guest operand is one faultable
        // access, including for unaligned addresses and unused results.
        let address = self.address(i)?;
        let [lo, hi] = [0, 1].map(|lane| {
            self.emit(Op::Wide {
                address,
                width: Wide::Pair,
                lane,
                store: None,
            })
        });
        let lo = self.emit(Op::Cast(Cast::ZeroExtend, lo, Type::U64));
        let hi = self.emit(Op::Cast(Cast::ZeroExtend, hi, Type::U64));
        let hi = self.bin(B::Shl, hi, 32u32.into());
        Ok(self.bin(B::Or, hi, lo))
    }

    fn x87_memory(&mut self, i: &Instruction) -> Result<Value> {
        if i.memory_size().size() == 8 {
            let bits = self.load_pair(i)?;
            return Ok(self.emit(Op::Unary(Unary::F64ToF80, bits)));
        }
        let bits = self.operand(i, 0)?;
        Ok(self.emit(Op::Unary(Unary::F32ToF80, bits)))
    }

    fn store_pair(&mut self, i: &Instruction, bits: Value) -> Result<()> {
        let address = self.address(i)?;
        let lo = self.emit(Op::Cast(Cast::Truncate, bits, Type::U32));
        let hi = self.bin(B::Shr, bits, 32u32.into());
        let hi = self.emit(Op::Cast(Cast::Truncate, hi, Type::U32));
        for (lane, word) in [lo, hi].into_iter().enumerate() {
            self.ops.push(Op::Wide {
                address,
                width: Wide::Pair,
                lane: lane as u8,
                store: Some(word),
            });
        }
        Ok(())
    }

    pub(super) fn x87(&mut self, i: &Instruction, mode: profile::X87) -> Result<()> {
        use Code::*;
        // Loading binary32/64 and moving them through the stack are exact. Do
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
            Fcom_m32fp | Fcomp_m32fp | Fcom_m64fp | Fcomp_m64fp | Fcom_st0_sti | Fcomp_st0_sti
            | Fucom_st0_sti | Fucomp_st0_sti | Fcompp | Fucompp => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let a = stack.get(0)?;
                let b = match i.code() {
                    Fcom_m32fp | Fcomp_m32fp | Fcom_m64fp | Fcomp_m64fp => self.x87_memory(i)?,
                    Fcompp | Fucompp => stack.get(1)?,
                    _ => stack.get(i.op1_register().number())?,
                };
                stack.comparison = Some((self.bin(B::F80Relation, a, b), 0u32.into()));
                if matches!(i.mnemonic(), M::Fcomp | M::Fucomp | M::Fcompp | M::Fucompp) {
                    stack.pop();
                }
                if matches!(i.code(), Fcompp | Fucompp) {
                    stack.pop();
                }
            }
            Fld_m32fp | Fld_m64fp | Fld1 | Fldz | Fild_m16int | Fild_m32int | Fild_m64int => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let value = match i.code() {
                    Fld1 | Fldz => {
                        let n = u32::from(i.code() == Fld1);
                        self.emit(Op::Unary(Unary::I32ToF80, n.into()))
                    }
                    Fld_m32fp | Fld_m64fp => {
                        let raw = self.x87_memory(i)?;
                        self.emit(Op::Unary(Unary::F80Quiet, raw))
                    }
                    Fild_m64int => {
                        let bits = self.load_pair(i)?;
                        self.emit(Op::Unary(Unary::I64ToF80, bits))
                    }
                    _ => {
                        let mut n = self.operand(i, 0)?;
                        if i.code() == Fild_m16int {
                            n = self.emit(Op::Cast(Cast::SignExtend, n, Type::U32));
                        }
                        self.emit(Op::Unary(Unary::I32ToF80, n))
                    }
                };
                stack.push(Slot {
                    value,
                    format: match i.code() {
                        Fild_m64int => Format::Extended,
                        Fld_m64fp | Fild_m32int => Format::Double,
                        _ => Format::Single,
                    },
                })?;
            }
            Fld_sti => stack.push(stack.slot(i.op0_register().number())?)?,
            Fcomi_st0_sti | Fucomi_st0_sti | Fcomip_st0_sti | Fucomip_st0_sti => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let a = stack.get(0)?;
                let b = stack.get(i.op1_register().number())?;
                let order = self.bin(B::F80Relation, a, b);
                self.state.flags = Some(Flags::Float(order, 0u32.into()));
                if matches!(i.code(), Fcomip_st0_sti | Fucomip_st0_sti) {
                    stack.pop();
                }
            }
            Fxch_st0_sti => {
                let n = i.op1_register().number();
                stack.get(n)?;
                stack.slots.swap(0, n);
            }
            Fist_m16int | Fist_m32int | Fistp_m16int | Fistp_m32int | Fistp_m64int
            | Fisttp_m16int | Fisttp_m32int | Fisttp_m64int => {
                self.store_integer(i, stack.get(0)?, mode)?;
                if matches!(i.mnemonic(), M::Fistp | M::Fisttp) {
                    stack.pop();
                }
            }
            Fst_m32fp | Fstp_m32fp | Fst_m64fp | Fstp_m64fp | Fst_sti | Fstp_sti => {
                let top = stack.slot(0)?;
                if i.op0_kind() == OpKind::Memory {
                    let format = if matches!(i.code(), Fst_m64fp | Fstp_m64fp) {
                        Format::Double
                    } else {
                        Format::Single
                    };
                    if top.format > format && mode.rounding != profile::Rounding::NearestEven {
                        return Err("unsupported x87 conversion mode");
                    }
                    if format == Format::Double {
                        let bits = self.emit(Op::Unary(Unary::F80ToF64, top.value));
                        self.store_pair(i, bits)?;
                    } else {
                        let dst = self.place(i, 0)?;
                        let bits = self.emit(Op::Unary(Unary::F80ToF32, top.value));
                        self.write(dst, bits);
                    }
                } else {
                    let n = i.op0_register().number();
                    stack.get(n)?;
                    stack.slots[n] = Some(top);
                }
                if i.mnemonic() == M::Fstp {
                    stack.pop();
                }
            }
            Fabs | Fchs | Fsqrt => {
                let op = match i.code() {
                    Fabs => Unary::F80Abs,
                    Fchs => Unary::F80Neg,
                    _ => {
                        arithmetic()?;
                        Unary::F80Sqrt
                    }
                };
                let top = stack.slot(0)?;
                stack.slots[0] = Some(Slot {
                    value: self.emit(Op::Unary(op, top.value)),
                    format: if i.code() == Fsqrt {
                        Format::Extended
                    } else {
                        top.format
                    },
                });
            }
            Fadd_m32fp | Fmul_m32fp | Fsub_m32fp | Fsubr_m32fp | Fdiv_m32fp | Fdivr_m32fp
            | Fadd_m64fp | Fmul_m64fp | Fsub_m64fp | Fsubr_m64fp | Fdiv_m64fp | Fdivr_m64fp
            | Fadd_st0_sti | Fmul_st0_sti | Fsub_st0_sti | Fsubr_st0_sti | Fdiv_st0_sti
            | Fdivr_st0_sti | Fadd_sti_st0 | Fmul_sti_st0 | Fsub_sti_st0 | Fsubr_sti_st0
            | Fdiv_sti_st0 | Fdivr_sti_st0 | Faddp_sti_st0 | Fmulp_sti_st0 | Fsubp_sti_st0
            | Fsubrp_sti_st0 | Fdivp_sti_st0 | Fdivrp_sti_st0 => {
                arithmetic()?;
                let (dst, right) = if i.op0_kind() == OpKind::Memory {
                    (0, self.x87_memory(i)?)
                } else {
                    (
                        i.op0_register().number(),
                        stack.get(i.op1_register().number())?,
                    )
                };
                let m = i.mnemonic();
                let op = match m {
                    M::Fadd | M::Faddp => B::F80Add,
                    M::Fmul | M::Fmulp => B::F80Mul,
                    M::Fsub | M::Fsubp => B::F80Sub,
                    M::Fsubr | M::Fsubrp => B::F80ReverseSub,
                    M::Fdivr | M::Fdivrp => B::F80ReverseDiv,
                    _ => B::F80Div,
                };
                stack.slots[dst] = Some(Slot {
                    value: self.bin(op, stack.get(dst)?, right),
                    format: Format::Extended,
                });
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
    use crate::ir::{EXTENDED_SOURCE, MEMORY_SOURCE, StackLayout};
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
        let mut src = format!("{MEMORY_SOURCE}\n{EXTENDED_SOURCE}\n");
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
        assert!(lower(&[0xd9, 0, 0xd8, 0, 0xdb, 0x19, 0xc3], &p).is_ok());
        p.target.x87.rounding = profile::Rounding::Up;
        assert_eq!(
            lower(&code, &p).unwrap_err(),
            "unsupported x87 conversion mode"
        );
        p.target.x87.rounding = profile::Rounding::TowardZero;
        assert!(lower(&code, &p).is_ok());
    }
}
