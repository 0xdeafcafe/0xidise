//! Keep stack slots in extended precision. A store projects a copy of
//! ST(0) and leaves the original intact unless the instruction also pops.
use super::*;
use crate::ir::{Wide, X87Function};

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
    /// No comparison in generated code set the condition bits, so the
    /// processor's own word is complete. A call ends this.
    pub(super) native: bool,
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
    // The projected ABI exposes at most two live values in ST order.
    // Intermediate instructions can still use all eight physical slots.
    const MAX_BOUNDARY: u8 = 2;

    /// The caller reserves `count` consecutive Type::F80 input slots.
    /// An unknown input has no narrower format guarantee.
    pub(super) fn entry(first_slot: usize, count: u8) -> Result<Self> {
        if count > Self::MAX_BOUNDARY {
            return Err("unsupported x87 input count");
        }
        let end = first_slot
            .checked_add(usize::from(count))
            .ok_or("x87 input slot overflow")?;
        let mut stack = Self::default();
        for (slot, input) in stack.slots.iter_mut().zip(first_slot..end) {
            *slot = Some(Slot {
                value: Value::Slot(input),
                format: Format::Extended,
            });
        }
        Ok(stack)
    }

    /// Require exactly ST(0)..ST(count-1) at this return. Never pad a
    /// missing result, discard an extra live slot or round a returned value.
    pub(super) fn results(self, count: u8) -> Result<Vec<Value>> {
        if count == 0 {
            self.balanced()?;
            return Ok(Vec::new());
        }
        if count > Self::MAX_BOUNDARY {
            return Err("unsupported x87 result count");
        }
        let n = usize::from(count);
        if self.slots[n..].iter().any(Option::is_some) {
            return Err("unexpected live x87 result");
        }
        self.slots[..n]
            .iter()
            .map(|slot| slot.map(|s| s.value).ok_or("missing x87 result"))
            .collect()
    }

    /// Contiguous values, ST(0) first.
    pub(super) fn holding(values: &[Value]) -> Result<Self> {
        let mut stack = Self::default();
        if values.len() > stack.slots.len() {
            return Err("x87 stack overflow");
        }
        for (slot, &value) in stack.slots.iter_mut().zip(values) {
            *slot = Some(Slot {
                value,
                format: Format::Extended,
            });
        }
        Ok(stack)
    }

    pub(super) fn depth(&self) -> u8 {
        self.slots.iter().flatten().count() as u8
    }

    /// Every live value in ST order. FFREE is not lifted, so there is no gap.
    pub(super) fn live(&self) -> Result<Vec<Value>> {
        let depth = usize::from(self.depth());
        self.slots[..depth]
            .iter()
            .map(|slot| slot.map(|s| s.value).ok_or("unknown x87 input"))
            .collect()
    }

    pub(super) fn values(&self) -> Vec<Value> {
        self.slots.iter().flatten().map(|s| s.value).collect()
    }

    /// Rebind the live values to consecutive slots, keeping their formats.
    pub(super) fn carried(self, first: usize) -> Self {
        let mut next = first;
        Self {
            slots: self.slots.map(|slot| {
                slot.map(|s| {
                    next += 1;
                    Slot {
                        value: Value::Slot(next - 1),
                        format: s.format,
                    }
                })
            }),
            comparison: None,
            native: self.native,
        }
    }

    /// Two carried stacks agree when the same registers are live.
    pub(super) fn meet(self, other: Self) -> Result<Self> {
        let mut out = self;
        for (a, b) in out.slots.iter_mut().zip(other.slots) {
            match (a, b) {
                (Some(a), Some(b)) => a.format = a.format.max(b.format),
                (None, None) => {}
                _ => return Err("live x87 stack at boundary"),
            }
        }
        out.native &= other.native;
        Ok(out)
    }

    pub(super) fn balanced(self) -> Result<()> {
        if self.slots.iter().any(Option::is_some) {
            Err("live x87 stack at boundary")
        } else {
            Ok(())
        }
    }

    fn slot(&self, n: usize) -> Result<Slot> {
        self.slots
            .get(n)
            .copied()
            .flatten()
            .ok_or("unknown x87 input")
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
        use iced_x86::MemorySize;
        // The operand format matters even at the same width. Convert signed
        // integers directly to extended precision, without a binary32 step.
        let (op, bits) = match i.memory_size() {
            MemorySize::Int16 => {
                let word = self.operand(i, 0)?;
                (
                    Unary::I32ToF80,
                    self.emit(Op::Cast(Cast::SignExtend, word, Type::U32)),
                )
            }
            MemorySize::Int32 => (Unary::I32ToF80, self.operand(i, 0)?),
            MemorySize::Int64 => (Unary::I64ToF80, self.load_pair(i)?),
            MemorySize::Float32 => (Unary::F32ToF80, self.operand(i, 0)?),
            MemorySize::Float64 => (Unary::F64ToF80, self.load_pair(i)?),
            _ => return Err("unsupported x87 memory format"),
        };
        Ok(self.emit(Op::Unary(op, bits)))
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
        // Never reuse condition codes across an unmodelled status update. Moves
        // only change C1, which the projected word leaves out, and compilers
        // schedule them between a comparison and the read of its result.
        if !matches!(
            i.code(),
            Fnstsw_AX
                | Fnstsw_m2byte
                | Fnstcw_m2byte
                | Fldcw_m2byte
                | Fnclex
                | Wait
                | Fld_m32fp
                | Fld_m64fp
                | Fld_m80fp
                | Fld_sti
                | Fld1
                | Fldz
                | Fild_m16int
                | Fild_m32int
                | Fild_m64int
                | Fst_m32fp
                | Fst_m64fp
                | Fst_sti
                | Fstp_m32fp
                | Fstp_m64fp
                | Fstp_m80fp
                | Fstp_sti
                | Fxch_st0_sti
        ) {
            // Arithmetic leaves C0, C2 and C3 undefined. These define them.
            stack.native &= !matches!(i.mnemonic(), M::Fprem | M::Fprem1 | M::Fxam);
            stack.comparison = None;
        }
        match i.code() {
            Fnstsw_AX | Fnstsw_m2byte if stack.comparison.is_none() && stack.native => {
                let word = self.intrinsic(crate::ir::Intrinsic::ReadX87Status, &[]);
                let dst = self.place(i, 0)?;
                self.write(dst, word);
                if i.code() == Fnstsw_AX {
                    self.state.status_ax = None;
                }
            }
            Fnclex => self.effect(crate::ir::Intrinsic::ClearX87Exceptions, &[]),
            Fnsave_m108byte | Frstor_m108byte => {
                // The image would show the registers, so only an empty stack fits.
                stack.balanced()?;
                let address = self.address(i)?;
                let kind = if i.code() == Fnsave_m108byte {
                    crate::ir::Intrinsic::SaveX87
                } else {
                    crate::ir::Intrinsic::RestoreX87
                };
                self.effect(kind, &[address]);
                stack.native = true;
            }
            Fldcw_m2byte => {
                let place = self.place(i, 0)?;
                let value = self.read(place);
                self.effect(crate::ir::Intrinsic::WriteX87Control, &[value]);
            }
            Fnstsw_AX | Fnstsw_m2byte => {
                let (a, b) = stack.comparison.ok_or("unknown x87 comparison")?;
                let dst = self.place(i, 0)?;
                let word = self.status_word(a, b);
                self.write(dst, word);
                if i.code() == Fnstsw_AX {
                    self.state.status_ax = Some((a, b));
                }
            }
            Fnstcw_m2byte => {
                let value = self.intrinsic(crate::ir::Intrinsic::ReadX87Control, &[]);
                let place = self.place(i, 0)?;
                self.write(place, value);
            }
            // These move all 80 bits and never change a signalling NaN.
            Fld_m80fp => {
                let address = self.address(i)?;
                let mut words = [address; 3];
                for (word, (offset, ty)) in
                    words
                        .iter_mut()
                        .zip([(0u32, Type::U32), (4, Type::U32), (8, Type::U16)])
                {
                    let address = self.bin(B::Add, address, offset.into());
                    *word = self.emit(Op::Load { address, ty });
                }
                words[2] = self.emit(Op::Cast(Cast::ZeroExtend, words[2], Type::U32));
                let value = self.assemble(words);
                stack.push(Slot {
                    value,
                    format: Format::Extended,
                })?;
            }
            Fstp_m80fp => {
                let address = self.address(i)?;
                let [low, high, sign] = self.split(stack.get(0)?);
                let sign = self.emit(Op::Cast(Cast::Truncate, sign, Type::U16));
                for (offset, value) in [(0u32, low), (4, high), (8, sign)] {
                    let address = self.bin(B::Add, address, offset.into());
                    self.ops.push(Op::Store { address, value });
                }
                stack.pop();
            }
            Ftst => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let zero = self.emit(Op::Unary(Unary::I32ToF80, 0u32.into()));
                let order = self.bin(B::F80Relation, stack.get(0)?, zero);
                stack.comparison = Some((order, 0u32.into()));
                stack.native = false;
            }
            Wait if mode.exceptions == profile::Exceptions::Masked => {}
            Fldpi | Fldl2e | Fldl2t | Fldlg2 | Fldln2 => {
                if mode.exceptions != profile::Exceptions::Masked
                    || mode.rounding != profile::Rounding::NearestEven
                {
                    return Err("unsupported x87 constant mode");
                }
                // The processor rounds these from a wider internal value.
                let (significand, exponent) = match i.code() {
                    Fldpi => (0xc90f_daa2_2168_c235, 0x4000),
                    Fldl2e => (0xb8aa_3b29_5c17_f0bc, 0x3fff),
                    Fldl2t => (0xd49a_784b_cd1b_8afe, 0x4000),
                    Fldlg2 => (0x9a20_9a84_fbcf_f799, 0x3ffd),
                    _ => (0xb172_17f7_d1cf_79ac, 0x3ffe),
                };
                let value = self.bin(
                    B::F80FromParts,
                    Value::Literal(Type::U64, significand),
                    exponent.into(),
                );
                stack.push(Slot {
                    value,
                    format: Format::Extended,
                })?;
            }
            Fxtract => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let value = stack.get(0)?;
                let format = Format::Extended;
                let exponent = self.x87_function(X87Function::Exponent, &[value]);
                let significand = self.x87_function(X87Function::Significand, &[value]);
                stack.slots[0] = Some(Slot {
                    value: exponent,
                    format,
                });
                stack.push(Slot {
                    value: significand,
                    format,
                })?;
            }
            Fsin | Fcos | Fptan | F2xm1 | Frndint | Fpatan | Fyl2x | Fyl2xp1 | Fscale | Fprem
            | Fxam => {
                if mode.exceptions != profile::Exceptions::Masked {
                    return Err("unsupported x87 exception mode");
                }
                let (function, two, pops) = match i.code() {
                    Fsin => (X87Function::Sine, false, false),
                    Fcos => (X87Function::Cosine, false, false),
                    Fptan => (X87Function::Tangent, false, false),
                    F2xm1 => (X87Function::Exp2Minus1, false, false),
                    Frndint => (X87Function::RoundToInteger, false, false),
                    Fpatan => (X87Function::Arctangent, true, true),
                    Fyl2x => (X87Function::ScaledLog2, true, true),
                    Fyl2xp1 => (X87Function::ScaledLog2Plus1, true, true),
                    Fprem => (X87Function::PartialRemainder, true, false),
                    Fxam => (X87Function::Examine, false, false),
                    _ => (X87Function::Scale, true, false),
                };
                let mut operands = vec![stack.get(0)?];
                if two {
                    operands.push(stack.get(1)?);
                }
                let format = if i.code() == Fxam {
                    stack.slot(0)?.format
                } else {
                    Format::Extended
                };
                let value = self.x87_function(function, &operands);
                if pops {
                    stack.pop();
                }
                stack.slots[0] = Some(Slot { value, format });
                // The processor that ran these still has their condition bits.
                stack.native |= matches!(i.code(), Fprem | Fxam);
                if i.code() == Fptan {
                    let one = self.emit(Op::Unary(Unary::I32ToF80, 1u32.into()));
                    stack.push(Slot {
                        value: one,
                        format: Format::Single,
                    })?;
                }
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
                stack.native = false;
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
                    _ => self.x87_memory(i)?,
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
            Fcmovb_st0_sti | Fcmove_st0_sti | Fcmovbe_st0_sti | Fcmovu_st0_sti
            | Fcmovnb_st0_sti | Fcmovne_st0_sti | Fcmovnbe_st0_sti | Fcmovnu_st0_sti => {
                let (old, new) = (stack.slot(0)?, stack.slot(i.op1_register().number())?);
                let condition = self.condition(match i.code() {
                    Fcmovb_st0_sti => C::b,
                    Fcmove_st0_sti => C::e,
                    Fcmovbe_st0_sti => C::be,
                    Fcmovu_st0_sti => C::p,
                    Fcmovnb_st0_sti => C::ae,
                    Fcmovne_st0_sti => C::ne,
                    Fcmovnbe_st0_sti => C::a,
                    _ => C::np,
                })?;
                stack.slots[0] = Some(Slot {
                    value: self.emit(Op::Select {
                        condition,
                        yes: new.value,
                        no: old.value,
                    }),
                    format: old.format.max(new.format),
                });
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
            | Fiadd_m16int | Fimul_m16int | Fisub_m16int | Fisubr_m16int | Fidiv_m16int
            | Fidivr_m16int | Fiadd_m32int | Fimul_m32int | Fisub_m32int | Fisubr_m32int
            | Fidiv_m32int | Fidivr_m32int | Fadd_st0_sti | Fmul_st0_sti | Fsub_st0_sti
            | Fsubr_st0_sti | Fdiv_st0_sti | Fdivr_st0_sti | Fadd_sti_st0 | Fmul_sti_st0
            | Fsub_sti_st0 | Fsubr_sti_st0 | Fdiv_sti_st0 | Fdivr_sti_st0 | Faddp_sti_st0
            | Fmulp_sti_st0 | Fsubp_sti_st0 | Fsubrp_sti_st0 | Fdivp_sti_st0 | Fdivrp_sti_st0 => {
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
                    M::Fadd | M::Faddp | M::Fiadd => B::F80Add,
                    M::Fmul | M::Fmulp | M::Fimul => B::F80Mul,
                    M::Fsub | M::Fsubp | M::Fisub => B::F80Sub,
                    M::Fsubr | M::Fsubrp | M::Fisubr => B::F80ReverseSub,
                    M::Fdivr | M::Fdivrp | M::Fidivr => B::F80ReverseDiv,
                    M::Fdiv | M::Fdivp | M::Fidiv => B::F80Div,
                    _ => unreachable!(),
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
        self.state.fp_peak = self.state.fp_peak.max(stack.depth());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{EXTENDED_SOURCE, MEMORY_SOURCE, StackLayout};
    use iced_x86::{Decoder, DecoderOptions};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    #[test]
    fn boundary_requires_exact_depth_and_keeps_st_order() {
        for count in 0..=2 {
            let stack = Stack::entry(42, count).unwrap();
            for n in 0..usize::from(count) {
                assert!(stack.slot(n).unwrap().format == Format::Extended);
            }
            assert!(stack.get(usize::from(count)).is_err());
            for proposed in 0..=2 {
                assert_eq!(stack.results(proposed).is_ok(), proposed == count);
            }
        }
        let mut stack = Stack::entry(42, 2).unwrap();
        assert_eq!(
            stack.results(2).unwrap(),
            [Value::Slot(42), Value::Slot(43)]
        );
        stack.pop();
        assert_eq!(stack.results(1).unwrap(), [Value::Slot(43)]);
        assert_eq!(stack.results(0).unwrap_err(), "live x87 stack at boundary");
        stack.pop();
        assert!(stack.results(0).unwrap().is_empty());
    }

    #[test]
    fn a_hole_or_a_value_below_the_declared_results_invalidates_the_return() {
        let mut stack = Stack::entry(8, 2).unwrap();
        stack.slots[0] = None;
        for count in 0..=2 {
            assert!(stack.results(count).is_err());
        }
        let mut stack = Stack::entry(8, 2).unwrap();
        stack.slots.swap(1, 7);
        assert!(stack.results(1).is_err());
        assert!(stack.results(2).is_err());
    }

    #[test]
    fn contract_limits_do_not_cut_down_scratch_capacity() {
        let mut stack = Stack::entry(8, 2).unwrap();
        let top = stack.slot(0).unwrap();
        for _ in 2..8 {
            stack.push(top).unwrap();
        }
        assert_eq!(stack.push(top).unwrap_err(), "x87 stack overflow");
        for count in [3, 8, 9, u8::MAX] {
            assert!(Stack::entry(8, count).is_err());
            assert!(stack.results(count).is_err());
        }
        assert!(Stack::entry(usize::MAX, 1).is_err());
        for _ in 2..8 {
            stack.pop();
        }
        assert_eq!(stack.results(2).unwrap(), [Value::Slot(8), Value::Slot(9)]);
    }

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
    fn integer_arithmetic_keeps_the_operand_order_width_and_fault_prefix() {
        let mut src = format!("{MEMORY_SOURCE}\n{EXTENDED_SOURCE}\n");
        let mut calls = String::new();
        for (opcode, width) in [(0xde, 2), (0xda, 4)] {
            // FLD dword [eax], FIop [eax+4], FSTP dword [ecx], RET.
            for (group, expected) in [
                (0, 6f32),
                (1, -16.),
                (4, 10.),
                (5, -10.),
                (6, -4.),
                (7, -0.25),
            ] {
                let bytes = [0xd9, 0, opcode, 0x40 | (group << 3), 4, 0xd9, 0x19, 0xc3];
                let code = lower(&bytes, &Profile::default())
                    .unwrap()
                    .compile_with_stack(StackLayout {
                        pointer: 4,
                        first_argument: 4,
                        argument_stride: 4,
                    })
                    .unwrap();
                let name = format!("fi_{width}_{group}");
                src += &code.source.replacen("candidate", &name, 1);
                calls += &format!("check({name}, {width}, 8., -2, {expected:?});\n");
            }
        }
        src += r#"
struct Bus { step: usize, fault: usize, width: u8, value: f32, integer: i32, out: Option<u32> }
impl Bus {
    fn access(&mut self, write: bool, a: u32, w: u8) -> Result<(), usize> {
        let expected = [(false,3,4), (false,7,self.width), (true,11,4)];
        assert_eq!((write,a,w), expected[self.step]);
        self.step += 1;
        if self.step == self.fault { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        self.access(false, a, w)?;
        Ok(if a == 3 { self.value.to_bits() }
           else if w == 2 { self.integer as u16 as u32 }
           else { self.integer as u32 })
    }
    fn write(&mut self, a: u32, w: u8, bits: u32) -> Result<(), usize> {
        self.access(true, a, w)?;
        self.out = Some(bits);
        Ok(())
    }
}
fn check(f: fn(u32, u32, &mut Bus) -> Result<u32, usize>, width: u8, value: f32, integer: i32, expected: f32) {
    for fault in 1..=4 {
        let mut bus = Bus { step: 0, fault, width, value, integer, out: None };
        assert_eq!(f(3, 11, &mut bus), if fault <= 3 { Err(fault) } else { Ok(3) });
        assert_eq!(bus.step, fault.min(3));
        assert_eq!(bus.out, (fault == 4).then_some(expected.to_bits()));
    }
}
fn main() {
    // Rounding the integer before addition loses the low bit.
    check(fi_4_0, 4, -16777216., 16777217, 1.);
    check(fi_2_4, 2, 0., -32768, 32768.);
    check(fi_4_6, 4, -1., 0, f32::NEG_INFINITY);
"#;
        src += &calls;
        src += "}\n";
        compile_and_run("x87-integer-arithmetic", &src);
    }

    #[test]
    fn integer_arithmetic_needs_a_live_top_and_supported_precision() {
        let mut p = Profile::default();
        assert_eq!(
            lower(&[0xda, 0, 0xc3], &p).unwrap_err(),
            "unknown x87 input"
        );
        let code = [0xd9, 0xe8, 0xda, 0, 0xd9, 0x19, 0xc3];
        p.target.x87.precision = profile::Precision::Double;
        assert_eq!(
            lower(&code, &p).unwrap_err(),
            "unsupported x87 arithmetic mode"
        );
        p.target.x87.precision = profile::Precision::Extended;
        p.target.x87.rounding = profile::Rounding::Up;
        assert_eq!(
            lower(&code, &p).unwrap_err(),
            "unsupported x87 arithmetic mode"
        );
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
