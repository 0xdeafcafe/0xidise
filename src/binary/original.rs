//! Run a function from its machine code, apart from the lifter. Instructions
//! are decoded from the image one at a time and run by the [cpu] of the Linux
//! runner. Calls go into the callee's own code. Nothing here reads lifted
//! code, so a wrong lift cannot agree with itself.
#![allow(dead_code)]
use crate::ir::Extended;
use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory, Mnemonic as M,
    OpKind as K, Register as R,
};
use std::collections::{BTreeMap, BTreeSet};

#[path = "runner/cpu.rs"]
mod cpu;

/// Most accesses noted in one run.
const TOUCHED: usize = 50_000;

/// What the runner records of a call. A run here keeps no record.
mod check {
    use super::cpu::Fault;

    pub enum Event {
        Read(u32, u32, u32),
        Write(u32, u32, u32),
    }

    pub struct Call;

    impl Call {
        pub fn start(_: u32, _: [u32; 9], _: u32) -> Option<Self> {
            None
        }

        pub fn record(&self, _: Event) -> Result<(), Fault> {
            Ok(())
        }

        pub fn check(self, _: &[u32; 9]) -> Result<(), Fault> {
            Ok(())
        }
    }
}

use cpu::{Arg, Cpu, Fault, Op, Segment};

impl Cpu {
    /// Used by repeated string instructions.
    fn charge(&mut self, n: u64) -> Result<(), Fault> {
        self.fuel = self.fuel.checked_sub(n).ok_or(Fault::Limit)?;
        Ok(())
    }
}

/// What a processor or a clock would say. Lifted code asks its host for these,
/// so both sides get them here. That checks when and with what they are used,
/// not the numbers.
pub(super) mod model {
    use crate::ir::{Extended, X87Function as F};

    pub const CONTROL: u16 = 0x37f;
    pub const MXCSR: u32 = 0x1f80;

    /// What the lifted function has asked for and set so far.
    #[derive(Clone, Copy)]
    pub struct Processor {
        pub clock: u64,
        pub control: u16,
        pub mxcsr: u32,
    }

    impl Default for Processor {
        fn default() -> Self {
            Self {
                clock: 0,
                control: CONTROL,
                mxcsr: MXCSR,
            }
        }
    }

    pub fn timestamp(n: u64) -> u64 {
        0x12_3456_7000 + n * 977
    }

    pub fn reciprocal(x: u32, square_root: bool) -> u32 {
        let x = f32::from_bits(x);
        let x = if square_root { x.sqrt() } else { x };
        (1.0 / x).to_bits()
    }

    /// `b` is ST(1), for functions of two numbers.
    pub fn function(f: F, a: Extended, b: Extended) -> Option<Extended> {
        let number = |v: Extended| f64::from_bits(v.to_f64());
        let (x, y) = (number(a), number(b));
        let v = match f {
            F::Sine => x.sin(),
            F::Cosine => x.cos(),
            F::Tangent => x.tan(),
            F::Arctangent => y.atan2(x),
            F::ScaledLog2 => y * x.log2(),
            F::ScaledLog2Plus1 => y * (x + 1.0).log2(),
            F::Exp2Minus1 => x.exp2() - 1.0,
            F::Scale => x * y.trunc().clamp(-1100.0, 1100.0).exp2(),
            F::RoundToInteger => return Some(Extended::from_i64(a.round_i64())),
            // The machine code side stops at these.
            F::Exponent | F::Significand | F::PartialRemainder | F::Examine => return None,
        };
        Some(Extended::from_f64(v.to_bits()))
    }
}

const PAGE: u32 = 0x1000;
/// Pages one run may touch.
const PAGES: usize = 4096;

/// Why a run says nothing.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Stop {
    /// An instruction that this processor does not have.
    Instruction(String),
    /// Control left the code of the image.
    Outside,
    Divide,
    Limit,
    Memory,
    /// The x87 stack ran over or out.
    Stack,
    /// A call left the image, or never comes back.
    Call,
    /// Another function was called than on the other side.
    Target(u32, u32),
}

pub(super) struct Finished {
    /// How far the stack pointer was from its place on entry when the function
    /// returned.
    pub slack: u32,
    /// In the processor's order.
    pub registers: [u32; 8],
    pub xmm: [u128; 8],
    /// What is left on the x87 stack, top last.
    pub stack: Vec<Extended>,
    /// Bytes that differ from the start.
    pub written: BTreeMap<u32, u8>,
    /// Words of memory touched, with the instruction that did.
    pub touched: Vec<(u32, u32)>,
}

pub(super) type Hook<'a> =
    &'a mut dyn FnMut(u32, &mut [u32; 8], [u32; 4]) -> Result<Option<u32>, Stop>;

pub(super) struct Run<'a> {
    cpu: Cpu,
    /// Page address to segment.
    pages: BTreeSet<u32>,
    /// Memory before the first instruction.
    memory: &'a dyn Fn(u32) -> u8,
    /// Code bytes of the image.
    code: &'a dyn Fn(u32) -> Option<u8>,
    info: InstructionInfoFactory,
    /// Segment bases of FS and GS.
    bases: [u32; 2],
    /// The x87 stack, top last, its condition bits and control word.
    stack: Vec<Extended>,
    condition: u16,
    control: u16,
    touched: Vec<(u32, u32)>,
    mxcsr: u32,
    clock: u64,
    /// Asked at every call, with the target, the registers and what lies on the
    /// stack. It can take the place of the callee: it changes the registers and
    /// says how many bytes of arguments go off the stack.
    pub hook: Option<Hook<'a>>,
}

fn register(r: R) -> Option<Arg> {
    if r.is_xmm() {
        return Some(Arg::VecReg(r.number()));
    }
    if r.is_gpr32() {
        return Some(Arg::Reg(r.number(), 4, 0));
    }
    if r.is_gpr16() {
        return Some(Arg::Reg(r.number(), 2, 0));
    }
    // AL CL DL BL AH CH DH BH.
    r.is_gpr8()
        .then(|| Arg::Reg(r.number() % 4, 1, 8 * (r.number() as u32 / 4)))
}

fn plain(m: M) -> Option<Op> {
    macro_rules! same {
        ($($name:ident)*) => {
            match m {
                $(M::$name => Some(Op::$name),)*
                _ => None,
            }
        };
    }
    same!(Add Adc Sub Sbb Cmp Test And Or Xor Shl Shr Sar Rol Ror Shld Shrd Inc Dec Neg Not
        Mul Imul Div Idiv Push Pop Bswap Bsr Bsf Tzcnt Bt Btr Bts Mov Movzx Movsx Lea Xchg
        Cmpxchg Xadd Leave Cld Std Clc Stc Cdq Cwde Movd Movq Movaps Movups Movapd Movupd
        Movdqa Movdqu Movss Movsd Pxor Xorps Xorpd Pand Por Pcmpeqb Pcmpeqd Pcmpeqw Psrlw
        Psrld Psrlq Psllw Pslld Psllq Paddd Psubd Pandn Andps Andpd Orpd Orps Punpcklqdq
        Unpcklps Unpcklpd Shufps Pinsrw Pextrw Pminub Pmovmskb Punpcklbw Punpcklwd Punpckldq
        Pshufd Pshuflw Pslldq Psrldq)
}

/// Binary32 arithmetic by lane. The first NaN wins and becomes quiet.
fn single(m: M, x: u32, y: u32) -> Option<u32> {
    let (a, b) = (f32::from_bits(x), f32::from_bits(y));
    let quiet = |v: f32| {
        if !v.is_nan() {
            v.to_bits()
        } else if a.is_nan() {
            x | 0x40_0000
        } else if b.is_nan() {
            y | 0x40_0000
        } else {
            0xffc0_0000
        }
    };
    Some(match m {
        M::Addss | M::Addps => quiet(a + b),
        M::Subss | M::Subps => quiet(a - b),
        M::Mulss | M::Mulps => quiet(a * b),
        M::Divss | M::Divps => quiet(a / b),
        // The second operand on a tie or a NaN.
        M::Minss | M::Minps => {
            if a < b {
                x
            } else {
                y
            }
        }
        M::Maxss | M::Maxps => {
            if a > b {
                x
            } else {
                y
            }
        }
        M::Rcpss | M::Rcpps => model::reciprocal(y, false),
        M::Rsqrtss | M::Rsqrtps => model::reciprocal(y, true),
        M::Sqrtss | M::Sqrtps => {
            let v = b.sqrt();
            if b.is_nan() {
                y | 0x40_0000
            } else if v.is_nan() {
                0xffc0_0000
            } else {
                v.to_bits()
            }
        }
        _ => return None,
    })
}

fn lanes(m: M) -> Option<usize> {
    Some(match m {
        M::Addss
        | M::Subss
        | M::Mulss
        | M::Divss
        | M::Minss
        | M::Maxss
        | M::Sqrtss
        | M::Rcpss
        | M::Rsqrtss => 1,
        M::Addps
        | M::Subps
        | M::Mulps
        | M::Divps
        | M::Minps
        | M::Maxps
        | M::Sqrtps
        | M::Rcpps
        | M::Rsqrtps => 4,
        _ => return None,
    })
}

impl<'a> Run<'a> {
    pub fn new(
        registers: [u32; 8],
        xmm: [u128; 8],
        bases: [u32; 2],
        memory: &'a dyn Fn(u32) -> u8,
        code: &'a dyn Fn(u32) -> Option<u8>,
        fuel: u64,
    ) -> Self {
        let mut cpu = Cpu::default();
        (cpu.fuel, cpu.xmm) = (fuel, xmm);
        cpu.r[..8].copy_from_slice(&registers);
        Self {
            cpu,
            pages: BTreeSet::new(),
            memory,
            code,
            info: InstructionInfoFactory::new(),
            bases,
            stack: Vec::new(),
            condition: 0,
            control: model::CONTROL,
            touched: Vec::new(),
            mxcsr: model::MXCSR,
            clock: 0,
            hook: None,
        }
    }

    /// Make a value of `size` bytes readable, also where it crosses two pages.
    fn map(&mut self, at: u32, size: u32) -> Result<(), Stop> {
        let last = at.wrapping_add(size.max(1) - 1);
        self.page(at)?;
        self.page(last)?;
        let holds = |s: &Segment, at: u32| (at.wrapping_sub(s.base) as usize) < s.data.len();
        let segments = &mut self.cpu.segments;
        let find = |segments: &[Segment], at| segments.iter().position(|s| holds(s, at));
        if let (Some(low), Some(high)) = (find(segments, at), find(segments, last))
            && low != high
            && at < last
        {
            let next = std::mem::take(&mut segments[high].data);
            segments[low].data.extend(next);
            segments.swap_remove(high);
        }
        Ok(())
    }

    fn page(&mut self, at: u32) -> Result<(), Stop> {
        let base = at & !(PAGE - 1);
        if self.pages.contains(&base) {
            return Ok(());
        }
        if self.pages.len() == PAGES {
            return Err(Stop::Limit);
        }
        self.pages.insert(base);
        self.cpu.segments.push(Segment {
            base,
            data: (0..PAGE).map(|n| (self.memory)(base + n)).collect(),
            writable: true,
        });
        Ok(())
    }

    fn operand(&self, i: &Instruction, n: u32) -> Option<Arg> {
        Some(match i.op_kind(n) {
            K::Register => register(i.op_register(n))?,
            K::NearBranch32 => Arg::Imm(i.near_branch32()),
            K::Immediate8
            | K::Immediate16
            | K::Immediate32
            | K::Immediate8to16
            | K::Immediate8to32 => Arg::Imm(i.immediate(n) as u32),
            K::Memory => {
                let part = |r: R| match r {
                    R::None => Some(8),
                    r if r.is_gpr32() => Some(r.number()),
                    _ => None,
                };
                let size = i.memory_size().size() as u32;
                if !matches!(size, 1 | 2 | 4 | 8 | 16) && i.mnemonic() != M::Lea {
                    return None;
                }
                let segment = match i.memory_segment() {
                    _ if i.mnemonic() == M::Lea => 0,
                    R::FS => self.bases[0],
                    R::GS => self.bases[1],
                    _ => 0,
                };
                let (base, index) = (part(i.memory_base())?, part(i.memory_index())?);
                let offset = i.memory_displacement32().wrapping_add(segment);
                Arg::Mem(size, base, index, i.memory_index_scale(), offset, false)
            }
            _ => return None,
        })
    }

    /// Lanes of a vector operand.
    fn lanes(&mut self, a: Arg) -> Result<[u32; 4], Fault> {
        match a {
            Arg::VecReg(n) => {
                let v = self.cpu.xmm[n];
                Ok(std::array::from_fn(|k| (v >> (32 * k)) as u32))
            }
            Arg::Mem(size, base, index, scale, offset, gs) if size == 16 => {
                let mut out = [0; 4];
                for (k, lane) in (0u32..).zip(&mut out) {
                    let at = offset.wrapping_add(4 * k);
                    *lane = self.cpu.get(Arg::Mem(4, base, index, scale, at, gs))?;
                }
                Ok(out)
            }
            a => Ok([self.cpu.get(a)?, 0, 0, 0]),
        }
    }

    /// Scalar and packed binary32 instructions, which the runner leaves out.
    /// None if it is another instruction.
    fn float(&mut self, i: &Instruction, a: Arg, b: Arg) -> Result<Option<()>, Fault> {
        let m = i.mnemonic();
        if let (Some(count), Arg::VecReg(n)) = (lanes(m), a) {
            let y = self.lanes(b)?;
            for (k, y) in y.into_iter().enumerate().take(count) {
                let x = (self.cpu.xmm[n] >> (32 * k)) as u32;
                let Some(v) = single(m, x, y) else {
                    return Ok(None);
                };
                let clear = !(u128::from(u32::MAX) << (32 * k));
                self.cpu.xmm[n] = self.cpu.xmm[n] & clear | u128::from(v) << (32 * k);
            }
            return Ok(Some(()));
        }
        match (m, a) {
            (M::Comiss | M::Ucomiss, Arg::VecReg(n)) => {
                let x = f32::from_bits(self.cpu.xmm[n] as u32);
                let y = f32::from_bits(self.lanes(b)?[0]);
                let mixed = x.is_nan() || y.is_nan();
                self.cpu.zf = mixed || x == y;
                self.cpu.pf = mixed;
                self.cpu.cf = mixed || x < y;
                (self.cpu.of, self.cpu.sf) = (false, false);
            }
            (M::Cvtsi2ss, Arg::VecReg(n)) => {
                let v = (self.cpu.get(b)? as i32 as f32).to_bits();
                self.cpu.xmm[n] = self.cpu.xmm[n] & !u128::from(u32::MAX) | u128::from(v);
            }
            (M::Cvttss2si | M::Cvtss2si, Arg::Reg(n, 4, _)) => {
                let x = f32::from_bits(self.lanes(b)?[0]);
                let x = if m == M::Cvttss2si {
                    x.trunc()
                } else {
                    x.round_ties_even()
                };
                let fits = (-2_147_483_648.0..2_147_483_648.0).contains(&x);
                self.cpu.r[n] = if fits { x as i32 as u32 } else { 1 << 31 };
            }
            (M::Movhlps, Arg::VecReg(n)) => {
                let y = self.lanes(b)?;
                let low = u128::from(y[2]) | u128::from(y[3]) << 32;
                self.cpu.xmm[n] = self.cpu.xmm[n] >> 64 << 64 | low;
            }
            (M::Movlhps, Arg::VecReg(n)) => {
                let y = self.lanes(b)?;
                let high = u128::from(y[0]) | u128::from(y[1]) << 32;
                self.cpu.xmm[n] = self.cpu.xmm[n] & u128::from(u64::MAX) | high << 64;
            }
            _ => return Ok(None),
        }
        Ok(Some(()))
    }

    /// An x87 instruction. `at` is the address of its memory operand. The
    /// arithmetic is that of [Extended], which lifted code uses too. Stack
    /// order, operands, flags and rounding are worked out here. None if it is
    /// another instruction.
    fn x87(&mut self, i: &Instruction, at: Option<u32>) -> Result<Option<()>, Stop> {
        use M::*;
        let unknown = || Stop::Instruction(format!("{:?}", i.code()));
        let size = i.memory_size().size();
        let memory = i.op_kinds().any(|k| k == K::Memory);
        let depth = |n: u32| {
            let r = i.op_register(n);
            r.is_st().then(|| r.number())
        };
        let m = i.mnemonic();
        // A number from memory, or a place on the stack.
        let source = |s: &Self| -> Result<Extended, Stop> {
            if !memory {
                let last = i.op_count().saturating_sub(1);
                return s.st(depth(last).unwrap_or(1));
            }
            let at = at.ok_or_else(unknown)?;
            let bytes = s.cpu.bytes(at, size).map_err(|_| Stop::Memory)?;
            let mut wide = [0; 8];
            wide[..size.min(8)].copy_from_slice(&bytes[..size.min(8)]);
            let bits = u64::from_le_bytes(wide);
            let whole = matches!(
                m,
                Fild | Fiadd | Fisub | Fisubr | Fimul | Fidiv | Fidivr | Ficom | Ficomp
            );
            Ok(match (whole, size) {
                (true, 2) => Extended::from_i32(i32::from(bits as i16) as u32),
                (true, 4) => Extended::from_i32(bits as u32),
                (true, 8) => Extended::from_i64(bits),
                (false, 4) => Extended::from_f32(bits as u32),
                (false, 8) => Extended::from_f64(bits),
                (false, 10) => Extended::from_bytes(bytes.try_into().map_err(|_| unknown())?),
                _ => return Err(unknown()),
            })
        };
        let pops = match m {
            Fstp | Fistp | Fisttp | Faddp | Fsubp | Fsubrp | Fmulp | Fdivp | Fdivrp | Fcomp
            | Fucomp | Ficomp | Fcomip | Fucomip => 1,
            Fcompp | Fucompp => 2,
            _ => 0,
        };
        match m {
            Fld | Fild => {
                let v = source(self)?;
                self.push87(v)?;
            }
            Fld1 => self.push87(Extended::from_f64(1f64.to_bits()))?,
            Fldz => self.push87(Extended::from_f64(0))?,
            Fst | Fstp if !memory => {
                let v = self.st(0)?;
                *self.place(depth(0).ok_or_else(unknown)?)? = v;
            }
            Fst | Fstp => {
                let v = self.st(0)?;
                match size {
                    4 => self.put87(at, &v.to_f32().to_le_bytes())?,
                    8 => self.put87(at, &v.to_f64().to_le_bytes())?,
                    10 => self.put87(at, &v.to_bytes())?,
                    _ => return Err(unknown()),
                }
            }
            Fist | Fistp | Fisttp => {
                let v = self.st(0)?;
                let truncates = match (m, self.control >> 10 & 3) {
                    (Fisttp, _) | (_, 3) => true,
                    (_, 0) => false,
                    _ => return Err(unknown()),
                };
                let whole = if truncates {
                    v.trunc_i64()
                } else {
                    v.round_i64()
                } as i64;
                match size {
                    2 => {
                        let v = i16::try_from(whole).unwrap_or(i16::MIN);
                        self.put87(at, &v.to_le_bytes())?;
                    }
                    4 => {
                        let v = i32::try_from(whole).unwrap_or(i32::MIN);
                        self.put87(at, &v.to_le_bytes())?;
                    }
                    _ => self.put87(at, &whole.to_le_bytes())?,
                }
            }
            Fadd | Faddp | Fiadd | Fsub | Fsubp | Fisub | Fsubr | Fsubrp | Fisubr | Fmul
            | Fmulp | Fimul | Fdiv | Fdivp | Fidiv | Fdivr | Fdivrp | Fidivr => {
                let y = source(self)?;
                let to = if memory { 0 } else { depth(0).unwrap_or(1) };
                let x = self.st(to)?;
                *self.place(to)? = match m {
                    Fadd | Faddp | Fiadd => x.plus(y),
                    Fsub | Fsubp | Fisub => x.minus(y),
                    Fsubr | Fsubrp | Fisubr => x.reverse_minus(y),
                    Fmul | Fmulp | Fimul => x.times(y),
                    Fdiv | Fdivp | Fidiv => x.over(y),
                    _ => x.reverse_over(y),
                };
            }
            Fchs => *self.place(0)? = self.st(0)?.flipped(),
            Fabs => *self.place(0)? = self.st(0)?.abs(),
            Fsqrt => *self.place(0)? = self.st(0)?.sqrt(),
            Fxch => {
                let n = depth(i.op_count().saturating_sub(1)).unwrap_or(1);
                let (a, b) = (self.st(0)?, self.st(n)?);
                (*self.place(0)?, *self.place(n)?) = (b, a);
            }
            Fcom | Fcomp | Fcompp | Fucom | Fucomp | Fucompp | Ficom | Ficomp | Ftst | Fcomi
            | Fcomip | Fucomi | Fucomip => {
                let x = self.st(0)?;
                let y = if m == Ftst {
                    Extended::from_f64(0)
                } else {
                    source(self)?
                };
                let order = f32::from_bits(x.relation(y));
                let mixed = order.is_nan();
                let (below, same) = (mixed || order < 0.0, mixed || order == 0.0);
                if matches!(m, Fcomi | Fcomip | Fucomi | Fucomip) {
                    (self.cpu.cf, self.cpu.pf, self.cpu.zf) = (below, mixed, same);
                    (self.cpu.of, self.cpu.sf) = (false, false);
                } else {
                    self.condition =
                        u16::from(below) << 8 | u16::from(mixed) << 10 | u16::from(same) << 14;
                }
            }
            Fnstsw => {
                // The other side does not know how deep the stack is.
                let word = self.condition;
                if memory {
                    self.put87(at, &word.to_le_bytes())?;
                } else {
                    self.cpu.r[0] = self.cpu.r[0] & !0xffff | u32::from(word);
                }
            }
            Fnstcw => self.put87(at, &self.control.to_le_bytes())?,
            Fldcw => {
                let bytes = self.cpu.bytes(at.ok_or_else(unknown)?, 2);
                let bytes = bytes.map_err(|_| Stop::Memory)?;
                self.control = u16::from_le_bytes([bytes[0], bytes[1]]);
            }
            Sahf => {
                let ah = self.cpu.r[0] >> 8;
                self.cpu.cf = ah & 1 != 0;
                self.cpu.pf = ah & 4 != 0;
                self.cpu.zf = ah & 0x40 != 0;
                self.cpu.sf = ah & 0x80 != 0;
            }
            Lahf => {
                let c = &self.cpu;
                let low = u32::from(c.cf)
                    | 2
                    | u32::from(c.pf) << 2
                    | u32::from(c.zf) << 6
                    | u32::from(c.sf) << 7;
                self.cpu.r[0] = self.cpu.r[0] & !0xff00 | low << 8;
            }
            Fsin | Fcos | Fptan | F2xm1 | Frndint | Fpatan | Fyl2x | Fyl2xp1 | Fscale => {
                use crate::ir::X87Function as F;
                if m == Frndint && self.control >> 10 & 3 != 0 {
                    return Err(unknown());
                }
                let (f, two, pops) = match m {
                    Fsin => (F::Sine, false, false),
                    Fcos => (F::Cosine, false, false),
                    Fptan => (F::Tangent, false, false),
                    F2xm1 => (F::Exp2Minus1, false, false),
                    Frndint => (F::RoundToInteger, false, false),
                    Fpatan => (F::Arctangent, true, true),
                    Fyl2x => (F::ScaledLog2, true, true),
                    Fyl2xp1 => (F::ScaledLog2Plus1, true, true),
                    _ => (F::Scale, true, false),
                };
                let a = self.st(0)?;
                let b = if two { self.st(1)? } else { a };
                if pops {
                    self.stack.pop();
                }
                *self.place(0)? = model::function(f, a, b).ok_or_else(unknown)?;
                if m == Fptan {
                    self.push87(Extended::from_i32(1))?;
                }
            }
            Wait => {}
            _ => return Ok(None),
        }
        for _ in 0..pops {
            self.stack.pop().ok_or(Stop::Stack)?;
        }
        Ok(Some(()))
    }

    fn st(&self, n: usize) -> Result<Extended, Stop> {
        self.stack.iter().rev().nth(n).copied().ok_or(Stop::Stack)
    }

    fn place(&mut self, n: usize) -> Result<&mut Extended, Stop> {
        self.stack.iter_mut().rev().nth(n).ok_or(Stop::Stack)
    }

    fn push87(&mut self, v: Extended) -> Result<(), Stop> {
        if self.stack.len() == 8 {
            return Err(Stop::Stack);
        }
        self.stack.push(v);
        Ok(())
    }

    fn put87(&mut self, at: Option<u32>, bytes: &[u8]) -> Result<(), Stop> {
        let to = at.and_then(|at| self.cpu.bytes_mut(at, bytes.len()).ok());
        to.ok_or(Stop::Memory)?.copy_from_slice(bytes);
        Ok(())
    }

    /// Run one instruction and give the address of the next.
    fn step(&mut self, i: &Instruction) -> Result<u32, Stop> {
        use M::*;
        let unknown = || Stop::Instruction(format!("{:?}", i.code()));
        let fault = |f: Fault| match f {
            Fault::Divide => Stop::Divide,
            Fault::Limit => Stop::Limit,
            Fault::Address(_) => Stop::Memory,
            _ => unknown(),
        };
        let next = i.next_ip32();
        let m = i.mnemonic();
        if i.is_string_instruction() {
            self.elements(i);
            return self.string(i).map(|()| next);
        }
        let cpu = &self.cpu;
        let used = self.info.info(i).used_memory().to_vec();
        let mut touched = Vec::new();
        for u in &used {
            let at = u.virtual_address(0, |r, _, _| match r {
                R::FS => Some(self.bases[0].into()),
                R::GS => Some(self.bases[1].into()),
                R::ES | R::CS | R::SS | R::DS => Some(0),
                r if r.is_gpr32() => Some(cpu.r[r.number()].into()),
                _ => None,
            });
            let at = at.ok_or_else(unknown)? as u32;
            touched.push((at, u.memory_size().size() as u32));
        }
        let first = touched.first().map(|t| t.0);
        for (at, size) in touched {
            for word in (0..size.max(1)).step_by(if size == 16 { 4 } else { 16 }) {
                self.touch(i, at.wrapping_add(word));
            }
            self.map(at, size)?;
        }
        if self.x87(i, first)?.is_some() {
            return Ok(next);
        }
        let (a, b, c) = (self.operand(i, 0), self.operand(i, 1), self.operand(i, 2));
        let cc = i.condition_code() as u8;
        if i.is_jcc_short_or_near() {
            return Ok(if self.cpu.test(cc) {
                i.near_branch32()
            } else {
                next
            });
        }
        if matches!(m, Jecxz) {
            return Ok(if self.cpu.r[1] == 0 {
                i.near_branch32()
            } else {
                next
            });
        }
        let name = format!("{m:?}");
        let count = i.op_count();
        match m {
            Int3 => {}
            Rdtsc => {
                let now = model::timestamp(self.clock);
                self.clock += 1;
                (self.cpu.r[0], self.cpu.r[2]) = (now as u32, (now >> 32) as u32);
            }
            Stmxcsr => self.put87(first, &self.mxcsr.to_le_bytes())?,
            Ldmxcsr => {
                let bytes = self.cpu.bytes(first.ok_or_else(unknown)?, 4);
                let bytes = bytes.map_err(|_| Stop::Memory)?;
                self.mxcsr = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            }
            Nop | Prefetcht0 | Prefetcht1 | Prefetcht2 | Prefetchnta | Mfence | Lfence | Sfence => {
            }
            Call => {
                let to = a.ok_or_else(unknown)?;
                return self.cpu.call(to, next).map_err(fault);
            }
            Jmp => return self.cpu.get(a.ok_or_else(unknown)?).map_err(fault),
            Ret => {
                let drop = if count == 0 { 0 } else { i.immediate16() };
                return self.cpu.ret(drop.into()).map_err(fault);
            }
            Cdq | Cwde | Cld | Std | Clc | Stc | Leave => {
                let op = plain(m).ok_or_else(unknown)?;
                self.cpu.simple(op).map_err(fault)?;
            }
            _ if name.starts_with("Set") && cc != 0 => {
                self.cpu.setcc(a.ok_or_else(unknown)?, cc).map_err(fault)?;
            }
            _ if name.starts_with("Cmov") && cc != 0 => {
                let (a, b) = (a.ok_or_else(unknown)?, b.ok_or_else(unknown)?);
                self.cpu.cmov(a, b, cc).map_err(fault)?;
            }
            _ => {
                if let (Some(a), Some(b)) = (a, b)
                    && self.float(i, a, b).map_err(fault)?.is_some()
                {
                    return Ok(next);
                }
                let op = plain(m).ok_or_else(unknown)?;
                let vector = i
                    .op_kinds()
                    .zip(0..)
                    .any(|(k, n)| k == K::Register && i.op_register(n).is_xmm());
                let done = match (count, a, b, c) {
                    (3, Some(a), Some(b), Some(c)) => self.cpu.three(op, a, b, c),
                    (2, Some(a), Some(b), _) if vector => self.cpu.vector(op, a, b),
                    (2, Some(a), Some(b), _) => self.cpu.binary(op, a, b),
                    (1, Some(a), ..) => self.cpu.unary(op, a),
                    _ => return Err(unknown()),
                };
                done.map_err(fault)?;
            }
        }
        Ok(next)
    }

    fn touch(&mut self, i: &Instruction, at: u32) {
        if self.touched.len() < TOUCHED {
            self.touched.push((i.ip32(), at));
        }
    }

    /// Note what a copy or fill is about to touch.
    fn elements(&mut self, i: &Instruction) {
        let size = i.memory_size().size() as u32;
        let count = if i.has_rep_prefix() { self.cpu.r[1] } else { 1 };
        let (from, to) = (self.cpu.r[6], self.cpu.r[7]);
        let name = format!("{:?}", i.mnemonic());
        for n in 0..count.min(TOUCHED as u32) {
            let off = n.wrapping_mul(size);
            if !name.starts_with("Stos") && !name.starts_with("Scas") {
                self.touch(i, from.wrapping_add(off));
            }
            if !name.starts_with("Lods") {
                self.touch(i, to.wrapping_add(off));
            }
        }
    }

    fn string(&mut self, i: &Instruction) -> Result<(), Stop> {
        use M::*;
        let unknown = || Stop::Instruction(format!("{:?}", i.code()));
        let (op, size) = match i.mnemonic() {
            Movsb => (Op::Movs, 1),
            Movsw => (Op::Movs, 2),
            Movsd => (Op::Movs, 4),
            Stosb => (Op::Stos, 1),
            Stosw => (Op::Stos, 2),
            Stosd => (Op::Stos, 4),
            Lodsb => (Op::Lods, 1),
            Lodsw => (Op::Lods, 2),
            Lodsd => (Op::Lods, 4),
            Scasb => (Op::Scas, 1),
            Scasw => (Op::Scas, 2),
            Scasd => (Op::Scas, 4),
            Cmpsb => (Op::Cmps, 1),
            Cmpsw => (Op::Cmps, 2),
            Cmpsd => (Op::Cmps, 4),
            _ => return Err(unknown()),
        };
        if i.has_segment_prefix() {
            return Err(unknown());
        }
        let rep = if i.has_rep_prefix() {
            1
        } else if i.has_repne_prefix() {
            2
        } else {
            0
        };
        // Registers move on after each element, so a missing page only pauses.
        loop {
            match self.cpu.string(op, size, rep) {
                Ok(()) => return Ok(()),
                Err(Fault::Address(at)) => {
                    self.map(at, size)?;
                    if self.cpu.bytes(at, size as usize).is_err() {
                        return Err(Stop::Memory);
                    }
                }
                Err(Fault::Limit) => return Err(Stop::Limit),
                Err(_) => return Err(unknown()),
            }
        }
    }

    /// Let the hook run a callee, if it wants to.
    fn ask(&mut self, target: u32) -> Result<u32, Stop> {
        if self.hook.is_none() {
            return Ok(target);
        }
        self.map(self.cpu.r[4], 20)?;
        let mut registers = [0; 8];
        registers.copy_from_slice(&self.cpu.r[..8]);
        let mut stack = [0; 4];
        for (n, word) in (1..).zip(&mut stack) {
            let at = registers[4].wrapping_add(4 * n);
            let bytes = self.cpu.bytes(at, 4).map_err(|_| Stop::Memory)?;
            *word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        }
        let answer = match &mut self.hook {
            Some(hook) => hook(target, &mut registers, stack)?,
            None => None,
        };
        let Some(drop) = answer else {
            return Ok(target);
        };
        self.cpu.r[..8].copy_from_slice(&registers);
        self.cpu.ret(drop).map_err(|_| Stop::Memory)
    }

    /// The arithmetic flags, as PUSHFD stores them.
    pub fn flags(&mut self, bits: u32) {
        let bit = |n: u32| bits >> n & 1 != 0;
        (self.cpu.cf, self.cpu.pf, self.cpu.zf) = (bit(0), bit(2), bit(6));
        (self.cpu.sf, self.cpu.of) = (bit(7), bit(11));
    }

    /// Values on the x87 stack, top last.
    pub fn wide(&mut self, stack: Vec<Extended>) {
        self.stack = stack;
    }

    /// Run from `entry` until it returns to its caller.
    pub fn run(
        mut self,
        entry: u32,
        decoded: &mut BTreeMap<u32, Instruction>,
        visited: &mut BTreeSet<u32>,
    ) -> Result<Finished, Stop> {
        let stack = self.cpu.r[4];
        // Where the return address of each open call lies.
        let mut calls: Vec<(u32, u32)> = Vec::new();
        let mut at = entry;
        let slack = loop {
            let i = match decoded.get(&at) {
                Some(i) => *i,
                None => {
                    let i = decode(self.code, at).ok_or(Stop::Outside)?;
                    decoded.insert(at, i);
                    i
                }
            };
            visited.insert(at);
            self.cpu.fuel = self.cpu.fuel.checked_sub(1).ok_or(Stop::Limit)?;
            let returns = i.mnemonic() == M::Ret;
            let top = self.cpu.r[4];
            at = self.step(&i)?;
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                let next = self.ask(at)?;
                if next == at {
                    calls.push((self.cpu.r[4], i.next_ip32()));
                }
                at = next;
            }
            if returns {
                // Some code pops its return address or moves it, and some jumps
                // by pushing an address.
                calls.retain(|call| call.0 >= top);
                let open = calls
                    .iter()
                    .rposition(|call| *call == (top, at) || call.1 == at);
                let slack = top.wrapping_sub(stack);
                match open {
                    Some(n) => calls.truncate(n),
                    None if (slack as i32) < 0 => {}
                    None => break slack,
                }
            }
        };
        let mut written = BTreeMap::new();
        for s in &self.cpu.segments {
            for (n, &b) in (0u32..).zip(&s.data) {
                if (self.memory)(s.base + n) != b {
                    written.insert(s.base + n, b);
                }
            }
        }
        let mut registers = [0; 8];
        registers.copy_from_slice(&self.cpu.r[..8]);
        Ok(Finished {
            slack,
            registers,
            xmm: self.cpu.xmm,
            stack: self.stack,
            written,
            touched: self.touched,
        })
    }
}

fn decode(code: &dyn Fn(u32) -> Option<u8>, at: u32) -> Option<Instruction> {
    let bytes: Vec<u8> = (0..15).map_while(|n| code(at.wrapping_add(n))).collect();
    let mut decoder = Decoder::with_ip(32, &bytes, at.into(), DecoderOptions::NONE);
    (!bytes.is_empty()).then(|| decoder.decode())
}

/// What each return `entry` can get to takes off the stack, if every call comes
/// back. None if a jump through a register or a table might go anywhere.
fn returns(entry: u32, code: &dyn Fn(u32) -> Option<u8>) -> Option<BTreeSet<u32>> {
    let (mut seen, mut found) = (BTreeSet::new(), BTreeSet::new());
    let mut work = vec![entry];
    while let Some(at) = work.pop() {
        if !seen.insert(at) {
            continue;
        }
        let i = decode(code, at)?;
        let next = i.next_ip32();
        match i.flow_control() {
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => work.push(next),
            FlowControl::ConditionalBranch => work.extend([next, i.near_branch32()]),
            FlowControl::UnconditionalBranch if i.op0_kind() == K::NearBranch32 => {
                work.push(i.near_branch32());
            }
            FlowControl::Return if i.op_count() == 0 => drop(found.insert(0)),
            FlowControl::Return => drop(found.insert(i.immediate16().into())),
            _ => return None,
        }
    }
    Some(found)
}

/// Whether no path from `entry` gets to a return.
pub fn is_endless(entry: u32, code: &dyn Fn(u32) -> Option<u8>) -> bool {
    returns(entry, code).is_some_and(|found| found.is_empty())
}

/// Bytes of arguments a function takes off the stack.
pub fn cleanup(entry: u32, code: &dyn Fn(u32) -> Option<u8>) -> Option<u32> {
    let found = returns(entry, code)?;
    (found.len() == 1).then(|| found.first().copied()).flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(code: &[u8], registers: [u32; 8]) -> Result<Finished, Stop> {
        let read = |at: u32| code.get(at.wrapping_sub(0x1000) as usize).copied();
        let run = Run::new(registers, [0; 8], [0; 2], &|_| 0, &read, 10_000);
        run.run(0x1000, &mut BTreeMap::new(), &mut BTreeSet::new())
    }

    #[test]
    fn a_loop_without_a_return_is_endless() {
        // l: call +0; test eax,eax; je l; jmp l
        let mut code = [0xe8, 0, 0, 0, 0, 0x85, 0xc0, 0x74, 0xf7, 0xeb, 0xf5, 0xc3];
        let endless = |code: &[u8]| {
            is_endless(0x1000, &|at| {
                code.get(at.wrapping_sub(0x1000) as usize).copied()
            })
        };
        assert!(endless(&code));
        // je to the ret
        code[8] = 2;
        assert!(!endless(&code));
    }

    #[test]
    fn a_call_runs_the_callee_and_returns() {
        // call +4; add eax,1; ret; mov eax,[esp+8]; mov [ecx],eax; ret
        let code = [
            0xe8, 4, 0, 0, 0, 0x83, 0xc0, 1, 0xc3, 0x8b, 0x44, 0x24, 8, 0x89, 1, 0xc3,
        ];
        let end = run(&code, [9, 0x5000, 0, 0, 0x8000, 0, 0, 0]).unwrap();
        assert_eq!(end.registers[0], 1);
        assert_eq!(end.registers[4], 0x8004);
        // The return address of the call stays below the stack.
        assert_eq!(end.written.get(&0x7ffc), Some(&5));
    }

    #[test]
    fn floats_and_strings_run_from_their_bytes() {
        // cvtsi2ss xmm0,edx; addss xmm0,xmm0; cvttss2si eax,xmm0; rep stosd; ret
        let code = [
            0xf3, 0x0f, 0x2a, 0xc2, 0xf3, 0x0f, 0x58, 0xc0, 0xf3, 0x0f, 0x2c, 0xc0, 0xf3, 0xab,
            0xc3,
        ];
        let end = run(&code, [0, 3, 7, 0, 0x8000, 0, 0, 0x5ffc]).unwrap();
        assert_eq!(
            (end.registers[0], end.registers[1], end.registers[7]),
            (14, 0, 0x6008)
        );
        let bytes: Vec<_> = end.written.into_iter().collect();
        assert_eq!(bytes, [(0x5ffc, 14), (0x6000, 14), (0x6004, 14)]);
    }

    #[test]
    fn x87_operands_keep_their_order() {
        // fild [ecx]; fild [ecx+4]; fsubp st1; fild [ecx+4]; fdivrp st1; fistp [ecx]; ret
        // (10-4)=6, then 4/6 rounds to 1. fdivrp st1 is st0/st1.
        let code = [
            0xdb, 0x01, 0xdb, 0x41, 4, 0xde, 0xe9, 0xdb, 0x41, 4, 0xde, 0xf1, 0xdb, 0x19, 0xc3,
        ];
        let start = |at: u32| match at {
            0x5000 => 10,
            0x5004 => 4,
            _ => 0,
        };
        let read = |at: u32| code.get(at.wrapping_sub(0x1000) as usize).copied();
        let registers = [0, 0x5000, 0, 0, 0x8000, 0, 0, 0];
        let run = Run::new(registers, [0; 8], [0; 2], &start, &read, 100);
        let end = run
            .run(0x1000, &mut BTreeMap::new(), &mut BTreeSet::new())
            .unwrap();
        assert_eq!(end.written.get(&0x5000), Some(&1));
        assert!(end.stack.is_empty());
    }

    #[test]
    fn a_reversed_subtraction_of_equal_nans_keeps_the_sign_of_the_stack() {
        // fld [ecx]; fsubr [ecx+4]; fstp [ecx+8]; ret
        let code = [0xd9, 0x01, 0xd8, 0x69, 4, 0xd9, 0x59, 8, 0xc3];
        let start = |at: u32| match at {
            0x5000 | 0x5004 => 1,
            0x5002 | 0x5006 => 0xc0,
            0x5003 => 0x7f,
            0x5007 => 0xff,
            _ => 0,
        };
        let read = |at: u32| code.get(at.wrapping_sub(0x1000) as usize).copied();
        let registers = [0, 0x5000, 0, 0, 0x8000, 0, 0, 0];
        let run = Run::new(registers, [0; 8], [0; 2], &start, &read, 100);
        let end = run
            .run(0x1000, &mut BTreeMap::new(), &mut BTreeSet::new())
            .unwrap();
        assert_eq!(end.written.get(&0x500b), Some(&0x7f));
    }

    #[test]
    fn code_that_starts_inside_a_frame_returns_from_its_own_frame() {
        // pop edi; call +6; add eax,1; ret; mov eax,[esp]; ret
        let code = [
            0x5f, 0xe8, 4, 0, 0, 0, 0x83, 0xc0, 1, 0xc3, 0x8b, 0x04, 0x24, 0xc3,
        ];
        let end = run(&code, [0, 0, 0, 0, 0x8000, 0, 0, 0]).unwrap();
        assert_eq!((end.registers[0], end.slack), (0x1007, 4));
    }

    #[test]
    fn a_stack_probe_returns_to_its_caller() {
        // mov eax,16; call +4; mov eax,esp; add esp,16; ret;
        // probe: pop ecx; sub esp,eax; push ecx; ret
        let code = [
            0xb8, 16, 0, 0, 0, 0xe8, 6, 0, 0, 0, 0x89, 0xe0, 0x83, 0xc4, 16, 0xc3, 0x59, 0x29,
            0xc4, 0x51, 0xc3,
        ];
        let end = run(&code, [0, 0, 0, 0, 0x8000, 0, 0, 0]).unwrap();
        assert_eq!((end.registers[0], end.slack), (0x7ff0, 0));
    }

    #[test]
    fn a_popped_return_address_is_not_a_return() {
        // call +0; pop eax; ret
        let end = run(
            &[0xe8, 0, 0, 0, 0, 0x58, 0xc3],
            [0, 0, 0, 0, 0x8000, 0, 0, 0],
        )
        .unwrap();
        assert_eq!((end.registers[0], end.slack), (0x1005, 0));
    }

    #[test]
    fn a_word_can_cross_two_pages() {
        // mov eax,[ecx]; add eax,1; mov [ecx],eax; ret
        let code = [0x8b, 0x01, 0x83, 0xc0, 1, 0x89, 0x01, 0xc3];
        let end = run(&code, [0, 0x5ffe, 0, 0, 0x8000, 0, 0, 0]).unwrap();
        assert_eq!(end.registers[0], 1);
        assert_eq!(end.written.get(&0x5ffe), Some(&1));
    }

    #[test]
    fn a_hook_takes_the_place_of_a_callee() {
        // push 7; call edx; add eax,1; ret
        let code = [0x6a, 7, 0xff, 0xd2, 0x83, 0xc0, 1, 0xc3];
        let read = |at: u32| code.get(at.wrapping_sub(0x1000) as usize).copied();
        let registers = [0, 0, 0x9000, 0, 0x8000, 0, 0, 0];
        let mut run = Run::new(registers, [0; 8], [0; 2], &|_| 0, &read, 100);
        let mut asked = Vec::new();
        let mut hook = |target: u32, registers: &mut [u32; 8], stack: [u32; 4]| {
            asked.push((target, stack[0]));
            registers[0] = 41;
            Ok(Some(4))
        };
        run.hook = Some(&mut hook);
        let end = run
            .run(0x1000, &mut BTreeMap::new(), &mut BTreeSet::new())
            .unwrap();
        assert_eq!((end.registers[0], end.registers[4]), (42, 0x8004));
        assert_eq!(asked, [(0x9000, 7)]);
    }

    #[test]
    fn cleanup_is_known_only_if_every_return_agrees() {
        // test eax,eax; je +3; ret 8; ret `last`
        let of = |last: u8| {
            let code = [0x85, 0xc0, 0x74, 3, 0xc2, 8, 0, 0xc2, last, 0];
            cleanup(0x1000, &|at| {
                code.get(at.wrapping_sub(0x1000) as usize).copied()
            })
        };
        assert_eq!((of(8), of(4)), (Some(8), None));
    }

    #[test]
    fn an_unknown_instruction_is_named() {
        // cpuid
        let end = run(&[0x0f, 0xa2], [0; 8]);
        assert!(matches!(end, Err(Stop::Instruction(name)) if name == "Cpuid"));
    }
}
