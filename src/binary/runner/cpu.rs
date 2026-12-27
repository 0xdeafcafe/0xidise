//! Integer, pointer and flag semantics shared by generated blocks.
use self::{Arg::*, Op::*};
use super::check::{Call, Event};
#[derive(Debug)]
pub enum Fault {
    Exit(u8),
    Mismatch(u32, &'static str),
    Address(u32),
    Target(u32),
    Unsupported(u32, &'static str),
    Operand,
    Divide,
    Limit,
    System(u32),
    Io,
}
type Result<T> = std::result::Result<T, Fault>;

#[derive(Default)]
pub struct Cpu {
    // Slot eight is the constant zero used in effective addresses.
    pub r: [u32; 9],
    pub xmm: [u128; 8],
    pub segments: Vec<Segment>,
    pub gs: u32,
    pub tls: u32,
    pub heap: u32,
    pub allocated: usize,
    pub fuel: u64,
    pub trace: bool,
    pub checking: bool,
    pub checked: std::collections::BTreeMap<u32, u64>,
    replay: Option<(u32, Call)>,
    pub cf: bool,
    pub zf: bool,
    pub sf: bool,
    pub of: bool,
    pub pf: bool,
    backwards: bool,
}
pub struct Segment {
    pub base: u32,
    pub data: Vec<u8>,
    pub writable: bool,
}
#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Reg(usize, u32, u32),
    VecReg(usize),
    Mem(u32, usize, usize, u32, u32, bool),
    Imm(u32),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Adc,
    Sub,
    Sbb,
    Cmp,
    Test,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    Rol,
    Ror,
    Shld,
    Shrd,
    Inc,
    Dec,
    Neg,
    Not,
    Mul,
    Imul,
    Div,
    Idiv,
    Push,
    Pop,
    Bswap,
    Bsr,
    Bsf,
    Tzcnt,
    Bt,
    Btr,
    Bts,
    Mov,
    Movzx,
    Movsx,
    Lea,
    Xchg,
    Cmpxchg,
    Xadd,
    Leave,
    Cld,
    Std,
    Clc,
    Stc,
    Cdq,
    Cwde,
    Movs,
    Stos,
    Lods,
    Scas,
    Cmps,
    Movd,
    Movq,
    Movaps,
    Movups,
    Movapd,
    Movupd,
    Movdqa,
    Movdqu,
    Movss,
    Movsd,
    Pxor,
    Xorps,
    Xorpd,
    Pand,
    Por,
    Pcmpeqb,
    Pcmpeqd,
    Pcmpeqw,
    Psrlw,
    Psrld,
    Psrlq,
    Psllw,
    Pslld,
    Psllq,
    Paddd,
    Psubd,
    Pandn,
    Andps,
    Andpd,
    Orpd,
    Orps,
    Punpcklqdq,
    Unpcklps,
    Unpcklpd,
    Shufps,
    Pinsrw,
    Pextrw,
    Pminub,
    Pmovmskb,
    Punpcklbw,
    Punpcklwd,
    Punpckldq,
    Pshufd,
    Pshuflw,
    Pslldq,
    Psrldq,
}
pub const EAX: Arg = Reg(0, 4, 0);
pub const ECX: Arg = Reg(1, 4, 0);
pub const EDX: Arg = Reg(2, 4, 0);
pub const EBX: Arg = Reg(3, 4, 0);
pub const ESP: Arg = Reg(4, 4, 0);
pub const EBP: Arg = Reg(5, 4, 0);
pub const ESI: Arg = Reg(6, 4, 0);
pub const EDI: Arg = Reg(7, 4, 0);
pub const AX: Arg = Reg(0, 2, 0);
pub const CX: Arg = Reg(1, 2, 0);
pub const DX: Arg = Reg(2, 2, 0);
pub const BX: Arg = Reg(3, 2, 0);
pub const SP: Arg = Reg(4, 2, 0);
pub const BP: Arg = Reg(5, 2, 0);
pub const SI: Arg = Reg(6, 2, 0);
pub const DI: Arg = Reg(7, 2, 0);
pub const AL: Arg = Reg(0, 1, 0);
pub const CL: Arg = Reg(1, 1, 0);
pub const DL: Arg = Reg(2, 1, 0);
pub const BL: Arg = Reg(3, 1, 0);
pub const AH: Arg = Reg(0, 1, 8);
pub const CH: Arg = Reg(1, 1, 8);
pub const DH: Arg = Reg(2, 1, 8);
pub const BH: Arg = Reg(3, 1, 8);
pub const XMM0: Arg = VecReg(0);
pub const XMM1: Arg = VecReg(1);
pub const XMM2: Arg = VecReg(2);
pub const XMM3: Arg = VecReg(3);
pub const XMM4: Arg = VecReg(4);
pub const XMM5: Arg = VecReg(5);
pub const XMM6: Arg = VecReg(6);
pub const XMM7: Arg = VecReg(7);
impl Arg {
    fn width(self) -> u32 {
        match self {
            Reg(_, w, _) | Mem(w, ..) => w,
            Imm(_) => 4,
            VecReg(_) => 16,
        }
    }
}
fn mask(w: u32) -> u32 {
    u32::MAX >> (32 - w * 8)
}
fn sign(x: u32, w: u32) -> i32 {
    let bits = 32 - w * 8;
    ((x << bits) as i32) >> bits
}
impl Cpu {
    pub fn bytes(&self, addr: u32, size: usize) -> Result<&[u8]> {
        for s in &self.segments {
            let off = addr.wrapping_sub(s.base) as usize;
            if let Some(data) = s.data.get(off..off + size) {
                return Ok(data);
            }
        }
        Err(Fault::Address(addr))
    }
    pub fn bytes_mut(&mut self, addr: u32, size: usize) -> Result<&mut [u8]> {
        for s in &mut self.segments {
            let off = addr.wrapping_sub(s.base) as usize;
            if s.writable
                && let Some(data) = s.data.get_mut(off..off + size)
            {
                return Ok(data);
            }
        }
        Err(Fault::Address(addr))
    }
    pub fn read(&self, addr: u32, w: u32) -> Result<u32> {
        let mut b = [0; 4];
        b[..w as usize].copy_from_slice(self.bytes(addr, w as usize)?);
        let value = u32::from_le_bytes(b);
        if let Some((_, call)) = &self.replay {
            call.record(Event::Read(addr, w, value))?;
        }
        Ok(value)
    }
    pub fn write(&mut self, addr: u32, w: u32, value: u32) -> Result<()> {
        self.bytes_mut(addr, w as usize)?
            .copy_from_slice(&value.to_le_bytes()[..w as usize]);
        if let Some((_, call)) = &self.replay {
            call.record(Event::Write(addr, w, value & mask(w)))?;
        }
        Ok(())
    }
    fn address(&self, a: Arg) -> Result<u32> {
        let Mem(_, base, index, scale, d, gs) = a else {
            return Err(Fault::Operand);
        };
        Ok(self.r[base]
            .wrapping_add(self.r[index].wrapping_mul(scale))
            .wrapping_add(d)
            .wrapping_add(if gs { self.gs } else { 0 }))
    }
    pub fn get(&self, a: Arg) -> Result<u32> {
        match a {
            Imm(x) => Ok(x),
            Reg(i, w, n) => Ok((self.r[i] >> n) & mask(w)),
            Mem(w, ..) if w <= 4 => self.read(self.address(a)?, w),
            _ => Err(Fault::Operand),
        }
    }
    fn put(&mut self, a: Arg, x: u32) -> Result<()> {
        match a {
            Reg(i, w, n) => {
                let m = mask(w) << n;
                self.r[i] = (self.r[i] & !m) | ((x << n) & m);
                Ok(())
            }
            Mem(w, ..) if w <= 4 => self.write(self.address(a)?, w, x),
            _ => Err(Fault::Operand),
        }
    }
    pub fn push(&mut self, v: u32) -> Result<()> {
        self.r[4] = self.r[4].wrapping_sub(4);
        self.write(self.r[4], 4, v)
    }
    fn pop(&mut self) -> Result<u32> {
        let v = self.read(self.r[4], 4)?;
        self.r[4] = self.r[4].wrapping_add(4);
        Ok(v)
    }
    pub fn call(&mut self, a: Arg, ret: u32) -> Result<u32> {
        let dest = self.get(a)?;
        self.push(ret)?;
        if self.checking {
            self.replay = Call::start(dest, self.r, self.gs).map(|call| (dest, call));
        }
        if self.trace {
            eprintln!("call {dest:#x} from {ret:#x}")
        }
        Ok(dest)
    }
    pub fn ret(&mut self, drop: u32) -> Result<u32> {
        if let Some((pc, call)) = self.replay.take() {
            call.check(&self.r)?;
            *self.checked.entry(pc).or_default() += 1;
        }
        let dest = self.pop()?;
        self.r[4] = self.r[4].wrapping_add(drop);
        Ok(dest)
    }
    pub fn select_gs(&mut self, a: Arg) -> Result<()> {
        if self.get(a)? & 0xffff != 0x33 {
            return Err(Fault::Operand);
        }
        self.gs = self.tls;
        Ok(())
    }
    pub fn test(&self, cc: u8) -> bool {
        let yes = match (cc - 1) / 2 {
            0 => self.of,
            1 => self.cf,
            2 => self.zf,
            3 => self.cf || self.zf,
            4 => self.sf,
            5 => self.pf,
            6 => self.sf != self.of,
            _ => self.zf || self.sf != self.of,
        };
        yes == (cc % 2 == 1)
    }
    pub fn setcc(&mut self, a: Arg, cc: u8) -> Result<()> {
        self.put(a, self.test(cc) as u32)
    }
    pub fn cmov(&mut self, a: Arg, b: Arg, cc: u8) -> Result<()> {
        let v = self.get(b)?;
        if self.test(cc) {
            self.put(a, v)?
        }
        Ok(())
    }
    fn flags(&mut self, x: u32, w: u32) -> u32 {
        let x = x & mask(w);
        self.zf = x == 0;
        self.sf = sign(x, w) < 0;
        self.pf = (x as u8).count_ones() % 2 == 0;
        x
    }
    fn arithmetic(&mut self, op: Op, x: u32, y: u32, w: u32) -> u32 {
        let carry = i64::from(self.cf && matches!(op, Adc | Sbb));
        let sub = matches!(op, Sub | Cmp | Sbb);
        let y = y & mask(w);
        let value = if sub {
            x as i64 - y as i64 - carry
        } else {
            x as i64 + y as i64 + carry
        };
        self.cf = value < 0 || value > mask(w) as i64;
        let f = if sub { x ^ y } else { !(x ^ y) };
        self.of = sign(f & (x ^ value as u32), w) < 0;
        self.flags(value as u32, w)
    }
    fn product(&mut self, x: u32, y: u32, w: u32) -> u32 {
        let full = sign(x, w) as i64 * sign(y, w) as i64;
        self.cf = full != sign(full as u32, w) as i64;
        self.of = self.cf;
        full as u32
    }
    pub fn binary(&mut self, op: Op, a: Arg, b: Arg) -> Result<()> {
        if op == Lea {
            return self.put(a, self.address(b)?);
        }
        let y = self.get(b)?;
        if matches!(op, Mov | Movzx | Movsx) {
            return self.put(
                a,
                if op == Movsx {
                    sign(y, b.width()) as u32
                } else {
                    y
                },
            );
        }
        let x = self.get(a)?;
        let w = a.width();
        let bits = 8 * w;
        let v = match op {
            Cmp | Sub | Add | Adc | Sbb => self.arithmetic(op, x, y, w),
            And | Or | Xor | Test => {
                self.of = false;
                self.cf = false;
                self.flags(
                    match op {
                        Or => x | y,
                        Xor => x ^ y,
                        _ => x & y,
                    },
                    w,
                )
            }
            Imul => self.product(x, y, w),
            Xchg => {
                self.put(a, y)?;
                return self.put(b, x);
            }
            Xadd => {
                let v = self.arithmetic(Add, x, y, w);
                self.put(a, v)?;
                if let (Reg(i, _, lo), Reg(j, _, hi)) = (a, b)
                    && i == j
                    && lo == hi
                {
                    return Ok(());
                }
                return self.put(b, x);
            }
            Cmpxchg => {
                let acc = Reg(0, w, 0);
                self.arithmetic(Cmp, self.get(acc)?, x, w);
                if self.zf {
                    y
                } else {
                    self.put(acc, x)?;
                    return Ok(());
                }
            }
            Bsr | Bsf | Tzcnt => {
                self.zf = y == 0;
                if op == Tzcnt {
                    self.cf = y == 0;
                    self.zf = y & 1 != 0;
                    y.trailing_zeros().min(bits)
                } else if y == 0 {
                    return Ok(());
                } else if op == Bsr {
                    31 - y.leading_zeros()
                } else {
                    y.trailing_zeros()
                }
            }
            Bt | Bts | Btr => {
                if matches!(a, Mem(..)) && y >= bits {
                    return Err(Fault::Operand);
                }
                let bit = 1 << (y % bits);
                self.cf = x & bit != 0;
                if op == Bt {
                    return Ok(());
                } else if op == Bts {
                    x | bit
                } else {
                    x & !bit
                }
            }
            Shl | Shr | Sar | Rol | Ror => {
                let mut n = y & 31;
                if matches!(op, Rol | Ror) {
                    n %= bits
                }
                if n == 0 {
                    return Ok(());
                }
                let left = matches!(op, Shl | Rol);
                let mut res = x;
                for _ in 0..n {
                    self.cf = if left { sign(res, w) < 0 } else { res & 1 != 0 };
                    res = match op {
                        Shl => res << 1,
                        Shr => res >> 1,
                        Sar => (sign(res, w) >> 1) as u32,
                        Rol => (res << 1) | self.cf as u32,
                        _ => (res >> 1) | ((self.cf as u32) << (bits - 1)),
                    } & mask(w);
                }
                self.of = if left {
                    (sign(res, w) < 0) != self.cf
                } else if op == Ror {
                    sign(res ^ (res << 1), w) < 0
                } else {
                    op == Shr && sign(x, w) < 0
                };
                if matches!(op, Rol | Ror) {
                    res
                } else {
                    self.flags(res, w)
                }
            }
            _ => return Err(Fault::Operand),
        };
        if !matches!(op, Cmp | Test) {
            self.put(a, v)?
        }
        Ok(())
    }
    pub fn simple(&mut self, op: Op) -> Result<()> {
        match op {
            Cdq => self.r[2] = ((self.r[0] as i32) >> 31) as u32,
            Cwde => self.r[0] = self.r[0] as i16 as u32,
            Leave => {
                self.r[4] = self.r[5];
                self.r[5] = self.pop()?;
            }
            Cld | Std => self.backwards = op == Std,
            Clc | Stc => self.cf = op == Stc,
            _ => return Err(Fault::Operand),
        }
        Ok(())
    }
    pub fn unary(&mut self, op: Op, a: Arg) -> Result<()> {
        if op == Pop {
            let x = self.pop()?;
            return self.put(a, x);
        }
        let x = self.get(a)?;
        let w = a.width();
        let v = match op {
            Push => return self.push(x),
            Inc | Dec => {
                let cf = self.cf;
                let v = self.arithmetic(if op == Inc { Add } else { Sub }, x, 1, w);
                self.cf = cf;
                v
            }
            Not => !x,
            Neg => self.arithmetic(Sub, 0, x, w),
            Bswap => x.swap_bytes(),
            Mul | Imul | Div | Idiv if w == 4 => {
                let lo = self.r[0];
                let both = ((self.r[2] as u64) << 32) | lo as u64;
                let (l, h) = match op {
                    Div => {
                        let n = both.checked_div(x as u64).ok_or(Fault::Divide)?;
                        (
                            u32::try_from(n).map_err(|_| Fault::Divide)?,
                            (both % x as u64) as u32,
                        )
                    }
                    Idiv => {
                        let y = x as i32 as i64;
                        let n = (both as i64).checked_div(y).ok_or(Fault::Divide)?;
                        (
                            i32::try_from(n).map_err(|_| Fault::Divide)? as u32,
                            (both as i64 % y) as u32,
                        )
                    }
                    _ => {
                        let z = if op == Mul {
                            lo as u64 * x as u64
                        } else {
                            (lo as i32 as i64 * x as i32 as i64) as u64
                        };
                        self.cf = if op == Mul {
                            z > u32::MAX as u64
                        } else {
                            z as i32 as i64 != z as i64
                        };
                        self.of = self.cf;
                        (z as u32, (z >> 32) as u32)
                    }
                };
                self.r[0] = l;
                self.r[2] = h;
                return Ok(());
            }
            _ => return Err(Fault::Operand),
        };
        self.put(a, v)
    }
    pub fn string(&mut self, op: Op, w: u32, rep: u8) -> Result<()> {
        let step = if self.backwards { w.wrapping_neg() } else { w };
        let acc = Reg(0, w, 0);
        while rep == 0 || self.r[1] != 0 {
            self.charge(1)?;
            let src = if matches!(op, Movs | Lods | Cmps) {
                self.read(self.r[6], w)?
            } else {
                self.get(acc)?
            };
            match op {
                Movs | Stos => self.write(self.r[7], w, src)?,
                Lods => self.put(acc, src)?,
                Scas | Cmps => {
                    let v = self.read(self.r[7], w)?;
                    self.arithmetic(Cmp, src, v, w);
                }
                _ => return Err(Fault::Operand),
            }
            if matches!(op, Movs | Lods | Cmps) {
                self.r[6] = self.r[6].wrapping_add(step)
            }
            if op != Lods {
                self.r[7] = self.r[7].wrapping_add(step)
            }
            if rep == 0 {
                break;
            }
            self.r[1] -= 1;
            if matches!(op, Scas | Cmps) && self.zf != (rep == 1) {
                break;
            }
        }
        Ok(())
    }
    fn wide(&self, a: Arg) -> Result<u128> {
        match a {
            VecReg(i) => Ok(self.xmm[i]),
            Mem(w, ..) if w <= 16 => {
                let mut b = [0; 16];
                b[..w as usize].copy_from_slice(self.bytes(self.address(a)?, w as usize)?);
                Ok(u128::from_le_bytes(b))
            }
            _ => Ok(self.get(a)? as u128),
        }
    }
    fn store(&mut self, a: Arg, x: u128) -> Result<()> {
        match a {
            VecReg(i) => self.xmm[i] = x,
            Mem(w, ..) if w <= 16 => self
                .bytes_mut(self.address(a)?, w as usize)?
                .copy_from_slice(&x.to_le_bytes()[..w as usize]),
            _ => self.put(a, x as u32)?,
        }
        Ok(())
    }
    pub fn vector(&mut self, op: Op, a: Arg, b: Arg) -> Result<()> {
        if matches!(op, Movaps | Movapd | Movdqa) {
            for p in [a, b] {
                if matches!(p, Mem(..)) && self.address(p)? & 15 != 0 {
                    return Err(Fault::Address(self.address(p)?));
                }
            }
        }
        let y = self.wide(b)?;
        let x = if let VecReg(i) = a { self.xmm[i] } else { 0 };
        let v = match op {
            Movaps | Movups | Movapd | Movupd | Movdqa | Movdqu => y,
            Movd => y & 0xffff_ffff,
            Movq => y & 0xffff_ffff_ffff_ffff,
            Movss | Movsd => {
                let m = if op == Movss {
                    u32::MAX as u128
                } else {
                    u64::MAX as u128
                };
                if matches!(b, VecReg(_)) {
                    (x & !m) | (y & m)
                } else {
                    y & m
                }
            }
            Pand | Andps | Andpd => x & y,
            Pandn => !x & y,
            Por | Orps | Orpd => x | y,
            Pcmpeqd | Pcmpeqw | Psrlw | Psrld | Psrlq | Psllw | Pslld | Psllq | Paddd | Psubd => {
                let bits = match op {
                    Psrlw | Psllw | Pcmpeqw => 16,
                    Psrlq | Psllq => 64,
                    _ => 32,
                };
                let mask = (1u128 << bits) - 1;
                let shift = (y as u64).min(bits);
                let mut result = 0;
                for i in 0..128 / bits {
                    let u = (x >> (i * bits)) & mask;
                    let v = (y >> (i * bits)) & mask;
                    let value = match op {
                        Pcmpeqd | Pcmpeqw => {
                            if u == v {
                                mask
                            } else {
                                0
                            }
                        }
                        Psrlw | Psrld | Psrlq => u >> shift,
                        Paddd => u + v,
                        Psubd => u.wrapping_sub(v),
                        _ => u << shift,
                    };
                    result |= (value & mask) << (i * bits);
                }
                result
            }
            Pxor | Xorpd | Xorps => x ^ y,
            Pcmpeqb | Pminub => {
                let l = x.to_le_bytes();
                let r = y.to_le_bytes();
                u128::from_le_bytes(std::array::from_fn(|j| {
                    if op == Pminub {
                        l[j].min(r[j])
                    } else {
                        u8::from(l[j] == r[j]).wrapping_neg()
                    }
                }))
            }
            Pmovmskb => y
                .to_le_bytes()
                .iter()
                .enumerate()
                .fold(0, |v, (i, b)| v | (((b >> 7) as u128) << i)),
            Pslldq | Psrldq => {
                if y >= 16 {
                    0
                } else if op == Pslldq {
                    x << (8 * y)
                } else {
                    x >> (8 * y)
                }
            }
            Punpcklbw | Punpcklwd | Punpckldq | Punpcklqdq | Unpcklps | Unpcklpd => {
                let size = match op {
                    Punpcklbw => 1,
                    Punpcklwd => 2,
                    Punpcklqdq | Unpcklpd => 8,
                    _ => 4,
                };
                let pair = [x.to_le_bytes(), y.to_le_bytes()];
                u128::from_le_bytes(std::array::from_fn(|j| {
                    pair[j / size % 2][j / (size * 2) * size + j % size]
                }))
            }
            _ => return Err(Fault::Operand),
        };
        self.store(a, v)
    }
    pub fn three(&mut self, op: Op, a: Arg, b: Arg, c: Arg) -> Result<()> {
        let n = self.get(c)?;
        if op == Pextrw {
            return self.put(a, ((self.wide(b)? >> (16 * (n & 7))) & 65535) as u32);
        }
        if op == Pinsrw {
            let shift = 16 * (n & 7);
            return self.store(
                a,
                (self.wide(a)? & !(65535u128 << shift)) | ((self.wide(b)? & 65535) << shift),
            );
        }
        if matches!(op, Pshufd | Pshuflw | Shufps) {
            let x = self.wide(b)?;
            let bits = if op == Pshuflw { 16 } else { 32 };
            let mut out = if bits == 32 { 0 } else { x & (!0u128 << 64) };
            for j in 0..4 {
                let x = if op == Shufps && j < 2 {
                    self.wide(a)?
                } else {
                    x
                };
                let k = (n >> (2 * j)) & 3;
                out |= ((x >> (bits * k)) & ((1u128 << bits) - 1)) << (bits * j);
            }
            return self.store(a, out);
        }
        let y = self.get(b)?;
        if op == Imul {
            let v = self.product(y, n, a.width());
            return self.put(a, v);
        }
        let n = n & 31;
        if n == 0 {
            return Ok(());
        }
        let w = a.width();
        let bits = 8 * w;
        let x = self.get(a)?;
        if n >= bits {
            return Err(Fault::Operand);
        }
        let v = if op == Shld {
            self.cf = (x >> (bits - n)) & 1 != 0;
            (x << n) | (y >> (bits - n))
        } else {
            self.cf = (x >> (n - 1)) & 1 != 0;
            (x >> n) | (y << (bits - n))
        };
        self.of = sign(x ^ v, w) < 0;
        self.flags(v, w);
        self.put(a, v)
    }
}
