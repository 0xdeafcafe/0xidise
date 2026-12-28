//! MMX. Each register is two words, held as extra rows of the vector state so
//! that joins, loops and blocks carry them like XMM lanes.
//!
//! MMX shares its registers with x87 and leaves the stack marked full until
//! EMMS. [clean] refuses a function that could return, call or use x87 before
//! that, so no other code can observe the state.
use super::super::calls::{bounds, switch};
use super::*;
use crate::ir::Wide;
use iced_x86::FlowControl;

type Word = [Value; 2];

#[derive(Clone, Copy)]
enum Saturate {
    Signed,
    Unsigned,
}

/// Row and first lane of an MMX register.
fn place(reg: Register) -> Result<(usize, usize)> {
    if !reg.is_mm() {
        return Err("unsupported operand");
    }
    Ok((8 + reg.number() / 2, 2 * (reg.number() % 2)))
}

/// No instruction reachable from `target` can notice the state MMX leaves, or
/// change an MMX register. Any exit that nobody can follow says no.
fn quiet(target: u32, code: &BTreeMap<u32, Instruction>, cx: &Context<'_>) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![target];
    let mut fuel = cx.profile.analysis.max_expanded_instructions;
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let Some(i) = cx.fetch(code, pc) else {
            return false;
        };
        let Some(left) = fuel.checked_sub(1) else {
            return false;
        };
        fuel = left;
        if uses(&i)
            || i.mnemonic() == M::Wait
            || i.fpu_stack_increment_info().writes_top()
            || i.cpuid_features().iter().any(|f| {
                use iced_x86::CpuidFeature as F;
                matches!(f, F::FPU | F::FPU287 | F::FPU387 | F::MMX | F::FXSR)
            })
        {
            return false;
        }
        match i.flow_control() {
            FlowControl::Return => {}
            FlowControl::Next => work.push(i.next_ip32()),
            FlowControl::Call if i.code() == Code::Call_rel32_32 => {
                work.extend([i.near_branch32(), i.next_ip32()]);
            }
            _ if direct_branch(&i) => {
                work.push(i.near_branch32());
                if !i.is_jmp_short_or_near() {
                    work.push(i.next_ip32());
                }
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn uses(i: &Instruction) -> bool {
    i.mnemonic() == M::Emms || (0..i.op_count()).any(|n| i.op_register(n).is_mm())
}

/// Every path from an MMX instruction reaches EMMS before anything that could
/// notice. The state at entry is assumed clean, as calling conventions need.
pub(super) fn clean(entry: u32, code: &BTreeMap<u32, Instruction>, cx: &Context<'_>) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![(entry, false)];
    let mut fuel = cx.profile.analysis.max_expanded_instructions;
    while let Some((pc, dirty)) = work.pop() {
        if !seen.insert((pc, dirty)) {
            continue;
        }
        let Some(i) = cx.fetch(code, pc) else {
            // Lowering stops here too, unless the state could matter.
            if dirty {
                return false;
            }
            continue;
        };
        let after = match i.mnemonic() {
            M::Emms => false,
            _ => dirty || uses(&i),
        };
        let flow = i.flow_control();
        let edge = matches!(
            flow,
            FlowControl::Next | FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        );
        if after && i.code() == Code::Call_rel32_32 && quiet(i.near_branch32(), code, cx) {
            work.push((i.next_ip32(), true));
            continue;
        }
        if after && (!edge || i.is_loop() || i.fpu_stack_increment_info().writes_top()) {
            return false;
        }
        if after && flow == FlowControl::Next && (0..i.op_count()).any(|n| i.op_register(n).is_st())
        {
            return false;
        }
        if cx.profile.analysis.jump_tables
            && i.mnemonic() == M::Cmp
            && let Some(table) = cx.image.and_then(|im| switch::table(im, &i, &mut fuel))
        {
            work.push((table.guard.near_branch32(), after));
            work.extend(table.cases.iter().map(|&case| (case, after)));
            continue;
        }
        if cx.profile.analysis.jump_tables
            && i.is_jmp_near_indirect()
            && let Some(cases) = (cx.image).and_then(|im| bounds::proven(im, entry, &i, &mut fuel))
        {
            work.extend(cases.into_iter().map(|case| (case, after)));
            continue;
        }
        if direct_branch(&i) {
            work.push((i.near_branch32(), after));
            if !i.is_jmp_short_or_near() {
                work.push((i.next_ip32(), after));
            }
        } else if matches!(
            flow,
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            work.push((i.next_ip32(), after));
        }
    }
    true
}

impl Builder {
    /// Unpacking into an undefined register leaves its old fields in the low
    /// half of each result. If the next use shifts them out, they never matter.
    pub(super) fn discarded_fields(
        &mut self,
        i: &Instruction,
        code: &BTreeMap<u32, Instruction>,
        cx: &Context<'_>,
    ) -> Result<()> {
        let width = match i.mnemonic() {
            M::Punpcklbw | M::Punpckhbw => 8,
            M::Punpcklwd | M::Punpckhwd => 16,
            _ => return Ok(()),
        };
        let to = i.op0_register();
        if !to.is_mm() || self.mm(to).is_ok() || i.op1_register() == to {
            return Ok(());
        }
        let mut pc = i.next_ip32();
        for _ in 0..8 {
            let Some(next) = cx.fetch(code, pc) else {
                break;
            };
            if next.flow_control() != FlowControl::Next || next.mnemonic() == M::Emms {
                break;
            }
            if (0..next.op_count()).any(|n| next.op_register(n) == to) {
                let shifts = match next.mnemonic() {
                    M::Psraw | M::Psrlw => width == 8,
                    M::Psrad | M::Psrld => width == 16,
                    _ => false,
                };
                if shifts
                    && next.op0_register() == to
                    && next.op1_kind() == OpKind::Immediate8
                    && next.immediate8() >= width
                {
                    self.set_mm(to, [0u32.into(); 2])?;
                }
                break;
            }
            pc = next.next_ip32();
        }
        Ok(())
    }

    /// Conversions between the low half of a vector and an MMX register.
    fn mm_convert(&mut self, i: &Instruction, mode: profile::Sse) -> Result<()> {
        if mode.rounding != profile::Rounding::NearestEven
            || mode.exceptions != profile::Exceptions::Masked
        {
            return Err("unsupported SSE conversion mode");
        }
        let op = match i.mnemonic() {
            M::Cvtpi2ps => {
                let words = self.mm_source(i, 1)?;
                for (lane, word) in words.into_iter().enumerate() {
                    let value = self.emit(Op::Unary(Unary::I32ToF32, word));
                    self.state.xmm[i.op0_register().number()][lane] = Some(value);
                }
                return Ok(());
            }
            M::Cvtps2pi => Unary::F32RoundToI32,
            _ => Unary::F32TruncToI32,
        };
        let words = if i.op1_kind() == OpKind::Memory {
            self.mm_source(i, 1)?
        } else {
            let row = self.state.xmm[i.op1_register().number()];
            [
                row[0].ok_or("unknown XMM input")?,
                row[1].ok_or("unknown XMM input")?,
            ]
        };
        let words = words.map(|word| self.emit(Op::Unary(op, word)));
        self.set_mm(i.op0_register(), words)
    }

    fn mm(&self, reg: Register) -> Result<Word> {
        let (row, lane) = place(reg)?;
        let words = &self.state.xmm[row][lane..lane + 2];
        Ok([
            words[0].ok_or("unknown MMX input")?,
            words[1].ok_or("unknown MMX input")?,
        ])
    }

    fn set_mm(&mut self, reg: Register, [low, high]: Word) -> Result<()> {
        let (row, lane) = place(reg)?;
        self.state.xmm[row][lane] = Some(low);
        self.state.xmm[row][lane + 1] = Some(high);
        Ok(())
    }

    /// A register or one eight-byte read. Low unpacks read only four bytes.
    fn mm_source(&mut self, i: &Instruction, n: u32) -> Result<Word> {
        if i.op_kind(n) != OpKind::Memory {
            return self.mm(i.op_register(n));
        }
        if i.memory_size().size() == 4 {
            let place = self.place(i, n)?;
            return Ok([self.read(place), 0u32.into()]);
        }
        let address = self.address(i)?;
        Ok([0, 1].map(|lane| {
            self.emit(Op::Wide {
                address,
                width: Wide::Pair,
                lane,
                store: None,
            })
        }))
    }

    /// One field of a word, sign-extended if asked.
    fn field(&mut self, word: Value, bits: u32, n: u32, signed: bool) -> Value {
        let word = if signed {
            self.bin(B::Shl, word, (32 - bits * (n + 1)).into())
        } else {
            self.bin(B::Shr, word, (bits * n).into())
        };
        if signed {
            self.bin(B::Sar, word, (32 - bits).into())
        } else if bits * (n + 1) == 32 {
            word
        } else {
            self.bin(B::And, word, ((1u32 << bits) - 1).into())
        }
    }

    /// Put the low bits of each field back together.
    fn gather(&mut self, bits: u32, fields: &[Value]) -> Value {
        let mut out = None;
        for (n, &field) in fields.iter().enumerate() {
            let mut field = field;
            if bits * (n as u32 + 1) != 32 {
                field = self.bin(B::And, field, ((1u32 << bits) - 1).into());
            }
            field = self.bin(B::Shl, field, (bits * n as u32).into());
            out = Some(match out {
                Some(word) => self.bin(B::Or, word, field),
                None => field,
            });
        }
        out.unwrap()
    }

    fn choose(&mut self, condition: Value, yes: Value, no: Value) -> Value {
        self.emit(Op::Select { condition, yes, no })
    }

    fn clamp(&mut self, value: Value, low: i32, high: i32) -> Value {
        let (low, high) = (low as u32, high as u32);
        let under = self.bin(B::Slt, value, low.into());
        let value = self.choose(under, low.into(), value);
        let over = self.bin(B::Slt, high.into(), value);
        self.choose(over, high.into(), value)
    }

    fn fields(
        &mut self,
        bits: u32,
        signed: bool,
        [a, b]: [Word; 2],
        mut f: impl FnMut(&mut Self, Value, Value) -> Value,
    ) -> Word {
        [0, 1].map(|half| {
            let out: Vec<_> = (0..32 / bits)
                .map(|n| {
                    let x = self.field(a[half], bits, n, signed);
                    let y = self.field(b[half], bits, n, signed);
                    f(self, x, y)
                })
                .collect();
            self.gather(bits, &out)
        })
    }

    fn pack(&mut self, from: u32, to: Saturate, [a, b]: [Word; 2]) -> Word {
        let bits = from / 2;
        let (low, high) = match to {
            Saturate::Signed => (-(1 << (bits - 1)), (1 << (bits - 1)) - 1),
            Saturate::Unsigned => (0, (1 << bits) - 1),
        };
        [a, b].map(|word| {
            let mut out = Vec::new();
            for half in word {
                for n in 0..32 / from {
                    let x = self.field(half, from, n, true);
                    out.push(self.clamp(x, low, high));
                }
            }
            self.gather(bits, &out)
        })
    }

    fn unpack(&mut self, bits: u32, a: Value, b: Value) -> Word {
        let count = 32 / bits;
        let mut mixed = Vec::new();
        for n in 0..count {
            mixed.push(self.field(a, bits, n, false));
            mixed.push(self.field(b, bits, n, false));
        }
        let (low, high) = mixed.split_at(count as usize);
        [self.gather(bits, low), self.gather(bits, high)]
    }

    /// Shift every field by one count. Counts past the width clear the field,
    /// or fill it with the sign.
    fn mm_shift(&mut self, i: &Instruction, op: B, bits: u32) -> Result<Word> {
        let a = self.mm(i.op0_register())?;
        let count = if i.op1_kind() == OpKind::Immediate8 {
            u32::from(i.immediate8()).into()
        } else {
            // The whole register is the count.
            let [low, high] = self.mm_source(i, 1)?;
            let small = self.bin(B::Eq, high, 0u32.into());
            self.choose(small, low, u32::MAX.into())
        };
        let over = self.bin(B::Ule, bits.into(), count);
        if bits == 64 {
            return Ok(self.shift_pair(a, op, count, over));
        }
        let count = self.choose(over, (bits - 1).into(), count);
        Ok(a.map(|word| {
            let out: Vec<_> = (0..32 / bits)
                .map(|n| {
                    let x = self.field(word, bits, n, op == B::Sar);
                    let moved = self.bin(op, x, count);
                    if op == B::Sar {
                        moved
                    } else {
                        self.choose(over, 0u32.into(), moved)
                    }
                })
                .collect();
            self.gather(bits, &out)
        }))
    }

    fn shift_pair(&mut self, [low, high]: Word, op: B, count: Value, over: Value) -> Word {
        // Shift the half that loses bits to the other as `from`.
        let (from, into, back) = if op == B::Shl {
            (low, high, B::Shr)
        } else {
            (high, low, B::Shl)
        };
        let far = self.bin(B::Ule, 32u32.into(), count);
        let within = self.bin(B::And, count, 31u32.into());
        let whole = self.bin(B::Eq, within, 0u32.into());
        let moved = self.bin(op, from, within);
        let rest = self.bin(op, into, within);
        // A shift by 32 is not defined, so the crossing bits need two steps.
        let spare = self.bin(B::Sub, 31u32.into(), within);
        let crossing = self.bin(back, from, spare);
        let crossing = self.bin(back, crossing, 1u32.into());
        let crossing = self.choose(whole, 0u32.into(), crossing);
        let near = self.bin(B::Or, rest, crossing);
        let into = self.choose(far, moved, near);
        let from = self.choose(far, 0u32.into(), moved);
        let [into, from] = [into, from].map(|v| self.choose(over, 0u32.into(), v));
        if op == B::Shl {
            [from, into]
        } else {
            [into, from]
        }
    }

    pub(super) fn mmx(&mut self, i: &Instruction, mode: profile::Sse) -> Result<()> {
        use M::*;
        let m = i.mnemonic();
        if m == Emms {
            for row in &mut self.state.xmm[8..] {
                *row = [None; 4];
            }
            return Ok(());
        }
        // MMX would overwrite any value still on the x87 stack.
        if !self.state.fp.live()?.is_empty() {
            return Err("live x87 stack at MMX instruction");
        }
        let to = i.op0_register();
        match m {
            Cvtpi2ps | Cvtps2pi | Cvttps2pi => return self.mm_convert(i, mode),
            Movd if !to.is_mm() => {
                let place = self.place(i, 0)?;
                let [low, _] = self.mm(i.op1_register())?;
                self.write(place, low);
                return Ok(());
            }
            Movq | Movntq if !to.is_mm() => {
                let words = self.mm(i.op1_register())?;
                let address = self.address(i)?;
                for (lane, word) in words.into_iter().enumerate() {
                    self.ops.push(Op::Wide {
                        address,
                        width: Wide::Pair,
                        lane: lane as u8,
                        store: Some(word),
                    });
                }
                return Ok(());
            }
            Movd => {
                let place = self.place(i, 1)?;
                let low = self.read(place);
                return self.set_mm(to, [low, 0u32.into()]);
            }
            Movq => {
                let words = self.mm_source(i, 1)?;
                return self.set_mm(to, words);
            }
            Pmovmskb => {
                let place = self.place(i, 0)?;
                let words = self.mm(i.op1_register())?;
                let mut mask = 0u32.into();
                for n in 0..8u32 {
                    let word = words[n as usize / 4];
                    let sign = self.bin(B::Shr, word, (8 * (n % 4) + 7).into());
                    let sign = self.bin(B::And, sign, 1u32.into());
                    let bit = self.bin(B::Shl, sign, n.into());
                    mask = self.bin(B::Or, mask, bit);
                }
                self.write(place, mask);
                return Ok(());
            }
            Pshufw => {
                let words = self.mm_source(i, 1)?;
                let order = u32::from(i.immediate8());
                let fields = [0, 1, 2, 3].map(|n| {
                    let from = order >> (2 * n) & 3;
                    self.field(words[from as usize / 2], 16, from % 2, false)
                });
                let out = [self.gather(16, &fields[..2]), self.gather(16, &fields[2..])];
                return self.set_mm(to, out);
            }
            Psllw | Pslld | Psllq | Psrlw | Psrld | Psrlq | Psraw | Psrad => {
                let (op, bits) = match m {
                    Psllw => (B::Shl, 16),
                    Pslld => (B::Shl, 32),
                    Psllq => (B::Shl, 64),
                    Psrlw => (B::Shr, 16),
                    Psrld => (B::Shr, 32),
                    Psrlq => (B::Shr, 64),
                    Psraw => (B::Sar, 16),
                    _ => (B::Sar, 32),
                };
                let out = self.mm_shift(i, op, bits)?;
                return self.set_mm(to, out);
            }
            Pxor | Psubb | Psubw | Psubd | Pandn | Pcmpgtb | Pcmpgtw | Pcmpgtd
                if i.op1_kind() == OpKind::Register && i.op1_register() == to =>
            {
                // Zero whatever the register held.
                return self.set_mm(to, [0u32.into(); 2]);
            }
            Pcmpeqb | Pcmpeqw | Pcmpeqd
                if i.op1_kind() == OpKind::Register && i.op1_register() == to =>
            {
                return self.set_mm(to, [u32::MAX.into(); 2]);
            }
            _ => {}
        }
        let b = self.mm_source(i, 1)?;
        let a = self.mm(to)?;
        let both = [a, b];
        let bits = match m {
            Paddb | Psubb | Pcmpeqb | Pcmpgtb | Pminub | Pmaxub => 8,
            Paddw | Psubw | Pcmpeqw | Pcmpgtw | Pminsw | Pmaxsw | Pmullw | Pmulhw => 16,
            _ => 32,
        };
        let halves = |b: &mut Self, f: &mut dyn FnMut(&mut Self, Value, Value) -> Value| {
            [0, 1].map(|n| f(b, both[0][n], both[1][n]))
        };
        let out = match m {
            Pxor => halves(self, &mut |s, x, y| s.bin(B::Xor, x, y)),
            Por => halves(self, &mut |s, x, y| s.bin(B::Or, x, y)),
            Pand => halves(self, &mut |s, x, y| s.bin(B::And, x, y)),
            Pandn => halves(self, &mut |s, x, y| {
                let x = s.emit(Op::Unary(Unary::Not, x));
                s.bin(B::And, x, y)
            }),
            Paddb | Paddw | Paddd => self.fields(bits, false, both, |s, x, y| s.bin(B::Add, x, y)),
            Psubb | Psubw | Psubd => self.fields(bits, false, both, |s, x, y| s.bin(B::Sub, x, y)),
            Pmullw => self.fields(bits, false, both, |s, x, y| s.bin(B::Mul, x, y)),
            Pmulhw => self.fields(bits, true, both, |s, x, y| {
                let product = s.bin(B::Mul, x, y);
                s.bin(B::Shr, product, 16u32.into())
            }),
            Pcmpeqb | Pcmpeqw | Pcmpeqd => self.fields(bits, false, both, |s, x, y| {
                let same = s.bin(B::Eq, x, y);
                s.choose(same, u32::MAX.into(), 0u32.into())
            }),
            Pcmpgtb | Pcmpgtw | Pcmpgtd => self.fields(bits, true, both, |s, x, y| {
                let more = s.bin(B::Slt, y, x);
                s.choose(more, u32::MAX.into(), 0u32.into())
            }),
            Pminsw | Pmaxsw | Pminub | Pmaxub => self.fields(bits, bits == 16, both, |s, x, y| {
                let less = s.bin(B::Slt, x, y);
                if matches!(m, Pminsw | Pminub) {
                    s.choose(less, x, y)
                } else {
                    s.choose(less, y, x)
                }
            }),
            Pmaddwd => halves(self, &mut |s, x, y| {
                let products = [0, 1].map(|n| {
                    let x = s.field(x, 16, n, true);
                    let y = s.field(y, 16, n, true);
                    s.bin(B::Mul, x, y)
                });
                s.bin(B::Add, products[0], products[1])
            }),
            Punpcklbw => self.unpack(8, a[0], b[0]),
            Punpcklwd => self.unpack(16, a[0], b[0]),
            Punpckldq => [a[0], b[0]],
            Punpckhbw => self.unpack(8, a[1], b[1]),
            Punpckhwd => self.unpack(16, a[1], b[1]),
            Punpckhdq => [a[1], b[1]],
            Packsswb => self.pack(16, Saturate::Signed, both),
            Packssdw => self.pack(32, Saturate::Signed, both),
            Packuswb => self.pack(16, Saturate::Unsigned, both),
            _ => return Err("unsupported instruction"),
        };
        self.set_mm(to, out)
    }
}
