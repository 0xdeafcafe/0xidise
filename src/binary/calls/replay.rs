//! Run a lifted function on made-up registers and memory. The tests compare
//! two lowerings of one function. Every guest access, call, failed check and
//! result must match in order. Floating point stays symbolic there: equal
//! operands give an equal, arbitrary result, so a wrong operand or operation
//! still changes the trace. With a [World] the arithmetic and callees are real,
//! which is how [super::super::oracle] checks a rewrite.
use super::super::original::model::{self, Processor};
use super::trail::{Change, Leaf, Trail};
use crate::ir::{AtomicKind, Binary as B, Block, Cast, Exit, Extended, Float32, Function, Op};
use crate::ir::{Type, Unary, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::binary) struct Word {
    pub ty: Type,
    pub bits: u64,
    /// Position in the [Trail], or zero for a word that no input decides.
    pub from: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::binary) enum Event {
    Read(u32, u32),
    Write(u32, u32, u64),
    Fence,
    Intrinsic(crate::ir::Intrinsic, Vec<u64>),
    Call(u64, Vec<u64>),
    Frame,
    Target(u32),
    Divide,
    /// Processor state that a case cannot hold.
    Unmodelled(String),
    Return(Vec<u64>),
}

/// Every function reachable from the one under test.
#[derive(Default)]
pub(in crate::binary) struct World {
    pub functions: BTreeMap<u32, Function>,
    /// Result registers after EAX, by name.
    pub extra: BTreeMap<u32, Vec<&'static str>>,
}

/// Callees to run for real where the exported text calls them directly.
pub(in crate::binary) struct Links<'a> {
    pub functions: &'a BTreeMap<u32, Function>,
    /// Direct callees of each exported function.
    pub targets: BTreeMap<u32, BTreeSet<u32>>,
}

/// Linked calls inside each other. Deeper ones get made-up answers.
pub(in crate::binary) const LINKS: usize = 6;

/// One call that left the lifted code.
#[derive(Clone, Debug)]
pub(in crate::binary) struct Stub {
    pub target: u32,
    /// EAX ECX EDX EBX ESP EBP ESI EDI, with ESP at the return address.
    pub registers: [u32; 8],
    pub stack: [u32; 16],
    pub answer: [u32; 3],
}

/// Registers after a call, in the lifter's order, and the x87 result.
pub(in crate::binary) struct Returned {
    pub registers: [u32; 8],
    pub st0: Option<Extended>,
}

pub(in crate::binary) struct Machine<'a> {
    pub seed: u64,
    pub memory: BTreeMap<u32, u8>,
    /// Constant bytes, such as jump tables.
    pub image: &'a dyn Fn(u32) -> Option<u8>,
    pub trace: Vec<Event>,
    pub fuel: usize,
    /// Operations run so far.
    pub steps: usize,
    calls: u64,
    /// Callees to run, and real arithmetic. None keeps both symbolic.
    pub world: Option<&'a World>,
    /// Bytes known before the first instruction.
    pub given: BTreeMap<u32, u8>,
    /// Initial contents of every byte read before it was written.
    pub first: BTreeMap<u32, u8>,
    /// Calls that no lifted function could answer.
    pub stubs: Vec<Stub>,
    /// Answers for those calls, in order. Made up once they run out.
    pub answers: Vec<[u32; 3]>,
    pub visited: BTreeSet<*const Block>,
    extended: Vec<Extended>,
    depth: usize,
    /// Forget the unused stack around each call, so an uninitialised local
    /// never shows what earlier code left there.
    pub clears_frames: bool,
    /// With a world, record every call and answer it as if nothing were lifted.
    /// Arithmetic stays real, so one body can be checked alone.
    pub isolated: bool,
    /// Set to answer processor state as the run of the
    /// machine code does.
    pub processor: Option<Processor>,
    /// A call left out a register that its target reads, and zero stood in.
    pub guessed: Option<String>,
    /// Bytes of arguments that each of `stubs` takes off the stack, if the call
    /// says so.
    pub cleanups: Vec<Option<u32>>,
    /// What ECX and EDX hold after a call by address whose callee does not return
    /// them. None keeps what they held before it.
    pub stale: Option<u32>,
    /// Numbers that the function compares or uses. Making some of them up
    /// reaches branches that random words never would.
    pub palette: Vec<u32>,
    /// Answers of calls to give instead of made-up ones.
    pub forced: Change,
    pub links: Option<&'a Links<'a>>,
    /// The function running now, for `links`.
    pub here: u32,
    /// Where every word came from, for a search for other inputs.
    pub trail: Option<Trail>,
}

/// Operations before a run counts as endless.
const FUEL: usize = 200_000;

pub(in crate::binary) fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Favour small numbers, so loops end and comparisons go both ways.
pub(in crate::binary) fn word(x: u64) -> u32 {
    let x = mix(x);
    match x % 8 {
        0 | 1 => 0,
        2 => 1,
        3 => (x >> 32) as u32 % 6,
        4 => u32::MAX,
        5 => (x >> 32) as u32 % 200,
        _ => (x >> 32) as u32 & 0x7ff_fffc,
    }
}

/// Like [word], with some ordinary floating-point values.
pub(in crate::binary) fn plausible(x: u64) -> u32 {
    let y = mix(x ^ 0x5bd1_e995);
    match y % 5 {
        0 => ((y >> 32) as i32 as f32 / 268_435_456.0).to_bits(),
        _ => word(x),
    }
}

enum Answer {
    None,
    Word(Type, u64),
    Wide(Extended),
}

/// What an operation outside registers and memory gives, if it is modelled.
fn processor(
    kind: crate::ir::Intrinsic,
    operands: &[Word],
    extended: &[Extended],
    state: &mut Processor,
) -> Option<Answer> {
    use crate::ir::Intrinsic as I;
    let bits = operands.first().map_or(0, |w| w.bits);
    let wide = |n: usize| {
        let word = operands.get(n).or(operands.first());
        word.map(|w| extended[w.bits as usize])
    };
    Some(match kind {
        I::Timestamp => {
            state.clock += 1;
            Answer::Word(Type::U64, model::timestamp(state.clock - 1))
        }
        I::Breakpoint => Answer::None,
        I::X87(f) => Answer::Wide(model::function(f, wide(0)?, wide(1)?)?),
        I::X87Status => Answer::Word(Type::U16, bits),
        I::Reciprocal { square_root } => {
            let x = model::reciprocal(bits as u32, square_root);
            Answer::Word(Type::U32, x.into())
        }
        I::ReadX87Control => Answer::Word(Type::U16, state.control.into()),
        I::ReadMxcsr => Answer::Word(Type::U32, state.mxcsr.into()),
        I::WriteX87Control => {
            state.control = bits as u16;
            Answer::None
        }
        I::WriteMxcsr => {
            state.mxcsr = bits as u32;
            Answer::None
        }
        _ => return None,
    })
}

enum Step<'b> {
    Next(&'b Block),
    Continue(Vec<Word>),
    Return(Vec<Word>),
    Stop,
}

impl Default for Word {
    fn default() -> Self {
        Self::new(Type::U32, 0)
    }
}

impl Word {
    pub fn new(ty: Type, bits: u64) -> Self {
        let bits = mask(ty, bits);
        Self { ty, bits, from: 0 }
    }
}

/// Answer for a vector word that nobody knows. It stands out if it is used.
const UNKNOWN: u32 = 0x7fad_c0de;

impl<'a> Machine<'a> {
    pub fn new(seed: u64, image: &'a dyn Fn(u32) -> Option<u8>) -> Self {
        Self {
            seed,
            memory: BTreeMap::new(),
            image,
            trace: Vec::new(),
            fuel: FUEL,
            steps: 0,
            calls: 0,
            world: None,
            given: BTreeMap::new(),
            first: BTreeMap::new(),
            stubs: Vec::new(),
            answers: Vec::new(),
            visited: BTreeSet::new(),
            extended: Vec::new(),
            depth: 0,
            clears_frames: false,
            isolated: false,
            processor: None,
            stale: None,
            guessed: None,
            cleanups: Vec::new(),
            palette: Vec::new(),
            forced: Change::new(),
            links: None,
            here: 0,
            trail: None,
        }
    }

    fn invent(&self, x: u64) -> u32 {
        let y = mix(x ^ 0x2545_f491_4f6c_dd1d);
        if self.palette.is_empty() || y % 3 != 0 {
            return plausible(x);
        }
        let near = [0, 0, 0, 0, 1, u32::MAX][(y >> 8) as usize % 6];
        self.palette[(y >> 32) as usize % self.palette.len()].wrapping_add(near)
    }

    pub fn byte(&self, at: u32) -> u8 {
        if let Some(&b) = self.memory.get(&at).or_else(|| self.given.get(&at)) {
            return b;
        }
        (self.image)(at).unwrap_or_else(|| {
            let x = self.seed ^ u64::from(at & !3).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let w = if self.world.is_some() {
                self.invent(x)
            } else {
                word(x)
            };
            w.to_le_bytes()[(at & 3) as usize]
        })
    }

    pub fn read(&mut self, at: u32, bytes: u32) -> u64 {
        if !self.forced.is_empty() {
            let when = self.trace.len();
            let range = Leaf::Later(when, 0, 0)..=Leaf::Later(when, u32::MAX, u32::MAX);
            for (leaf, bits) in self.forced.range(range) {
                if let Leaf::Later(_, at, bytes) = *leaf {
                    let bytes = bits.to_le_bytes().into_iter().take(bytes as usize);
                    let at = (0u32..).map(|k| at.wrapping_add(k));
                    self.memory.extend(at.zip(bytes));
                }
            }
        }
        self.trace.push(Event::Read(at, bytes));
        if self.world.is_some() {
            for at in (0..bytes).map(|n| at.wrapping_add(n)) {
                if !self.memory.contains_key(&at) {
                    self.first.insert(at, self.byte(at));
                }
            }
        }
        (0..bytes).fold(0, |v, n| {
            v | u64::from(self.byte(at.wrapping_add(n))) << (8 * n)
        })
    }

    pub fn write(&mut self, at: u32, bytes: u32, value: u64) {
        self.trace.push(Event::Write(at, bytes, value));
        for n in 0..bytes {
            self.memory
                .insert(at.wrapping_add(n), (value >> (8 * n)) as u8);
        }
    }

    /// Nothing else runs, so a locked operation is a read and a write.
    fn atomic(&mut self, kind: AtomicKind, ty: Type, operands: &[Word]) -> Word {
        let at = operands[0].bits as u32;
        let bytes = ty.bits() / 8;
        let old = self.read(at, bytes);
        let new = operands[1].bits;
        let new = match kind {
            AtomicKind::Add => old.wrapping_add(new),
            AtomicKind::And => old & new,
            AtomicKind::Or => old | new,
            AtomicKind::Xor => old ^ new,
            AtomicKind::Exchange => new,
            AtomicKind::CompareExchange if old == mask(ty, operands[2].bits) => new,
            // The processor stores here too.
            AtomicKind::CompareExchange => old,
        };
        self.write(at, bytes, mask(ty, new));
        Word::new(ty, old)
    }

    /// Run an operation and note where its result came from.
    fn op(&mut self, op: Op, slots: &mut Vec<Word>) -> Option<()> {
        if self.trail.is_none() {
            return self.compute(op, slots);
        }
        let (mut parts, mut n) = ([Word::default(); 3], 0);
        let mut shape = op;
        shape.map_values(&mut |v| {
            parts[n] = match v {
                Value::Slot(i) => slots[i],
                Value::Literal(ty, bits) => Word { ty, bits, from: 0 },
            };
            n += 1;
            Value::Slot(n - 1)
        });
        let [a, b, c] = parts;
        // Written memory no longer shows an input.
        let written = match op {
            Op::Load { ty, .. } => self.written(a.bits as u32, ty.bits() / 8),
            Op::Wide { lane, .. } => {
                self.written((a.bits as u32).wrapping_add(4 * u32::from(lane)), 4)
            }
            _ => false,
        };
        let when = self.trace.len();
        let trail = self.trail.as_mut()?;
        match op {
            Op::CheckFrame { .. } => trail.test(a.bits == b.bits, a, Some(b), when),
            Op::CheckTarget { expected, .. } => {
                let to = Word::new(Type::U32, expected.into());
                trail.test(a.bits == to.bits, a, Some(to), when);
            }
            Op::Divide { .. } => trail.test(c.bits != 0, c, None, when),
            Op::Select { .. } => trail.test(a.bits != 0, a, None, when),
            Op::Store { .. } => trail.store(a.bits as u32, a, b, when),
            Op::Wide {
                lane,
                store: Some(_),
                ..
            } => trail.store(
                (a.bits as u32).wrapping_add(4 * u32::from(lane)),
                a,
                b,
                when,
            ),
            _ => {}
        }
        let before = slots.len();
        self.compute(op, slots)?;
        if let [word] = &mut slots[before..] {
            word.from = 0;
            if !matches!(op, Op::Intrinsic(..)) {
                self.trail
                    .as_mut()?
                    .result(shape, parts, written, when, word);
            }
        }
        Some(())
    }

    fn written(&self, at: u32, bytes: u32) -> bool {
        (0..bytes).any(|n| self.memory.contains_key(&at.wrapping_add(n)))
    }

    /// What an operation would give for other operands, with some leaves
    /// changed. Loads see the memory as it is now.
    pub fn compute_quietly(
        &mut self,
        op: Op,
        mut slots: Vec<Word>,
        change: &Change,
    ) -> Option<Word> {
        let (at, ty) = match op {
            Op::Load { ty, .. } => (slots[0].bits as u32, ty),
            Op::Wide {
                lane, store: None, ..
            } => (
                (slots[0].bits as u32).wrapping_add(4 * u32::from(lane)),
                Type::U32,
            ),
            Op::Intrinsic(..) | Op::Store { .. } | Op::Wide { .. } => return None,
            _ => {
                let trace = self.trace.len();
                let done = self.compute(op, &mut slots);
                self.trace.truncate(trace);
                done?;
                return slots.get(3).map(|w| Word { from: 0, ..*w });
            }
        };
        let byte = |at: u32| {
            let changed = change.iter().find_map(|(leaf, bits)| match *leaf {
                Leaf::Memory(base, bytes) if at.wrapping_sub(base) < bytes => {
                    Some((bits >> (8 * at.wrapping_sub(base))) as u8)
                }
                _ => None,
            });
            changed.unwrap_or_else(|| self.byte(at))
        };
        let bits =
            (0..ty.bits() / 8).fold(0, |v, n| v | u64::from(byte(at.wrapping_add(n))) << (8 * n));
        Some(Word::new(ty, bits))
    }

    /// How many extended values exist, to drop later ones again.
    pub fn extended_count(&self) -> usize {
        self.extended.len()
    }

    pub fn drop_extended(&mut self, count: usize) {
        self.extended.truncate(count);
    }

    fn compute(&mut self, op: Op, slots: &mut Vec<Word>) -> Option<()> {
        if self.world.is_some()
            && let Some(word) = self.float(op, slots)
        {
            slots.push(word);
            return Some(());
        }
        let get = |v: Value| match v {
            Value::Slot(i) => slots[i],
            Value::Literal(ty, bits) => Word { ty, bits, from: 0 },
        };
        let symbolic = |ty: Type, name: String, args: &[Word]| {
            let mut x = name.bytes().fold(7u64, |h, b| mix(h ^ u64::from(b)));
            for a in args {
                x = mix(x ^ a.bits);
            }
            Word {
                from: 0,
                ty,
                bits: mask(ty, x),
            }
        };
        let out = match op {
            Op::FrameOffset { base, bias, index } => {
                let at = base.wrapping_add(bias).wrapping_add(get(index).bits as u32);
                Word::new(Type::U32, at.into())
            }
            Op::Store { address, value } => {
                let value = get(value);
                let at = get(address).bits as u32;
                self.write(at, value.ty.bits() / 8, value.bits);
                return Some(());
            }
            Op::Load { address, ty } => {
                let at = get(address).bits as u32;
                Word {
                    from: 0,
                    ty,
                    bits: self.read(at, ty.bits() / 8),
                }
            }
            Op::Wide {
                address,
                lane,
                store,
                ..
            } => {
                let at = (get(address).bits as u32).wrapping_add(4 * u32::from(lane));
                if let Some(value) = store {
                    let value = get(value).bits;
                    self.write(at, 4, value);
                    return Some(());
                }
                Word {
                    from: 0,
                    ty: Type::U32,
                    bits: self.read(at, 4),
                }
            }
            Op::Intrinsic(kind, operands) => {
                use crate::ir::Intrinsic as I;
                let operands = &operands.map(get)[..kind.operands()];
                if self.isolated {
                    slots.extend(self.intrinsic(kind, operands));
                    return Some(());
                }
                if self.world.is_some() {
                    if let Some(state) = &mut self.processor
                        && let Some(answer) = processor(kind, operands, &self.extended, state)
                    {
                        match answer {
                            Answer::None => {}
                            Answer::Word(ty, bits) => slots.push(Word::new(ty, bits)),
                            Answer::Wide(x) => {
                                let word = self.wide(x);
                                slots.push(word);
                            }
                        }
                        return Some(());
                    }
                    let I::Atomic(kind, ty) = kind else {
                        // Processor state is not part of a case. Leave it out.
                        self.unmodelled(format!("uses {kind:?}"));
                        return None;
                    };
                    let word = self.atomic(kind, ty, operands);
                    slots.push(word);
                    return Some(());
                }
                // Every effect returns something new, as an atomic would.
                let mut name = format!("{kind:?}");
                if !matches!(kind, I::X87Status | I::Cpuid(_)) {
                    let bits = operands.iter().map(|w| w.bits).collect();
                    self.trace.push(Event::Intrinsic(kind, bits));
                    name += &self.trace.len().to_string();
                }
                if !kind.produces_value() {
                    return Some(());
                }
                let ty = match kind {
                    I::Atomic(_, ty) | I::PortRead(ty) => ty,
                    I::Timestamp | I::DescriptorTable => Type::U64,
                    I::X87(_) => Type::F80,
                    I::X87Status | I::ReadX87Control | I::ReadX87Status => Type::U16,
                    _ => Type::U32,
                };
                symbolic(ty, name, operands)
            }
            Op::StoreFence => {
                self.trace.push(Event::Fence);
                return Some(());
            }
            Op::CheckFrame { actual, expected } => {
                if get(actual).bits != get(expected).bits {
                    self.trace.push(Event::Frame);
                    return None;
                }
                return Some(());
            }
            Op::CheckTarget { actual, expected } => {
                if get(actual).bits != u64::from(expected) {
                    self.trace.push(Event::Target(get(actual).bits as u32));
                    return None;
                }
                return Some(());
            }
            Op::Divide {
                high,
                low,
                divisor,
                signed,
            } => {
                let [h, l, d] = [high, low, divisor].map(|v| get(v).bits as u32);
                let result = if signed {
                    crate::ir::DivideError::signed(h, l, d)
                } else {
                    crate::ir::DivideError::unsigned(h, l, d)
                };
                let Ok(bits) = result else {
                    self.trace.push(Event::Divide);
                    return None;
                };
                Word {
                    from: 0,
                    ty: Type::U64,
                    bits,
                }
            }
            Op::Select { condition, yes, no } => {
                if get(condition).bits != 0 {
                    get(yes)
                } else {
                    get(no)
                }
            }
            Op::Cast(kind, v, ty) => {
                let v = get(v);
                let bits = if kind == Cast::SignExtend {
                    signed(v) as u64
                } else {
                    v.bits
                };
                Word {
                    from: 0,
                    ty,
                    bits: mask(ty, bits),
                }
            }
            Op::Unary(op, v) => {
                let a = get(v);
                let width = a.ty.bits();
                let bits = match op {
                    Unary::Not => !a.bits,
                    Unary::Neg => a.bits.wrapping_neg(),
                    Unary::SwapBytes => a.bits.swap_bytes() >> (64 - width),
                    Unary::CountOnes => a.bits.count_ones().into(),
                    Unary::TrailingZeros => a.bits.trailing_zeros().min(width).into(),
                    Unary::LeadingZeros => (a.bits.leading_zeros() + width - 64).into(),
                    Unary::EvenParity8 => (a.bits as u8).count_ones().is_multiple_of(2).into(),
                    _ => {
                        let name = format!("{op:?}");
                        let ty = if op == Unary::F80Significand {
                            Type::U64
                        } else if op == Unary::F80SignExponent {
                            Type::U32
                        } else if name.ends_with("ToF80") {
                            Type::F80
                        } else if name.ends_with("ToI64") || name.ends_with("ToF64") {
                            Type::U64
                        } else if a.ty == Type::F80 && !name.contains("To") {
                            Type::F80
                        } else {
                            Type::U32
                        };
                        slots.push(symbolic(ty, name, &[a]));
                        return Some(());
                    }
                };
                let ty = if op == Unary::EvenParity8 {
                    Type::Bool
                } else {
                    a.ty
                };
                Word {
                    from: 0,
                    ty,
                    bits: mask(ty, bits),
                }
            }
            Op::Binary(op, a, b) => {
                let (x, y) = (get(a), get(b));
                let width = u64::from(x.ty.bits());
                let test = |b: bool| Word {
                    from: 0,
                    ty: Type::Bool,
                    bits: b.into(),
                };
                let bits = match op {
                    B::Add => x.bits.wrapping_add(y.bits),
                    B::Sub => x.bits.wrapping_sub(y.bits),
                    B::Mul => x.bits.wrapping_mul(y.bits),
                    B::And => x.bits & y.bits,
                    B::Or => x.bits | y.bits,
                    B::Xor => x.bits ^ y.bits,
                    B::Shl if y.bits >= width => 0,
                    B::Shl => x.bits << y.bits,
                    B::Shr if y.bits >= width => 0,
                    B::Shr => x.bits >> y.bits,
                    B::Sar => (signed(x) >> y.bits.min(63)) as u64,
                    B::RotateLeft | B::RotateRight => {
                        let n = y.bits % width;
                        let n = if op == B::RotateLeft { n } else { width - n } % width;
                        if n == 0 {
                            x.bits
                        } else {
                            x.bits << n | x.bits >> (width - n)
                        }
                    }
                    _ => {
                        slots.push(match op {
                            B::Eq => test(x.bits == y.bits),
                            B::Ne => test(x.bits != y.bits),
                            B::Ult => test(x.bits < y.bits),
                            B::Ule => test(x.bits <= y.bits),
                            B::Slt => test(signed(x) < signed(y)),
                            B::Sle => test(signed(x) <= signed(y)),
                            // Predicates must agree with each other. CF or ZF is not
                            // the same expression as below or equal.
                            B::F32Eq | B::F32Lt | B::F32Unordered => {
                                let [x, y] = [x, y].map(|v| f32::from_bits(v.bits as u32));
                                test(match op {
                                    B::F32Eq => x == y,
                                    B::F32Lt => x < y,
                                    _ => x.is_nan() || y.is_nan(),
                                })
                            }
                            _ => {
                                let ty = match op {
                                    B::F80Relation => Type::U32,
                                    B::F80FromParts => Type::F80,
                                    _ => x.ty,
                                };
                                symbolic(ty, format!("{op:?}"), &[x, y])
                            }
                        });
                        return Some(());
                    }
                };
                Word {
                    from: 0,
                    ty: x.ty,
                    bits: mask(x.ty, bits),
                }
            }
        };
        slots.push(out);
        Some(())
    }

    /// An effect whose answer both sides make up alike.
    pub fn intrinsic(&mut self, kind: crate::ir::Intrinsic, operands: &[Word]) -> Option<Word> {
        use crate::ir::Intrinsic as I;
        if let I::Atomic(kind, ty) = kind {
            return Some(self.atomic(kind, ty, operands));
        }
        let bits: Vec<_> = operands.iter().map(|&w| self.seen(w)).collect();
        let mut x = format!("{kind:?}")
            .bytes()
            .fold(self.seed, |h, b| mix(h ^ u64::from(b)));
        x = bits.iter().fold(x, |h, b| mix(h ^ b));
        // Nothing changes the condition bits, so reading them leaves no trace.
        if !matches!(kind, I::X87Status | I::Cpuid(_)) {
            self.trace.push(Event::Intrinsic(kind, bits));
            x = mix(x ^ self.trace.len() as u64);
        }
        let ty = match kind {
            _ if !kind.produces_value() => return None,
            I::PortRead(ty) => ty,
            I::Timestamp | I::DescriptorTable => Type::U64,
            I::X87(_) => Type::F80,
            I::X87Status | I::ReadX87Control | I::ReadX87Status => Type::U16,
            _ => Type::U32,
        };
        Some(self.made_up(ty, x))
    }

    pub fn made_up(&mut self, ty: Type, x: u64) -> Word {
        match ty {
            Type::F80 => self.wide(Extended::from_f32(plausible(x))),
            Type::U64 => Word::new(ty, mix(x)),
            _ => Word {
                from: 0,
                ty,
                bits: mask(ty, self.invent(x).into()),
            },
        }
    }

    pub fn wide(&mut self, x: Extended) -> Word {
        self.extended.push(x);
        Word {
            from: 0,
            ty: Type::F80,
            bits: self.extended.len() as u64 - 1,
        }
    }

    /// What a trace shows of a word. Extended values are positions otherwise.
    pub fn seen(&self, w: Word) -> u64 {
        if self.isolated && w.ty == Type::F80 {
            let x = self.extended(w);
            return mix(x.significand() ^ mix(x.sign_exponent().into()));
        }
        w.bits
    }

    /// Record a call and make up its results.
    pub fn outside(&mut self, target: u64, words: &[Word], results: &[Type]) -> Vec<Word> {
        let words = words.iter().map(|&w| self.seen(w)).collect();
        self.trace.push(Event::Call(target, words));
        self.calls += 1;
        let seed = self.seed ^ self.calls << 8;
        if let Some(trail) = &mut self.trail {
            trail.called = self.trace.len();
        }
        let call = self.calls;
        (results.iter().enumerate())
            .map(|(n, &ty)| {
                let leaf = Leaf::Answer(call, n);
                let word = match self.forced.get(&leaf) {
                    Some(&bits) if ty == Type::F80 => self.wide(Extended::from_f64(bits)),
                    Some(&bits) => Word::new(ty, bits),
                    None => self.made_up(ty, mix(seed ^ n as u64)),
                };
                match &mut self.trail {
                    Some(trail) => trail.leaf(word, leaf),
                    None => word,
                }
            })
            .collect()
    }

    /// Floating point and x87 words as the emitted Rust computes them. An
    /// extended value holds its position in a side table.
    fn float(&mut self, op: Op, slots: &[Word]) -> Option<Word> {
        let get = |v: Value| match v {
            Value::Slot(i) => slots[i],
            Value::Literal(ty, bits) => Word { ty, bits, from: 0 },
        };
        let word = |bits: u32| Word {
            from: 0,
            ty: Type::U32,
            bits: bits.into(),
        };
        let wide = |bits| Word {
            from: 0,
            ty: Type::U64,
            bits,
        };
        let x = match op {
            Op::Unary(op, v) => {
                let v = get(v);
                let bits = v.bits as u32;
                let x = || self.extended[v.bits as usize];
                match op {
                    Unary::F32Sqrt => return Some(word(f32::from_bits(bits).sqrt().to_bits())),
                    Unary::F32QuietSqrt => return Some(word(Float32::sqrt(bits))),
                    Unary::I32ToF32 => return Some(word((bits as i32 as f32).to_bits())),
                    Unary::F32TruncToI32 => return Some(word(Float32::trunc_i32(bits))),
                    Unary::F32RoundToI32 => return Some(word(Float32::round_i32(bits))),
                    Unary::F80Significand => return Some(wide(x().significand())),
                    Unary::F80SignExponent => return Some(word(x().sign_exponent())),
                    Unary::F80RoundToI64 => return Some(wide(x().round_i64())),
                    Unary::F80TruncToI64 => return Some(wide(x().trunc_i64())),
                    Unary::F80ToF64 => return Some(wide(x().to_f64())),
                    Unary::F80ToF32 => return Some(word(x().to_f32())),
                    Unary::F80RoundToI32 => return Some(word(x().round_i32())),
                    Unary::F80TruncToI32 => return Some(word(x().trunc_i32())),
                    Unary::F32ToF80 => Extended::from_f32(bits),
                    Unary::F64ToF80 => Extended::from_f64(v.bits),
                    Unary::I32ToF80 => Extended::from_i32(bits),
                    Unary::I64ToF80 => Extended::from_i64(v.bits),
                    Unary::F80Quiet => x().quiet(),
                    Unary::F80Abs => x().abs(),
                    Unary::F80Neg => x().flipped(),
                    Unary::F80Sqrt => x().sqrt(),
                    _ => return None,
                }
            }
            Op::Binary(op, a, b) => {
                let (a, b) = (get(a), get(b));
                let (n, m) = (a.bits as u32, b.bits as u32);
                let native = |f: fn(f32, f32) -> f32| {
                    Some(word(f(f32::from_bits(n), f32::from_bits(m)).to_bits()))
                };
                let x = || self.extended[a.bits as usize];
                let y = || self.extended[b.bits as usize];
                match op {
                    B::F32Add => return native(|a, b| a + b),
                    B::F32Sub => return native(|a, b| a - b),
                    B::F32Mul => return native(|a, b| a * b),
                    B::F32Div => return native(|a, b| a / b),
                    B::F32QuietAdd => return Some(word(Float32::add(n, m))),
                    B::F32QuietSub => return Some(word(Float32::sub(n, m))),
                    B::F32QuietMul => return Some(word(Float32::mul(n, m))),
                    B::F32QuietDiv => return Some(word(Float32::div(n, m))),
                    B::F32ProductToI32 => return Some(word(Float32::round_product_i32(n, m))),
                    B::F80Relation => return Some(word(x().relation(y()))),
                    B::F80FromParts => Extended::from_parts(a.bits, m),
                    B::F80Add => x().plus(y()),
                    B::F80Sub => x().minus(y()),
                    B::F80ReverseSub => x().reverse_minus(y()),
                    B::F80Mul => x().times(y()),
                    B::F80Div => x().over(y()),
                    B::F80ReverseDiv => x().reverse_over(y()),
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.extended.push(x);
        Some(Word {
            from: 0,
            ty: Type::F80,
            bits: self.extended.len() as u64 - 1,
        })
    }

    /// Run one block and its joins. Slots grow as in the validator.
    fn block<'b>(&mut self, block: &'b Block, slots: &mut Vec<Word>) -> Step<'b> {
        if self.world.is_some() {
            self.visited.insert(block);
        }
        for (step, &op) in block.ops.iter().enumerate() {
            if let Some(trail) = &mut self.trail {
                (trail.block, trail.step) = (std::ptr::from_ref(block).addr(), step);
            }
            if self.fuel == 0 || self.op(op, slots).is_none() {
                self.fuel = 0;
                return Step::Stop;
            }
            self.fuel -= 1;
            self.steps += 1;
        }
        if self.fuel == 0 {
            return Step::Stop;
        }
        self.fuel -= 1;
        self.steps += 1;
        let get = |v: &Value| match *v {
            Value::Slot(i) => slots[i],
            Value::Literal(ty, bits) => Word { ty, bits, from: 0 },
        };
        let when = self.trace.len();
        if let Some(trail) = &mut self.trail
            && let Exit::Branch { condition, .. } | Exit::Join { condition, .. } = &block.exit
        {
            let word = get(condition);
            (trail.block, trail.step) = (std::ptr::from_ref(block).addr(), block.ops.len());
            trail.test(word.bits != 0, word, None, when);
        }
        match &block.exit {
            Exit::Branch { condition, yes, no } => {
                Step::Next(if get(condition).bits != 0 { yes } else { no })
            }
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                let mut arm: &Block = if get(condition).bits != 0 { yes } else { no };
                let mut local = slots.clone();
                let values = loop {
                    match self.block(arm, &mut local) {
                        Step::Next(next) => arm = next,
                        Step::Continue(values) => break values,
                        step => return step,
                    }
                };
                slots.extend(values);
                Step::Next(next)
            }
            Exit::Yield(values) => Step::Continue(values.iter().map(get).collect()),
            Exit::Continue(values) => Step::Continue(values.iter().map(get).collect()),
            Exit::Loop { initial, body } => {
                let base = slots.len();
                let mut values: Vec<_> = initial.iter().map(get).collect();
                loop {
                    slots.truncate(base);
                    slots.append(&mut values);
                    let mut at: &Block = body;
                    values = loop {
                        match self.block(at, slots) {
                            Step::Next(next) => at = next,
                            Step::Continue(values) => break values,
                            step => return step,
                        }
                    };
                }
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                let words = arguments.iter().map(get).collect();
                self.call(get(target).bits, words, &[Type::U32], slots)
                    .map_or(Step::Stop, |()| Step::Next(next))
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                let words = arguments.iter().map(get).collect();
                self.call(get(target).bits, words, results, slots)
                    .map_or(Step::Stop, |()| Step::Next(next))
            }
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => Step::Return(vec![get(v)]),
            Exit::ReturnMany { values, .. } => Step::Return(values.iter().map(get).collect()),
            Exit::TailCall {
                target, arguments, ..
            } => {
                let (target, words) = (get(target).bits, arguments.iter().map(get).collect());
                let mut result = Vec::new();
                let done = self.call(target, words, &[Type::U32], &mut result);
                if done.is_some() && self.world.is_some() {
                    return Step::Return(result);
                }
                self.fuel = 0;
                Step::Stop
            }
        }
    }

    fn call(
        &mut self,
        target: u64,
        words: Vec<Word>,
        results: &[Type],
        slots: &mut Vec<Word>,
    ) -> Option<()> {
        if self.isolated {
            if let Some(links) = self.links
                && self.depth < LINKS
                && let Some(f) = links.functions.get(&(target as u32))
                && f.inputs.len() == words.len()
                && let Some(known) = links.targets.get(&self.here)
                && known.contains(&(target as u32))
            {
                let here = std::mem::replace(&mut self.here, target as u32);
                let values = self.enter(f, words);
                self.here = here;
                slots.extend(values?);
                return Some(());
            }
            slots.extend(self.outside(target, &words, results));
            return Some(());
        }
        if let Some(world) = self.world {
            let target = target as u32;
            if let Some(f) = world.functions.get(&target)
                && f.inputs.len() == words.len()
            {
                slots.extend(self.enter(f, words)?);
                return Some(());
            }
            if self.processor.is_some() && words.len() >= 8 {
                slots.extend(self.guest(target, &words, results)?);
                return Some(());
            }
            // The wide form also carries x87 or vector values, which a case
            // cannot record or answer.
            if words.len() > 14 || results.len() > 7 {
                self.unmodelled("calls with x87 or vector values".into());
                return None;
            }
            let registers = std::array::from_fn(|r| words.get(r).map_or(0, |w| w.bits as u32));
            let after = self.dispatch(target, registers)?.registers;
            // One word is EAX. Host calls return every register but ESP.
            let order = [0, 1, 2, 3, 5, 6, 7];
            slots.extend(results.iter().zip(order).map(|(&ty, r)| Word {
                from: 0,
                ty,
                bits: after[r].into(),
            }));
            return Some(());
        }
        let words = words.iter().map(|w| w.bits).collect();
        self.trace.push(Event::Call(target, words));
        self.calls += 1;
        for (n, &ty) in results.iter().enumerate() {
            let x = mix(self.seed ^ self.calls << 8 ^ n as u64);
            // Keep saved registers half the time, so frames can survive.
            let bits = u64::from(word(x));
            slots.push(Word {
                from: 0,
                ty,
                bits: mask(ty, bits),
            });
        }
        Some(())
    }

    fn unmodelled(&mut self, why: String) {
        self.fuel = 0;
        self.trace.push(Event::Unmodelled(why));
    }

    /// A call by address with every register that [WordHost] passes, answered
    /// in the same layout.
    ///
    /// [WordHost]: crate::ir::WordHost
    fn guest(&mut self, target: u32, words: &[Word], results: &[Type]) -> Option<Vec<Word>> {
        let word = |n: usize| words.get(n).map_or(0, |w| w.bits as u32);
        let mut registers: [u32; 8] = std::array::from_fn(word);
        let flags = word(12);
        let depth = (flags & 0xff) as usize;
        let mut x87: Vec<_> = (0..depth)
            .map(|n| 14 + 3 * n)
            .map(|n| {
                let low = u64::from(word(n)) | u64::from(word(n + 1)) << 32;
                Extended::from_parts(low, word(n + 2))
            })
            .collect();
        let vectors = flags >> 16 & 1 != 0;
        let mask = 14 + 3 * depth;
        let mut xmm: [Option<u32>; 32] = std::array::from_fn(|n| {
            (vectors && word(mask) >> n & 1 != 0).then(|| word(mask + 1 + n))
        });
        let lane = |name: &str| {
            let (n, lane) = name.strip_prefix("xmm")?.split_once('_')?;
            Some(4 * n.parse::<usize>().ok()? + lane.parse::<usize>().ok()?)
        };
        let world = self.world?;
        if let Some(f) = world.functions.get(&target) {
            let mut inputs = Vec::new();
            let mut taken = 0;
            for (i, (name, ty)) in f.inputs.iter().enumerate() {
                let bits = if let Some(&r) = registers.get(i) {
                    r
                } else if *ty == Type::F80 {
                    let n = name.strip_prefix("st").and_then(|n| n.parse().ok());
                    let Some(&x) = n.and_then(|n: usize| x87.get(n)) else {
                        self.unmodelled(format!("calls a function that needs {name}"));
                        return None;
                    };
                    taken += 1;
                    let x = self.wide(x);
                    inputs.push(x);
                    continue;
                } else if let Some(n) = lane(name) {
                    xmm.get(n).copied().flatten().unwrap_or_else(|| {
                        self.guessed = Some("an XMM register".into());
                        0
                    })
                } else if name.starts_with("arg_") {
                    self.argument(name, registers[4])
                } else {
                    self.guessed = Some(name.clone());
                    0
                };
                inputs.push(Word::new(*ty, bits.into()));
            }
            self.forget_below(registers[4]);
            let values = self.enter(f, inputs)?;
            self.forget_below(registers[4].wrapping_add(4));
            if let Some(stale) = self.stale {
                (registers[1], registers[2]) = (stale, stale);
                xmm = [Some(stale); 32];
            }
            registers[0] = values[0].bits as u32;
            let mut left = Vec::new();
            for (name, v) in world
                .extra
                .get(&target)
                .into_iter()
                .flatten()
                .zip(&values[1..])
            {
                let inputs = super::super::lift::INPUTS;
                if matches!(*name, "st0" | "st1") {
                    left.push(self.extended[v.bits as usize]);
                } else if let Some(n) = lane(name) {
                    xmm[n] = Some(v.bits as u32);
                } else if let Some(r) = inputs.iter().position(|n| n == name) {
                    registers[r] = v.bits as u32;
                }
            }
            x87.splice(..taken, left);
        } else {
            registers = self.dispatch(target, registers)?.registers;
            // A jump does not know how much its target takes off.
            let known = words.len() > 9 && word(9) < 0xffff;
            self.cleanups.resize(self.stubs.len() - 1, None);
            self.cleanups.push(known.then(|| word(9)));
        }
        if x87.len() != (flags >> 8 & 0xff) as usize {
            self.unmodelled("calls a function that leaves another x87 stack".into());
            return None;
        }
        let order = [0, 1, 2, 3, 5, 6, 7];
        let mut all: Vec<u32> = order.into_iter().map(|r| registers[r]).collect();
        for x in x87 {
            let low = x.significand();
            all.extend([low as u32, (low >> 32) as u32, x.sign_exponent()]);
        }
        if vectors {
            // Nobody may use a word that the caller did not know and the
            // target did not write.
            all.extend(xmm.map(|x| x.unwrap_or(UNKNOWN)));
        }
        let answer = results.iter().zip(all);
        Some(
            answer
                .map(|(&ty, bits)| Word::new(ty, bits.into()))
                .collect(),
        )
    }

    /// Run a callee to its return. None if it stopped anywhere inside.
    fn enter(&mut self, f: &Function, words: Vec<Word>) -> Option<Vec<Word>> {
        if self.depth == 256 {
            self.fuel = 0;
            return None;
        }
        self.depth += 1;
        let mut slots = words;
        let mut at = &f.body;
        let result = loop {
            match self.block(at, &mut slots) {
                Step::Next(next) => at = next,
                Step::Return(values) => break Some(values),
                Step::Continue(_) | Step::Stop => break None,
            }
        };
        self.depth -= 1;
        result
    }

    /// Call a guest address with plain registers, as a function pointer would.
    /// Without a lifted body, record the call and answer it.
    pub fn dispatch(&mut self, target: u32, mut registers: [u32; 8]) -> Option<Returned> {
        let world = self.world?;
        if let Some(f) = world.functions.get(&target)
            && f.inputs.iter().all(|(_, ty)| *ty != Type::F80)
        {
            let words = f.inputs.iter().enumerate().map(|(i, (name, ty))| Word {
                from: 0,
                ty: *ty,
                bits: match registers.get(i) {
                    Some(&r) => r.into(),
                    None => self.argument(name, registers[4]).into(),
                },
            });
            let words = words.collect();
            // Nothing below the return address is live on entry or on return.
            self.forget_below(registers[4]);
            let values = self.enter(f, words)?;
            self.forget_below(registers[4].wrapping_add(4));
            registers[0] = values[0].bits as u32;
            let mut st0 = None;
            if let Some(stale) = self.stale {
                (registers[1], registers[2]) = (stale, stale);
            }
            let names = world.extra.get(&target).into_iter().flatten();
            for (name, v) in names.zip(&values[1..]) {
                match *name {
                    "st0" => st0 = Some(self.extended[v.bits as usize]),
                    name => {
                        let inputs = super::super::lift::INPUTS;
                        if let Some(r) = inputs.iter().position(|n| *n == name) {
                            registers[r] = v.bits as u32;
                        }
                    }
                }
            }
            return Some(Returned { registers, st0 });
        }
        let n = self.stubs.len();
        let answer = self.answers.get(n).copied().unwrap_or_else(|| {
            std::array::from_fn(|r| plausible(mix(self.seed ^ (n as u64) << 8 ^ r as u64)))
        });
        let peek =
            |at: u32| u32::from_le_bytes([0, 1, 2, 3].map(|b| self.byte(at.wrapping_add(b))));
        let stack = std::array::from_fn(|i| peek(registers[4].wrapping_add(4 * (i as u32 + 1))));
        self.stubs.push(Stub {
            target,
            registers,
            stack,
            answer,
        });
        registers[..3].copy_from_slice(&answer);
        self.forget_below(registers[4].wrapping_add(4));
        Some(Returned {
            registers,
            st0: None,
        })
    }

    fn forget_below(&mut self, end: u32) {
        if self.clears_frames {
            let dead = self.memory.range(end.saturating_sub(0x100_0000)..end);
            let dead: Vec<_> = dead.map(|(&at, _)| at).collect();
            for at in dead {
                self.memory.remove(&at);
            }
        }
    }

    /// A stack argument that became an input, or zero.
    pub fn argument(&self, name: &str, stack: u32) -> u32 {
        let word = name
            .strip_prefix("arg_")
            .and_then(|n| n.parse::<u32>().ok());
        word.map_or(0, |n| {
            let at = stack.wrapping_add(4 * n);
            u32::from_le_bytes([0, 1, 2, 3].map(|b| self.byte(at.wrapping_add(b))))
        })
    }

    pub fn extended(&self, v: Word) -> Extended {
        self.extended[v.bits as usize]
    }

    pub fn run(&mut self, f: &Function, inputs: &[u32]) -> Option<Vec<Word>> {
        let words = f
            .inputs
            .iter()
            .zip(inputs)
            .map(|(&(_, ty), &bits)| Word {
                from: 0,
                ty,
                bits: bits.into(),
            })
            .collect();
        self.run_words(f, words)
    }

    pub fn run_words(&mut self, f: &Function, mut slots: Vec<Word>) -> Option<Vec<Word>> {
        let mut at = &f.body;
        loop {
            match self.block(at, &mut slots) {
                Step::Next(next) => at = next,
                Step::Return(values) => {
                    let bits = values.iter().map(|&v| self.seen(v)).collect();
                    self.trace.push(Event::Return(bits));
                    return Some(values);
                }
                Step::Continue(_) | Step::Stop => return None,
            }
        }
    }
}

fn mask(ty: Type, bits: u64) -> u64 {
    bits & u64::MAX >> 64u32.saturating_sub(ty.bits())
}

fn signed(v: Word) -> i64 {
    let shift = 64u32.saturating_sub(v.ty.bits());
    (v.bits << shift) as i64 >> shift
}

/// Each form may vouch for different vector lanes in a wide host call. The
/// lanes that both vouch for must agree, and so must everything else.
fn same_words(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() || a.len() < 47 || !(a.len() - 47).is_multiple_of(3) {
        return a == b;
    }
    let ((a, x), (b, y)) = (a.split_at(a.len() - 33), b.split_at(b.len() - 33));
    let both = x[0] & y[0];
    a == b && (0..32).all(|n| both & (1 << n) == 0 || x[n + 1] == y[n + 1])
}

/// The common prefix must match. Only a run that ended may be shorter.
pub(in crate::binary) fn differs(a: &[Event], b: &[Event]) -> Option<usize> {
    let n = a.len().min(b.len());
    for i in 0..n {
        match (&a[i], &b[i]) {
            // One form stops at an unknown jump. The other hands the same
            // target to the host.
            (Event::Target(t), Event::Call(u, _)) | (Event::Call(u, _), Event::Target(t))
                if u64::from(*t) == *u =>
            {
                return None;
            }
            (Event::Call(t, x), Event::Call(u, y)) if t == u && same_words(x, y) => {}
            (a, b) if a == b => {}
            _ => return Some(i),
        }
    }
    let ended = |t: &[Event]| {
        matches!(
            t.last(),
            Some(Event::Return(_) | Event::Frame | Event::Target(_) | Event::Divide)
        )
    };
    (a.len() != b.len() && ended(if a.len() < b.len() { a } else { b })).then_some(n)
}

#[cfg(test)]
#[derive(Default, Debug)]
pub(in crate::binary) struct Tally {
    /// Check one part of the image, so several processes can share it.
    pub shard: u32,
    pub shards: u32,
    pub same: usize,
    /// Of those, pairs that only match with real callees.
    pub inlined: usize,
    pub refused: BTreeMap<&'static str, usize>,
    pub returned: usize,
    pub runs: usize,
    pub events: usize,
    pub different: Vec<String>,
    /// Pairs that differ, to compare again once every callee can run.
    again: Vec<(u32, Function, Function)>,
}

#[cfg(test)]
pub(in crate::binary) static TALLY: std::sync::Mutex<Option<Tally>> = std::sync::Mutex::new(None);

#[cfg(test)]
pub(in crate::binary) fn check(
    id: u32,
    expected: &Function,
    actual: super::super::lift::Lifted,
    image: &dyn Fn(u32) -> Option<u8>,
) {
    let mut guard = TALLY.lock().unwrap();
    let Some(tally) = guard.as_mut() else { return };
    if (id.wrapping_mul(0x9e37_79b1) >> 16) % tally.shards.max(1) != tally.shard {
        return;
    }
    let actual = match actual {
        Ok(f) => f,
        Err(reason) => {
            *tally.refused.entry(reason).or_default() += 1;
            return;
        }
    };
    if expected.inputs != actual.inputs {
        tally.different.push(format!("{id:08x}: inputs"));
        return;
    }
    for seed in 0..12u64 {
        let seed = mix(seed ^ u64::from(id) << 8);
        let mut inputs: Vec<_> = (0..expected.inputs.len() as u64)
            .map(|n| word(seed ^ n.wrapping_mul(0x1234_5678_9abc_def1)))
            .collect();
        inputs[4] = 0x7000_0000;
        let mut traces = [expected, &actual].map(|f| {
            let mut m = Machine::new(seed, image);
            m.run(f, &inputs);
            m.trace
        });
        let [a, b] = &mut traces;
        tally.runs += 1;
        tally.events += a.len().min(b.len());
        tally.returned += usize::from(matches!(a.last(), Some(Event::Return(_))));
        if differs(a, b).is_some() {
            tally.again.push((id, expected.clone(), actual));
            return;
        }
    }
    tally.same += 1;
}

/// One form may inline a helper that the other calls. Run the callees too, so
/// that both leave the same trace.
#[cfg(test)]
pub(in crate::binary) fn settle(
    functions: &BTreeMap<u32, Function>,
    extra: &BTreeMap<u32, Vec<&'static str>>,
    image: &dyn Fn(u32) -> Option<u8>,
) {
    let mut guard = TALLY.lock().unwrap();
    let Some(tally) = guard.as_mut() else { return };
    if tally.again.is_empty() {
        return;
    }
    let world = World {
        functions: functions.clone(),
        extra: extra.clone(),
    };
    'pairs: for (id, expected, actual) in std::mem::take(&mut tally.again) {
        for seed in 0..12u64 {
            let seed = mix(seed ^ u64::from(id) << 8);
            let mut inputs: Vec<_> = (0..expected.inputs.len() as u64)
                .map(|n| word(seed ^ n.wrapping_mul(0x1234_5678_9abc_def1)))
                .collect();
            inputs[4] = 0x7000_0000;
            let [a, b] = [&expected, &actual].map(|f| {
                let mut m = Machine::new(seed, image);
                m.world = Some(&world);
                m.run(f, &inputs);
                (m.trace, m.stubs.len())
            });
            let ((a, left), (b, right)) = (a, b);
            let Some(at) = differs(&a, &b) else { continue };
            if left != right {
                // One form reaches code that the other could not lift.
                let reason = "only one form leaves a call to the host";
                *tally.refused.entry(reason).or_default() += 1;
                continue 'pairs;
            }
            let show = |t: &[Event]| format!("{:x?}", t.get(at));
            tally.different.push(format!(
                "{id:08x} seed {seed:x} event {at}: {} / {}",
                show(&a),
                show(&b)
            ));
            continue 'pairs;
        }
        tally.same += 1;
        tally.inlined += 1;
    }
}

/// Compare every structured function in a real image with its block form.
/// OXIDISE_IMAGE=game.xbe cargo test --release block_form -- --ignored --nocapture
#[test]
#[ignore = "needs an image"]
fn block_form_matches_structured_control_flow() {
    let path = std::env::var_os("OXIDISE_IMAGE").expect("OXIDISE_IMAGE");
    let bytes = std::fs::read(path).unwrap();
    let mut profile = crate::binary::Profile::default();
    profile.analysis.bridge_calls = true;
    let part = |name| std::env::var(name).map_or(0, |n| n.parse().unwrap());
    *TALLY.lock().unwrap() = Some(Tally {
        shard: part("OXIDISE_SHARD"),
        shards: part("OXIDISE_SHARDS"),
        ..Tally::default()
    });
    crate::binary::lower_only(&bytes, &profile).unwrap();
    let tally = TALLY.lock().unwrap().take().unwrap();
    for line in tally.different.iter().take(40) {
        println!("{line}");
    }
    println!(
        "{} functions match ({} with real callees) over {} runs ({} returned) and {} events, {} differ, refused {:?}",
        tally.same,
        tally.inlined,
        tally.runs,
        tally.returned,
        tally.events,
        tally.different.len(),
        tally.refused
    );
    assert!(tally.different.is_empty() && tally.same > 0);
}
