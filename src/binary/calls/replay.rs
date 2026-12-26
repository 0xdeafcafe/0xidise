//! Run two lowerings of one function on the same registers and memory.
//! Every guest access, call, failed check and result must match in order.
//! Floating point stays symbolic: equal operands give an equal, arbitrary
//! result, so a wrong operand or operation still changes the trace.
use crate::ir::{Binary as B, Block, Cast, Exit, Function, Op, Type, Unary, Value};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::binary) struct Word {
    ty: Type,
    pub bits: u64,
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
    Return(Vec<u64>),
}

pub(in crate::binary) struct Machine<'a> {
    pub seed: u64,
    pub memory: BTreeMap<u32, u8>,
    /// Constant bytes, such as jump tables.
    pub image: &'a dyn Fn(u32) -> Option<u8>,
    pub trace: Vec<Event>,
    pub fuel: usize,
    calls: u64,
}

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

enum Step<'b> {
    Next(&'b Block),
    Continue(Vec<Word>),
    Stop,
}

impl<'a> Machine<'a> {
    pub fn new(seed: u64, image: &'a dyn Fn(u32) -> Option<u8>) -> Self {
        Self {
            seed,
            memory: BTreeMap::new(),
            image,
            trace: Vec::new(),
            fuel: 200_000,
            calls: 0,
        }
    }

    fn byte(&self, at: u32) -> u8 {
        if let Some(&b) = self.memory.get(&at) {
            return b;
        }
        (self.image)(at).unwrap_or_else(|| {
            let w = word(self.seed ^ u64::from(at & !3).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            w.to_le_bytes()[(at & 3) as usize]
        })
    }

    fn read(&mut self, at: u32, bytes: u32) -> u64 {
        self.trace.push(Event::Read(at, bytes));
        (0..bytes).fold(0, |v, n| {
            v | u64::from(self.byte(at.wrapping_add(n))) << (8 * n)
        })
    }

    fn write(&mut self, at: u32, bytes: u32, value: u64) {
        self.trace.push(Event::Write(at, bytes, value));
        for n in 0..bytes {
            self.memory
                .insert(at.wrapping_add(n), (value >> (8 * n)) as u8);
        }
    }

    fn op(&mut self, op: Op, slots: &mut Vec<Word>) -> Option<()> {
        let get = |v: Value| match v {
            Value::Slot(i) => slots[i],
            Value::Literal(ty, bits) => Word { ty, bits },
        };
        let symbolic = |ty: Type, name: String, args: &[Word]| {
            let mut x = name.bytes().fold(7u64, |h, b| mix(h ^ u64::from(b)));
            for a in args {
                x = mix(x ^ a.bits);
            }
            Word {
                ty,
                bits: mask(ty, x),
            }
        };
        let out = match op {
            Op::Store { address, value } => {
                let value = get(value);
                let at = get(address).bits as u32;
                self.write(at, value.ty.bits() / 8, value.bits);
                return Some(());
            }
            Op::Load { address, ty } => {
                let at = get(address).bits as u32;
                Word {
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
                    ty: Type::U32,
                    bits: self.read(at, 4),
                }
            }
            Op::Intrinsic(kind, operands) => {
                use crate::ir::Intrinsic as I;
                let operands = &operands.map(get)[..kind.operands()];
                // Every effect returns something new, as an atomic would.
                let mut name = format!("{kind:?}");
                if kind != I::X87Status {
                    let bits = operands.iter().map(|w| w.bits).collect();
                    self.trace.push(Event::Intrinsic(kind, bits));
                    name += &self.trace.len().to_string();
                }
                if !kind.produces_value() {
                    return Some(());
                }
                let ty = match kind {
                    I::Atomic(_, ty) | I::PortRead(ty) => ty,
                    I::Timestamp => Type::U64,
                    I::X87(_) => Type::F80,
                    I::X87Status | I::ReadX87Control => Type::U16,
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
                    ty,
                    bits: mask(ty, bits),
                }
            }
            Op::Binary(op, a, b) => {
                let (x, y) = (get(a), get(b));
                let width = u64::from(x.ty.bits());
                let test = |b: bool| Word {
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
                    ty: x.ty,
                    bits: mask(x.ty, bits),
                }
            }
        };
        slots.push(out);
        Some(())
    }

    /// Run one block and its joins. Slots grow as in the validator.
    fn block<'b>(&mut self, block: &'b Block, slots: &mut Vec<Word>) -> Step<'b> {
        for &op in &block.ops {
            if self.fuel == 0 || self.op(op, slots).is_none() {
                self.fuel = 0;
                return Step::Stop;
            }
            self.fuel -= 1;
        }
        if self.fuel == 0 {
            return Step::Stop;
        }
        self.fuel -= 1;
        let get = |v: &Value| match *v {
            Value::Slot(i) => slots[i],
            Value::Literal(ty, bits) => Word { ty, bits },
        };
        let bits = |values: &[Value]| values.iter().map(|v| get(v).bits).collect::<Vec<_>>();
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
                        Step::Stop => return Step::Stop,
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
                            Step::Stop => return Step::Stop,
                        }
                    };
                }
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                let event = Event::Call(get(target).bits, bits(arguments));
                self.call(event, &[Type::U32], slots);
                Step::Next(next)
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                let event = Event::Call(get(target).bits, bits(arguments));
                self.call(event, results, slots);
                Step::Next(next)
            }
            exit => {
                let event = match exit {
                    Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                        Event::Return(vec![get(v).bits])
                    }
                    Exit::ReturnMany { values, .. } => Event::Return(bits(values)),
                    Exit::TailCall {
                        target, arguments, ..
                    } => Event::Call(get(target).bits, bits(arguments)),
                    _ => unreachable!(),
                };
                self.trace.push(event);
                self.fuel = 0;
                Step::Stop
            }
        }
    }

    fn call(&mut self, event: Event, results: &[Type], slots: &mut Vec<Word>) {
        self.trace.push(event);
        self.calls += 1;
        for (n, &ty) in results.iter().enumerate() {
            let x = mix(self.seed ^ self.calls << 8 ^ n as u64);
            // Keep saved registers half the time, so frames can survive.
            let bits = u64::from(word(x));
            slots.push(Word {
                ty,
                bits: mask(ty, bits),
            });
        }
    }

    pub fn run(&mut self, f: &Function, inputs: &[u32]) {
        let mut slots: Vec<_> = f
            .inputs
            .iter()
            .zip(inputs)
            .map(|(&(_, ty), &bits)| Word {
                ty,
                bits: bits.into(),
            })
            .collect();
        let mut at = &f.body;
        while let Step::Next(next) = self.block(at, &mut slots) {
            at = next;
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

/// The common prefix must match. Only a run that ended may be shorter.
pub(in crate::binary) fn differs(a: &[Event], b: &[Event]) -> Option<usize> {
    let n = a.len().min(b.len());
    if let Some(at) = (0..n).find(|&i| a[i] != b[i]) {
        return Some(at);
    }
    let ended = |t: &[Event]| {
        matches!(
            t.last(),
            Some(Event::Return(_) | Event::Frame | Event::Target(_) | Event::Divide)
        )
    };
    (a.len() != b.len() && ended(if a.len() < b.len() { a } else { b })).then_some(n)
}

#[derive(Default, Debug)]
pub(in crate::binary) struct Tally {
    /// Check one part of the image, so several processes can share it.
    pub shard: u32,
    pub shards: u32,
    pub same: usize,
    pub refused: BTreeMap<&'static str, usize>,
    pub returned: usize,
    pub runs: usize,
    pub events: usize,
    pub different: Vec<String>,
}

pub(in crate::binary) static TALLY: std::sync::Mutex<Option<Tally>> = std::sync::Mutex::new(None);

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
        if let Some(at) = differs(a, b) {
            let show = |t: &[Event]| format!("{:x?}", t.get(at));
            tally.different.push(format!(
                "{id:08x} seed {seed:x} event {at}: {} / {}",
                show(a),
                show(b)
            ));
            return;
        }
    }
    tally.same += 1;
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
        "{} functions match over {} runs ({} returned) and {} events, {} differ, refused {:?}",
        tally.same,
        tally.runs,
        tally.returned,
        tally.events,
        tally.different.len(),
        tally.refused
    );
    assert!(tally.different.is_empty() && tally.same > 0);
}
