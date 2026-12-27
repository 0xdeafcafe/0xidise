//! Remember where the words of one run came from, to find inputs that take the
//! other side of a test. Every made-up word is a [Leaf]. A node keeps the
//! operation and operands behind a word, so a wanted value can be pushed back
//! to the leaves, and any change to a leaf can be tried on one test without
//! running the function again.
use super::replay::{Machine, Word};
use crate::ir::{Binary as B, Cast, Extended, Op, Type, Unary, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;

/// A word that nothing in the function computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::binary) enum Leaf {
    Input(usize),
    /// Address and bytes, before anything was written there.
    Memory(u32, u32),
    /// Which call, and which of its results.
    Answer(u64, usize),
    /// Memory that a callee, or something outside the program, changed before
    /// the read at this position of the trace.
    Later(usize, u32, u32),
}

/// New values for some leaves. An extended value is given as an f64.
pub(in crate::binary) type Change = BTreeMap<Leaf, u64>;

struct Node {
    op: Option<(Op, [Word; 3])>,
    leaf: Option<Leaf>,
    word: Word,
}

/// A condition the run met: whether `a` equals `b`, or without `b`, whether
/// `a` is not zero.
#[derive(Clone, Copy, Debug)]
pub(in crate::binary) struct Test {
    /// The block and the operation in it.
    pub key: (usize, usize),
    pub held: bool,
    pub a: Word,
    pub b: Option<Word>,
    /// Position in the trace.
    pub when: usize,
}

#[derive(Default)]
pub(in crate::binary) struct Trail {
    nodes: Vec<Node>,
    /// Whole words written, by address.
    stored: HashMap<u32, Word>,
    pub tests: Vec<Test>,
    /// How often each side of each test was kept.
    kept: HashMap<((usize, usize), bool), usize>,
    /// Memory that no input may change.
    fixed: Vec<Range<u32>>,
    pub block: usize,
    pub step: usize,
    /// Where each address was last seen, and the last call.
    seen: HashMap<u32, usize>,
    pub called: usize,
    /// Memory may change between two reads, as a device register does.
    pub volatile: bool,
}

/// Tests kept of each kind in one run. Later rounds of a loop say little new.
const ROUNDS: usize = 4;
/// Nodes looked at to find the leaves of one test.
const REACH: usize = 3000;
const NODES: usize = 400_000;
/// Entries of a constant table looked at in each direction.
const ENTRIES: u32 = 512;
/// Nodes worked out again for one search.
const WORK: usize = 150_000;
/// Most steps backwards for one search.
const PATHS: usize = 40_000;

impl Trail {
    pub fn new(fixed: &[Range<u32>]) -> Self {
        Self {
            fixed: fixed.to_vec(),
            ..Self::default()
        }
    }

    pub fn leaf(&mut self, mut word: Word, leaf: Leaf) -> Word {
        self.push(&mut word, None, Some(leaf));
        word
    }

    fn push(&mut self, word: &mut Word, op: Option<(Op, [Word; 3])>, leaf: Option<Leaf>) {
        if self.nodes.len() >= NODES {
            word.from = 0;
            return;
        }
        let node = Node {
            op,
            leaf,
            word: *word,
        };
        self.nodes.push(node);
        word.from = self.nodes.len() as u32;
    }

    pub fn test(&mut self, held: bool, a: Word, b: Option<Word>, when: usize) {
        if a.from == 0 && b.is_none_or(|b| b.from == 0) {
            return;
        }
        let key = (self.block, self.step);
        let n = self.kept.entry((key, held)).or_default();
        *n += 1;
        if *n <= ROUNDS {
            self.tests.push(Test {
                key,
                held,
                a,
                b,
                when,
            });
        }
    }

    /// `base` is where the address came from.
    pub fn store(&mut self, at: u32, base: Word, word: Word, when: usize) {
        if self.is_fixed(at) {
            // Look for inputs that write elsewhere.
            let here = Word::new(Type::U32, base.bits);
            self.test(true, base, Some(here), when);
        }
        self.seen.insert(at, when);
        self.stored.insert(at, word);
    }

    fn is_fixed(&self, at: u32) -> bool {
        self.fixed.iter().any(|r| r.contains(&at))
    }

    /// Say where the result of an operation came from.
    pub fn result(
        &mut self,
        op: Op,
        parts: [Word; 3],
        written: bool,
        when: usize,
        word: &mut Word,
    ) {
        let load = match op {
            Op::Load { ty, .. } => Some((parts[0].bits as u32, ty.bits() / 8)),
            Op::Wide {
                lane, store: None, ..
            } => Some(((parts[0].bits as u32).wrapping_add(4 * u32::from(lane)), 4)),
            _ => None,
        };
        let Some((at, bytes)) = load else {
            if parts.iter().any(|p| p.from != 0) {
                self.push(word, Some((op, parts)), None);
            }
            return;
        };
        let seen = self.seen.insert(at, when);
        let later = (!self.is_fixed(at) && seen.is_some_and(|s| self.volatile || s < self.called))
            .then_some(Leaf::Later(when, at, bytes));
        if !written && later.is_none() {
            let leaf = (!self.is_fixed(at)).then_some(Leaf::Memory(at, bytes));
            if leaf.is_some() || parts[0].from != 0 {
                self.push(word, Some((op, parts)), leaf);
            }
            return;
        }
        if !written {
            return self.push(word, Some((op, parts)), later);
        }
        let old = self.stored.get(&at).copied().unwrap_or_default();
        if old.ty == word.ty && old.bits == word.bits && later.is_none() {
            word.from = old.from;
        } else if old.from != 0
            && word.ty.bits() <= old.ty.bits()
            && Word::new(word.ty, old.bits).bits == word.bits
        {
            let cut = Op::Cast(Cast::Truncate, Value::Slot(0), word.ty);
            let parts = [old, Word::default(), Word::default()];
            self.push(word, Some((cut, parts)), later);
        } else if later.is_some() {
            self.push(word, None, later);
        }
    }
}

fn float(m: &Machine, w: Word) -> f64 {
    match w.ty {
        Type::F80 => f64::from_bits(m.extended(w).to_f64()),
        Type::U64 => f64::from_bits(w.bits),
        _ => f32::from_bits(w.bits as u32).into(),
    }
}

/// Bits of a number in the form [Change] uses for this type.
fn encode(ty: Type, x: f64) -> u64 {
    if matches!(ty, Type::F80 | Type::U64) {
        x.to_bits()
    } else {
        (x as f32).to_bits().into()
    }
}

struct Seeker<'r, 'm> {
    m: &'r mut Machine<'m>,
    trail: &'r Trail,
    /// Nodes worked out so far.
    work: usize,
    /// Steps taken backwards.
    paths: usize,
}

/// Inputs that send this run the other way at `test`, best first. Those that
/// keep the tests before it as they were come first.
pub(in crate::binary) fn turn(
    m: &mut Machine,
    trail: &Trail,
    at: usize,
    turn: usize,
) -> (Vec<Change>, usize) {
    let test = trail.tests[at];
    let want = !test.held;
    let mut s = Seeker {
        m,
        trail,
        work: 0,
        paths: 0,
    };
    let mut found: Vec<Change> = Vec::new();
    let mut tried = HashSet::new();
    for guess in [false, true] {
        // Guess only where working backwards was no help.
        if guess && !found.is_empty() {
            break;
        }
        let mut offered = Vec::new();
        if !guess {
            offered = s.propose(&test, want);
        } else if let Some((leaves, near)) = s.reach(&test) {
            s.guess(&leaves, &near, &mut offered);
        }
        for change in offered {
            if s.work > WORK {
                break;
            }
            if change.is_empty() || !tried.insert(change.clone()) {
                continue;
            }
            if s.holds(&test, &change) == Some(want) {
                found.push(change);
                if found.len() == if guess { 2 * turn + 3 } else { 12 } {
                    break;
                }
            }
        }
    }
    let before = &trail.tests[at.saturating_sub(60)..at];
    let mut scored: Vec<_> = found
        .into_iter()
        .map(|c| {
            if s.work > 2 * WORK {
                return (usize::MAX, c);
            }
            let broken = before.iter().filter(|t| s.holds(t, &c) != Some(t.held));
            (broken.count(), c)
        })
        .collect();
    scored.sort_by_key(|(n, _)| *n);
    let n = scored.len().max(1);
    let mut found: Vec<_> = scored.into_iter().map(|(_, c)| c).collect();
    // Another round at the same test starts further down.
    found.rotate_left((2 * turn) % n);
    found.truncate(2);
    (found, s.work + s.paths / 4)
}

impl Seeker<'_, '_> {
    fn node(&self, w: Word) -> Option<&Node> {
        self.trail.nodes.get((w.from as usize).checked_sub(1)?)
    }

    fn propose(&mut self, t: &Test, want: bool) -> Vec<Change> {
        let mut out = Vec::new();
        match t.b {
            None => self.truth(t.a, want, 0, &mut out),
            Some(b) => self.equal(t.a, b, want, &mut out),
        }
        out
    }

    fn equal(&mut self, a: Word, b: Word, want: bool, out: &mut Vec<Change>) {
        let near: &[u64] = if want { &[0] } else { &[1, u64::MAX, 2] };
        for &n in near {
            self.invert(a, b.bits.wrapping_add(n), 0, out);
            self.invert(b, a.bits.wrapping_add(n), 0, out);
        }
    }

    /// Make a condition true or false.
    fn truth(&mut self, w: Word, want: bool, depth: usize, out: &mut Vec<Change>) {
        if depth > 40 {
            return;
        }
        let Some((op, [a, b, _])) = self.node(w).and_then(|n| n.op) else {
            self.invert(w, want.into(), depth, out);
            return;
        };
        let depth = depth + 1;
        match op {
            Op::Binary(op, ..) => match op {
                B::Eq => self.equal(a, b, want, out),
                B::Ne => self.equal(a, b, !want, out),
                B::Ult | B::Ule | B::Slt | B::Sle => {
                    let bits = a.ty.bits();
                    let top = u64::MAX >> (64 - bits.clamp(1, 64));
                    let half = 1u64 << (bits.clamp(1, 64) - 1);
                    let (low, high) = if matches!(op, B::Ult | B::Ule) {
                        (0, top)
                    } else {
                        (half, half - 1)
                    };
                    // The left side goes below or above the right one.
                    let step = if want { u64::MAX } else { 1 };
                    let (left, right) = if want { (low, high) } else { (high, low) };
                    for target in [b.bits, b.bits.wrapping_add(step), left] {
                        self.invert(a, target, depth, out);
                    }
                    let back = 0u64.wrapping_sub(step);
                    for target in [a.bits, a.bits.wrapping_add(back), right] {
                        self.invert(b, target, depth, out);
                    }
                }
                B::F32Eq | B::F32Lt | B::F32Unordered => self.relate(a, b, depth, out),
                B::And | B::Or if w.ty == Type::Bool => {
                    // One side decides, or both have to agree.
                    if want == (op == B::Or) {
                        self.truth(a, want, depth, out);
                        self.truth(b, want, depth, out);
                        return;
                    }
                    let (mut x, mut y) = (Vec::new(), Vec::new());
                    if (a.bits != 0) != want {
                        self.truth(a, want, depth, &mut x);
                    }
                    if (b.bits != 0) != want {
                        self.truth(b, want, depth, &mut y);
                    }
                    if x.is_empty() || y.is_empty() {
                        out.append(&mut x);
                        out.append(&mut y);
                        return;
                    }
                    for x in x.iter().take(6) {
                        for y in y.iter().take(6) {
                            let mut both = x.clone();
                            both.extend(y);
                            out.push(both);
                        }
                    }
                }
                B::Xor if w.ty == Type::Bool => {
                    self.truth(a, want != (b.bits != 0), depth, out);
                    self.truth(b, want != (a.bits != 0), depth, out);
                }
                _ => self.nonzero(w, want, depth, out),
            },
            Op::Unary(Unary::Not, _) if w.ty == Type::Bool => self.truth(a, !want, depth, out),
            Op::Unary(Unary::EvenParity8, _) => {
                for low in [0, 1, 3, 4, 0x40, 0x41, 0x44, 0x45] {
                    self.invert(a, a.bits & !0xff | low, depth, out);
                }
            }
            Op::Cast(..) if a.ty == Type::Bool => self.truth(a, want, depth, out),
            _ => self.nonzero(w, want, depth, out),
        }
    }

    fn nonzero(&mut self, w: Word, want: bool, depth: usize, out: &mut Vec<Change>) {
        if !want {
            return self.invert(w, 0, depth, out);
        }
        for bit in 0..w.ty.bits().min(64) {
            self.invert(w, 1 << bit, depth, out);
        }
        self.invert(w, u64::MAX, depth, out);
    }

    /// Put two numbers in each order.
    fn relate(&mut self, a: Word, b: Word, depth: usize, out: &mut Vec<Change>) {
        let (x, y) = (float(self.m, a), float(self.m, b));
        for (w, near) in [(a, y), (b, x)] {
            let near = if near.is_finite() { near } else { 0.0 };
            let step = (near.abs() / 2.0).max(1.0);
            for v in [near, near + step, near - step, f64::NAN] {
                self.invert(w, encode(w.ty, v), depth, out);
            }
        }
    }

    /// Give a word a value by changing one leaf under it.
    fn invert(&mut self, w: Word, target: u64, depth: usize, out: &mut Vec<Change>) {
        let target = if w.ty == Type::F80 {
            target
        } else {
            Word::new(w.ty, target).bits
        };
        // Both sides of an operation are tried, so the paths can multiply.
        self.paths += 1;
        let Some(node) = self.node(w) else { return };
        if depth > 60 || out.len() > 400 || self.paths > PATHS {
            return;
        }
        let mut late = None;
        if let Some(leaf) = node.leaf {
            if matches!(leaf, Leaf::Later(..)) {
                // What was stored comes first.
                late = Some(leaf);
            } else {
                out.push(Change::from([(leaf, target)]));
                return;
            }
        }
        if let Some((op, parts)) = node.op {
            self.invert_through(op, parts, w, target, depth, out);
        }
        if let Some(leaf) = late {
            out.push(Change::from([(leaf, target)]));
        }
    }

    fn invert_through(
        &mut self,
        op: Op,
        [a, b, c]: [Word; 3],
        w: Word,
        target: u64,
        depth: usize,
        out: &mut Vec<Change>,
    ) {
        let depth = depth + 1;
        let same = |w: Word| Word::new(w.ty, target).bits == target;
        match op {
            Op::Cast(kind, ..) => {
                let back = match kind {
                    // Keep what the cast drops.
                    Cast::Truncate => a.bits & !(u64::MAX >> (64 - w.ty.bits().min(64))) | target,
                    _ => target,
                };
                if kind != Cast::ZeroExtend || same(a) {
                    self.invert(a, back, depth, out);
                }
            }
            Op::Select { .. } => {
                self.invert(if a.bits != 0 { b } else { c }, target, depth, out);
                let other = if a.bits != 0 { c } else { b };
                if other.ty != Type::F80 && other.bits == target {
                    self.truth(a, a.bits == 0, depth, out);
                }
            }
            Op::Unary(op, _) => {
                let bits = a.ty.bits().min(64);
                let single = f64::from(f32::from_bits(target as u32));
                let wide = f64::from_bits(target);
                let back = match op {
                    Unary::Not => !target,
                    Unary::Neg => target.wrapping_neg(),
                    Unary::SwapBytes => target.swap_bytes() >> (64 - bits),
                    Unary::CountOnes => (1u64 << target.min(63)) - 1,
                    Unary::TrailingZeros => 1u64.checked_shl(target as u32).unwrap_or(0),
                    Unary::LeadingZeros => (1u64 << (bits - 1)) >> target.min(63),
                    Unary::EvenParity8 => target ^ 1,
                    Unary::I32ToF32 => single as i32 as u64,
                    Unary::F32Sqrt | Unary::F32QuietSqrt => encode(Type::U32, single * single),
                    Unary::F32TruncToI32 | Unary::F32RoundToI32 => {
                        encode(Type::U32, (target as i32).into())
                    }
                    Unary::F32ToF80 => encode(Type::U32, wide),
                    Unary::F64ToF80 | Unary::F80ToF64 | Unary::F80Abs | Unary::F80Quiet => target,
                    Unary::I32ToF80 => wide as i32 as u64,
                    Unary::I64ToF80 => wide as i64 as u64,
                    Unary::F80ToF32 => single.to_bits(),
                    Unary::F80Neg => (-wide).to_bits(),
                    Unary::F80Sqrt => (wide * wide).to_bits(),
                    Unary::F80RoundToI32 | Unary::F80TruncToI32 => {
                        f64::from(target as i32).to_bits()
                    }
                    Unary::F80RoundToI64 | Unary::F80TruncToI64 => (target as i64 as f64).to_bits(),
                    Unary::F80Significand | Unary::F80SignExponent => return,
                };
                self.invert(a, back, depth, out);
            }
            Op::Binary(op, ..) => self.invert_binary(op, w, [a, b], target, depth, out),
            // The quotient is the low word.
            Op::Divide { .. } => {
                let quotient = target as u32;
                if let Some(low) = quotient.checked_mul(c.bits as u32) {
                    self.invert(b, low.into(), depth, out);
                }
            }
            Op::Load { ty, .. } => {
                for at in self.entries(op, a.bits as u32, ty.bits() / 8, target) {
                    self.invert(a, at.into(), depth, out);
                }
            }
            _ => {}
        }
    }

    /// Places near `at` in a constant table that hold `target`, nearest first.
    fn entries(&mut self, op: Op, at: u32, bytes: u32, target: u64) -> Vec<u32> {
        let Some(table) = self.trail.fixed.iter().find(|r| r.contains(&at)) else {
            return Vec::new();
        };
        let near = (1..=ENTRIES).flat_map(|k| {
            let off = k * bytes;
            [at.checked_add(off), at.checked_sub(off)]
        });
        let near = near.flatten().filter(|at| table.contains(at));
        self.work += 2 * ENTRIES as usize / 16;
        near.filter(|&at| {
            let at = Word::new(Type::U32, at.into());
            let read = self.m.compute_quietly(op, vec![at], &Change::new());
            read.is_some_and(|w| w.bits == target)
        })
        .take(4)
        .collect()
    }

    fn invert_binary(
        &mut self,
        op: B,
        w: Word,
        [a, b]: [Word; 2],
        t: u64,
        depth: usize,
        out: &mut Vec<Change>,
    ) {
        if w.ty == Type::Bool && !matches!(op, B::And | B::Or | B::Xor) {
            return self.truth(w, t != 0, depth, out);
        }
        let (x, y) = (a.bits, b.bits);
        let full = u64::MAX >> (64 - w.ty.bits().min(64));
        let bits = u64::from(w.ty.bits());
        let mut left = |s: &mut Self, v: u64| s.invert(a, v, depth, out);
        match op {
            B::Add => {
                left(self, t.wrapping_sub(y));
                self.invert(b, t.wrapping_sub(x), depth, out);
            }
            B::Sub => {
                left(self, t.wrapping_add(y));
                self.invert(b, x.wrapping_sub(t), depth, out);
            }
            B::Xor => {
                left(self, t ^ y);
                self.invert(b, t ^ x, depth, out);
            }
            B::And => {
                if t & !y == 0 {
                    left(self, x & !y | t);
                }
                if t & !x == 0 {
                    self.invert(b, y & !x | t, depth, out);
                }
                if a.from != 0 && b.from != 0 && a.from != b.from {
                    self.both(a, b, t, depth, out);
                }
            }
            B::Or => {
                if y & !t == 0 {
                    left(self, t);
                }
                if x & !t == 0 {
                    self.invert(b, t, depth, out);
                }
                if a.from != 0 && b.from != 0 && a.from != b.from {
                    self.both(a, b, t, depth, out);
                }
            }
            B::Mul => {
                for (w, by) in [(a, y), (b, x)] {
                    if by & 1 == 1 {
                        // Newton's method doubles the correct bits each time.
                        let mut inverse = by;
                        for _ in 0..6 {
                            inverse =
                                inverse.wrapping_mul(2u64.wrapping_sub(by.wrapping_mul(inverse)));
                        }
                        self.invert(w, t.wrapping_mul(inverse), depth, out);
                    } else if by != 0 && t.is_multiple_of(by) {
                        self.invert(w, t / by, depth, out);
                    }
                }
            }
            B::Shl if y < bits => left(self, t >> y | x & !(full >> y)),
            B::Shr | B::Sar if y < bits => left(self, t << y | x & ((1 << y) - 1)),
            B::RotateLeft | B::RotateRight if bits > 1 => {
                let n = y % bits;
                let n = if op == B::RotateLeft { bits - n } else { n } % bits;
                left(self, if n == 0 { t } else { t << n | t >> (bits - n) });
            }
            B::F80Relation => self.relate(a, b, depth, out),
            B::F80FromParts => {}
            _ => {
                let (x, y) = (float(self.m, a), float(self.m, b));
                let t = if w.ty == Type::F80 {
                    f64::from_bits(t)
                } else {
                    f32::from_bits(t as u32).into()
                };
                let (p, q) = match op {
                    B::F32Add | B::F32QuietAdd | B::F80Add => (t - y, t - x),
                    B::F32Sub | B::F32QuietSub | B::F80Sub => (t + y, x - t),
                    B::F80ReverseSub => (y - t, t + x),
                    B::F32Mul | B::F32QuietMul | B::F80Mul => (t / y, t / x),
                    B::F32Div | B::F32QuietDiv | B::F80Div => (t * y, x / t),
                    B::F80ReverseDiv => (y / t, t * x),
                    _ => return,
                };
                left(self, encode(a.ty, p));
                self.invert(b, encode(b.ty, q), depth, out);
            }
        }
    }

    /// Give both operands the same value.
    fn both(&mut self, a: Word, b: Word, t: u64, depth: usize, out: &mut Vec<Change>) {
        let (mut x, mut y) = (Vec::new(), Vec::new());
        self.invert(a, t, depth + 20, &mut x);
        self.invert(b, t, depth + 20, &mut y);
        for x in x.iter().take(3) {
            for y in y.iter().take(3) {
                let mut both = x.clone();
                both.extend(y);
                out.push(both);
            }
        }
    }

    /// Leaves under a test, and constants and values it meets on the way.
    /// None if there is too much to look at.
    fn reach(&self, t: &Test) -> Option<(Vec<(Leaf, Word)>, BTreeSet<u64>)> {
        let mut work = vec![t.a.from];
        work.extend(t.b.map(|b| b.from));
        let mut near = BTreeSet::new();
        near.extend(t.b.map(|b| b.bits));
        let (mut seen, mut leaves) = (HashSet::new(), Vec::new());
        while let Some(id) = work.pop() {
            if id == 0 || !seen.insert(id) {
                continue;
            }
            if seen.len() > REACH {
                return None;
            }
            let node = &self.trail.nodes[id as usize - 1];
            if let Some(leaf) = node.leaf {
                leaves.push((leaf, node.word));
            }
            if let Some((op, parts)) = &node.op {
                work.extend(parts.iter().map(|p| p.from));
                if let Op::Binary(..) = op {
                    let numbers = parts.iter().filter(|p| p.ty != Type::F80);
                    near.extend(numbers.map(|p| p.bits).take(2));
                }
            }
        }
        Some((leaves, near))
    }

    /// Ordinary values for each leaf, where working backwards was no help.
    fn guess(&self, leaves: &[(Leaf, Word)], near: &BTreeSet<u64>, out: &mut Vec<Change>) {
        let room = 6000 / leaves.len().max(1);
        for &(leaf, word) in leaves.iter().take(40) {
            let mut values: Vec<u64> = Vec::new();
            if word.ty == Type::F80 {
                values.extend([0.0, 1.0, -1.0, 0.5, 1e9, -1e9, f64::NAN].map(f64::to_bits));
            } else {
                values.extend([0, 1, u64::MAX]);
                let near = near.iter().take(60);
                values.extend(near.flat_map(|n| [*n, n.wrapping_add(1), n.wrapping_sub(1)]));
                values.extend((0..word.ty.bits()).map(|n| 1u64 << n));
                values.extend((0..word.ty.bits()).map(|n| word.bits ^ 1u64 << n));
                values.extend(2..256);
                if word.ty == Type::U32 {
                    let floats = [1.0f32, -1.0, 0.5, 1e9, -1e9, f32::NAN];
                    values.extend(floats.map(|x| u64::from(x.to_bits())));
                }
            }
            for v in values.into_iter().take(room.max(40)) {
                let v = if word.ty == Type::F80 {
                    v
                } else {
                    Word::new(word.ty, v).bits
                };
                out.push(Change::from([(leaf, v)]));
            }
        }
    }

    /// Outcome of a test after a change. None if the change stops the run
    /// before it, or it takes too much to tell.
    fn holds(&mut self, t: &Test, change: &Change) -> Option<bool> {
        let count = self.m.extended_count();
        let mut known = HashMap::new();
        let a = self.value(t.a, change, &mut known);
        let b = t.b.map(|b| self.value(b, change, &mut known));
        self.m.drop_extended(count);
        Some(match b {
            None => a?.bits != 0,
            Some(b) => a?.bits == b?.bits,
        })
    }

    fn value(
        &mut self,
        w: Word,
        change: &Change,
        known: &mut HashMap<u32, Option<Word>>,
    ) -> Option<Word> {
        let trail = self.trail;
        let Some(node) = (w.from as usize).checked_sub(1).map(|n| &trail.nodes[n]) else {
            return Some(w);
        };
        if let Some(&v) = known.get(&w.from) {
            return v;
        }
        self.work += 1;
        if known.len() > REACH {
            return None;
        }
        // The word itself, as a leaf that changed or as it was.
        let mut v = Some(w);
        let changed = node.leaf.and_then(|leaf| change.get(&leaf));
        if let Some(&bits) = changed {
            v = Some(if w.ty == Type::F80 {
                self.m.wide(Extended::from_f64(bits))
            } else {
                Word::new(w.ty, bits)
            });
        } else if let Some((op, parts)) = node.op {
            let mut slots = Vec::with_capacity(4);
            let mut moved = false;
            for p in parts {
                let new = self.value(p, change, known);
                let Some(new) = new else {
                    known.insert(w.from, None);
                    return None;
                };
                moved |= new.bits != p.bits;
                slots.push(new);
            }
            if moved {
                v = self.m.compute_quietly(op, slots, change);
            }
        }
        known.insert(w.from, v);
        v
    }
}
