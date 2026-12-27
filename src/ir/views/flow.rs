//! Carry declared owner types to every address they reach. Recovery alone
//! stops at loops, joins, spills, saved registers and globals. Each of those
//! adds a rule here instead of a base of its own, so an export without an
//! owner table does not change.
//!
//! A type only names an address. It never changes which bytes are accessed.
//! A value that might be something else stays untyped all the same.
use super::{
    choices::{self, Content, Way},
    locals::Local,
    *,
};
use crate::ir::blocks;
use crate::owners::Table;
use std::collections::HashMap;
use std::fmt::Write;

/// Bases numbered from here exist only for the owner pass.
pub(super) const DERIVED: usize = 1 << 32;

/// Any address in the stack frame of a function, where a call or a join would
/// otherwise lose it. It is no record, and an access to it is a local.
const FRAME: Base = Base(u32::MAX, DERIVED);
const FRAME_TYPE: &str = "stack frame";
/// Starts the type of a word that refers to a tag of the group that follows.
const TAG: &str = "tag ";

/// Types that only this pass knows. Those of records start with a capital.
fn private(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_lowercase())
}

/// What a value could be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Source {
    Null,
    Unknown,
    At(Base, u32),
}

/// Where a value crosses between functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Node {
    Base(Base),
    Register(u32, usize),
    /// Counted from one after the return address.
    Stack(u32, u32),
    Result(u32, usize),
    Global(u32),
    /// A variable in a function's frame, by distance from the entry stack
    /// pointer.
    Local(u32, i32),
    /// Where a pointer that a loop moves on starts.
    Start(Base),
}

#[derive(Clone)]
enum Rule {
    /// Every value that arrives must have the type.
    All(Node, Vec<Source>),
    /// A use of the first shows what the second is.
    Use(Node, Node),
    /// The second is always the first.
    Same(Node, Base),
    Field(Base, u32, Base),
    /// A multiple of `step` was added to the address.
    Element(Base, u32, u32, Base),
    /// The first is an entry of a table, chosen by the second.
    Chosen(Base, Base),
    /// A multiple of `step` was added to a fixed address.
    Indexed(u32, u32, Base),
    /// The first is the word at an offset of a record. A multiple of the word
    /// at another offset of the same record was added to it.
    Counted(Base, u32, u32, Base),
    /// The word at an offset of the second was added to the first, a record.
    Within(Base, Node, u32, Base),
}

#[derive(Clone, Copy)]
pub(super) struct Known {
    pub site: Option<Site>,
    /// The untouched input this is, even after a spill.
    entry: Option<usize>,
    /// The value is `rest` and a multiple of this.
    step: u32,
    rest: i32,
    /// The value is this slot, so many times over.
    times: Option<(usize, u32)>,
    /// Word that this is an index from.
    index: Option<Base>,
    /// Distance from the entry stack pointer. This believes what the frame
    /// held, which is enough for types but not for the emitted code.
    pub at: Option<i32>,
    number: Option<u32>,
    /// A count or a small number, which no address is.
    amount: bool,
    /// Where the word was loaded from.
    field: Option<(Node, u32)>,
    /// Loaded words that this is a product of.
    by: [Option<(Node, u32)>; 2],
}

impl Known {
    pub fn new(site: Option<Site>) -> Self {
        Self {
            site,
            entry: None,
            step: 1,
            rest: 0,
            times: None,
            index: None,
            at: None,
            number: None,
            amount: false,
            field: None,
            by: [None; 2],
        }
    }

    /// The word itself, or the one an index was made from.
    fn word(&self) -> Option<Base> {
        let whole = self.site.filter(|s| s.offset == 0 && s.base != FRAME);
        self.index.or(whole.map(|s| s.base))
    }

    /// Equal on both paths into a join.
    pub fn same(&self, other: &Self) -> bool {
        self.source() == other.source()
            && self.entry == other.entry
            && (self.step, self.rest) == (other.step, other.rest)
            && self.at == other.at
            && self.number == other.number
            && self.by == other.by
    }

    pub fn literal(n: u32) -> Self {
        Self {
            step: n,
            number: Some(n),
            ..Self::new(None)
        }
    }

    /// Step and rest. A number has no step at all.
    fn series(&self) -> (u32, i32) {
        self.number
            .map_or((self.step, self.rest), |n| (0, n as i32))
    }

    fn with(self, (step, rest): (u32, i32)) -> Self {
        match step {
            0 => Self {
                step: rest.unsigned_abs(),
                rest: 0,
                ..self
            },
            1 => Self {
                step,
                rest: 0,
                ..self
            },
            _ => Self { step, rest, ..self },
        }
    }

    /// An arithmetic result without a place of its own.
    pub fn result(op: Op, get: impl Fn(Value) -> Self) -> Self {
        match Self::progress(op, get) {
            // Numbers make a number, which no step describes.
            (0, n) => Self::literal(n as u32),
            series => Self::new(None).with(series),
        }
    }

    /// What holds for both values.
    fn meet(&self, other: &Self) -> Self {
        let ((a, x), (b, y)) = (self.series(), other.series());
        let step = gcd(gcd(a, b), x.wrapping_sub(y).unsigned_abs());
        Self {
            entry: self.entry.filter(|_| self.entry == other.entry),
            at: self.at.filter(|_| self.at == other.at),
            number: self.number.filter(|_| self.number == other.number),
            amount: self.amount && other.amount,
            ..Self::new(None).with((step, x))
        }
    }

    /// Step and rest of an arithmetic result.
    fn progress(op: Op, get: impl Fn(Value) -> Self) -> (u32, i32) {
        use Binary::{Add, Mul, Shl, Sub};
        let Op::Binary(kind @ (Add | Mul | Shl | Sub), a, b) = op else {
            return (1, 0);
        };
        let ((s, x), (t, y)) = (get(a).series(), get(b).series());
        // Without a rest, the step alone divides the value.
        let whole = |s, x: i32| gcd(s, x.unsigned_abs());
        // What was added to an index before this only counts whole steps.
        let times = |s: u32, x: i32, n: i32| {
            let step = i64::from(s) * i64::from(n.unsigned_abs());
            let rest = i64::from(x) * i64::from(n);
            match u32::try_from(step) {
                Ok(0) => (0, rest as i32),
                Ok(step) => (step, rest.rem_euclid(i64::from(step)) as i32),
                Err(_) => (1, 0),
            }
        };
        match (kind, s, t) {
            (Add, ..) => (gcd(s, t), x.wrapping_add(y)),
            (Sub, ..) => (gcd(s, t), x.wrapping_sub(y)),
            (Mul, _, 0) => times(s, x, y),
            (Mul, 0, _) => times(t, y, x),
            (Mul, ..) => (whole(s, x).saturating_mul(whole(t, y)), 0),
            (Shl, _, 0) if (0..31).contains(&y) => times(s, x, 1 << y),
            _ => (1, 0),
        }
    }

    /// Whether a result is no address, whatever it was made of: a narrow or a
    /// shifted word, or small numbers put together.
    fn counts(op: Op, get: impl Fn(Value) -> Self) -> bool {
        use Binary::{Add, And, Mul, Sar, Shl, Shr, Sub};
        const LARGEST: u32 = 0xffff;
        let small = |v| match v {
            Value::Literal(_, n) => (n as i32).unsigned_abs() <= LARGEST,
            Value::Slot(_) => get(v).amount,
        };
        match op {
            Op::Cast(Cast::ZeroExtend | Cast::SignExtend, ..) => true,
            Op::Binary(And, v, Value::Literal(_, n)) | Op::Binary(And, Value::Literal(_, n), v) => {
                n as u32 <= LARGEST || small(v)
            }
            Op::Binary(Shr | Sar, _, Value::Literal(_, n)) => n != 0,
            Op::Binary(Add | Sub | Mul, a, b) => small(a) && small(b),
            Op::Binary(Shl, a, Value::Literal(..)) => small(a),
            _ => false,
        }
    }

    /// Follow the stack pointer through one operation.
    pub fn moved(op: Op, get: impl Fn(Value) -> Self) -> Option<i32> {
        use Binary::{Add, And, Sub};
        match op {
            Op::Binary(Add, a, b) => {
                let (a, b) = (get(a), get(b));
                let sum = |a: Self, b: Self| Some(a.at?.wrapping_add(b.number? as i32));
                sum(a, b).or_else(|| sum(b, a))
            }
            Op::Binary(Sub, a, b) => Some(get(a).at?.wrapping_sub(get(b).number? as i32)),
            Op::Cast(_, v, Type::U32) => get(v).at,
            // An aligned frame. Nothing depends on where the caller's frame ends,
            // so take one that is aligned already.
            Op::Binary(And, v, Value::Literal(_, mask))
            | Op::Binary(And, Value::Literal(_, mask), v)
                if (mask as u32).leading_ones() + (mask as u32).trailing_zeros() == 32 =>
            {
                Some(get(v).at? & mask as i32)
            }
            _ => None,
        }
    }

    fn framed(&self) -> bool {
        self.site.is_some_and(|s| s.base == FRAME)
    }

    /// The same value where the frame is not followed any further.
    pub fn leaving(mut self, frame: Option<i32>) -> Self {
        self.at = frame.or(self.at);
        match (self.site, self.at) {
            (None, Some(at)) => Self {
                site: Some(Site {
                    offset: at as u32,
                    ..site(FRAME, 0)
                }),
                ..self
            },
            _ => self,
        }
    }

    fn source(self) -> Source {
        match self.site {
            Some(s) => Source::At(s.base, s.offset),
            None if self.step == 0 => Source::Null,
            None => Source::Unknown,
        }
    }
}

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn site(base: Base, slot: usize) -> Site {
    Site {
        typed_pointer: false,
        role: None,
        repeated: false,
        base,
        record: None,
        slot,
        offset: 0,
    }
}

type Spills = BTreeMap<i32, Known>;

/// A slot or frame word that a loop can change, and what each way into a pass
/// puts in it.
#[derive(Clone)]
struct Carried {
    base: Option<Base>,
    from: Vec<Source>,
    /// A fixed address that the loop moves on from, and the step.
    fixed: Option<(u32, u32)>,
}

/// What a pass starts with.
#[derive(Clone, Default)]
struct Pass {
    scope: Scope,
    slots: Vec<Carried>,
    words: BTreeMap<i32, Carried>,
}

/// A loop over basic blocks has one pass for each block, by its number. Its
/// slots and frame words hold unrelated values in different blocks.
#[derive(Default, Clone)]
struct Loop {
    /// Slot with the number of the block, and the first slot of the loop.
    selector: Option<usize>,
    outer: usize,
    passes: BTreeMap<u32, Pass>,
    /// Blocks that the code being read can belong to.
    possible: Vec<u32>,
}

/// Where one access goes, before types are known.
#[derive(Clone, Copy)]
pub(super) enum Spot {
    /// Distance from the entry stack pointer.
    Local(i32),
    Global(u32),
    At(Base, u32),
    Unknown,
}

/// What a body does, in the order it is read.
#[derive(Clone, Default)]
pub(super) struct Visits {
    /// Place, bytes and whether it writes.
    pub accesses: Vec<(Spot, u32, bool)>,
    /// Stack pointer at each call.
    pub calls: Vec<Option<i32>>,
}

/// An input that a result can still hold when the function returns.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Input {
    Register(usize),
    Stack(u32),
}

/// Rules for one batch, and the state of the function being read.
#[derive(Clone, Default)]
pub(super) struct Flow {
    rules: Vec<Rule>,
    arriving: BTreeMap<Node, Vec<Source>>,
    /// Inputs a function returns unchanged, by result position.
    kept: BTreeMap<u32, Vec<Option<usize>>>,
    returns: Option<Vec<Option<usize>>>,
    /// Inputs that some paths return, by function and result position. What
    /// the other paths return arrives at the result's node.
    passed: BTreeMap<(u32, usize), Vec<Input>>,
    /// First rule of the function being read.
    first: usize,
    loops: Vec<Loop>,
    pub visits: BTreeMap<u32, Visits>,
    /// Loads that no rule describes, with the place in the frame if known.
    lost: BTreeMap<Base, Option<i32>>,
    /// Parameters whose symbol says they are no known record.
    closed: BTreeSet<Node>,
    /// Parameters whose symbol gives them a type, but not a place. The code
    /// leaves only one.
    pub placed: BTreeSet<Base>,
    /// Record that the first result points to, by the function's symbol.
    declared: BTreeMap<u32, String>,
    /// Ways that a function can take the parameters of its symbol.
    ways: Vec<Vec<Way>>,
    /// Addresses of variables that the function being read passes on.
    locals: BTreeMap<i32, Base>,
    /// Words that this function loaded from a fixed address.
    fixed: BTreeMap<Base, u32>,
    id: u32,
    count: usize,
}

/// Registers after a call in result order, by input position.
const RESULTS: [usize; 7] = [0, 1, 2, 3, 5, 6, 7];

/// Read a function's body in step with [Evidence::scan].
impl Flow {
    pub fn enter(&mut self, id: u32, inputs: &mut [Known]) {
        self.id = id;
        self.visits.insert(id, Visits::default());
        self.returns = None;
        self.locals.clear();
        self.fixed.clear();
        self.first = self.rules.len();
        for (i, input) in inputs.iter_mut().enumerate().take(8) {
            input.entry = Some(i);
            if input.site.is_some() {
                let node = Node::Register(id, i);
                self.arriving.entry(node).or_default();
                self.rules.push(Rule::Use(Node::Base(Base(id, i)), node));
            }
        }
    }

    /// A symbol says the parameter is something else than a known record.
    pub fn close(&mut self, place: &crate::signatures::Place) {
        self.closed.insert(Node::parameter(self.id, *place));
    }

    /// The symbol's parameters can be in several places.
    pub fn choose(&mut self, ways: Vec<Way>) {
        if !ways.is_empty() {
            self.ways.push(ways);
        }
    }

    /// Take the type of the first result from the function's symbol.
    pub fn declare(&mut self, ty: &str) {
        self.declared.insert(self.id, ty.to_owned());
    }

    pub fn leave(&mut self) {
        if let Some(kept) = self.returns.take() {
            self.kept.insert(self.id, kept);
        }
        self.split_results();
    }

    /// Tell what a caller gets back of its own from what the function adds.
    /// Otherwise each caller would receive what the others passed in.
    fn split_results(&mut self) {
        let mut joins = HashMap::new();
        let mut inputs = HashMap::new();
        for rule in &self.rules[self.first..] {
            match rule {
                Rule::All(Node::Base(to), from) => {
                    joins.insert(*to, from);
                }
                Rule::Same(Node::Stack(_, n), to) => {
                    inputs.insert(*to, Input::Stack(*n));
                }
                _ => {}
            }
        }
        for n in 0..RESULTS.len() {
            let node = Node::Result(self.id, n);
            let Some(from) = self.arriving.get(&node) else {
                continue;
            };
            let (mut passed, mut own) = (Vec::new(), Vec::new());
            let mut seen = BTreeSet::new();
            let mut work = from.clone();
            while let Some(source) = work.pop() {
                let Source::At(base, 0) = source else {
                    if !own.contains(&source) {
                        own.push(source);
                    }
                    continue;
                };
                if !seen.insert(base) {
                    continue;
                }
                let register = (base.1 < 8).then_some(Input::Register(base.1));
                if let Some(input) = register.or_else(|| inputs.get(&base).copied()) {
                    passed.push(input);
                } else if let Some(from) = joins.get(&base) {
                    work.extend(from.iter());
                } else {
                    own.push(source);
                }
            }
            if passed.is_empty() {
                continue;
            }
            self.passed.insert((self.id, n), passed);
            own.retain(|s| *s != Source::Null);
            if own.is_empty() {
                self.arriving.remove(&node);
            } else {
                self.arriving.insert(node, own);
            }
        }
    }

    fn derive(&mut self) -> Base {
        self.count += 1;
        Base(self.id, DERIVED + self.count)
    }

    /// The value of a new slot whose contents came from somewhere else.
    fn merge(&mut self, from: Vec<Source>, slot: usize) -> Option<(Base, Site)> {
        if !from.iter().any(|s| matches!(s, Source::At(..))) {
            return None;
        }
        let base = self.derive();
        for &s in &from {
            if let Source::At(b, 0) = s {
                self.rules.push(Rule::Use(Node::Base(base), Node::Base(b)));
            }
        }
        self.rules.push(Rule::All(Node::Base(base), from));
        Some((base, site(base, slot)))
    }

    fn arrive(&mut self, node: Node, slot: usize) -> Known {
        // One caller's use says nothing about the others.
        let base = self.derive();
        self.arriving.entry(node).or_default();
        self.link(node, base);
        Known::new(Some(site(base, slot)))
    }

    /// An address takes the type of everything that arrives at a node.
    fn link(&mut self, node: Node, base: Base) {
        self.rules.push(Rule::Same(node, base));
    }

    /// The address of a variable, passed to `node`. A callee that has a type
    /// for it tells the other callees what they get.
    fn local(&mut self, at: i32, node: Node) -> Base {
        let place = Node::Local(self.id, at);
        self.rules.push(Rule::Use(node, place));
        if let Some(&base) = self.locals.get(&at) {
            return base;
        }
        let base = self.derive();
        self.locals.insert(at, base);
        self.link(place, base);
        base
    }

    /// One load. `site` is the address, `fresh` the base of the loaded word.
    pub fn load(
        &mut self,
        address: Value,
        frame: Option<i32>,
        argument: Option<u32>,
        from: Option<Site>,
        fresh: Site,
        spills: &Spills,
    ) -> Known {
        let mut known = Known::new(Some(fresh));
        let base = fresh.base;
        if let Some(spill) = frame.and_then(|at| spills.get(&at)) {
            known.entry = spill.entry;
            (known.step, known.rest) = (spill.step, spill.rest);
            (known.at, known.number) = (spill.at, spill.number);
            known.amount = spill.amount;
            (known.field, known.by) = (spill.field, spill.by);
            if let Source::At(b, 0) = spill.source() {
                self.rules.push(Rule::Use(Node::Base(base), Node::Base(b)));
            }
            self.rules
                .push(Rule::All(Node::Base(base), vec![spill.source()]));
        } else if let Some(n) = argument {
            let node = Node::Stack(self.id, n);
            self.arriving.entry(node).or_default();
            self.rules.push(Rule::Use(Node::Base(base), node));
            self.link(node, base);
        } else if let Value::Literal(_, at) = address {
            let node = Node::Global(at as u32);
            self.rules.push(Rule::Use(Node::Base(base), node));
            self.link(node, base);
            self.fixed.insert(base, at as u32);
        } else if let Some(s) = from {
            known.field = Some((self.record(s.base), s.offset));
            self.rules.push(Rule::Field(s.base, s.offset, base));
        } else {
            self.lost.insert(base, frame);
        }
        known
    }

    pub fn store(
        &mut self,
        address: Value,
        frame: Option<i32>,
        bytes: u32,
        value: Known,
        spills: &mut Spills,
    ) {
        if let Some(at) = frame {
            spills.retain(|&held, _| held + 4 <= at || held >= at + bytes as i32);
            if bytes == 4 {
                // The slot can be gone by the time this is read back.
                let value = Known {
                    times: None,
                    ..value
                };
                spills.insert(at, value);
            }
        } else if let Value::Literal(_, at) = address
            && let Source::At(b, 0) = value.source()
            && !value.framed()
            && bytes == 4
        {
            self.rules
                .push(Rule::Use(Node::Base(b), Node::Global(at as u32)));
        }
    }

    pub fn visit(
        &mut self,
        address: Value,
        frame: Option<i32>,
        site: Option<Site>,
        bytes: u32,
        store: bool,
    ) {
        let spot = match (frame, address, site) {
            (Some(at), ..) => Spot::Local(at),
            (_, Value::Literal(_, at), _) => Spot::Global(at as u32),
            (.., Some(s)) => Spot::At(s.base, s.offset),
            _ => Spot::Unknown,
        };
        let visits = self.visits.entry(self.id).or_default();
        visits.accesses.push((spot, bytes, store));
    }

    /// The record at an address. Loads from one fixed address find the same.
    fn record(&self, base: Base) -> Node {
        let fixed = self.fixed.get(&base).copied();
        fixed.map_or(Node::Base(base), Node::Global)
    }

    /// The low half of a word, read on its own.
    pub fn half(&mut self, from: Site) -> Known {
        let base = self.derive();
        self.rules.push(Rule::Field(from.base, from.offset, base));
        Known {
            index: Some(base),
            field: Some((self.record(from.base), from.offset)),
            ..Known::new(None)
        }
    }

    /// An arithmetic result that recovery gives no base.
    pub fn arithmetic(&mut self, op: Op, get: impl Fn(Value) -> Known, slot: usize) -> Known {
        use Binary::{Add, And, Mul, Shl, Sub};
        let index = |v| match v {
            Value::Slot(_) => get(v).word(),
            Value::Literal(..) => None,
        };
        // A datum word holds an index in its low half.
        if let Op::Cast(_, v, _) | Op::Binary(And, v, Value::Literal(_, 0xffff)) = op {
            return Known {
                index: index(v),
                amount: Known::counts(op, &get),
                field: match (op, v) {
                    (Op::Cast(..), Value::Slot(_)) => get(v).field,
                    _ => None,
                },
                ..Known::new(None)
            };
        }
        let Op::Binary(kind @ (Add | Mul | Shl | Sub), a, b) = op else {
            return Known {
                amount: Known::counts(op, &get),
                ..Known::new(None)
            };
        };
        let literal = |v| match v {
            Value::Literal(_, n) => Some(n as u32),
            Value::Slot(_) => None,
        };
        let mut known = Known::result(op, &get);
        known.amount = Known::counts(op, &get);
        known.index = match (index(a), index(b)) {
            (Some(x), Some(y)) if x != y => None,
            (x, y) => x.or(y),
        };
        if kind == Mul {
            let field = |v| match v {
                Value::Slot(_) => get(v).field,
                Value::Literal(..) => None,
            };
            known.by = [field(a), field(b)];
        }
        // Compilers build a stride from sums, such as (i + i * 2) * 4.
        let times = |v| match v {
            Value::Slot(i) => Some(get(v).times.unwrap_or((i, 1))),
            Value::Literal(..) => None,
        };
        known.times = match (kind, times(a), times(b)) {
            (Add, Some((x, n)), Some((y, m))) if x == y => n.checked_add(m).map(|n| (x, n)),
            (Sub, Some((x, n)), Some((y, m))) if x == y && n > m => Some((x, n - m)),
            (Mul, Some((x, n)), None) => literal(b)
                .filter(|&by| by > 0)
                .and_then(|by| n.checked_mul(by))
                .map(|n| (x, n)),
            (Mul, None, Some((x, n))) => literal(a)
                .filter(|&by| by > 0)
                .and_then(|by| n.checked_mul(by))
                .map(|n| (x, n)),
            (Shl, Some((x, n)), None) => literal(b)
                .and_then(|by| 1u32.checked_shl(by))
                .and_then(|by| n.checked_mul(by))
                .map(|n| (x, n)),
            _ => None,
        };
        if let Some((slot, n)) = known.times {
            let (step, rest) = get(Value::Slot(slot)).series();
            if let Some(step) = step.checked_mul(n).filter(|&s| s > known.step) {
                let rest = i64::from(rest) * i64::from(n);
                (known.step, known.rest) = (step, rest.rem_euclid(i64::from(step)) as i32);
            }
        }
        let fixed = match (literal(a), literal(b)) {
            (Some(at), None) => Some((at, b)),
            (None, Some(at)) => Some((at, a)),
            _ => None,
        };
        // Small numbers are offsets, not addresses.
        if kind == Add
            && let Some((at, index)) = fixed.filter(|f| f.0 > 0xffff)
            && get(index).step >= 4
        {
            let base = self.derive();
            let Known { step, rest, .. } = get(index);
            let at = at.wrapping_add(rest as u32);
            self.rules.push(Rule::Indexed(at, step, base));
            known.site = Some(site(base, slot));
            return known;
        }
        // The size of an element can stand next to the address of the first.
        let counted = |one: Value, other: Value| {
            let (Value::Slot(_), Value::Slot(_)) = (one, other) else {
                return None;
            };
            let (first, index) = (get(one), get(other));
            let (record, data) = first.field?;
            let base = first.site.filter(|s| s.offset == 0)?.base;
            let mut by = index.by.into_iter().flatten();
            let (_, size) = by.find(|(from, _)| *from == record)?;
            Some((base, data, size))
        };
        if kind == Add
            && let Some((first, data, size)) = counted(a, b).or_else(|| counted(b, a))
        {
            let base = self.derive();
            self.rules.push(Rule::Counted(first, data, size, base));
            known.site = Some(site(base, slot));
            return known;
        }
        if kind == Add && known.times.is_none() {
            let (pointer, index) = match (get(a).site, get(b).site) {
                (Some(s), None) => (s, b),
                (None, Some(s)) => (s, a),
                // A loaded index also has a base. The scaled one is the index.
                (Some(s), Some(_)) if get(b).amount && !get(a).amount => (s, b),
                (Some(_), Some(s)) if get(a).amount && !get(b).amount => (s, a),
                (Some(s), Some(_)) if get(b).step > 1 => (s, b),
                (Some(_), Some(s)) if get(a).step > 1 => (s, a),
                _ => return known,
            };
            let Known {
                step, rest, amount, ..
            } = get(index);
            if (step >= 4 || amount) && literal(index).is_none() {
                let base = self.derive();
                let offset = pointer.offset.wrapping_add(rest as u32);
                self.rules
                    .push(Rule::Element(pointer.base, offset, step, base));
                if let Some((record, at)) = get(index).field.filter(|_| pointer.offset == 0) {
                    let part = Rule::Within(pointer.base, record, at, base);
                    self.rules.push(part);
                }
                if let Some(word) = get(index).word().filter(|_| step >= 4) {
                    self.rules.push(Rule::Chosen(base, word));
                }
                known.site = Some(site(base, slot));
            }
        }
        known
    }

    pub fn returned(&mut self, values: impl Iterator<Item = Known>) {
        let mut entries = Vec::new();
        for (n, known) in values.take(RESULTS.len()).enumerate() {
            entries.push(known.entry);
            self.arriving
                .entry(Node::Result(self.id, n))
                .or_default()
                .push(known.source());
        }
        match &mut self.returns {
            Some(kept) => {
                for (a, b) in kept.iter_mut().zip(entries) {
                    if *a != b {
                        *a = None;
                    }
                }
            }
            None => self.returns = Some(entries),
        }
    }

    /// Values for the slots a call appends.
    #[allow(clippy::too_many_arguments)]
    pub fn call(
        &mut self,
        target: Value,
        arguments: &[Value],
        results: usize,
        stack: Option<i32>,
        get: impl Fn(Value) -> Known,
        spills: &mut Spills,
        slot: usize,
    ) -> Vec<Known> {
        self.visits.entry(self.id).or_default().calls.push(stack);
        let id = match target {
            Value::Literal(_, id) => Some(id as u32),
            Value::Slot(_) => None,
        };
        if let Some(id) = id {
            let mut pass = |node, known: Known| {
                // Callees come first. An unread argument has no node.
                if !self.arriving.contains_key(&node) {
                    return;
                }
                // Only EBP says where a frame is. Another pointer into one is
                // the address of a local, which has a type of its own.
                let local = known.site.filter(|s| s.base == FRAME);
                let local = local.filter(|_| !matches!(node, Node::Register(_, 4 | 5)));
                let source = match local {
                    Some(s) => Source::At(self.local(s.offset as i32, node), 0),
                    None => known.source(),
                };
                if let (Source::At(b, 0), None) = (source, local) {
                    self.rules.push(Rule::Use(node, Node::Base(b)));
                }
                self.arriving.entry(node).or_default().push(source);
            };
            for (i, &v) in arguments.iter().enumerate().take(8) {
                pass(Node::Register(id, i), get(v));
            }
            for n in 1..=16 {
                let known = stack.and_then(|at| spills.get(&(at + 4 * n as i32)));
                pass(
                    Node::Stack(id, n),
                    known.copied().unwrap_or(Known::new(None)),
                );
            }
        }
        // A function lists only the registers it changes. The host gives all
        // of them back, and then only the first is in the same place.
        let listed = id.and_then(|id| self.kept.get(&id));
        let aligned = listed.is_none_or(|kept| kept.len() == results.min(RESULTS.len()));
        let passed: Vec<Option<Vec<Source>>> = (0..results.min(RESULTS.len()))
            .map(|n| {
                let inputs = self.passed.get(&(id?, n)).filter(|_| aligned || n == 0)?;
                let inputs = inputs.iter();
                let held = |n: &u32| spills.get(&(stack? + 4 * *n as i32)).copied();
                let source = |input: &Input| match input {
                    Input::Register(i) => arguments.get(*i).map(|&v| get(v)),
                    Input::Stack(n) => held(n),
                };
                let sources = inputs.map(|i| source(i).map_or(Source::Unknown, Known::source));
                Some(sources.collect())
            })
            .collect();
        // The callee owns its arguments and everything below them.
        match stack {
            Some(at) => spills.retain(|&held, _| held > at),
            None => spills.clear(),
        }
        (0..results)
            .map(|n| {
                let same = self.same(id, n, results);
                if let Some(&v) = same.and_then(|i| arguments.get(i)) {
                    let known = get(v);
                    let mut out = Known {
                        site: None,
                        ..known
                    };
                    out.site = self
                        .merge(vec![known.source()], slot + n)
                        .map(|(_, site)| site);
                    return out;
                }
                if let (Some(id), Some(Some(sources))) = (id, passed.get(n)) {
                    let mut sources = sources.clone();
                    let node = Node::Result(id, n);
                    if self.arriving.contains_key(&node) {
                        sources.push(self.arrive(node, slot + n).source());
                    }
                    return Known::new(self.merge(sources, slot + n).map(|(_, site)| site));
                }
                match id {
                    Some(id) if n == 0 || aligned && n < RESULTS.len() => {
                        self.arrive(Node::Result(id, n), slot + n)
                    }
                    _ => Known::new(None),
                }
            })
            .collect()
    }

    pub fn join(&mut self, yes: Vec<Known>, no: Vec<Known>, slot: usize) -> Vec<Known> {
        yes.iter()
            .zip(&no)
            .enumerate()
            .map(|(n, (a, b))| Known {
                site: self
                    .merge(vec![a.source(), b.source()], slot + n)
                    .map(|(_, site)| site),
                ..a.meet(b)
            })
            .collect()
    }

    /// Read a loop's body next. Returns its slots and frame words, unless they
    /// depend on the block.
    pub fn start(
        &mut self,
        initial: &[Known],
        spills: &Spills,
        passes: Passes,
        outer: usize,
    ) -> (Vec<Known>, Spills) {
        let Passes {
            numbered,
            first,
            states,
            touched,
        } = passes;
        let mut state = Loop {
            selector: numbered.then(|| outer + initial.len() - 1),
            outer,
            ..Loop::default()
        };
        for (key, mut scope) in states {
            let enters = key == first;
            let mut slots = Vec::new();
            for (n, steady) in scope.slots.iter_mut().enumerate() {
                let start = enters.then_some(&initial[n]);
                slots.push(self.carry(start, steady, numbered, outer + n));
            }
            let mut words = BTreeMap::new();
            scope.words.retain(|at, steady| {
                let start = spills.get(at);
                if *at > touched.low && !touched.words.contains(at) {
                    // Nothing in the loop writes it.
                    return start.is_some_and(|known| {
                        *steady = *known;
                        true
                    });
                }
                // A counter that the loop moves by whole elements.
                if steady.at.is_none() && steady.number.is_none() && steady.step < 4 {
                    let start = start.filter(|_| enters);
                    words.insert(*at, self.carry(start, steady, true, 0));
                }
                true
            });
            state.passes.insert(
                key,
                Pass {
                    scope,
                    slots,
                    words,
                },
            );
        }
        state.possible = state.passes.keys().copied().collect();
        let scope = match &state.possible[..] {
            [only] => state.passes[only].scope.clone(),
            _ => Scope {
                slots: vec![Known::new(None); initial.len()],
                words: Spills::new(),
            },
        };
        self.loops.push(state);
        (scope.slots, scope.words)
    }

    /// Give a slot or word that a loop changes a place of its own. `always`
    /// also when nothing is known about its first value.
    fn carry(
        &mut self,
        start: Option<&Known>,
        steady: &mut Known,
        always: bool,
        slot: usize,
    ) -> Carried {
        let source = start.map(|known| known.source());
        let wanted = match source {
            // A null start can still walk a list.
            Some(source) => source != Source::Unknown || always,
            None => true,
        };
        let moves = steady.number.is_none() && steady.at.is_none();
        let fixed = start.and_then(|known| moved_from(known, steady));
        let base = (fixed.is_some() || wanted && (moves || !always)).then(|| self.derive());
        if let Some(base) = base {
            if let Some(Source::At(b, 0)) = source {
                self.rules.push(Rule::Use(Node::Base(base), Node::Base(b)));
            }
            steady.site = Some(site(base, slot));
        }
        Carried {
            base,
            from: source.into_iter().collect(),
            fixed,
        }
    }

    /// The way back into the innermost loop.
    pub fn repeat(&mut self, values: &[Known], spills: &Spills) {
        let state = self.loops.last_mut().expect("inside a loop");
        let numbered = state.selector.is_some();
        let block = (values.last().filter(|_| numbered)).and_then(|known| known.number);
        let pass = match block {
            Some(block) => state.passes.get_mut(&block),
            None => state.passes.values_mut().next(),
        };
        // Code that no block reaches leads nowhere.
        let Some(pass) = pass else {
            return;
        };
        let slots = (pass.slots.iter_mut().zip(&pass.scope.slots)).zip(values.iter().map(Some));
        let words = (pass.words.iter_mut())
            .map(|(at, carried)| ((carried, &pass.scope.words[at]), spills.get(at)));
        for ((carried, steady), known) in slots.chain(words) {
            let source = known.map_or(Source::Unknown, |known| known.source());
            if carried.base.is_some_and(|b| source == Source::At(b, 0)) {
                continue;
            }
            if numbered && let Some(known) = known {
                carried.fixed = carried.fixed.or_else(|| moved_from(known, steady));
                if let (Some(base), Source::At(b, 0)) = (carried.base, source) {
                    self.rules.push(Rule::Use(Node::Base(base), Node::Base(b)));
                }
            }
            carried.from.push(source);
        }
    }

    pub fn finish(&mut self) {
        let state = self.loops.pop().expect("inside a loop");
        for pass in state.passes.into_values() {
            for carried in pass.slots.into_iter().chain(pass.words.into_values()) {
                let Some(base) = carried.base else {
                    continue;
                };
                self.rules.push(match carried.fixed {
                    Some((at, step)) => Rule::Indexed(at, step, base),
                    None => Rule::All(Node::Base(base), carried.from),
                });
            }
        }
    }

    /// Enter one arm of a branch. Where it tests the number of the block and
    /// leaves only one, the slots and frame words are those of that block.
    /// Returns the blocks that were possible before, for [Flow::widen].
    pub fn narrow(
        &mut self,
        body: &Block,
        taken: bool,
        scope: &mut [Known],
        spills: &mut Spills,
    ) -> Option<Vec<u32>> {
        let state = self.loops.last_mut()?;
        let test = blocks::chosen(body, scope.len(), state.selector?)?;
        let before = state.possible.clone();
        state.possible.retain(|&block| test.holds(block) == taken);
        if before.len() > 1
            && let [only] = state.possible[..]
        {
            let pass = &state.passes[&only].scope;
            scope[state.outer..][..pass.slots.len()].copy_from_slice(&pass.slots);
            spills.clone_from(&pass.words);
        }
        Some(before)
    }

    pub fn widen(&mut self, before: Option<Vec<u32>>) {
        if let Some(before) = before {
            self.loops.last_mut().expect("inside a loop").possible = before;
        }
    }
}

/// Where a slot walks from, if one way in gives it a fixed address and the
/// others move it by a step.
fn moved_from(start: &Known, steady: &Known) -> Option<(u32, u32)> {
    let moves = steady.number.is_none() && steady.at.is_none() && steady.step >= 2;
    let at = start.number.filter(|&at| at > 0xffff && moves)?;
    Some((at, steady.step))
}

/// Frame words that a loop body can change.
pub(super) struct Touched {
    pub words: BTreeSet<i32>,
    /// Highest stack pointer passed to a call.
    pub low: i32,
}

impl Default for Touched {
    fn default() -> Self {
        Self {
            words: BTreeSet::new(),
            low: i32::MIN,
        }
    }
}

impl Touched {
    fn add(&mut self, mut other: Self) {
        self.words.append(&mut other.words);
        self.low = self.low.max(other.low);
    }
}

/// Slots and frame words in a loop, without a place of their own.
#[derive(Clone, Default)]
struct Scope {
    slots: Vec<Known>,
    words: Spills,
}

impl Scope {
    /// Keep what also holds for another way in. Tells whether that is less.
    fn meet(&mut self, other: &Self) -> bool {
        let old = self.clone();
        for (held, new) in self.slots.iter_mut().zip(&other.slots) {
            *held = held.meet(new);
        }
        meet(&mut self.words, &other.words);
        let equal = |(a, b): (&Known, &Known)| a.same(b);
        old.words.len() != self.words.len()
            || !old.slots.iter().zip(&self.slots).all(equal)
            || !old.words.values().zip(self.words.values()).all(equal)
    }
}

/// What holds at the start of each pass of a loop, by the number of the block
/// if it is a loop over basic blocks.
pub(super) struct Passes {
    numbered: bool,
    first: u32,
    states: BTreeMap<u32, Scope>,
    touched: Touched,
}

impl Flow {
    /// Input position whose value a call gives back as result `n`.
    fn same(&self, id: Option<u32>, n: usize, results: usize) -> Option<usize> {
        let listed = id.and_then(|id| self.kept.get(&id));
        match listed.filter(|kept| kept.len() == results.min(RESULTS.len())) {
            Some(kept) => kept.get(n).copied().flatten(),
            // Unlinked calls keep the registers that conventions save. So do
            // calls through the host, which always gives every register back.
            None if results >= RESULTS.len() && (3..7).contains(&n) => Some(RESULTS[n]),
            None => None,
        }
    }

    /// What a loop's slots and frame words are at the start of every pass.
    /// `scope` has the slots outside.
    pub fn looped(
        &self,
        body: &Block,
        plan: &Plan,
        scope: &[Known],
        initial: &[Known],
        spills: &Spills,
    ) -> Passes {
        let placeless = |k: &Known| Known {
            at: k.at,
            number: k.number,
            entry: k.entry,
            amount: k.amount,
            ..Known::new(None).with(k.series())
        };
        let mut scope = Scope {
            slots: scope.iter().map(placeless).collect(),
            words: Spills::new(),
        };
        let start = scope.slots.len();
        let held = Scope {
            slots: initial.iter().map(placeless).collect(),
            words: spills.iter().map(|(&at, k)| (at, placeless(k))).collect(),
        };
        let block = |held: &Scope| held.slots.last().and_then(|known| known.number);
        let first = block(&held).filter(|_| blocks::numbered(body, start, initial.len()));
        let selector = first.map(|_| start + initial.len() - 1);
        let first = first.unwrap_or(0);
        let mut states = BTreeMap::from([(first, held)]);
        let mut changes = BTreeMap::new();
        let mut work = BTreeSet::from([first]);
        // Each round leaves less that holds for all ways in, or is the last.
        while let Some(key) = work.pop_first() {
            scope.slots.extend(&states[&key].slots);
            scope.words.clone_from(&states[&key].words);
            let mut back = Vec::new();
            let (_, touched) = self.written(body, plan, &mut scope, selector, &mut back);
            scope.slots.truncate(start);
            changes.insert(key, touched.unwrap_or_default());
            for way in back {
                let to = selector.map_or(first, |_| block(&way).expect("a literal"));
                let less = match states.entry(to) {
                    std::collections::btree_map::Entry::Vacant(state) => {
                        state.insert(way);
                        true
                    }
                    std::collections::btree_map::Entry::Occupied(mut state) => {
                        state.get_mut().meet(&way)
                    }
                };
                if less {
                    work.insert(to);
                }
            }
        }
        let mut touched = Touched::default();
        changes.into_values().for_each(|change| touched.add(change));
        Passes {
            numbered: selector.is_some(),
            first,
            states,
            touched,
        }
    }

    /// Read one block of a loop, and collect in `back` what each way back gives
    /// the next pass. Returns what a join arm yields, and what the block changes
    /// if the loop can repeat after it. The code after a loop is inside its body
    /// too, and changes nothing for the next pass.
    fn written(
        &self,
        body: &Block,
        plan: &Plan,
        scope: &mut Scope,
        selector: Option<usize>,
        back: &mut Vec<Scope>,
    ) -> (Option<Vec<Known>>, Option<Touched>) {
        let outer = scope.slots.len();
        let mut own = Touched::default();
        let exact = |v| plan.frame.as_ref().and_then(|f| f.offset(v));
        for &op in &body.ops {
            let get = |v| held(&exact, &scope.slots, v);
            if let Op::Store { address, value } = op
                && let Some(at) = get(address).at
            {
                own.words.extend(at - 3..at + 4);
                let ty = match value {
                    Value::Slot(i) => plan.types[i],
                    Value::Literal(ty, _) => ty,
                };
                let (bytes, value) = (ty.bits() as i32 / 8, get(value));
                (scope.words).retain(|&word, _| word + 4 <= at || word >= at + bytes);
                if bytes == 4 {
                    scope.words.insert(at, value);
                }
            }
            if op.produces_value() {
                let known = match op {
                    Op::Load {
                        address,
                        ty: Type::U32,
                    } => (get(address).at).and_then(|at| scope.words.get(&at).copied()),
                    _ => None,
                };
                let mut known = known.unwrap_or_else(|| Known {
                    at: Known::moved(op, get),
                    ..Known::result(op, get)
                });
                known.at = exact(Value::Slot(scope.slots.len())).or(known.at);
                scope.slots.push(known);
            }
        }
        let list = |scope: &Scope, values: &[Value]| -> Vec<Known> {
            (values.iter())
                .map(|&v| held(&exact, &scope.slots, v))
                .collect()
        };
        let mut yielded = None;
        let after = match &body.exit {
            // Only one arm belongs to this block.
            Exit::Branch { yes, no, .. }
                if let Some((block, test)) = selector.and_then(|slot| {
                    let block = scope.slots[slot].number?;
                    Some((block, blocks::chosen(body, scope.slots.len(), slot)?))
                }) =>
            {
                let (arm, plan) = match test.holds(block) {
                    true => (yes, &plan.children[0]),
                    false => (no, &plan.children[1]),
                };
                self.written(arm, plan, scope, selector, back).1
            }
            Exit::Branch { yes, no, .. } => {
                let words = scope.words.clone();
                let (_, a) = self.written(yes, &plan.children[0], scope, selector, back);
                scope.words = words;
                let (_, b) = self.written(no, &plan.children[1], scope, selector, back);
                match (a, b) {
                    (Some(mut a), Some(b)) => {
                        a.add(b);
                        Some(a)
                    }
                    (a, b) => a.or(b),
                }
            }
            Exit::Join { yes, no, next, .. } => {
                let words = scope.words.clone();
                let (a, left) = self.written(yes, &plan.children[0], scope, selector, back);
                let words = std::mem::replace(&mut scope.words, words);
                let (b, right) = self.written(no, &plan.children[1], scope, selector, back);
                let (a, b) = a.zip(b).expect("join arms yield");
                scope.slots.extend(a.iter().zip(&b).map(|(a, b)| a.meet(b)));
                meet(&mut scope.words, &words);
                let (values, rest) = self.written(next, &plan.children[2], scope, selector, back);
                yielded = values;
                rest.map(|mut rest| {
                    for arm in [left, right].into_iter().flatten() {
                        rest.add(arm);
                    }
                    rest
                })
            }
            Exit::Call {
                target,
                arguments,
                next,
            }
            | Exit::CallMany {
                target,
                arguments,
                next,
                ..
            } => {
                let given = list(scope, arguments);
                let at = given.get(4).and_then(|k| k.at);
                own.low = at.unwrap_or(i32::MAX);
                scope.words.retain(|&word, _| word > own.low);
                let id = match target {
                    Value::Literal(_, id) => Some(*id as u32),
                    Value::Slot(_) => None,
                };
                let count = body.exit.child_slots();
                scope.slots.extend((0..count).map(|n| {
                    let same = self.same(id, n, count).and_then(|i| given.get(i));
                    same.copied().unwrap_or(Known::new(None))
                }));
                let (values, rest) = self.written(next, &plan.children[0], scope, selector, back);
                yielded = values;
                rest
            }
            Exit::Continue(values) => {
                back.push(Scope {
                    slots: list(scope, values),
                    words: scope.words.clone(),
                });
                Some(Touched::default())
            }
            Exit::Yield(values) => {
                yielded = Some(list(scope, values));
                Some(Touched::default())
            }
            // A loop inside only repeats itself.
            _ => None,
        };
        scope.slots.truncate(outer);
        let after = after.map(|mut after| {
            after.add(own);
            after
        });
        (yielded, after)
    }
}

fn meet(words: &mut Spills, others: &Spills) {
    words.retain(|at, known| {
        others.get(at).is_some_and(|other| {
            *known = known.meet(other);
            true
        })
    });
}

/// A slot or literal, with the frame offset that the plan proved, if any.
fn held(exact: &impl Fn(Value) -> Option<i32>, scope: &[Known], v: Value) -> Known {
    let known = match v {
        Value::Slot(i) => scope[i],
        Value::Literal(_, n) => Known::literal(n as u32),
    };
    Known {
        at: exact(v).or(known.at),
        ..known
    }
}

/// A type, and whether a declaration or a use shows it directly.
type Fact = Option<(u32, bool)>;

/// Why each base has its type, and what kept others from having one.
#[derive(Default)]
pub(super) struct Trace {
    pub rules: BTreeMap<Base, &'static str>,
    /// Bases left untyped because their sources disagree.
    pub clashes: BTreeSet<Base>,
    /// A value, then two types that reach it, each with its way back. The
    /// flag says whether an access gets its address from the value.
    pub conflicts: Vec<([String; 3], bool)>,
    /// Bases that point into a record, where no field has a type to name.
    pub interior: BTreeMap<Base, (String, u32)>,
    /// Bases that move through a record by a step that nothing at their own
    /// offset has: the record, the offset and the step.
    pub strides: BTreeMap<Base, (String, u32, u32)>,
    /// Where each base without a type came from.
    pub origins: BTreeMap<Base, Origin>,
    /// The nearest place whose type would give the base one.
    pub roots: BTreeMap<Base, String>,
    /// Bases that point into the stack frame of a function.
    pub frames: BTreeSet<Base>,
    /// Records that callees expect in the frame of a function.
    pub locals: BTreeMap<u32, Vec<Local>>,
    /// Parameters that point to the start of a named record.
    pub parameters: Vec<crate::owners::Input>,
    /// Words that an access gets its address from, and that nothing gives a
    /// type: the record and the offset, or no record and a fixed address.
    pub holes: BTreeSet<(String, u32)>,
    /// Records without a name that meet another type, which can have one.
    pub meetings: BTreeSet<(String, String)>,
}

impl Trace {
    /// Record and offset of an access at a base without a type of its own. An
    /// address that moves by a step is resolved here, since only the access
    /// says which array of the record it is in.
    pub fn inner(&self, table: &Table, base: Base, offset: u32) -> Option<(&String, u32)> {
        if let Some((ty, start)) = self.interior.get(&base) {
            return Some((ty, start.wrapping_add(offset)));
        }
        let (ty, start, step) = self.strides.get(&base)?;
        let at = start.wrapping_add(offset);
        table.stepped(ty, at, *step).map(|_| (ty, at))
    }
}

/// What an untyped address was made from, past any plain moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Origin {
    /// Two types reach it.
    Conflict,
    /// A parameter that callers fill with untyped words.
    Argument,
    /// A parameter of a function nothing in the export calls.
    Entry,
    /// Loaded from a typed record, whose field has no type.
    Field,
    /// Loaded from memory that has no type itself.
    Load,
    Global,
    /// Fixed table in memory without a declared element.
    Table,
    Result,
    /// Moves through a typed record by a step that no part of it has.
    Element,
    /// Arithmetic that is not a pointer plus an offset or a stride.
    Computed,
    Nothing,
}

impl Origin {
    pub fn describe(self) -> &'static str {
        match self {
            Origin::Conflict => "types disagree",
            Origin::Argument => "untyped argument",
            Origin::Entry => "argument without callers",
            Origin::Field => "field without a type",
            Origin::Load => "loaded from untyped memory",
            Origin::Global => "untyped global",
            Origin::Table => "undeclared table",
            Origin::Result => "untyped call result",
            Origin::Element => "unknown stride",
            Origin::Computed => "computed",
            Origin::Nothing => "no source",
        }
    }
}

impl Node {
    pub(super) fn parameter(id: u32, place: crate::signatures::Place) -> Self {
        match place {
            crate::signatures::Place::Register(i) => Node::Register(id, i),
            crate::signatures::Place::Stack(n) => Node::Stack(id, n),
        }
    }

    fn describe(self) -> String {
        match self {
            Node::Base(b) if b.1 < DERIVED => b.name(),
            Node::Base(b) => format!("{:08x} value {}", b.0, b.1 - DERIVED),
            Node::Register(id, i) => format!("{id:08x} register {i}"),
            Node::Stack(id, n) => format!("{id:08x} argument {n}"),
            Node::Result(id, n) => format!("{id:08x} result {n}"),
            Node::Global(at) => format!("global {at:08x}"),
            Node::Local(id, at) => format!("{id:08x} local {at}"),
            Node::Start(b) => format!("start of {}", Node::Base(b).describe()),
        }
    }
}

struct Solver<'a> {
    table: &'a Table,
    /// Loads that no rule describes.
    lost: BTreeMap<Base, Option<i32>>,
    names: Vec<String>,
    /// Record and offset of a name that stands for a place inside it.
    interior: HashMap<u32, (u32, u32)>,
    /// Record, offset and step of nodes that have no type, because no array
    /// starts at the offset. They never meet the types of other nodes.
    strides: HashMap<u32, (u32, u32, u32)>,
    ids: HashMap<String, u32>,
    facts: Vec<Fact>,
    fixed: Vec<bool>,
    /// Nodes that may be more than one thing.
    blocked: Vec<bool>,
    /// Rule that gave each fact.
    why: Vec<Option<u32>>,
    /// Both ways to a node, from when it was blocked. A loop can feed itself,
    /// and then the evidence goes with its type.
    clashes: BTreeMap<u32, [String; 3]>,
    /// Names of records that only their use describes. Any other type is
    /// better evidence, so these never stand against one.
    weak: Vec<bool>,
    /// Nodes that several records without a name reach.
    torn: Vec<bool>,
    meetings: BTreeSet<(u32, u32)>,
    /// Nodes that take the type of the sources that have one.
    open: Vec<bool>,
    /// Word that chose each table entry.
    chosen: HashMap<u32, u32>,
    dependents: Vec<Vec<u32>>,
    /// How far the accesses through each node go.
    ends: Vec<u32>,
    /// Records that others hold somewhere inside.
    members: BTreeSet<&'a str>,
    /// Parameters whose place the types that reach them decided.
    settled: BTreeSet<u32>,
    /// Parameters that a row of the table gives a type.
    listed: BTreeSet<u32>,
}

/// Give a pointer that a loop moves on the type of an element that is some
/// number of steps after its first value.
fn follow_walks(rules: &mut Vec<Dense>, nodes: &mut Vec<Node>) {
    let mut moves = Vec::new();
    for rule in &*rules {
        if let Dense::All(to, from) = rule
            && matches!(nodes[*to as usize], Node::Base(_))
        {
            let from = from.iter().flatten();
            moves.extend(from.map(|&(from, by)| (from, *to, by)));
        }
    }
    let walks = walks::walks(nodes.len(), &moves);
    let mut place = HashMap::new();
    for (n, walk) in walks.iter().enumerate() {
        place.extend(walk.nodes.iter().map(|&(node, at)| (node, (n, at))));
    }
    let mut starts = vec![Vec::new(); walks.len()];
    rules.retain_mut(|rule| {
        let Dense::All(to, from) = rule else {
            return true;
        };
        let Some(&(walk, at)) = place.get(to) else {
            return true;
        };
        for source in from {
            match source {
                Some((from, _)) if place.get(from).is_some_and(|p| p.0 == walk) => {}
                Some((from, by)) => {
                    starts[walk].push(Some((*from, by.wrapping_sub(at))));
                }
                None => starts[walk].push(None),
            }
        }
        false
    });
    for (walk, from) in walks.iter().zip(starts) {
        let Node::Base(first) = nodes[walk.nodes[0].0 as usize] else {
            unreachable!("only the moves of values are read");
        };
        let start = nodes.len() as u32;
        nodes.push(Node::Start(first));
        rules.push(Dense::All(start, from));
        for &(node, at) in &walk.nodes {
            rules.push(Dense::Element(start, at, walk.step, node));
        }
    }
}

/// Rules over dense indices.
enum Dense {
    All(u32, Vec<Option<(u32, u32)>>),
    Use(u32, u32),
    Same(u32, u32),
    Field(u32, u32, u32),
    Element(u32, u32, u32, u32),
    Indexed(u32, u32, u32),
    Within(u32, u32, u32, u32),
}

/// How far the function that has a value reads or writes from it. A copy that
/// has only one source is the same value.
fn ends(rules: &[Dense], accessed: &BTreeMap<u32, u32>, count: usize) -> Vec<u32> {
    let mut ends = vec![0; count];
    let mut copies = vec![Vec::new(); count];
    for rule in rules {
        if let Dense::All(to, from) = rule
            && let [Some((from, by))] = from[..]
        {
            copies[*to as usize].push((from, by));
        }
    }
    let mut work: Vec<_> = accessed.iter().map(|(&node, &end)| (node, end)).collect();
    while let Some((node, end)) = work.pop() {
        if end > ends[node as usize] {
            ends[node as usize] = end;
            let back = copies[node as usize].iter();
            let back =
                back.filter_map(|&(from, by)| Some((from, end.checked_add_signed(by as i32)?)));
            work.extend(back);
        }
    }
    ends
}

impl Solver<'_> {
    fn name(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = self.names.len() as u32;
        let record = name.split_once('+').map_or(name, |(record, _)| record);
        self.weak.push(self.table.unnamed(record));
        self.names.push(name.into());
        self.ids.insert(name.into(), id);
        id
    }

    /// Leave out the ways to take parameters that the types so far speak
    /// against. Tells whether that gives another place a type.
    fn arrange(
        &mut self,
        ways: &[Vec<Way>],
        places: &HashMap<Node, u32>,
        settled: &mut BTreeSet<u32>,
        start: &mut [Fact],
    ) -> bool {
        let before = settled.len();
        for ways in ways {
            let found = choices::settled(ways, |node, held| {
                let node = places[&node];
                let fact = self.facts[node as usize].map(|f| f.0);
                let fact = fact
                    .filter(|ty| !self.weak[*ty as usize] && !private(&self.names[*ty as usize]));
                match held {
                    Content::Record(ty) => {
                        let ty = self.name(ty);
                        self.passes(node, ty)
                            || fact.is_some_and(|fact| {
                                !self.yields(fact, ty) && self.shared(fact, ty).is_none()
                            })
                    }
                    Content::Pointer => false,
                    Content::Number => fact.is_some(),
                }
            });
            for (node, ty) in found {
                let (node, ty) = (places[&node], self.name(&ty));
                if !self.blocked[node as usize]
                    && start[node as usize].is_none()
                    && settled.insert(node)
                {
                    start[node as usize] = Some((ty, true));
                    self.fixed[node as usize] = !self.weak[ty as usize];
                }
            }
        }
        settled.len() != before
    }

    /// Whether the accesses through a node leave a record that others hold.
    /// A record starts where its first member does, so a callee that takes the
    /// member says nothing about the whole.
    fn passes(&self, node: u32, ty: u32) -> bool {
        let name = self.names[ty as usize].as_str();
        let size = self
            .table
            .apart(name)
            .filter(|_| self.members.contains(name));
        size.is_some_and(|size| self.ends[node as usize] > size)
    }

    /// Record a type belongs to, and how far into it the type starts.
    fn place(&self, ty: u32) -> (u32, u32) {
        self.interior.get(&ty).copied().unwrap_or((ty, 0))
    }

    /// Type of an address inside an owner.
    fn at(&mut self, ty: u32, offset: u32, step: u32) -> Option<u32> {
        if offset == 0 && step == 0 {
            return Some(ty);
        }
        let name = &self.names[ty as usize];
        if private(name) {
            return (name == FRAME_TYPE).then_some(ty);
        }
        let (record, start) = self.place(ty);
        let mut offset = start.wrapping_add(offset);
        let mut step = step;
        let name = &self.names[record as usize];
        // Whole records on, there is the same place in another one. A pointer
        // to one of many is enough for that, without an array to hold them.
        if let Some(size) = self.table.apart(name)
            && step != 0
            && step.is_multiple_of(size)
        {
            offset = (offset as i32).rem_euclid(size as i32) as u32;
            step = 0;
        }
        if offset == 0 && step == 0 {
            return Some(record);
        }
        if let Some((element, rest)) = self.table.beyond(name, offset, step) {
            let element = element?.to_owned();
            let element = self.name(&element);
            return self.at(element, rest, 0);
        }
        if let Some(inner) = self.table.inside(name, offset, step) {
            let inner = inner.to_owned();
            return Some(self.name(&inner));
        }
        // Keep the way back to the record when nothing names this part.
        let size = self.table.types.get(name)?.size;
        let size = size.or(self.weak[record as usize].then_some(i32::MAX as u32))?;
        if step != 0 || offset >= size {
            return None;
        }
        let ty = self.name(&format!("{name}+{offset}"));
        self.interior.insert(ty, (record, offset));
        Some(ty)
    }

    /// Whether a type says that there is an address, but not of what.
    fn loose(&self, ty: u32) -> bool {
        let name = self.names[ty as usize].as_str();
        matches!(
            name,
            FRAME_TYPE | "GuestBytes" | "GuestPointer" | "TagPayload"
        )
    }

    /// Whether one type is no evidence against the other, which says more. A
    /// variable can hold any record, but it is no part of another one. Bytes
    /// say less than a name, and so does a record that has none.
    fn yields(&self, less: u32, more: u32) -> bool {
        let is_frame = |ty: u32| self.names[ty as usize] == FRAME_TYPE;
        if less == more || is_frame(more) {
            return false;
        }
        if is_frame(less) {
            return !self.interior.contains_key(&more);
        }
        if self.weak[more as usize] {
            return false;
        }
        self.weak[less as usize] || self.loose(less) && !self.loose(more)
    }

    /// The one record that two types both point to the start of. That is an
    /// embedded record two ways lead to, or the first part of the larger one.
    fn shared(&mut self, one: u32, other: u32) -> Option<u32> {
        if one == other {
            return Some(one);
        }
        let [one, other] = [one, other].map(|ty| self.starts(ty));
        one.into_iter().find(|ty| other.contains(ty))
    }

    /// Every record that starts where a type points to, largest first. A
    /// place inside a record counts from the smallest one that holds it.
    fn starts(&mut self, ty: u32) -> Vec<u32> {
        let (record, mut offset) = self.place(ty);
        if self.weak[ty as usize] || private(&self.names[record as usize]) {
            return vec![ty];
        }
        let (mut record, mut out) = (record, Vec::new());
        loop {
            if offset == 0 {
                out.push(record);
            }
            let name = &self.names[record as usize];
            let Some((child, rest)) = self.table.child(name, offset) else {
                break;
            };
            let child = child.to_owned();
            (record, offset) = (self.name(&child), rest);
        }
        if offset != 0 {
            let name = format!("{}+{offset}", self.names[record as usize]);
            let ty = self.name(&name);
            self.interior.insert(ty, (record, offset));
            out.push(ty);
        }
        out
    }

    /// Type that a source gives, `offset` bytes on.
    fn moved(&mut self, node: u32, offset: u32) -> Option<u32> {
        if let Some((ty, _)) = self.facts[node as usize] {
            return self.at(ty, offset, 0);
        }
        let &(record, start, step) = self.strides.get(&node)?;
        let name = &self.names[record as usize];
        let (element, rest) = (self.table).stepped(name, start.wrapping_add(offset), step)?;
        let element = element?.to_owned();
        let element = self.name(&element);
        self.at(element, rest, 0)
    }

    /// Note where a step goes if no type can say it yet. Tells if that is new.
    fn stride(&mut self, rule: &Dense) -> bool {
        let &Dense::Element(parent, offset, step, to) = rule else {
            return false;
        };
        let Some((ty, _)) = self.facts[parent as usize] else {
            return false;
        };
        if private(&self.names[ty as usize]) || self.at(ty, offset, step).is_some() {
            return false;
        }
        let (record, start) = self.place(ty);
        let place = (record, start.wrapping_add(offset), step);
        if self.weak[record as usize]
            && (self.strides.get(&to)).is_some_and(|old| !self.weak[old.0 as usize])
        {
            return false;
        }
        self.strides.insert(to, place) != Some(place)
    }

    fn eval(&mut self, rule: &Dense) -> Option<(u32, Fact)> {
        let fact = |s: &Self, n: u32| s.facts[n as usize];
        Some(match *rule {
            Dense::All(to, ref from) => {
                // Assume the missing ones agree. The check comes later.
                let mut found: Option<u32> = None;
                let mut torn = false;
                for &(node, offset) in from.iter().flatten() {
                    let ty = match (fact(self, node), self.moved(node, offset)) {
                        (_, Some(ty)) => ty,
                        (Some((ty, _)), None) if self.weak[ty as usize] || self.loose(ty) => {
                            continue;
                        }
                        (Some(_), None) => return None,
                        (None, None) => continue,
                    };
                    let Some(old) = found else {
                        found = Some(ty);
                        continue;
                    };
                    if self.yields(ty, old) {
                        continue;
                    }
                    found = Some(if self.yields(old, ty) {
                        torn = false;
                        ty
                    } else if self.weak[old as usize] && self.weak[ty as usize] {
                        torn |= old != ty;
                        old
                    } else {
                        self.shared(old, ty)?
                    });
                }
                (to, Some((found.filter(|_| !torn)?, false)))
            }
            Dense::Use(from, to) => {
                // What one caller passes says nothing about the others, so only
                // a type that the callee shows goes back to them.
                let (ty, direct) = fact(self, from)?;
                (to, (direct && !self.passes(to, ty)).then_some((ty, true)))
            }
            Dense::Within(whole, holder, offset, to) => {
                let (whole, direct) = fact(self, whole)?;
                let holder = fact(self, holder)?.0;
                if private(&self.names[whole as usize]) || private(&self.names[holder as usize]) {
                    return None;
                }
                // The offset counts from the start of the record it is in.
                let holders = self.starts(holder);
                let part = (self.starts(whole).into_iter())
                    .filter(|ty| holders.contains(ty))
                    .find_map(|ty| self.table.part(&self.names[ty as usize], offset))?;
                let part = part.to_owned();
                (to, Some((self.name(&part), direct)))
            }
            Dense::Same(from, to) => (to, Some((fact(self, from)?.0, false))),
            Dense::Field(parent, offset, to) => {
                let (record, start, direct) = match fact(self, parent) {
                    Some((ty, direct)) => {
                        let (record, start) = self.place(ty);
                        (record, start, direct)
                    }
                    None => {
                        let &(record, start, step) = self.strides.get(&parent)?;
                        let name = &self.names[record as usize];
                        let at = start.wrapping_add(offset);
                        self.table.stepped(name, at, step)?;
                        (record, start, false)
                    }
                };
                let offset = start.wrapping_add(offset);
                let record = &self.names[record as usize];
                let Some(pointee) = self.table.pointee(record, offset) else {
                    let group = self.table.reference(record, offset)?;
                    let ty = self.name(&format!("{TAG}{group}"));
                    return Some((to, Some((ty, true))));
                };
                if pointee == "TagPayload"
                    && let Some(&word) = self.chosen.get(&parent)
                    && let Some((held, _)) = fact(self, word)
                    && let Some(group) = self.names[held as usize].strip_prefix(TAG)
                    && let Some(ty) = self.table.group(group)
                {
                    let ty = self.name(&ty.to_owned());
                    return Some((to, Some((ty, true))));
                }
                let ty = self.name(&pointee);
                (to, Some((ty, direct)))
            }
            Dense::Element(parent, offset, step, to) => {
                let (ty, direct) = fact(self, parent)?;
                let ty = self.at(ty, offset, step)?;
                (to, Some((ty, direct)))
            }
            Dense::Indexed(at, step, to) => {
                let (ty, offset) = self.table.global_element(at, step)?;
                let ty = ty.to_owned();
                let ty = self.name(&ty);
                (to, Some((self.at(ty, offset, 0)?, true)))
            }
        })
    }

    fn propagate(&mut self, rules: &[Dense], nodes: &[Node]) {
        let mut work: Vec<u32> = (0..rules.len() as u32).rev().collect();
        let mut queued = vec![true; rules.len()];
        while let Some(n) = work.pop() {
            queued[n as usize] = false;
            if let Dense::Element(.., to) = rules[n as usize]
                && self.stride(&rules[n as usize])
            {
                for &d in &self.dependents[to as usize] {
                    if !std::mem::replace(&mut queued[d as usize], true) {
                        work.push(d);
                    }
                }
            }
            let Some((to, Some((ty, direct)))) = self.eval(&rules[n as usize]) else {
                continue;
            };
            let at = to as usize;
            if self.fixed[at] || self.blocked[at] {
                continue;
            }
            let weak = |s: &Self, ty: u32| s.weak[ty as usize];
            if weak(self, ty) && self.torn[at] {
                continue;
            }
            // Two ways to an embedded record do not disagree.
            let ty = match self.facts[at] {
                Some((old, _)) if self.yields(old, ty) || self.yields(ty, old) => ty,
                Some((old, _)) if !weak(self, old) && !weak(self, ty) => {
                    let shared = self.shared(old, ty);
                    if shared.is_some_and(|shared| shared != old) {
                        self.facts[at] = shared.map(|shared| (shared, direct));
                        self.why[at] = Some(n);
                        for &d in &self.dependents[at] {
                            if !std::mem::replace(&mut queued[d as usize], true) {
                                work.push(d);
                            }
                        }
                        continue;
                    }
                    shared.unwrap_or(ty)
                }
                _ => ty,
            };
            self.facts[at] = match self.facts[at] {
                Some((old, _)) if self.yields(ty, old) => continue,
                Some((old, _)) if self.yields(old, ty) => {
                    self.why[at] = Some(n);
                    Some((ty, direct))
                }
                Some((old, _)) if old != ty && weak(self, ty) && weak(self, old) => {
                    self.meet(old, ty);
                    self.torn[at] = true;
                    None
                }
                Some((old, _)) if old != ty => {
                    let way = |s: &mut Self, n: u32, ty| {
                        let given = s.given(&rules[n as usize]);
                        (given.iter().find(|g| g.1 == ty).map_or(to, |g| g.0), ty)
                    };
                    let first = self.why[at].map_or((to, old), |n| way(self, n, old));
                    let second = way(self, n, ty);
                    self.clash(rules, nodes, to, [first, second]);
                    self.blocked[at] = true;
                    None
                }
                Some((_, old)) if old || !direct => continue,
                _ => {
                    self.why[at] = Some(n);
                    Some((ty, direct))
                }
            };
            for &d in &self.dependents[at] {
                if !std::mem::replace(&mut queued[d as usize], true) {
                    work.push(d);
                }
            }
        }
    }
}

impl Solver<'_> {
    /// Note that two types reach one place, at least one without a name.
    fn meet(&mut self, one: u32, other: u32) {
        let [one, other] = [one, other].map(|ty| self.place(ty));
        // Two places in one record are a walk through it.
        if one.0 != other.0 && one.1 == 0 && other.1 == 0 {
            self.meetings
                .insert((one.0.min(other.0), one.0.max(other.0)));
        }
    }

    /// Nodes a rule reads, with the type each one gives its target.
    fn given(&mut self, rule: &Dense) -> Vec<(u32, u32)> {
        match *rule {
            Dense::All(_, ref from) => {
                let known: Vec<_> = from.iter().flatten().copied().collect();
                known
                    .into_iter()
                    .filter_map(|(node, offset)| Some((node, self.moved(node, offset)?)))
                    .collect()
            }
            Dense::Use(from, _)
            | Dense::Same(from, _)
            | Dense::Field(from, ..)
            | Dense::Element(from, ..)
            | Dense::Within(from, ..) => match self.eval(rule) {
                Some((_, Some((ty, _)))) => vec![(from, ty)],
                _ => vec![],
            },
            // The address is in the code, so nothing comes before it.
            Dense::Indexed(.., to) => match self.eval(rule) {
                Some((_, Some((ty, _)))) => vec![(to, ty)],
                _ => vec![],
            },
        }
    }

    /// The nodes a type came through, nearest first.
    fn chain(&mut self, rules: &[Dense], nodes: &[Node], mut node: u32, mut ty: u32) -> String {
        let mut out = self.names[ty as usize].clone();
        let mut seen = BTreeSet::new();
        while seen.insert(node) && seen.len() <= 24 {
            write!(out, " < {}", nodes[node as usize].describe()).unwrap();
            let Some((held, _)) = self.facts[node as usize] else {
                break;
            };
            if held != ty {
                write!(out, " in {}", self.names[held as usize]).unwrap();
                if let Some(offset) = self.crossed(rules, node, held, ty) {
                    write!(out, "+{offset}").unwrap();
                }
                ty = held;
            }
            let Some(n) = self.why[node as usize] else {
                break;
            };
            let given = self.given(&rules[n as usize]);
            let Some(&(from, _)) = given.iter().find(|g| g.1 == ty) else {
                break;
            };
            node = from;
        }
        out
    }

    /// Offset of the declared field that turns one type into the other.
    fn crossed(&self, rules: &[Dense], node: u32, held: u32, ty: u32) -> Option<u32> {
        let (record, start) = self.place(held);
        let (record, ty) = (&self.names[record as usize], &self.names[ty as usize]);
        let mut fields =
            (self.dependents[node as usize].iter()).filter_map(|&n| match rules[n as usize] {
                Dense::Field(from, offset, _) if from == node => Some(start.wrapping_add(offset)),
                _ => None,
            });
        fields.find(|&at| self.table.pointee(record, at).as_ref() == Some(ty))
    }

    /// Keep the first two ways that disagree about a node.
    fn clash(&mut self, rules: &[Dense], nodes: &[Node], to: u32, ways: [(u32, u32); 2]) {
        // Two places in one record are a walk through it, not two types.
        let [one, other] = ways.map(|(_, ty)| self.place(ty).0);
        if one != other && !self.clashes.contains_key(&to) {
            let [first, second] = ways.map(|(from, ty)| self.chain(rules, nodes, from, ty));
            let row = [nodes[to as usize].describe(), first, second];
            self.clashes.insert(to, row);
        }
    }

    /// Follow moves back from each untyped base to what made the address.
    fn origins(&self, rules: &[Dense], nodes: &[Node]) -> BTreeMap<Base, Origin> {
        let mut sources = vec![Vec::new(); nodes.len()];
        for rule in rules {
            // A use shows what an address is for, not where it came from.
            if let Dense::All(to, _)
            | Dense::Same(_, to)
            | Dense::Field(.., to)
            | Dense::Element(.., to)
            | Dense::Indexed(.., to) = rule
            {
                sources[*to as usize].push(rule);
            }
        }
        let typed = |node: u32| {
            let ty = self.facts[node as usize].map(|(ty, _)| &self.names[ty as usize]);
            ty.is_some_and(|ty| !private(ty))
        };
        let origin = |start: u32| {
            let mut found = BTreeSet::new();
            let mut seen = BTreeSet::from([start]);
            let mut work = vec![start];
            while let Some(node) = work.pop() {
                if self.clashes.contains_key(&node) {
                    found.insert(Origin::Conflict);
                    continue;
                }
                let mut follow = |from: u32| {
                    if !typed(from) && seen.insert(from) {
                        work.push(from);
                    }
                };
                for rule in &sources[node as usize] {
                    match rule {
                        Dense::All(_, from) => {
                            for source in from {
                                match source {
                                    Some((from, _)) => follow(*from),
                                    None => drop(found.insert(Origin::Computed)),
                                }
                            }
                        }
                        Dense::Same(from, _) => {
                            let called = sources[*from as usize].iter().any(
                                |rule| matches!(rule, Dense::All(_, from) if !from.is_empty()),
                            );
                            found.insert(match nodes[*from as usize] {
                                _ if self.clashes.contains_key(from) => Origin::Conflict,
                                Node::Register(..) | Node::Stack(..) if called => Origin::Argument,
                                Node::Register(..) | Node::Stack(..) => Origin::Entry,
                                Node::Result(..) => Origin::Result,
                                Node::Global(_) => Origin::Global,
                                Node::Local(..) => Origin::Computed,
                                Node::Base(_) | Node::Start(_) => {
                                    follow(*from);
                                    continue;
                                }
                            });
                        }
                        Dense::Field(from, ..) => {
                            found.insert(if typed(*from) {
                                Origin::Field
                            } else {
                                Origin::Load
                            });
                        }
                        Dense::Element(from, ..) if typed(*from) => {
                            found.insert(Origin::Element);
                        }
                        Dense::Element(from, ..) => follow(*from),
                        Dense::Indexed(..) => drop(found.insert(Origin::Table)),
                        Dense::Use(..) | Dense::Within(..) => {}
                    }
                }
            }
            found.first().copied().unwrap_or(Origin::Nothing)
        };
        (nodes.iter().enumerate())
            .filter(|(at, _)| self.facts[*at].is_none())
            .filter_map(|(at, node)| match node {
                Node::Base(base) => Some((*base, origin(at as u32))),
                _ => None,
            })
            .collect()
    }

    /// Walk back from each untyped address, through calls and untyped records
    /// too, to the nearest place that nothing gives a type.
    fn roots(&self, rules: &[Dense], nodes: &[Node], accessed: &[u32]) -> BTreeMap<Base, String> {
        let mut sources = vec![Vec::new(); nodes.len()];
        for rule in rules {
            if let Dense::All(to, _)
            | Dense::Same(_, to)
            | Dense::Field(.., to)
            | Dense::Element(.., to)
            | Dense::Indexed(.., to) = rule
            {
                sources[*to as usize].push(rule);
            }
        }
        let name = |node: u32| {
            let (ty, _) = self.facts[node as usize]?;
            let (record, start) = self.place(ty);
            Some((self.names[record as usize].as_str(), start))
        };
        let root = |start: u32| {
            let mut seen = BTreeSet::from([start]);
            // The last call result on the way here is where the callee shows.
            let mut work = std::collections::VecDeque::from([(start, None)]);
            while let Some((node, via)) = work.pop_front() {
                let place = nodes[node as usize];
                if self.clashes.contains_key(&node) {
                    return format!("conflict at {}", place.describe());
                }
                let mut next = Vec::new();
                for rule in &sources[node as usize] {
                    match rule {
                        Dense::All(_, from) if from.is_empty() => {}
                        Dense::All(_, from) => {
                            let known = from.iter().flatten().map(|s| s.0);
                            next.extend(known.filter(|n| name(*n).is_none()));
                            if next.is_empty() && from.contains(&None) {
                                return format!("computed at {}", place.describe());
                            }
                        }
                        Dense::Field(from, offset, _) => match name(*from) {
                            Some((ty, start)) => {
                                return format!("field {ty}+{}", start.wrapping_add(*offset));
                            }
                            None => next.push(*from),
                        },
                        Dense::Element(from, offset, step, _) => match name(*from) {
                            Some((ty, start)) => {
                                let at = start.wrapping_add(*offset);
                                return format!("stride {step} in {ty}+{at}");
                            }
                            None => next.push(*from),
                        },
                        Dense::Same(from, _) => next.push(*from),
                        Dense::Indexed(at, step, _) => {
                            return format!("table {at:08x} stride {step}");
                        }
                        Dense::Use(..) | Dense::Within(..) => {}
                    }
                }
                let via = match place {
                    Node::Result(..) => via.or(Some(place)),
                    _ => via,
                };
                if next.is_empty() {
                    let through = via.filter(|via| *via != place);
                    let through =
                        through.map_or(String::new(), |v| format!(" through {}", v.describe()));
                    return match place {
                        Node::Base(b) => {
                            let why = match self.lost.get(&b) {
                                Some(Some(at)) => format!("frame word {at} lost"),
                                Some(None) => "address unknown".into(),
                                None => "no source".into(),
                            };
                            format!("{why} at {}{through}", place.describe())
                        }
                        Node::Register(..) | Node::Stack(..) => {
                            format!("no caller, {}", place.describe())
                        }
                        _ => place.describe(),
                    };
                }
                let next = next.into_iter().filter(|n| seen.insert(*n));
                work.extend(next.map(|n| (n, via)));
            }
            "cycle".into()
        };
        (accessed.iter())
            .filter(|n| self.facts[**n as usize].is_none())
            .filter_map(|&n| match nodes[n as usize] {
                Node::Base(base) => Some((base, root(n))),
                _ => None,
            })
            .collect()
    }

    /// Nodes that an access gets its address from. With `own`, only those
    /// that the function of the access reads itself.
    fn addressed(rules: &[Dense], mut work: Vec<u32>, count: usize, own: bool) -> Vec<bool> {
        let mut from = vec![Vec::new(); count];
        for rule in rules {
            if own && !matches!(rule, Dense::All(..) | Dense::Element(..)) {
                continue;
            }
            match rule {
                Dense::All(to, sources) => {
                    from[*to as usize].extend(sources.iter().flatten().map(|s| s.0));
                }
                Dense::Same(source, to)
                | Dense::Field(source, _, to)
                | Dense::Element(source, .., to) => from[*to as usize].push(*source),
                // This is evidence about the second, not a way to get there.
                Dense::Use(..) | Dense::Indexed(..) | Dense::Within(..) => {}
            }
        }
        let mut found = vec![false; count];
        while let Some(node) = work.pop() {
            if !std::mem::replace(&mut found[node as usize], true) {
                work.extend(&from[node as usize]);
            }
        }
        found
    }

    fn trace(&mut self, rules: &[Dense], nodes: &[Node], accessed: Vec<u32>) -> Trace {
        let addressed = Self::addressed(rules, accessed.clone(), nodes.len(), false);
        // A value that only another function follows can be a number here.
        let followed = Self::addressed(rules, accessed.clone(), nodes.len(), true);
        let mut trace = Trace::default();
        let mut reaching = BTreeMap::<u32, BTreeMap<u32, u32>>::new();
        for rule in rules {
            let (Dense::All(to, _)
            | Dense::Use(_, to)
            | Dense::Same(_, to)
            | Dense::Field(.., to)
            | Dense::Element(.., to)
            | Dense::Indexed(.., to)
            | Dense::Within(.., to)) = *rule;
            for (from, ty) in self.given(rule) {
                reaching.entry(to).or_default().entry(ty).or_insert(from);
            }
        }
        for (&to, types) in &mut reaching {
            // A declared type is a source of its own.
            if self.fixed[to as usize]
                && let Some((ty, _)) = self.facts[to as usize]
            {
                types.insert(ty, to);
            }
            let all: Vec<u32> = types.keys().copied().collect();
            types.retain(|ty, _| {
                !self.loose(*ty) || !all.iter().any(|more| self.yields(*ty, *more))
            });
            let (weak, named): (Vec<u32>, Vec<u32>) =
                types.keys().partition(|ty| self.weak[**ty as usize]);
            for (n, &one) in weak.iter().enumerate() {
                for &other in weak[n + 1..].iter().chain(&named) {
                    self.meet(one, other);
                }
            }
            types.retain(|ty, _| !self.weak[*ty as usize]);
            let Some((&a, &x)) = types.first_key_value() else {
                continue;
            };
            let record = self.place(a).0;
            let other = types.iter().map(|(ty, from)| (*ty, *from));
            let other: Vec<_> = other
                .filter(|(ty, _)| self.place(*ty).0 != record)
                .collect();
            let other = (other.into_iter()).find(|(ty, _)| self.shared(a, *ty).is_none());
            if let Some((b, y)) = other {
                self.clash(rules, nodes, to, [(x, a), (y, b)]);
            }
        }
        for rule in rules {
            if let Dense::Same(from, to) = *rule
                && followed[to as usize]
                && let Node::Global(at) = nodes[from as usize]
                && self.facts[from as usize].is_none()
                && !self.clashes.contains_key(&from)
            {
                trace.holes.insert((String::new(), at));
            }
            if let Dense::Field(from, offset, to) = *rule
                && followed[to as usize]
                && self.facts[to as usize].is_none()
                && !self.clashes.contains_key(&to)
                && let Some((ty, _)) = self.facts[from as usize]
                && !private(&self.names[ty as usize])
            {
                let (record, start) = self.place(ty);
                let record = self.names[record as usize].clone();
                (trace.holes).insert((record, start.wrapping_add(offset)));
            }
        }
        trace.meetings = (std::mem::take(&mut self.meetings).into_iter())
            .map(|(a, b)| {
                (
                    self.names[a as usize].clone(),
                    self.names[b as usize].clone(),
                )
            })
            .collect();
        trace.origins = self.origins(rules, nodes);
        trace.roots = self.roots(rules, nodes, &accessed);
        for (to, row) in std::mem::take(&mut self.clashes) {
            if let (Node::Base(base), None) = (nodes[to as usize], self.facts[to as usize]) {
                trace.clashes.insert(base);
            }
            trace.conflicts.push((row, addressed[to as usize]));
        }
        trace.conflicts.sort();
        for (at, node) in nodes.iter().enumerate() {
            if let Node::Local(id, at_frame) = *node
                && let Some((ty, _)) = self.facts[at]
                && let name = self.names[ty as usize].as_str()
                && let Some(size) = self.table.apart(name)
                && !self.weak[ty as usize]
            {
                trace.locals.entry(id).or_default().push(Local {
                    at: at_frame,
                    size,
                    ty: name.to_owned(),
                });
            }
            if let Node::Register(function, _) | Node::Stack(function, _) = *node
                && let Some((ty, _)) = self.facts[at]
                && let name = &self.names[ty as usize]
                && !(self.weak[ty as usize] || private(name) || self.interior.contains_key(&ty))
                && !crate::owners::placeholder(name)
                // The function has to read it.
                && !self.dependents[at].is_empty()
            {
                let input = match *node {
                    Node::Register(_, i) => crate::signatures::REGISTERS[i].to_lowercase(),
                    Node::Stack(_, n) => format!("arg_{n}"),
                    _ => unreachable!("checked above"),
                };
                let rule = match self.why[at].map(|n| &rules[n as usize]) {
                    None if self.listed.contains(&(at as u32)) => "listed",
                    None => "chosen",
                    // The symbol or a callee shows it.
                    Some(Dense::Use(..)) => "use",
                    Some(_) => "callers",
                };
                trace.parameters.push(crate::owners::Input {
                    function,
                    input,
                    ty: name.clone(),
                    rule,
                });
            }
            let Node::Base(base) = node else { continue };
            if self.facts[at].is_none() {
                if let Some(&(record, offset, step)) = self.strides.get(&(at as u32)) {
                    let record = self.names[record as usize].clone();
                    trace.strides.insert(*base, (record, offset, step));
                }
                continue;
            }
            let rule = match self.why[at].map(|n| &rules[n as usize]) {
                None => "declared",
                Some(Dense::All(..)) => "join",
                Some(Dense::Use(from, _)) => match nodes[*from as usize] {
                    Node::Register(..) | Node::Stack(..) => "parameter",
                    _ => "use",
                },
                Some(Dense::Field(from, ..))
                    if self.chosen.contains_key(from)
                        && self.names[self.facts[at].unwrap().0 as usize] != "TagPayload" =>
                {
                    "ref-group"
                }
                Some(Dense::Field(..)) => "field",
                Some(Dense::Element(..)) => "element",
                Some(Dense::Within(..)) => "offset",
                Some(Dense::Indexed(..)) => "global",
                Some(Dense::Same(from, _)) if self.settled.contains(from) => "chosen",
                Some(Dense::Same(from, _)) if self.listed.contains(from) => "listed",
                Some(Dense::Same(from, _)) => match nodes[*from as usize] {
                    Node::Register(..) | Node::Stack(..) => "argument",
                    Node::Result(..) => "result",
                    Node::Global(_) => "global",
                    Node::Local(..) => "local",
                    Node::Base(_) | Node::Start(_) => "join",
                },
            };
            trace.rules.insert(*base, rule);
            let (ty, _) = self.facts[at].expect("checked above");
            if private(&self.names[ty as usize]) {
                if self.names[ty as usize] == FRAME_TYPE {
                    trace.frames.insert(*base);
                }
                trace.rules.remove(base);
                continue;
            }
            if let Some(&(record, offset)) = self.interior.get(&ty) {
                let record = self.names[record as usize].clone();
                trace.interior.insert(*base, (record, offset));
            }
        }
        trace
    }
}

/// What constant propagation knows of a word.
#[derive(Clone, Copy, PartialEq)]
enum Held {
    /// Nothing has arrived yet.
    Nothing,
    /// The header of the array in a global.
    Header(u32),
    /// The first element of the array in a global.
    Elements(u32),
    Other,
}

impl Held {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Held::Nothing, one) | (one, Held::Nothing) => one,
            (a, b) if a == b => a,
            _ => Held::Other,
        }
    }
}

/// Words that point to the elements of an array in a known global, with the
/// global. Only a value that can be nothing else counts. This reads the words
/// before recovery puts the ones that share a callee together, since a helper
/// that takes any array would mix them all.
fn elements(table: &Table, rules: &[Rule]) -> BTreeMap<Base, u32> {
    let Some(data) = table.array_data().filter(|_| !table.arrays().is_empty()) else {
        return BTreeMap::new();
    };
    let target = |rule: &Rule| match rule {
        Rule::All(to, _) => Some(*to),
        Rule::Same(_, to)
        | Rule::Field(.., to)
        | Rule::Element(.., to)
        | Rule::Indexed(.., to)
        | Rule::Counted(.., to)
        | Rule::Within(.., to) => Some(Node::Base(*to)),
        Rule::Use(..) | Rule::Chosen(..) => None,
    };
    let known = |node: &Node| match node {
        Node::Global(at) if table.arrays().contains_key(at) => Some(Held::Header(*at)),
        _ => None,
    };
    let mut held: HashMap<Node, Held> = (rules.iter().filter_map(target))
        .map(|node| (node, known(&node).unwrap_or(Held::Nothing)))
        .collect();
    // A word that no rule gives a value can be anything.
    let get = |held: &HashMap<Node, Held>, node: Node| {
        let found = held.get(&node).copied().or_else(|| known(&node));
        found.unwrap_or(Held::Other)
    };
    loop {
        let mut changed = false;
        for rule in rules {
            let Some(to) = target(rule).filter(|to| known(to).is_none()) else {
                continue;
            };
            let old = held[&to];
            if old == Held::Other {
                continue;
            }
            let found = match rule {
                Rule::Same(from, _) => get(&held, *from),
                Rule::All(_, from) => {
                    let mut from = from.iter().filter(|s| **s != Source::Null).peekable();
                    match from.peek() {
                        None => Held::Other,
                        Some(_) => from.fold(Held::Nothing, |all, source| {
                            all.meet(match source {
                                Source::At(b, 0) => get(&held, Node::Base(*b)),
                                _ => Held::Other,
                            })
                        }),
                    }
                }
                Rule::Field(from, offset, _) if *offset == data => {
                    match get(&held, Node::Base(*from)) {
                        Held::Header(at) => Held::Elements(at),
                        Held::Nothing => Held::Nothing,
                        _ => Held::Other,
                    }
                }
                _ => Held::Other,
            };
            let new = old.meet(found);
            if new != old {
                held.insert(to, new);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (held.into_iter())
        .filter_map(|(node, held)| match (node, held) {
            (Node::Base(base), Held::Elements(at)) => Some((base, at)),
            _ => None,
        })
        .collect()
}

impl Flow {
    /// Types reached from the seeds in `types`, for every base.
    pub fn solve(
        mut self,
        table: &Table,
        types: &BTreeMap<Base, String>,
        accessed: &BTreeMap<Base, u32>,
        mut root: impl FnMut(Base) -> Base,
    ) -> (Vec<(Base, String)>, Trace) {
        for (node, from) in std::mem::take(&mut self.arriving) {
            self.rules.push(Rule::All(node, from));
            if let Node::Register(id, i) = node {
                self.link(node, Base(id, i));
            }
        }
        // Words that recovery put together must agree on the element.
        let mut elements = BTreeMap::<Base, Option<&str>>::new();
        for (base, at) in self::elements(table, &self.rules) {
            let ty = table.arrays()[&at].as_str();
            (elements.entry(root(base)))
                .and_modify(|t| *t = t.filter(|t| *t == ty))
                .or_insert(Some(ty));
        }
        let elements: BTreeMap<_, _> = (elements.into_iter())
            .filter_map(|(base, ty)| Some((base, ty?)))
            .collect();
        let placed: Vec<_> = (std::mem::take(&mut self.placed).into_iter())
            .map(&mut root)
            .collect();
        let lost = (std::mem::take(&mut self.lost).into_iter())
            .map(|(base, at)| (root(base), at))
            .collect();
        let mut index = HashMap::<Node, u32>::new();
        let mut nodes = Vec::new();
        let mut dense = |node: Node| {
            let node = match node {
                Node::Base(b) => Node::Base(root(b)),
                node => node,
            };
            *index.entry(node).or_insert_with(|| {
                nodes.push(node);
                nodes.len() as u32 - 1
            })
        };
        let ways = std::mem::take(&mut self.ways);
        let places: HashMap<Node, u32> = (ways.iter().flatten().flatten())
            .map(|(node, _)| (*node, dense(*node)))
            .collect();
        let header = table.array_data().zip(table.array_step());
        let mut chosen = HashMap::new();
        let mut rules: Vec<Dense> = self
            .rules
            .into_iter()
            .filter_map(|rule| match rule {
                Rule::Chosen(entry, word) => {
                    chosen.insert(dense(Node::Base(entry)), dense(Node::Base(word)));
                    None
                }
                rule => Some(rule),
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|rule| match rule {
                Rule::Chosen(..) => unreachable!(),
                Rule::All(to, from) => Dense::All(
                    dense(to),
                    from.into_iter()
                        .filter(|s| *s != Source::Null)
                        .map(|s| match s {
                            Source::At(b, offset) => Some((dense(Node::Base(b)), offset)),
                            _ => None,
                        })
                        .collect(),
                ),
                Rule::Within(whole, holder, offset, to) => Dense::Within(
                    dense(Node::Base(whole)),
                    dense(holder),
                    offset,
                    dense(Node::Base(to)),
                ),
                Rule::Use(from, to) => Dense::Use(dense(from), dense(to)),
                Rule::Same(from, to) => Dense::Same(dense(from), dense(Node::Base(to))),
                Rule::Field(b, offset, to) => {
                    Dense::Field(dense(Node::Base(b)), offset, dense(Node::Base(to)))
                }
                Rule::Indexed(at, step, to) => Dense::Indexed(at, step, dense(Node::Base(to))),
                // Only a declared header says that the two words are the
                // elements and the size of each. Any element will do then.
                Rule::Counted(first, data, size, to) if header == Some((data, size)) => {
                    Dense::Element(dense(Node::Base(first)), 0, 0, dense(Node::Base(to)))
                }
                Rule::Counted(.., to) => Dense::All(dense(Node::Base(to)), vec![None]),
                Rule::Element(b, offset, step, to) => {
                    Dense::Element(dense(Node::Base(b)), offset, step, dense(Node::Base(to)))
                }
            })
            .collect();
        let accessed: BTreeMap<_, _> = {
            let mut ends = BTreeMap::new();
            for (&base, &end) in accessed {
                let held = ends.entry(dense(Node::Base(base))).or_insert(0);
                *held = end.max(*held);
            }
            ends
        };
        // A pointer to anything says nothing about what it points to.
        let seeds: Vec<_> = types
            .iter()
            .filter(|(_, ty)| *ty != "GuestPointer")
            .map(|(&b, ty)| (Node::Base(b), ty.as_str()))
            .chain(
                table
                    .global_pointers()
                    .map(|(at, ty)| (Node::Global(at), ty)),
            )
            .chain(
                table
                    .array_headers()
                    .map(|at| (Node::Global(at), "DataArray")),
            )
            .chain(elements.iter().map(|(b, ty)| (Node::Base(*b), *ty)))
            .chain((table.parameters()).map(|(id, place, ty)| (Node::parameter(id, place), ty)))
            .chain([(Node::Base(FRAME), FRAME_TYPE)])
            .map(|(node, ty)| (dense(node), ty, true))
            .collect();
        let listed = (table.parameters())
            .map(|(id, place, _)| dense(Node::parameter(id, place)))
            .collect();
        // What the code returns can speak against a symbol.
        let declared: Vec<_> = (self.declared.iter())
            .map(|(&id, ty)| (dense(Node::Result(id, 0)), ty.as_str(), false))
            .collect();
        follow_walks(&mut rules, &mut nodes);
        let count = nodes.len();
        let ends = ends(&rules, &accessed, count);
        let accessed = accessed.into_keys().collect();
        let mut solver = Solver {
            table,
            lost,
            names: Vec::new(),
            interior: HashMap::new(),
            strides: HashMap::new(),
            ids: HashMap::new(),
            facts: Vec::new(),
            fixed: vec![false; count],
            blocked: vec![false; count],
            why: vec![None; count],
            clashes: BTreeMap::new(),
            weak: Vec::new(),
            torn: vec![false; count],
            meetings: BTreeSet::new(),
            open: nodes
                .iter()
                .map(|n| match n {
                    Node::Register(..) | Node::Stack(..) => !self.closed.contains(n),
                    Node::Result(..) => true,
                    _ => false,
                })
                .collect(),
            chosen,
            dependents: vec![Vec::new(); count],
            ends,
            members: table.members(),
            settled: BTreeSet::new(),
            listed,
        };
        for (n, rule) in rules.iter().enumerate() {
            let mut on = |node: u32| solver.dependents[node as usize].push(n as u32);
            match rule {
                Dense::All(_, from) => from.iter().flatten().for_each(|s| on(s.0)),
                Dense::Use(from, _)
                | Dense::Same(from, _)
                | Dense::Field(from, ..)
                | Dense::Element(from, ..) => {
                    on(*from);
                }
                Dense::Within(whole, holder, ..) => {
                    on(*whole);
                    on(*holder);
                }
                Dense::Indexed(..) => {}
            }
        }
        for (n, rule) in rules.iter().enumerate() {
            if let Dense::Field(from, ..) = rule
                && let Some(&word) = solver.chosen.get(from)
            {
                solver.dependents[word as usize].push(n as u32);
            }
        }
        let mut start = vec![None; count];
        for (node, ty, sure) in seeds.into_iter().chain(declared) {
            let ty = solver.name(ty);
            start[node as usize] = Some((ty, true));
            solver.fixed[node as usize] = sure && !solver.weak[ty as usize];
        }
        let mut settled = BTreeSet::new();
        loop {
            // Blocking a node leaves facts that came from it, so start again
            // until a round blocks nothing.
            let stopped = |s: &Solver| {
                let both = s.blocked.iter().zip(&s.torn);
                both.map(|(b, t)| usize::from(*b) + usize::from(*t))
                    .sum::<usize>()
            };
            let before = stopped(&solver);
            solver.facts.clone_from(&start);
            for (fact, blocked) in solver.facts.iter_mut().zip(&solver.blocked) {
                *fact = fact.filter(|_| !blocked);
            }
            solver.why.fill(None);
            solver.strides.clear();
            solver.propagate(&rules, &nodes);
            for rule in &rules {
                let Dense::All(to, from) = rule else { continue };
                let at = *to as usize;
                let Some((ty, direct)) = solver.facts[at] else {
                    continue;
                };
                if solver.fixed[at] || direct {
                    continue;
                }
                let closed =
                    !solver.open[at] && matches!(nodes[at], Node::Register(..) | Node::Stack(..));
                let agrees = from.iter().all(|s| {
                    let fact = s.and_then(|(node, _)| solver.facts[node as usize]);
                    let held = s.and_then(|(node, offset)| solver.moved(node, offset));
                    let held = held.or(fact.map(|_| u32::MAX));
                    if let Some((held, _)) = fact
                        && solver.loose(held)
                        && solver.yields(held, ty)
                    {
                        return !closed;
                    }
                    // A record without a name is no evidence against one.
                    let yields = fact.is_some_and(|(held, _)| solver.weak[held as usize]);
                    match held.filter(|held| *held == ty || !yields) {
                        Some(u32::MAX) => false,
                        Some(held) => solver.shared(held, ty) == Some(ty),
                        // Callers without a type do not speak against one.
                        None => {
                            solver.open[at]
                                && s.is_none_or(|(n, _)| !solver.clashes.contains_key(&n))
                        }
                    }
                });
                if !agrees && solver.weak[ty as usize] {
                    solver.torn[at] = true;
                } else if !agrees {
                    let given = solver.given(rule);
                    if let Some(other) =
                        (given.iter()).find(|g| g.1 != ty && !solver.yields(g.1, ty))
                        && let Some(one) = given.iter().find(|g| g.1 == ty)
                    {
                        solver.clash(&rules, &nodes, *to, [*one, *other]);
                    }
                    solver.blocked[at] = true;
                }
            }
            if stopped(&solver) == before
                && !solver.arrange(&ways, &places, &mut settled, &mut start)
            {
                break;
            }
        }
        solver.settled = settled;
        let mut trace = solver.trace(&rules, &nodes, accessed);
        for base in elements.keys() {
            trace.rules.insert(*base, "array");
        }
        for base in placed {
            if let Some(rule) = trace
                .rules
                .get_mut(&base)
                .filter(|rule| **rule == "declared")
            {
                *rule = "placed";
            }
        }
        let types = nodes
            .iter()
            .zip(&solver.facts)
            .filter_map(|(node, fact)| match (node, fact) {
                (Node::Base(b), Some((ty, _))) if !solver.interior.contains_key(ty) => {
                    let name = &solver.names[*ty as usize];
                    (!private(name)).then(|| (*b, name.clone()))
                }
                _ => None,
            })
            .collect();
        (types, trace)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_call_through_the_host_does_not_read_a_shorter_result_list_by_place() {
        let mut flow = Flow::default();
        // It changes EAX, ECX and EDX, and returns only those.
        flow.kept.insert(0x1020, vec![None, None, Some(6)]);
        let saved: Vec<_> = (0..7).map(|n| flow.same(Some(0x1020), n, 7)).collect();
        assert_eq!(
            saved,
            [None, None, None, Some(3), Some(5), Some(6), Some(7)]
        );
        // A linked call has the same list.
        assert_eq!(flow.same(Some(0x1020), 2, 3), Some(6));
        let arguments: Vec<_> = (0..8).map(Value::Slot).collect();
        let get = |v| match v {
            Value::Slot(i) => Known::new(Some(site(Base(0x1000, i), i))),
            Value::Literal(..) => Known::new(None),
        };
        let target = Value::Literal(Type::U32, 0x1020);
        let results = flow.call(target, &arguments, 7, None, get, &mut Spills::new(), 8);
        let known: Vec<_> = results.iter().map(|k| k.site.is_some()).collect();
        assert_eq!(known, [true, false, false, true, true, true, true]);
        assert!(!flow.arriving.contains_key(&Node::Result(0x1020, 1)));
    }
}
