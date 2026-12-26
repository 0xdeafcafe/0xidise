//! Work out which guest type each address leads to. Facts from outside the
//! program seed a few values. Copies, spills, calls and pointer fields carry
//! them through every body in the batch, to a fixed point.
//!
//! Types move two ways. A value keeps the type of whatever it was copied from,
//! and takes the type its users demand. Only demands travel back to callers, so
//! a helper that accepts anything cannot join the types of its callers.
use super::{validate::Plan, views::Base, widen, *};
use crate::facts::{Field, Layouts};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

/// Slot in the lifter's register order holding the stack pointer.
const STACK: usize = 4;
/// A constant this large is an address, not the offset of a field.
const FAR: u32 = 0x1_0000;

/// Known types of values at function boundaries, whatever supplied them.
#[derive(Clone, Debug, Default)]
pub(super) struct Seeds {
    /// Type an incoming register points to.
    pub registers: BTreeMap<(u32, usize), String>,
    /// Type a stack argument points to, counting words from one.
    pub words: BTreeMap<(u32, u32), String>,
    pub results: BTreeMap<u32, String>,
    /// Types without fields of their own, such as a string.
    pub scalars: BTreeSet<String>,
    /// Name in the program of each type above.
    pub paths: BTreeMap<String, String>,
    pub layouts: Layouts,
}

pub(super) type Var = usize;

/// What an address is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Word {
    /// A value plus a constant.
    At(Var, u32),
    /// Distance from the entry stack pointer, if constant.
    Frame(Option<i32>),
    Literal(u32),
    /// An index times a stride of at least two, plus a constant. Without an
    /// index, all that is known is that the stride divides the first part.
    Times(Option<Var>, u32, u32),
    /// A value plus something computed.
    Element,
    /// Relative to a constant address.
    Image,
    Other,
}
use Word::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Origin {
    Register(u32, usize),
    Argument(u32, u32),
    Load(u32, usize),
    /// One of several values, by where paths meet.
    Merge(u32),
    /// A number worked out here, such as an index.
    Number(u32),
    Result(u32, usize),
    /// What one call returned.
    Outside(u32),
    Global(u32),
    Field(usize, u32),
}

/// Type and distance from its start.
type Spot = (usize, u32);

#[derive(Clone, Copy, Debug)]
struct Fact {
    spot: Spot,
    /// Value it came from, and whether that value's users demanded it.
    from: Option<(Var, bool)>,
}

#[derive(Clone, Copy)]
enum Edge {
    /// The second value is a copy of the first plus a constant.
    Copy((Var, u32), Var),
    /// An element some multiple of the stride past the first value.
    Element((Var, u32), u32, Var),
    /// What a call returned. Its use says nothing about other callers.
    Return((Var, u32), Var),
    Load((Var, u32), Var),
    Store((Var, u32), (Var, u32)),
}

struct Site {
    function: u32,
    address: Word,
    width: u32,
    store: bool,
}

type Slots = BTreeMap<i32, Word>;

struct Loop {
    values: Vec<Option<Var>>,
    slots: BTreeMap<i32, Var>,
    /// Everything that reaches each value, from outside and from below.
    from: BTreeMap<Var, Vec<Word>>,
}

#[derive(Default)]
struct Graph {
    origins: Vec<Origin>,
    index: HashMap<Origin, Var>,
    edges: Vec<Edge>,
    sites: Vec<Site>,
    loads: Vec<(Base, Word)>,
    /// Values that can also come from somewhere unknown.
    open: BTreeSet<Var>,
    /// Loop values that turned out never to change.
    alias: HashMap<Var, Var>,
    /// Pointers that step through an array, with each step. Zero is unknown.
    walks: BTreeMap<Var, BTreeSet<u32>>,
    /// Address of every access in each body.
    addresses: BTreeMap<u32, Vec<(Word, u32, bool)>>,
    /// Stack pointer at every call in each body.
    calls: BTreeMap<u32, Vec<Option<i32>>>,
    summaries: HashMap<u32, Vec<Word>>,
    inputs: HashMap<u32, usize>,
}

impl Graph {
    fn var(&mut self, origin: Origin) -> Var {
        *self.index.entry(origin).or_insert_with(|| {
            self.origins.push(origin);
            self.origins.len() - 1
        })
    }

    fn fresh(&mut self, function: u32) -> Var {
        self.origins.push(Origin::Merge(function));
        self.origins.len() - 1
    }

    /// Let a value reach another place that holds one.
    fn pass(&mut self, value: Word, to: Var) {
        match self.settled(value) {
            At(v, 0) if v == to => {}
            At(v, delta) => self.edges.push(Edge::Copy((v, delta), to)),
            // Null fits every type.
            Literal(0) => {}
            _ => {
                self.open.insert(to);
            }
        }
    }

    fn settled(&self, mut value: Word) -> Word {
        while let At(v, delta) = value
            && let Some(&same) = self.alias.get(&v)
        {
            value = At(same, delta);
        }
        value
    }

    /// Work out what one loop does to each value it carries.
    fn close(&mut self, from: BTreeMap<Var, Vec<Word>>) {
        // A saved register that comes back untouched is still that register.
        loop {
            let mut changed = false;
            for (&var, words) in &from {
                if self.alias.contains_key(&var) {
                    continue;
                }
                let mut words = words
                    .iter()
                    .map(|&w| self.settled(w))
                    .filter(|&w| w != At(var, 0));
                if let Some(At(v, 0)) = words.next()
                    && words.all(|w| w == At(v, 0))
                {
                    self.alias.insert(var, v);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (var, words) in from {
            if self.alias.contains_key(&var) {
                let At(same, _) = self.settled(At(var, 0)) else {
                    unreachable!()
                };
                self.edges.push(Edge::Copy((same, 0), var));
                continue;
            }
            for word in words {
                match self.settled(word) {
                    At(v, delta) if v == var && delta != 0 => {
                        let step = (delta as i32).unsigned_abs();
                        self.walks.entry(var).or_default().insert(step);
                    }
                    Element => {
                        self.walks.entry(var).or_default().insert(0);
                    }
                    word => self.pass(word, var),
                }
            }
        }
    }

    fn merge(&mut self, function: u32, a: Word, b: Word) -> Word {
        if a == b {
            return a;
        }
        match (a, b) {
            (Frame(_), _) | (_, Frame(_)) => Frame(None),
            // Null beside a pointer is still a pointer.
            (At(..), Literal(0)) => a,
            (Literal(0), At(..)) => b,
            (Element, _) | (_, Element) => Element,
            (Image, _) | (_, Image) => Image,
            (At(..), _) | (_, At(..)) => {
                let to = self.fresh(function);
                self.pass(a, to);
                self.pass(b, to);
                At(to, 0)
            }
            _ => Other,
        }
    }
}

/// Multiply by a constant, keeping track of the stride.
fn times(a: Word, n: u32) -> Word {
    match a {
        Literal(a) => Literal(a.wrapping_mul(n)),
        _ if n == 0 => Literal(0),
        _ if n == 1 => a,
        At(v, c) => Times(Some(v), n, c.wrapping_mul(n)),
        Times(v, k, c) => match k.checked_mul(n) {
            Some(k) => Times(v, k, c.wrapping_mul(n)),
            None => Other,
        },
        Element | Other => Times(None, n, 0),
        Frame(_) | Image => Other,
    }
}

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// Add two multiples. Lifted code builds `i * 72` from shifts and sums.
fn combine(a: (Option<Var>, u32, u32), b: (Option<Var>, u32, u32), subtract: bool) -> Word {
    let turn = |n: u32| if subtract { n.wrapping_neg() } else { n };
    let c = a.2.wrapping_add(turn(b.2));
    if a.0.is_some() && a.0 == b.0 {
        let k = a.1.wrapping_add(turn(b.1)) as i32;
        return match k.unsigned_abs() {
            0 => Literal(c),
            1 if k == 1 => At(a.0.unwrap(), c),
            1 => Other,
            k => Times(a.0, k, c),
        };
    }
    match gcd(a.1, b.1) {
        1 => Other,
        k => Times(None, k, c),
    }
}

fn add(a: Word, b: Word, subtract: bool) -> Word {
    let turn = |n: u32| if subtract { n.wrapping_neg() } else { n };
    let far = |n: u32| (n as i32).unsigned_abs() >= FAR;
    match (a, b) {
        (Literal(a), Literal(b)) => Literal(a.wrapping_add(turn(b))),
        (Frame(at), Literal(n)) => Frame(at.map(|at| at.wrapping_add(turn(n) as i32))),
        (Frame(_), Frame(_)) if subtract => Other,
        (Frame(_), _) => Frame(None),
        (Times(v, k, c), Literal(n)) if !far(n) => Times(v, k, c.wrapping_add(turn(n))),
        (Times(..), Times(..)) => {
            let (Times(v, k, c), Times(w, j, d)) = (a, b) else {
                unreachable!()
            };
            combine((v, k, c), (w, j, d), subtract)
        }
        (Times(v, k, c), At(w, d)) | (At(w, d), Times(v, k, c)) if v == Some(w) => {
            let (times, one) = ((v, k, c), (v, 1, d));
            if matches!(a, At(..)) {
                combine(one, times, subtract)
            } else {
                combine(times, one, subtract)
            }
        }
        (At(..) | Element | Other | Times(..), Literal(n)) if far(n) => Image,
        (At(v, delta), Literal(n)) => At(v, delta.wrapping_add(turn(n))),
        (Element, Literal(_)) => Element,
        (Image, _) => Image,
        (Literal(_) | At(..), Frame(_)) | (Literal(_), _) if !subtract => add(b, a, false),
        (_, Frame(_)) if !subtract => Frame(None),
        (_, Image) if !subtract => Image,
        (At(..) | Element, _) => Element,
        (_, At(..) | Element) if !subtract => Element,
        _ => Other,
    }
}

/// True if every back edge of this loop leaves the value in `slot` alone.
fn constant(body: &Block, slot: usize, index: usize) -> bool {
    let mut work = vec![body];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Continue(values) if values[index] != Value::Slot(slot) => return false,
            // An inner loop has its own back edges.
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
    true
}

struct Scan<'a> {
    graph: &'a mut Graph,
    id: u32,
    /// Next load, numbered like [views::recover] does.
    next: usize,
    loops: Vec<Loop>,
    returns: Option<Vec<Word>>,
    addresses: Vec<(Word, u32, bool)>,
    calls: Vec<Option<i32>>,
}

impl Scan<'_> {
    /// Add two words. A known pointer plus a multiple is an element.
    fn sum(&mut self, a: Word, b: Word, subtract: bool) -> Word {
        let (base, (index, stride, c)) = match (a, b) {
            (At(v, d), Times(w, k, c)) => {
                ((v, d), (w, k, if subtract { c.wrapping_neg() } else { c }))
            }
            (Times(w, k, c), At(v, d)) if !subtract => ((v, d), (w, k, c)),
            _ => return add(a, b, subtract),
        };
        if index == Some(base.0) {
            return add(a, b, subtract);
        }
        let to = self.graph.fresh(self.id);
        let from = (base.0, base.1.wrapping_add(c));
        self.graph.edges.push(Edge::Element(from, stride, to));
        At(to, 0)
    }

    fn leave(&mut self, values: Vec<Word>) {
        let old = self.returns.take();
        self.returns = Some(match old {
            Some(old) => old
                .into_iter()
                .zip(values)
                .map(|(a, b)| self.graph.merge(self.id, a, b))
                .collect(),
            None => values,
        });
    }

    /// Scan one block and return what its yield passes on.
    fn block(
        &mut self,
        body: &Block,
        outer: &[Word],
        mut slots: Slots,
    ) -> Option<(Vec<Word>, Slots)> {
        let mut scope = outer.to_vec();
        let kind = |v: Value| match v {
            Value::Literal(ty, _) => Some(ty),
            Value::Slot(_) => None,
        };
        let mut widths = HashMap::new();
        for &op in &body.ops {
            let get = |v| match v {
                Value::Slot(i) => scope[i],
                Value::Literal(_, n) => Literal(n as u32),
            };
            let result = match op {
                Op::Load { address, ty } => {
                    let at = get(address);
                    self.access(at, ty.bits() / 8, false);
                    if ty != Type::U32 {
                        scope.push(Other);
                        continue;
                    }
                    let base = Base(self.id, self.next);
                    self.next += 1;
                    let word = self.load(at, base, &mut slots);
                    self.graph.loads.push((base, word));
                    word
                }
                Op::Store { address, value } => {
                    let bytes = match (kind(value), value) {
                        (Some(ty), _) => ty.bits() / 8,
                        (None, Value::Slot(i)) => widths.get(&i).copied().unwrap_or(4),
                        _ => 4,
                    };
                    self.access(get(address), bytes, true);
                    let value = if bytes == 4 { get(value) } else { Other };
                    self.store(get(address), value, &mut slots);
                    continue;
                }
                Op::Wide {
                    address,
                    lane,
                    store,
                    ..
                } => {
                    let at = add(get(address), Literal(4 * u32::from(lane)), false);
                    self.access(at, 4, store.is_some());
                    if let Some(value) = store {
                        self.store(at, get(value), &mut slots);
                        continue;
                    }
                    match at {
                        Frame(Some(at)) => slots.get(&at).copied().unwrap_or(Other),
                        _ => Other,
                    }
                }
                Op::Binary(Binary::Add, a, b) => {
                    let (a, b) = (get(a), get(b));
                    self.sum(a, b, false)
                }
                Op::Binary(Binary::Sub, a, b) if a != b => {
                    let (a, b) = (get(a), get(b));
                    self.sum(a, b, true)
                }
                Op::Binary(Binary::Mul, a, Value::Literal(Type::U32, n))
                | Op::Binary(Binary::Mul, Value::Literal(Type::U32, n), a) => {
                    times(get(a), n as u32)
                }
                Op::Binary(Binary::Shl, a, Value::Literal(_, n)) if n < 32 && kind(a).is_none() => {
                    match a {
                        Value::Slot(i) if widths.contains_key(&i) => Other,
                        _ => times(get(a), 1 << n),
                    }
                }
                // The same index is often scaled twice.
                Op::Binary(Binary::And, ..) if op.produces_value() => self.number(),
                Op::Select { yes, no, .. } => self.graph.merge(self.id, get(yes), get(no)),
                Op::Cast(_, _, ty) => {
                    if ty.bits() < 32 {
                        widths.insert(scope.len(), ty.bits().div_ceil(8));
                    }
                    if ty == Type::U32 {
                        self.number()
                    } else {
                        Other
                    }
                }
                Op::Intrinsic(Intrinsic::Atomic(_, ty), [address, ..]) => {
                    self.access(get(address), ty.bits() / 8, true);
                    Other
                }
                _ if op.produces_value() => Other,
                _ => continue,
            };
            scope.push(result);
        }
        let get = |v: &Value| match *v {
            Value::Slot(i) => scope[i],
            Value::Literal(_, n) => Literal(n as u32),
        };
        match &body.exit {
            Exit::Yield(values) => Some((values.iter().map(get).collect(), slots)),
            Exit::Continue(values) => {
                let values: Vec<_> = values.iter().map(get).collect();
                let now = self.loops.last()?;
                let mut back: Vec<_> = now
                    .values
                    .iter()
                    .zip(values)
                    .filter_map(|(var, value)| Some(((*var)?, value)))
                    .collect();
                back.extend(
                    now.slots
                        .iter()
                        .map(|(at, var)| (*var, slots.get(at).copied().unwrap_or(Other))),
                );
                let now = self.loops.last_mut().unwrap();
                for (var, value) in back {
                    now.from.entry(var).or_default().push(value);
                }
                None
            }
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                self.leave(vec![get(v)]);
                None
            }
            Exit::ReturnMany { values, .. } => {
                self.leave(values.iter().map(get).collect());
                None
            }
            Exit::Branch { yes, no, .. } => {
                let a = self.block(yes, &scope, slots.clone());
                let b = self.block(no, &scope, slots);
                self.meet(a, b)
            }
            Exit::Join { yes, no, next, .. } => {
                let a = self.block(yes, &scope, slots.clone());
                let b = self.block(no, &scope, slots);
                let count = body.exit.child_slots();
                let (mut values, slots) = self.meet(a, b).unwrap_or_default();
                values.resize(count, Other);
                scope.extend(values);
                self.block(next, &scope, slots)
            }
            Exit::Loop { initial, body } => {
                let start = scope.len();
                let mut values = Vec::new();
                let mut from = BTreeMap::new();
                for (i, v) in initial.iter().enumerate() {
                    let value = get(v);
                    values.push(if constant(body, start + i, i) {
                        (value, None)
                    } else {
                        match value {
                            Frame(_) => (Frame(None), None),
                            Element | Image => (value, None),
                            _ => {
                                let var = self.graph.fresh(self.id);
                                from.insert(var, vec![value]);
                                (At(var, 0), Some(var))
                            }
                        }
                    });
                }
                let mut merged = BTreeMap::new();
                for (&at, value) in &mut slots {
                    if matches!(*value, At(..) | Literal(_)) {
                        let var = self.graph.fresh(self.id);
                        from.insert(var, vec![*value]);
                        merged.insert(at, var);
                        *value = At(var, 0);
                    }
                }
                scope.extend(values.iter().map(|v| v.0));
                self.loops.push(Loop {
                    values: values.into_iter().map(|v| v.1).collect(),
                    slots: merged,
                    from,
                });
                let result = self.block(body, &scope, slots);
                let from = self.loops.pop().unwrap().from;
                self.graph.close(from);
                let settle = |value: Word| self.graph.settled(value);
                let result = result.map(|(values, slots)| {
                    let values = values.into_iter().map(settle).collect();
                    let slots = slots.into_iter().map(|(at, v)| (at, settle(v))).collect();
                    (values, slots)
                });
                result
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                let arguments: Vec<_> = arguments.iter().map(get).collect();
                let results = self.call(get(target), &arguments, 1, &mut slots);
                scope.extend(results);
                self.block(next, &scope, slots)
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                let arguments: Vec<_> = arguments.iter().map(get).collect();
                let results = self.call(get(target), &arguments, results.len(), &mut slots);
                scope.extend(results);
                self.block(next, &scope, slots)
            }
            Exit::TailCall {
                target, arguments, ..
            } => {
                let arguments: Vec<_> = arguments.iter().map(get).collect();
                let results = self.call(get(target), &arguments, 1, &mut slots);
                self.leave(results);
                None
            }
        }
    }

    fn meet(
        &mut self,
        a: Option<(Vec<Word>, Slots)>,
        b: Option<(Vec<Word>, Slots)>,
    ) -> Option<(Vec<Word>, Slots)> {
        let ((left, mut slots), (right, others)) = match (a, b) {
            (Some(a), Some(b)) => (a, b),
            (a, b) => return a.or(b),
        };
        let values = left
            .into_iter()
            .zip(right)
            .map(|(a, b)| self.graph.merge(self.id, a, b))
            .collect();
        slots.retain(|at, _| others.contains_key(at));
        for (at, value) in &mut slots {
            *value = self.graph.merge(self.id, *value, others[at]);
        }
        Some((values, slots))
    }

    fn access(&mut self, address: Word, width: u32, store: bool) {
        self.addresses.push((address, width, store));
        if matches!(address, At(..) | Element | Other | Times(..)) {
            self.graph.sites.push(Site {
                function: self.id,
                address,
                width,
                store,
            });
        }
    }

    fn load(&mut self, address: Word, base: Base, slots: &mut Slots) -> Word {
        match address {
            Frame(Some(at)) => {
                if let Some(&known) = slots.get(&at) {
                    return known;
                }
                if at < 4 || at % 4 != 0 {
                    return Other;
                }
                let word = At(self.graph.var(Origin::Argument(self.id, at as u32 / 4)), 0);
                slots.insert(at, word);
                word
            }
            At(v, offset) => {
                let var = self.graph.var(Origin::Load(base.0, base.1));
                self.graph.edges.push(Edge::Load((v, offset), var));
                At(var, 0)
            }
            Literal(at) => {
                let from = self.graph.var(Origin::Global(at));
                let var = self.graph.var(Origin::Load(base.0, base.1));
                self.graph.edges.push(Edge::Copy((from, 0), var));
                At(var, 0)
            }
            Frame(None) => Other,
            Element | Image | Other | Times(..) => {
                At(self.graph.var(Origin::Load(base.0, base.1)), 0)
            }
        }
    }

    fn store(&mut self, address: Word, value: Word, slots: &mut Slots) {
        match (address, value) {
            (Frame(Some(at)), _) => {
                slots.insert(at & !3, value);
            }
            (At(v, offset), At(from, delta)) => {
                self.graph
                    .edges
                    .push(Edge::Store((v, offset), (from, delta)));
            }
            (Literal(at), _) => {
                let to = self.graph.var(Origin::Global(at));
                self.graph.pass(value, to);
            }
            _ => {}
        }
    }

    fn call(
        &mut self,
        target: Word,
        arguments: &[Word],
        count: usize,
        slots: &mut Slots,
    ) -> Vec<Word> {
        let argument = |i: usize| arguments.get(i).copied().unwrap_or(Other);
        let stack = match argument(STACK) {
            Frame(at) => at,
            _ => None,
        };
        self.calls.push(stack);
        let callee = match target {
            Literal(id) => self.graph.inputs.get(&id).map(|&n| (id, n)),
            _ => None,
        };
        if let Some((id, inputs)) = callee {
            // Calls through the host also pass the eight registers first.
            for (i, &value) in arguments.iter().enumerate().take(inputs.min(8)) {
                if i != STACK {
                    let to = self.graph.var(Origin::Register(id, i));
                    self.graph.pass(value, to);
                }
            }
            if let Some(stack) = stack {
                // Words the callee never reads get no users and do no harm.
                for n in 1..=16 {
                    let value = slots.get(&(stack + 4 * n)).copied().unwrap_or(Other);
                    let to = self.graph.var(Origin::Argument(id, n as u32));
                    self.graph.pass(value, to);
                }
            } else {
                for n in 1..=16 {
                    let to = self.graph.var(Origin::Argument(id, n));
                    self.graph.open.insert(to);
                }
            }
        }
        match stack {
            Some(stack) => slots.retain(|&at, _| at > stack),
            None => slots.clear(),
        }
        let summary = callee
            .filter(|&(_, inputs)| inputs == arguments.len())
            .and_then(|(id, _)| self.graph.summaries.get(&id).cloned());
        const KEPT: [usize; 7] = [0, 1, 2, 3, 5, 6, 7];
        (0..count)
            .map(|n| {
                if let Some(word) = summary.as_ref().and_then(|s| s.get(n)) {
                    match *word {
                        At(v, delta) => {
                            if let (Origin::Register(_, i), Some((id, _))) =
                                (self.graph.origins[v], callee)
                                && self.graph.origins[v] == Origin::Register(id, i)
                            {
                                return add(argument(i), Literal(delta), false);
                            }
                        }
                        Literal(n) => return Literal(n),
                        Frame(Some(at)) => {
                            return add(argument(STACK), Literal(at as u32), false);
                        }
                        _ => {}
                    }
                } else if count == KEPT.len() && n >= 3 {
                    // Calling conventions keep the last four.
                    return argument(KEPT[n]);
                }
                let here = self.outside();
                match callee {
                    Some((id, _)) if n == 0 || summary.is_some() => {
                        let from = self.graph.var(Origin::Result(id, n));
                        self.graph.edges.push(Edge::Return((from, 0), here));
                    }
                    _ => {
                        self.graph.open.insert(here);
                    }
                }
                At(here, 0)
            })
            .collect()
    }

    fn number(&mut self) -> Word {
        self.graph.origins.push(Origin::Number(self.id));
        At(self.graph.origins.len() - 1, 0)
    }

    fn outside(&mut self) -> Var {
        self.graph.origins.push(Origin::Outside(self.id));
        self.graph.origins.len() - 1
    }
}

/// Facts that cannot all hold. Kept across restarts, so they only grow.
#[derive(Default)]
struct Rejected {
    /// Copies of values with different types. The value may still get a type
    /// from its users.
    copied: BTreeMap<Var, [Fact; 2]>,
    /// Values that can come from somewhere without that type.
    loose: BTreeSet<Var>,
    /// Users that disagree with each other, or with where the value came from.
    clash: BTreeMap<Var, [(Fact, bool); 2]>,
}

/// What is known about one type, with its pointees numbered.
#[derive(Clone, Default)]
struct Shape {
    size: Option<u32>,
    pointers: HashMap<u32, usize>,
    widened: BTreeMap<u32, Field>,
}

struct Solver<'a> {
    graph: &'a mut Graph,
    names: Vec<String>,
    records: Vec<Shape>,
    scalars: BTreeSet<usize>,
    seeds: HashMap<Var, usize>,
    rejected: Rejected,
    copied: Vec<Option<Fact>>,
    wanted: Vec<Option<Fact>>,
}

impl Solver<'_> {
    /// Type of a value for everything it is copied to.
    fn known(&self, v: Var) -> Option<Fact> {
        if let Some(&ty) = self.seeds.get(&v) {
            return Some(Fact {
                spot: (ty, 0),
                from: None,
            });
        }
        if self.rejected.clash.contains_key(&v) {
            return None;
        }
        self.wanted[v]
            .or(self.copied[v].filter(|_| !self.rejected.loose.contains(&v)))
            .filter(|fact| self.stays(v, fact.spot.0))
    }

    fn demand(&self, v: Var) -> Option<Fact> {
        if self.seeds.contains_key(&v) {
            return self.known(v);
        }
        self.wanted[v]
            .filter(|_| !self.rejected.clash.contains_key(&v))
            .filter(|fact| self.stays(v, fact.spot.0))
    }

    /// True if a pointer that steps through memory only moves by whole records.
    fn stays(&self, v: Var, ty: usize) -> bool {
        self.graph.walks.get(&v).is_none_or(|steps| {
            let size = self.records[ty].size;
            size.is_some_and(|size| steps.iter().all(|n| *n > 0 && n % size == 0))
        })
    }

    /// Spot in an element, if the stride is a whole number of records.
    fn element(&self, (from, delta): (Var, u32), stride: u32) -> Option<Spot> {
        let (ty, at) = self.known(from)?.spot;
        let size = self.records[ty].size.filter(|size| stride % size == 0)?;
        let at = i64::from(at) + i64::from(delta as i32);
        Some((ty, at.rem_euclid(size.into()) as u32))
    }

    fn give(&mut self, v: Var, spot: Spot, from: Var, demanded: bool) -> bool {
        let fact = Fact {
            spot,
            from: Some((from, demanded)),
        };
        let side = if demanded {
            &mut self.wanted
        } else {
            &mut self.copied
        };
        match side[v] {
            Some(old) if old.spot == spot => return false,
            Some(old) => {
                if demanded {
                    let pair = [(old, true), (fact, true)];
                    return !self.rejected.clash.contains_key(&v)
                        && self.rejected.clash.insert(v, pair).is_none();
                }
                return !self.rejected.copied.contains_key(&v)
                    && self.rejected.copied.insert(v, [old, fact]).is_none();
            }
            None if !demanded && self.rejected.copied.contains_key(&v) => return false,
            None => side[v] = Some(fact),
        }
        // A pointer to the first member has two right answers. Without the
        // layout of both types there is no telling, so report it.
        if let (Some(copied), Some(wanted)) = (self.copied[v], self.wanted[v])
            && !self.rejected.copied.contains_key(&v)
            && copied.spot.1 == wanted.spot.1
            && copied.spot.0 != wanted.spot.0
        {
            self.rejected
                .clash
                .entry(v)
                .or_insert([(copied, false), (wanted, true)]);
        }
        true
    }

    fn carry(&self, (from, delta): (Var, u32)) -> Option<Spot> {
        let (ty, at) = self.known(from)?.spot;
        let at = at.wrapping_add(delta);
        // An offset into a string or a number is not a field, and an address
        // before the start of a record is not in it.
        let inside = at < FAR && (delta == 0 || !self.scalars.contains(&ty));
        inside.then_some((ty, at))
    }

    fn copy(&mut self, (from, delta): (Var, u32), to: Var) -> bool {
        let mut changed = false;
        if let Some(spot) = self.carry((from, delta)) {
            changed |= self.give(to, spot, from, false);
        }
        if delta == 0
            && let Some(fact) = self.demand(to)
        {
            changed |= self.give(from, fact.spot, to, true);
        }
        changed
    }

    fn field(&mut self, (base, offset): (Var, u32)) -> Option<Var> {
        let (ty, at) = self.known(base)?.spot;
        if self.scalars.contains(&ty) {
            return None;
        }
        let at = at.wrapping_add(offset);
        let var = self.graph.var(Origin::Field(ty, at));
        if let Some(&pointee) = self.records[ty].pointers.get(&at) {
            self.seeds.entry(var).or_insert(pointee);
        }
        self.copied.resize(self.graph.origins.len(), None);
        self.wanted.resize(self.graph.origins.len(), None);
        Some(var)
    }

    /// Repeat from the seeds without anything found contradictory, until no
    /// new contradiction turns up. Nothing derived from one survives.
    fn solve(&mut self) {
        loop {
            let count = |r: &Rejected| (r.copied.len(), r.clash.len(), r.loose.len());
            let before = count(&self.rejected);
            self.copied = vec![None; self.graph.origins.len()];
            self.wanted = vec![None; self.graph.origins.len()];
            loop {
                let mut changed = false;
                for i in 0..self.graph.edges.len() {
                    changed |= match self.graph.edges[i] {
                        Edge::Copy(from, to) => self.copy(from, to),
                        Edge::Element(from, stride, to) => match self.element(from, stride) {
                            Some(spot) => self.give(to, spot, from.0, false),
                            None => false,
                        },
                        Edge::Return(from, to) => match self.carry(from) {
                            Some(spot) => self.give(to, spot, from.0, false),
                            None => false,
                        },
                        Edge::Load(at, to) => match self.field(at) {
                            Some(field) => self.copy((field, 0), to),
                            None => false,
                        },
                        Edge::Store(at, from) => match self.field(at) {
                            Some(field) => self.copy(from, field),
                            None => false,
                        },
                    };
                }
                if !changed {
                    break;
                }
            }
            // A type has to hold for everything that arrives.
            let mut loose: Vec<Var> = self.graph.open.iter().copied().collect();
            for edge in &self.graph.edges {
                if let Edge::Copy(from, to) | Edge::Return(from, to) = *edge
                    && let Some(fact) = self.copied[to]
                    && self.carry(from) != Some(fact.spot)
                {
                    loose.push(to);
                }
            }
            self.rejected.loose.extend(loose);
            if before == count(&self.rejected) {
                return;
            }
        }
    }

    fn label(&self, v: Var) -> String {
        match self.graph.origins[v] {
            Origin::Register(id, i) => {
                let name = crate::signatures::REGISTERS.get(i).unwrap_or(&"input");
                format!("{id:08x}:{name}")
            }
            Origin::Argument(id, n) => format!("{id:08x}:arg_{n}"),
            Origin::Load(id, n) => format!("{id:08x}:load_{n}"),
            Origin::Merge(id) => format!("{id:08x}:merge"),
            Origin::Result(id, n) => format!("{id:08x}:result_{n}"),
            Origin::Number(id) => format!("{id:08x}:number"),
            Origin::Outside(id) => format!("{id:08x}:call"),
            Origin::Global(at) => format!("global_{at:08x}"),
            Origin::Field(ty, at) => format!("{}+{at:#x}", self.names[ty]),
        }
    }

    /// Values a type passed through, back to the seed.
    fn chain(&self, fact: Fact) -> String {
        let (ty, at) = fact.spot;
        let mut out = format!("{}+{at:#x}", self.names[ty]);
        let mut next = fact.from;
        for _ in 0..24 {
            let Some((v, demanded)) = next else { break };
            write!(out, " < {}", self.label(v)).unwrap();
            if self.seeds.contains_key(&v) {
                break;
            }
            let wanted = self.wanted[v].filter(|_| demanded || self.copied[v].is_none());
            next = wanted.or(self.copied[v]).and_then(|f| f.from);
        }
        out
    }
}

/// Where each address in the batch leads.
#[derive(Debug, Default)]
pub(crate) struct Typing {
    /// Types of inputs and loads that point to the start of a record.
    pub(super) bases: BTreeMap<Base, String>,
    pub sites: String,
    pub conflicts: String,
    pub(crate) widened: Vec<widen::Use>,
    /// Functions that need the parameter of a record, see `widen::takers`.
    pub(crate) takers: BTreeMap<(u32, String), bool>,
    /// Bytes and direction of each access, in bodies with a widened field.
    pub(crate) accesses: BTreeMap<u32, Vec<(u32, bool)>>,
}

pub(super) fn infer(bodies: &[(u32, Function, Plan)], seeds: &Seeds) -> Typing {
    let mut graph = Graph::default();
    graph
        .inputs
        .extend(bodies.iter().map(|(id, f, _)| (*id, f.inputs.len())));
    // Bodies arrive callee first, so a direct callee has its summary.
    for (id, f, plan) in bodies {
        let framed = plan
            .frame
            .as_ref()
            .is_some_and(|frame| frame.offset(Value::Slot(STACK)) == Some(0));
        let inputs: Vec<_> = f
            .inputs
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| match ty {
                Type::U32 if framed && i == STACK => Frame(Some(0)),
                Type::U32 => At(graph.var(Origin::Register(*id, i)), 0),
                _ => Other,
            })
            .collect();
        let mut scan = Scan {
            graph: &mut graph,
            id: *id,
            next: inputs.len(),
            loops: Vec::new(),
            returns: None,
            addresses: Vec::new(),
            calls: Vec::new(),
        };
        scan.block(&f.body, &inputs, Slots::new());
        let returns = scan.returns.unwrap_or_default();
        let (addresses, calls) = (scan.addresses, scan.calls);
        graph.calls.insert(*id, calls);
        graph.addresses.insert(*id, addresses);
        let returns: Vec<_> = returns.into_iter().map(|w| graph.settled(w)).collect();
        for (n, &word) in returns.iter().enumerate() {
            let to = graph.var(Origin::Result(*id, n));
            graph.pass(word, to);
        }
        graph.summaries.insert(*id, returns);
    }

    let mut names = Vec::new();
    let mut numbers = HashMap::new();
    // Every name of a record leads to one number.
    let mut number = |name: &String| {
        let path = seeds.paths.get(name).unwrap_or(name);
        let root = seeds.layouts.root(path).to_owned();
        *numbers.entry(root).or_insert_with(|| {
            names.push(name.clone());
            names.len() - 1
        })
    };
    let registers = seeds
        .registers
        .iter()
        .map(|(&(id, i), ty)| (Origin::Register(id, i), ty));
    let words = seeds
        .words
        .iter()
        .map(|(&(id, n), ty)| (Origin::Argument(id, n), ty));
    let results = seeds
        .results
        .iter()
        .map(|(&id, ty)| (Origin::Result(id, 0), ty));
    let mut known = HashMap::new();
    for (origin, ty) in registers.chain(words).chain(results) {
        known.insert(graph.var(origin), number(ty));
    }
    let scalars = seeds.scalars.iter().map(&mut number).collect();
    let mut shapes = HashMap::new();
    for (root, record) in seeds.layouts.records() {
        // A Rust name reads better than a path in a file format.
        let name = record
            .names
            .iter()
            .find(|n| n.starts_with(char::is_uppercase));
        let id = number(name.unwrap_or(&root.to_owned()));
        let mut shape = Shape {
            size: record.size,
            widened: record.widened,
            ..Shape::default()
        };
        for (at, field) in record.fields {
            if let Some(to) = field
                .pointee
                .as_ref()
                .filter(|_| field.rust_type == "pointer")
            {
                shape.pointers.insert(at, number(to));
            }
        }
        shapes.insert(id, shape);
    }
    let records = (0..names.len())
        .map(|id| shapes.remove(&id).unwrap_or_default())
        .collect();
    let mut solver = Solver {
        graph: &mut graph,
        names,
        records,
        scalars,
        seeds: known,
        rejected: Rejected::default(),
        copied: Vec::new(),
        wanted: Vec::new(),
    };
    solver.solve();
    let mut typing = solver.report();
    let (places, extended) = (solver.places(), solver.widened());
    typing.takers = widen::takers(&places, &extended);
    typing.widened = widen::find(bodies, &places, &extended);
    let sources = |u: &widen::Use| [Some(u.function), u.source.map(|s| s.0)];
    for id in typing.widened.iter().flat_map(sources).flatten() {
        let list = solver.graph.addresses[&id].iter();
        let list = list.map(|&(_, width, store)| (width, store)).collect();
        typing.accesses.insert(id, list);
    }
    typing
}

impl Solver<'_> {
    /// Fields that an outside package makes wider, with their owners.
    fn widened(&self) -> Vec<(String, usize, Field)> {
        let all = self.records.iter().enumerate();
        all.flat_map(|(ty, record)| {
            record
                .widened
                .values()
                .map(move |f| (format!("{}.{}", self.names[ty], f.name), ty, f.clone()))
        })
        .collect()
    }

    fn places(&self) -> BTreeMap<u32, widen::Body> {
        let place = |word: Word| match word {
            Frame(Some(at)) => widen::Place::Local(at),
            Literal(at) => widen::Place::Global(at),
            At(..) => match self.explain(word).0 {
                Some((ty, at)) => widen::Place::Field(ty, at),
                None => widen::Place::Unknown,
            },
            _ => widen::Place::Unknown,
        };
        let bodies = self.graph.addresses.iter();
        bodies
            .map(|(id, list)| {
                let accesses = list.iter().map(|a| place(a.0)).collect();
                let calls = self.graph.calls[id].clone();
                (*id, widen::Body { accesses, calls })
            })
            .collect()
    }

    fn report(&self) -> Typing {
        let mut typing = Typing::default();
        let base = |v: Var| match self.graph.origins[v] {
            Origin::Register(id, i) => Some(Base(id, i)),
            _ => None,
        };
        let inputs = (0..self.graph.origins.len()).filter_map(|v| Some((base(v)?, At(v, 0))));
        for (base, word) in inputs.chain(self.graph.loads.iter().copied()) {
            if let At(v, delta) = word
                && let Some(fact) = self.known(v)
                && fact.spot.1.wrapping_add(delta) == 0
                && !self.scalars.contains(&fact.spot.0)
            {
                typing.bases.insert(base, self.names[fact.spot.0].clone());
            }
        }
        typing.sites = String::from("entry\tsite\ttype\toffset\twidth\taccess\trule\tcause\n");
        let mut place = (0, 0);
        for site in &self.graph.sites {
            place = if place.0 == site.function {
                (place.0, place.1 + 1)
            } else {
                (site.function, 0)
            };
            let (spot, rule, cause) = self.explain(site.address);
            write!(typing.sites, "{:08x}\t{}\t", place.0, place.1).unwrap();
            match spot {
                Some((ty, at)) => write!(typing.sites, "{}\t{at}", self.names[ty]).unwrap(),
                None => typing.sites.push('\t'),
            }
            let access = if site.store { 'w' } else { 'r' };
            writeln!(typing.sites, "\t{}\t{access}\t{rule}\t{cause}", site.width).unwrap();
        }
        typing.conflicts = String::from("value\tkind\tfirst\tsecond\n");
        for (&v, [a, b]) in &self.rejected.clash {
            let kind = if a.1 { "users" } else { "source_and_user" };
            let (value, a, b) = (self.label(v), self.chain(a.0), self.chain(b.0));
            writeln!(typing.conflicts, "{value}\t{kind}\t{a}\t{b}").unwrap();
        }
        for (&v, [a, b]) in &self.rejected.copied {
            let (value, a, b) = (self.label(v), self.chain(*a), self.chain(*b));
            writeln!(typing.conflicts, "{value}\tsources\t{a}\t{b}").unwrap();
        }
        typing
    }

    /// Type of one address, the rule that found it, or why there is none.
    fn explain(&self, address: Word) -> (Option<Spot>, &'static str, &'static str) {
        let (v, delta) = match address {
            At(v, delta) => (v, delta),
            Element | Times(..) => return (None, "none", "computed_offset"),
            _ => return (None, "none", "unknown_origin"),
        };
        if let Some(fact) = self.known(v).filter(|f| f.spot.1.wrapping_add(delta) < FAR) {
            let rule = if self.seeds.contains_key(&v) {
                "seed"
            } else {
                "propagated"
            };
            let (ty, at) = fact.spot;
            return (Some((ty, at.wrapping_add(delta))), rule, "");
        }
        if self.graph.walks.contains_key(&v) {
            return (None, "none", "array_walk");
        }
        if self.rejected.clash.contains_key(&v) {
            return (None, "conflict", "clash");
        }
        if self.rejected.copied.contains_key(&v) {
            return (None, "conflict", "several_sources");
        }
        let cause = match self.graph.origins[v] {
            Origin::Register(..) => "register_argument",
            Origin::Argument(..) => "stack_argument",
            Origin::Load(..) => "loaded_pointer",
            Origin::Merge(_) => "merged_paths",
            Origin::Number(_) => "number",
            Origin::Result(..) => "result",
            Origin::Outside(_) => "call_result",
            Origin::Global(_) => "global",
            Origin::Field(..) => "field",
        };
        (None, "none", cause)
    }
}
