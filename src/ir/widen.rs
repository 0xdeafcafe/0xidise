//! Some fields hold larger numbers once a package outside the program extends
//! it. Follow their values and list everything that relies on the original
//! size. Nothing is changed: the program's own types stay as they were.
use super::{validate::Plan, validate::infer, *};
use crate::facts::Field;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Where one access goes, as far as the types tell.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Place {
    /// Distance from the entry stack pointer.
    Local(i32),
    Global(u32),
    Field(usize, u32),
    Unknown,
}

/// What the walk needs to know about one body, in traversal order.
#[derive(Default)]
pub(super) struct Body {
    pub accesses: Vec<Place>,
    /// Stack pointer at each call.
    pub calls: Vec<Option<i32>>,
}

/// How a value got from the field to the code using it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Route {
    Direct,
    Stack,
    Call,
    Memory,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Use {
    pub function: u32,
    /// Position of the access among those in the body, if it is one.
    pub access: Option<usize>,
    pub field: String,
    /// Associated type standing for the field, or why it cannot have one.
    pub parameter: String,
    pub assumes: String,
    pub route: Route,
    /// The read the value came from.
    pub source: Option<(u32, usize)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Input(u32, usize),
    Local(u32, i32),
    Output(u32, usize),
    Global(u32),
    Field(usize, u32),
}

type Node = usize;

#[derive(Default)]
struct Flow {
    count: Node,
    keys: HashMap<Key, Node>,
    links: Vec<(Node, Node, Route)>,
    /// A read or write of memory: value, function, position, bytes, is write.
    accesses: Vec<(Option<Node>, u32, usize, Place, u32, bool)>,
    uses: Vec<(Node, u32, Option<usize>, String)>,
}

impl Flow {
    fn node(&mut self) -> Node {
        self.count += 1;
        self.count - 1
    }

    fn at(&mut self, key: Key) -> Node {
        if let Some(&node) = self.keys.get(&key) {
            return node;
        }
        let node = self.node();
        self.keys.insert(key, node);
        node
    }

    fn link(&mut self, from: Option<Node>, to: Node, route: Route) {
        if let Some(from) = from {
            self.links.push((from, to, route));
        }
    }
}

struct Walk<'a> {
    flow: &'a mut Flow,
    id: u32,
    body: &'a Body,
    next: usize,
    call: usize,
    inputs: &'a HashMap<u32, usize>,
    loops: Vec<Vec<Node>>,
}

impl Walk<'_> {
    fn place(&mut self, place: Place) -> Option<(Node, Route)> {
        Some(match place {
            Place::Local(at) => (self.flow.at(Key::Local(self.id, at)), Route::Stack),
            Place::Global(at) => (self.flow.at(Key::Global(at)), Route::Memory),
            Place::Field(ty, at) => (self.flow.at(Key::Field(ty, at)), Route::Memory),
            Place::Unknown => return None,
        })
    }

    fn access(&mut self, value: Option<Node>, bytes: u32, store: bool) -> Option<Node> {
        let at = self.next;
        self.next += 1;
        let place = self.body.accesses.get(at).copied();
        let place = place.unwrap_or(Place::Unknown);
        let value = if store { value } else { Some(self.flow.node()) };
        let entry = (value, self.id, at, place, bytes, store);
        self.flow.accesses.push(entry);
        if let Some((there, route)) = self.place(place) {
            if store {
                self.flow.link(value, there, route);
            } else {
                self.flow.link(Some(there), value.unwrap(), route);
            }
        }
        if let (true, Some(value), 1 | 2) = (store, value, bytes) {
            let what = format!("stored in {} bits", 8 * bytes);
            self.flow.uses.push((value, self.id, Some(at), what));
        }
        value
    }

    fn uses(&mut self, value: Option<Node>, assumes: impl Into<String>) {
        if let Some(value) = value {
            self.flow.uses.push((value, self.id, None, assumes.into()));
        }
    }

    /// Follow one operation and return the node of its result.
    fn op(&mut self, op: Op, scope: &[Option<Node>], types: &[Type]) -> Option<Node> {
        let get = |v: Value| match v {
            Value::Slot(i) => scope[i],
            Value::Literal(..) => None,
        };
        let bits = |v: Value| match v {
            Value::Slot(i) => types[i].bits(),
            Value::Literal(ty, _) => ty.bits(),
        };
        let literal = |v: Value| match v {
            Value::Literal(_, n) => Some(n),
            Value::Slot(_) => None,
        };
        match op {
            Op::Load { ty, .. } => return self.access(None, ty.bits() / 8, false),
            Op::Store { value, .. } => return self.access(get(value), bits(value) / 8, true),
            Op::Wide { store, .. } => {
                return self.access(store.and_then(get), 4, store.is_some());
            }
            Op::Intrinsic(Intrinsic::Atomic(_, ty), [_, value, _]) => {
                self.access(get(value), ty.bits() / 8, true);
            }
            Op::Cast(cast, v, ty) => {
                let from = bits(v);
                match cast {
                    Cast::Truncate if ty.bits() <= 16 => {
                        self.uses(get(v), format!("truncated to {} bits", ty.bits()));
                    }
                    Cast::ZeroExtend if from <= 16 => {
                        self.uses(get(v), format!("zero extended from {from} bits"));
                    }
                    Cast::SignExtend if from <= 16 => {
                        self.uses(get(v), format!("sign extended from {from} bits"));
                    }
                    _ => {}
                }
                let to = self.flow.node();
                self.flow.link(get(v), to, Route::Direct);
                return Some(to);
            }
            Op::Select { yes, no, .. } => {
                let to = self.flow.node();
                self.flow.link(get(yes), to, Route::Direct);
                self.flow.link(get(no), to, Route::Direct);
                return Some(to);
            }
            Op::Binary(kind, a, b) => {
                use Binary::*;
                let narrow = bits(a) <= 16;
                let edge = [a, b].into_iter().filter_map(literal);
                let edge = edge.into_iter().next();
                let what = match kind {
                    Eq | Ne | Ult | Ule | Slt | Sle if narrow => {
                        Some(format!("compared as {} bits", bits(a)))
                    }
                    // Limits and sentinels of a word, after an extension.
                    Eq | Ne | Ult | Ule | Slt | Sle => edge
                        .filter(|n| matches!(n, 0x7fff | 0x8000 | 0xffff | 0x1_0000 | 0xffff_8000))
                        .map(|n| format!("compared with {n:#x}")),
                    And => edge
                        .filter(|n| *n <= 0xffff)
                        .map(|n| format!("masked with {n:#x}")),
                    Shl | Shr | Sar if literal(b) == Some(16) => Some("shifted by 16 bits".into()),
                    Shl | Shr | Sar | RotateLeft | RotateRight if narrow => {
                        Some(format!("shifted within {} bits", bits(a)))
                    }
                    Add | Sub | Mul | Or | Xor if narrow => {
                        Some(format!("arithmetic in {} bits", bits(a)))
                    }
                    _ => None,
                };
                if let Some(what) = what {
                    self.uses(get(a), what.clone());
                    if a != b {
                        self.uses(get(b), what);
                    }
                }
                // A scaled index is an offset, no longer the number itself.
                let same = match kind {
                    Add | Sub => edge.is_some(),
                    And | Or | Xor => true,
                    Shl | Shr | Sar => literal(b).is_some_and(|n| n >= 15),
                    _ => false,
                };
                if same {
                    let to = self.flow.node();
                    self.flow.link(get(a), to, Route::Direct);
                    self.flow.link(get(b), to, Route::Direct);
                    return Some(to);
                }
            }
            _ => {}
        }
        None
    }

    fn call(
        &mut self,
        target: Value,
        arguments: &[Option<Node>],
        count: usize,
    ) -> Vec<Option<Node>> {
        let stack = self.body.calls.get(self.call).copied().flatten();
        self.call += 1;
        let callee = match target {
            Value::Literal(_, id) => Some(id as u32),
            Value::Slot(_) => None,
        };
        let callee = callee.and_then(|id| Some((id, *self.inputs.get(&id)?)));
        let Some((id, inputs)) = callee else {
            return vec![None; count];
        };
        for (i, &value) in arguments.iter().enumerate().take(inputs) {
            if value.is_some() {
                let to = self.flow.at(Key::Input(id, i));
                self.flow.link(value, to, Route::Call);
            }
        }
        for n in stack
            .into_iter()
            .flat_map(|s| (1..=16).map(move |n| (s, n)))
        {
            // Only slots something wrote or will write have a node to follow.
            let from = self.flow.at(Key::Local(self.id, n.0 + 4 * n.1));
            let to = self.flow.at(Key::Local(id, 4 * n.1));
            self.flow.link(Some(from), to, Route::Call);
        }
        (0..count)
            .map(|n| {
                let from = self.flow.at(Key::Output(id, n));
                let to = self.flow.node();
                self.flow.link(Some(from), to, Route::Call);
                Some(to)
            })
            .collect()
    }

    fn leave(&mut self, values: impl Iterator<Item = Option<Node>>) {
        for (n, value) in values.enumerate() {
            if value.is_some() {
                let to = self.flow.at(Key::Output(self.id, n));
                self.flow.link(value, to, Route::Direct);
            }
        }
    }

    /// Returns the values this block yields to an enclosing join.
    fn block(
        &mut self,
        body: &Block,
        plan: &Plan,
        outer: &[Option<Node>],
    ) -> Option<Vec<Option<Node>>> {
        let mut scope = outer.to_vec();
        let mut types = plan.types.clone();
        for &op in &body.ops {
            let result = self.op(op, &scope, &types);
            if op.produces_value() {
                scope.push(result);
                types.push(infer(op, &types).ok().flatten().unwrap_or(Type::U32));
            }
        }
        let get = |v: &Value| match *v {
            Value::Slot(i) => scope[i],
            Value::Literal(..) => None,
        };
        let all = |values: &[Value]| values.iter().map(get).collect::<Vec<_>>();
        match &body.exit {
            Exit::Yield(values) => return Some(all(values)),
            Exit::Continue(values) => {
                let values = all(values);
                if let Some(slots) = self.loops.last().cloned() {
                    for (value, slot) in values.into_iter().zip(slots) {
                        self.flow.link(value, slot, Route::Direct);
                    }
                }
            }
            Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                self.leave([get(value)].into_iter());
            }
            Exit::ReturnMany { values, .. } => self.leave(all(values).into_iter()),
            Exit::Branch { yes, no, .. } => {
                let a = self.block(yes, &plan.children[0], &scope);
                let b = self.block(no, &plan.children[1], &scope);
                return self.meet(a, b);
            }
            Exit::Join { yes, no, next, .. } => {
                let a = self.block(yes, &plan.children[0], &scope);
                let b = self.block(no, &plan.children[1], &scope);
                let mut values = self.meet(a, b).unwrap_or_default();
                values.resize(body.exit.child_slots(), None);
                scope.extend(values);
                return self.block(next, &plan.children[2], &scope);
            }
            Exit::Loop {
                initial,
                body: next,
            } => {
                let slots: Vec<_> = initial
                    .iter()
                    .map(|v| {
                        let slot = self.flow.node();
                        self.flow.link(get(v), slot, Route::Direct);
                        slot
                    })
                    .collect();
                scope.extend(slots.iter().map(|&slot| Some(slot)));
                self.loops.push(slots);
                let result = self.block(next, &plan.children[0], &scope);
                self.loops.pop();
                return result;
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                let results = self.call(*target, &all(arguments), 1);
                scope.extend(results);
                return self.block(next, &plan.children[0], &scope);
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                let results = self.call(*target, &all(arguments), results.len());
                scope.extend(results);
                return self.block(next, &plan.children[0], &scope);
            }
            Exit::TailCall {
                target, arguments, ..
            } => {
                let results = self.call(*target, &all(arguments), 1);
                self.leave(results.into_iter());
            }
        }
        None
    }

    fn meet(
        &mut self,
        a: Option<Vec<Option<Node>>>,
        b: Option<Vec<Option<Node>>>,
    ) -> Option<Vec<Option<Node>>> {
        let (Some(a), Some(b)) = (&a, &b) else {
            return a.or(b);
        };
        let pairs = a.iter().zip(b);
        Some(
            pairs
                .map(|(&a, &b)| {
                    if a == b {
                        return a;
                    }
                    let to = self.flow.node();
                    self.flow.link(a, to, Route::Direct);
                    self.flow.link(b, to, Route::Direct);
                    Some(to)
                })
                .collect(),
        )
    }
}

/// List what depends on the original size of each widened field.
/// Functions that use a record with a parameter, so must take it as well.
/// The value tells whether they touch the extended field itself.
pub(super) fn takers(
    places: &BTreeMap<u32, Body>,
    fields: &[(String, usize, Field)],
) -> BTreeMap<(u32, String), bool> {
    let mut out = BTreeMap::new();
    for (name, ty, field) in fields {
        let Some(parameter) = field.parameter.as_ref().filter(|_| field.held().is_none()) else {
            continue;
        };
        let record = name.split('.').next().unwrap_or(name);
        let span = field.offset..field.offset + field.width;
        for (id, body) in places {
            for place in &body.accesses {
                if let Place::Field(owner, at) = place
                    && owner == ty
                {
                    let key = (*id, format!("{record}\t{parameter}"));
                    *out.entry(key).or_insert(false) |= span.contains(at);
                }
            }
        }
    }
    out
}

pub(super) fn find(
    bodies: &[(u32, Function, Plan)],
    places: &BTreeMap<u32, Body>,
    fields: &[(String, usize, Field)],
) -> Vec<Use> {
    if fields.is_empty() {
        return Vec::new();
    }
    let inputs = bodies.iter().map(|(id, f, _)| (*id, f.inputs.len()));
    let inputs = inputs.collect();
    let mut flow = Flow::default();
    for (id, f, plan) in bodies {
        let Some(body) = places.get(id) else { continue };
        let scope: Vec<_> = (0..f.inputs.len())
            .map(|i| Some(flow.at(Key::Input(*id, i))))
            .collect();
        let mut walk = Walk {
            flow: &mut flow,
            id: *id,
            body,
            next: 0,
            call: 0,
            inputs: &inputs,
            loops: Vec::new(),
        };
        walk.block(&f.body, plan, &scope);
    }
    let mut next = vec![Vec::new(); flow.count];
    for &(from, to, route) in &flow.links {
        next[from].push((to, route));
    }
    let mut out = BTreeSet::new();
    for (name, ty, field) in fields {
        let (start, end) = (field.offset, field.offset + field.width);
        let element = field.element();
        let parameter = match (field.held(), &field.parameter) {
            (Some(why), _) => format!("held: {why}"),
            (None, parameter) => parameter.clone().unwrap_or_default(),
        };
        let mut reached = BTreeMap::<Node, (Route, (u32, usize))>::new();
        let mut work = VecDeque::new();
        for &(value, function, access, place, bytes, store) in &flow.accesses {
            let Place::Field(owner, at) = place else {
                continue;
            };
            if owner != *ty || at >= end || at + bytes <= start {
                continue;
            }
            let whole = at >= start && bytes == element && (at - start).is_multiple_of(element);
            let verb = if store { "written" } else { "read" };
            let assumes = if whole {
                format!("{verb} as {} bits", 8 * bytes)
            } else {
                format!("{verb} as part of {bytes} bytes at {at}")
            };
            out.insert(Use {
                function,
                access: Some(access),
                field: name.clone(),
                parameter: parameter.clone(),
                assumes,
                route: Route::Direct,
                source: None,
            });
            if let (Some(value), false) = (value, store) {
                reached.entry(value).or_insert_with(|| {
                    work.push_back(value);
                    (Route::Direct, (function, access))
                });
            }
        }
        // Shortest kind of route first, so a direct use is never shown as less.
        for level in [Route::Direct, Route::Stack, Route::Call, Route::Memory] {
            work.extend(reached.keys().copied());
            while let Some(from) = work.pop_front() {
                let (route, source) = reached[&from];
                for &(to, step) in &next[from] {
                    if step <= level && !reached.contains_key(&to) {
                        reached.insert(to, (route.max(step), source));
                        work.push_back(to);
                    }
                }
            }
        }
        for (value, function, access, assumes) in &flow.uses {
            if let Some(&(route, source)) = reached.get(value) {
                out.insert(Use {
                    function: *function,
                    access: *access,
                    field: name.clone(),
                    parameter: parameter.clone(),
                    assumes: assumes.clone(),
                    route,
                    source: Some(source),
                });
            }
        }
    }
    out.into_iter().collect()
}
