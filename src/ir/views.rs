//! Infer field offsets from address provenance. A view holds only a guest
//! address. Every getter and setter performs exactly one adapter operation.
use super::{validate::Plan, *};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
mod choices;
mod flow;
mod locals;
mod unnamed;
mod walks;
use flow::{DERIVED, Flow, Known};

/// A proposed grouping of accesses, without assumptions about alignment,
/// ownership, padding, disjointness or the original source language.
#[derive(Debug)]
pub struct RecoveredStruct {
    pub name: String,
    /// Optional supporting data for a proposed name. Never affects execution.
    pub inference: Option<LayoutInference>,
    /// Functions that actually access fields, in guest address order.
    pub functions: Vec<u32>,
    pub fields: Vec<RecoveredField>,
    pub source: String,
}

#[derive(Debug)]
pub struct RecoveredField {
    /// Accessor stem. Unknown and repeated roles include the hexadecimal offset.
    pub name: String,
    pub offset: u32,
    pub ty: Type,
    /// Guest view reached by every observed load of this word. An address
    /// can still be null, invalid or aliased. The storage type stays u32.
    pub pointee: Option<String>,
    /// Static access sites in the simplified IR.
    pub reads: usize,
    pub writes: usize,
    /// Distinct guest entries that access this field, before any host effects.
    pub readers: BTreeSet<u32>,
    pub writers: BTreeSet<u32>,
}

// An input or a particular load, identified independently of branch-local
// slot numbering. A new load always starts a new base, even at the same address.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Base(pub(super) u32, pub(super) usize);

impl Base {
    fn parse(name: &str) -> Option<Self> {
        let (id, n) = name.strip_prefix("View")?.split_once("Base")?;
        let base = Self(u32::from_str_radix(id, 16).ok()?, n.parse().ok()?);
        (base.name() == name).then_some(base)
    }

    fn name(self) -> String {
        format!("View{:08x}Base{}", self.0, self.1)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub typed_pointer: bool,
    pub base: Base,
    pub record: Option<Record>,
    pub role: Option<&'static str>,
    pub repeated: bool,
    pub slot: usize,
    pub offset: u32,
}

impl Site {
    pub fn field_name(self) -> String {
        if let Some(record) = self.record {
            return record
                .fields
                .iter()
                .find(|f| f.0 == self.offset)
                .unwrap()
                .2
                .into();
        }
        field_name(self.role, self.offset, self.repeated)
    }
    pub fn name(self) -> String {
        self.record
            .map_or_else(|| self.base.name(), |r| r.name.into())
    }
    fn shift(mut self, bytes: u32) -> Self {
        self.offset = self.offset.wrapping_add(bytes);
        self
    }
}

fn field_name(role: Option<&str>, offset: u32, repeated: bool) -> String {
    match role {
        Some(stem) if !repeated => stem.into(),
        _ => format!("{}_{offset:02x}", role.unwrap_or("field")),
    }
}

#[derive(Clone)]
pub(super) struct Label {
    pub stem: Option<String>,
    pub owner: Option<String>,
    pub field: Option<String>,
}

#[derive(Default)]
struct Evidence {
    returned: BTreeSet<Base>,
    // Only bases used for memory, directly or through linked arguments,
    // enter this forest. A common scalar argument is not layout evidence.
    parents: BTreeMap<Base, Base>,
    accesses: Vec<(Site, Type, bool, bool)>,
    // Field -> fresh base from this particular load. Unknown writes veto
    // a typed relationship, even if a different path dereferences the word.
    pointers: Vec<(Site, Option<Base>)>,
    // Named guest type of a base. Never join bases of different types.
    types: BTreeMap<Base, String>,
    /// Present only with an owner table.
    flow: Option<Flow>,
    /// A caller's word and the parameter it fills. One caller says nothing
    /// about the others, so with an owner table these wait for its types.
    links: Vec<(Base, Base)>,
    /// Accesses per function whose address has no base at all.
    unknown: BTreeMap<u32, u32>,
}

impl Evidence {
    fn root(&mut self, mut id: Base) -> Base {
        while let Some(&parent) = self.parents.get(&id) {
            if parent == id {
                break;
            }
            self.parents.insert(id, self.parents[&parent]);
            id = parent;
        }
        id
    }

    fn forward(&mut self, caller: Base, callee: Base) {
        if self.parents.contains_key(&callee) {
            if self.flow.is_some() {
                self.links.push((caller, callee));
                return;
            }
            let a = self.root(caller);
            let b = self.root(callee);
            match (self.types.get(&a), self.types.get(&b)) {
                (Some(x), Some(y)) if x != y => return,
                (Some(ty), None) | (None, Some(ty)) => {
                    let ty = ty.clone();
                    self.types.insert(a, ty.clone());
                    self.types.insert(b, ty);
                }
                _ => {}
            }
            self.parents.insert(a.min(b), a.min(b));
            self.parents.insert(a.max(b), a.min(b));
        }
    }

    fn scan(
        &mut self,
        body: &Block,
        plan: &mut Plan,
        outer: &[Known],
        next: &mut Base,
        reader: bool,
        symbols: Option<&Symbols>,
        mut spills: BTreeMap<i32, Known>,
    ) -> Option<(Vec<Known>, BTreeMap<i32, Known>)> {
        fn known(scope: &[Known], v: Value) -> Known {
            match v {
                Value::Slot(i) => scope[i],
                Value::Literal(_, n) => Known::literal(n as u32),
            }
        }
        let mut scope = outer.to_vec();
        for (index, &op) in body.ops.iter().enumerate() {
            let get = |v| match v {
                Value::Slot(i) => scope[i].site,
                _ => None,
            };
            let site = match op {
                Op::Load { address, .. } | Op::Store { address, .. } => get(address),
                _ => None,
            };
            if let Some(s) = site {
                let (ty, store) = match op {
                    Op::Load { ty, .. } => (ty, false),
                    Op::Store {
                        value: Value::Slot(i),
                        ..
                    } => (plan.types[i], true),
                    Op::Store {
                        value: Value::Literal(t, _),
                        ..
                    } => (t, true),
                    _ => unreachable!(),
                };
                self.parents.entry(s.base).or_insert(s.base);
                self.accesses.push((s, ty, store, reader));
                plan.fields.insert(index, s);
                match op {
                    Op::Load { ty: Type::U32, .. } => self.pointers.push((s, Some(*next))),
                    Op::Store { value, .. } if ty == Type::U32 && value != 0u32.into() => {
                        self.pointers.push((s, None));
                    }
                    _ => {}
                }
            }
            let offset = |v| {
                let exact = plan.frame.as_ref().and_then(|f| f.offset(v));
                exact.or_else(|| known(&scope, v).at)
            };
            if let Some(flow) = &mut self.flow {
                let access = match op {
                    Op::Load { address, ty } => Some((address, ty.bits() / 8, false)),
                    Op::Store { address, value } => {
                        let ty = match value {
                            Value::Slot(i) => plan.types[i],
                            Value::Literal(ty, _) => ty,
                        };
                        Some((address, ty.bits() / 8, true))
                    }
                    Op::Wide { address, store, .. } => Some((address, 4, store.is_some())),
                    Op::Intrinsic(Intrinsic::Atomic(_, ty), [address, ..]) => {
                        Some((address, ty.bits() / 8, true))
                    }
                    _ => None,
                };
                if let Some((address, bytes, store)) = access {
                    flow.visit(address, offset(address), get(address), bytes, store);
                }
                if let Op::Store { address, value } = op {
                    let ty = match value {
                        Value::Slot(i) => plan.types[i],
                        Value::Literal(ty, _) => ty,
                    };
                    let value = known(&scope, value).leaving(offset(value));
                    let bytes = ty.bits() / 8;
                    flow.store(address, offset(address), bytes, value, &mut spills);
                }
                if let Op::Load { address, .. } | Op::Store { address, .. } = op
                    && site.is_none()
                    && offset(address).is_none()
                    && matches!(address, Value::Slot(_))
                {
                    *self.unknown.entry(next.0).or_default() += 1;
                }
            }
            let value = match op {
                Op::Wide { store: Some(_), .. }
                | Op::Store { .. }
                | Op::CheckFrame { .. }
                | Op::CheckTarget { .. }
                | Op::StoreFence => continue,
                Op::Intrinsic(op, _) if !op.produces_value() => continue,
                Op::Load {
                    address,
                    ty: Type::U32,
                } => {
                    if let Some(symbols) = symbols
                        && let Some(contract) = plan
                            .contract
                            .as_ref()
                            .or(plan.stack_words.as_ref().filter(|_| self.flow.is_some()))
                        && let Some(n) = plan.frame.as_ref().and_then(|f| f.argument(address, 4))
                        && let Some(p) = contract.stack_word(n)
                        && let Some(ty) = contracts::record_handle(&p.shape, symbols)
                    {
                        self.types.insert(*next, ty.to_owned());
                        if let Some(flow) = self.flow.as_mut().filter(|_| contract.placed) {
                            flow.placed.insert(*next);
                        }
                    }
                    let s = Site {
                        typed_pointer: false,
                        role: None,
                        repeated: false,
                        base: *next,
                        record: None,
                        slot: scope.len(),
                        offset: 0,
                    };
                    next.1 += 1;
                    if let Some(flow) = &mut self.flow {
                        let argument = plan.frame.as_ref().and_then(|f| f.argument(address, 4));
                        scope.push(flow.load(address, offset(address), argument, site, s, &spills));
                        continue;
                    }
                    Some(s)
                }
                Op::Load {
                    ty: Type::U16,
                    address,
                } if let Some(flow) = &mut self.flow
                    && let Some(s) = site
                    && offset(address).is_none() =>
                {
                    scope.push(flow.half(s));
                    continue;
                }
                Op::Binary(Binary::Add, v, Value::Literal(Type::U32, n))
                | Op::Binary(Binary::Add, Value::Literal(Type::U32, n), v) => {
                    get(v).map(|s| s.shift(n as u32))
                }
                Op::Binary(Binary::Sub, v, Value::Literal(Type::U32, n)) => {
                    get(v).map(|s| s.shift((n as u32).wrapping_neg()))
                }
                _ => None,
            };
            let mut value = match &mut self.flow {
                Some(flow) if value.is_none() => {
                    flow.arithmetic(op, |v| known(&scope, v), scope.len())
                }
                // The step is that of the value before the offset was added.
                Some(_) => {
                    let mut known = Known::result(op, |v| known(&scope, v));
                    known.site = value;
                    known
                }
                None => Known::new(value),
            };
            if self.flow.is_some() {
                let slot = Value::Slot(scope.len());
                let exact = plan.frame.as_ref().and_then(|f| f.offset(slot));
                value.at = exact.or_else(|| Known::moved(op, |v| known(&scope, v)));
            }
            scope.push(value);
        }
        if let Exit::Return(Value::Slot(slot))
        | Exit::ReturnWithStack {
            value: Value::Slot(slot),
            ..
        } = body.exit
            && let Some(Site {
                base, offset: 0, ..
            }) = scope[slot].site
            && base.1 < DERIVED
        {
            self.returned.insert(base);
        }
        if let Some(link) = &plan.link {
            let args = match &body.exit {
                Exit::Call { arguments, .. }
                | Exit::CallMany { arguments, .. }
                | Exit::TailCall { arguments, .. } => arguments,
                _ => unreachable!(),
            };
            for &(i, ty) in &link.parameters {
                if ty == Type::U32
                    && let Value::Slot(slot) = args[i]
                    && let Some(Site {
                        base, offset: 0, ..
                    }) = scope[slot].site
                    && base.1 < DERIVED
                {
                    self.forward(base, Base(link.target, i));
                }
            }
        }
        let outer = scope.len();
        if self.flow.is_none() {
            children_with_slots(body, plan, |child, p, slots| {
                scope.resize(outer + slots, Known::new(None));
                self.scan(child, p, &scope, next, reader, symbols, BTreeMap::new());
            });
            return None;
        }
        let frame = plan.frame.clone();
        let known = |scope: &[Known], v| {
            let at = frame.as_ref().and_then(|f| f.offset(v));
            known(scope, v).leaving(at)
        };
        let list = |scope: &[Known], values: &[Value]| -> Vec<Known> {
            values.iter().map(|&v| known(scope, v)).collect()
        };
        let stack = |scope: &[Known], plan: &Plan, arguments: &[Value]| {
            let at = *arguments.get(4)?;
            let exact = plan.frame.as_ref().and_then(|f| f.offset(at));
            exact.or_else(|| known(scope, at).at)
        };
        macro_rules! flow {
            () => {
                self.flow.as_mut().unwrap()
            };
        }
        match &body.exit {
            Exit::Branch { yes, no, .. } => {
                let [left, right] = &mut plan.children[..] else {
                    unreachable!()
                };
                for (child, plan, taken) in [(yes, left, true), (no, right, false)] {
                    let (mut scope, mut held) = (scope.clone(), spills.clone());
                    let before = flow!().narrow(body, taken, &mut scope, &mut held);
                    self.scan(child, plan, &scope, next, reader, symbols, held);
                    flow!().widen(before);
                }
            }
            Exit::Join {
                yes,
                no,
                next: after,
                ..
            } => {
                let [left, right, rest] = &mut plan.children[..] else {
                    unreachable!()
                };
                let held = spills.clone();
                let a = self.scan(yes, left, &scope, next, reader, symbols, held);
                let b = self.scan(no, right, &scope, next, reader, symbols, spills);
                let ((a, mut held), (b, other)) = a.zip(b).expect("join arms yield");
                scope.extend(flow!().join(a, b, outer));
                held.retain(|at, v| other.get(at).is_some_and(|w| v.same(w)));
                return self.scan(after, rest, &scope, next, reader, symbols, held);
            }
            Exit::Loop { initial, body } => {
                let start = list(&scope, initial);
                let child = &plan.children[0];
                let passes = flow!().looped(body, child, &scope, &start, &spills);
                let (slots, spills) = flow!().start(&start, &spills, passes, outer);
                scope.extend(slots);
                self.scan(
                    body,
                    &mut plan.children[0],
                    &scope,
                    next,
                    reader,
                    symbols,
                    spills,
                );
                flow!().finish();
            }
            Exit::Call {
                target,
                arguments,
                next: after,
            }
            | Exit::CallMany {
                target,
                arguments,
                next: after,
                ..
            } => {
                let count = body.exit.child_slots();
                let at = stack(&scope, plan, arguments);
                let get = |v| known(&scope, v);
                let results = flow!().call(*target, arguments, count, at, get, &mut spills, outer);
                scope.extend(results);
                return self.scan(
                    after,
                    &mut plan.children[0],
                    &scope,
                    next,
                    reader,
                    symbols,
                    spills,
                );
            }
            Exit::TailCall {
                target, arguments, ..
            } => {
                let at = stack(&scope, plan, arguments);
                let get = |v| known(&scope, v);
                let count = plan.outputs.len();
                let results = flow!().call(*target, arguments, count, at, get, &mut spills, outer);
                flow!().returned(results.into_iter());
            }
            Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                flow!().returned([known(&scope, *value)].into_iter());
            }
            Exit::ReturnMany { values, .. } => {
                flow!().returned(values.iter().map(|&v| known(&scope, v)));
            }
            Exit::Continue(values) => {
                flow!().repeat(&list(&scope, values), &spills);
            }
            Exit::Yield(values) => return Some((list(&scope, values), spills)),
        }
        None
    }

    /// Spread owner types, then drop every access the table does not declare.
    fn apply_owners(
        &mut self,
        table: &crate::owners::Table,
        bodies: &[(u32, Function, Plan)],
    ) -> (crate::owners::Report, crate::owners::Table) {
        let mut report = crate::owners::Report {
            renames: table.renames.clone(),
            ..Default::default()
        };
        let mut types = BTreeMap::new();
        for (base, ty) in std::mem::take(&mut self.types) {
            types.entry(self.root(base)).or_insert(ty);
        }
        for (original, owner) in &table.originals {
            let Some(base) = Base::parse(original) else {
                continue;
            };
            let root = self.root(base);
            let why = if !self.parents.contains_key(&base) {
                "no such view in this export"
            } else if types.get(&root).is_some_and(|ty| ty != owner) {
                "the view already has another type"
            } else {
                types.insert(root, owner.clone());
                continue;
            };
            report
                .unmatched
                .push((original.clone(), owner.clone(), why));
        }
        let mut flow = self.flow.take().unwrap();
        let visits = std::mem::take(&mut flow.visits);
        // How far the accesses through each base go.
        let mut accessed = BTreeMap::new();
        for &(spot, width, _) in visits.values().flat_map(|v| &v.accesses) {
            if let flow::Spot::At(base, offset) = spot {
                let end = accessed.entry(base).or_insert(0);
                if offset <= i32::MAX as u32 {
                    *end = (offset + width).max(*end);
                }
            }
        }
        let mut search = unnamed::Search::new(table);
        let (found, mut trace) = loop {
            let (found, trace) =
                (flow.clone()).solve(&search.table, &types, &accessed, |b| self.root(b));
            let mut held: BTreeMap<_, _> = types.iter().map(|(b, ty)| (*b, ty)).collect();
            held.extend(found.iter().map(|(b, ty)| (*b, ty)));
            let accesses = visits.iter().flat_map(|(&id, v)| {
                (v.accesses.iter()).filter_map(move |&(spot, width, _)| match spot {
                    flow::Spot::At(base, offset) => Some((id, base, offset, width)),
                    _ => None,
                })
            });
            let accesses = accesses.map(|(id, base, offset, width)| {
                let root = self.root(base);
                (id, root, offset, width)
            });
            if !search.learn(&held, &trace, accesses) {
                break (found, trace);
            }
        };
        report.unnamed = search.report();
        let table = search.table;
        let table = &table;
        report.conflicts = std::mem::take(&mut trace.conflicts);
        report.inputs = std::mem::take(&mut trace.parameters);
        for (base, ty) in found {
            types.entry(base).or_insert(ty);
        }
        self.types = types;
        report.usage = self.usage(table);
        for (&id, visits) in &visits {
            let locals = trace.locals.get(&id).map_or(&[][..], Vec::as_slice);
            let locals = locals::kept(table, visits, locals);
            let visits = visits.accesses.iter();
            let visits = visits.map(|v| self.visit(table, &trace, &report.usage, &locals, v));
            let visits = visits.collect();
            report.visits.insert(id, visits);
        }
        if !table.extended.is_empty() {
            report.extended = self.extended(table, bodies, visits, &trace);
        }
        for (&id, &n) in &self.unknown {
            report.sites.entry(id).or_default().unknown += n;
        }
        let mut accesses = std::mem::take(&mut self.accesses);
        accesses.retain(|&(site, access, store, _)| {
            let root = self.root(site.base);
            let row = report.sites.entry(site.base.0).or_default();
            let ty = self.types.get(&root);
            let inner = trace.inner(table, root, site.offset);
            let inner = inner.filter(|_| ty.is_none());
            report.accesses.push(crate::owners::Access {
                function: site.base.0,
                ty: ty.or(inner.map(|i| i.0)).cloned(),
                offset: inner.map_or(site.offset, |i| i.1),
                width: access.bits() / 8,
                store,
                rule: match (trace.rules.get(&root), ty) {
                    (Some(rule), _) => rule,
                    (None, Some(_)) => "declared",
                    (None, None) if inner.is_some() => "element",
                    (None, None) if trace.clashes.contains(&root) => "conflict",
                    (None, None) => "none",
                },
            });
            let Some(ty) = ty else {
                *if inner.is_some() {
                    &mut row.interior
                } else {
                    &mut row.untyped
                } += 1;
                return site.base.1 < DERIVED;
            };
            let part = (site.offset, access.bits() / 8);
            match table.resolve(ty, site.offset, access) {
                Ok(_) => {
                    row.typed += 1;
                    true
                }
                Err(crate::owners::Reject::Undeclared)
                    if table
                        .vacant(ty, part.0, part.1)
                        .and_then(|(_, ty, at)| report.usage.get(ty)?.get(&(at, part.1)))
                        .is_some_and(|used| used.declined.is_none()) =>
                {
                    row.used += 1;
                    true
                }
                Err(crate::owners::Reject::Device) => {
                    row.device += 1;
                    false
                }
                Err(crate::owners::Reject::Opaque) => {
                    row.opaque += 1;
                    false
                }
                Err(crate::owners::Reject::Packed) => {
                    row.packed += 1;
                    false
                }
                Err(_)
                    if table
                        .vacant(ty, part.0, part.1)
                        .and_then(|(_, ty, at)| report.usage.get(ty)?.get(&(at, part.1)))
                        .is_some_and(|used| used.declined == Some(crate::owners::PACKED)) =>
                {
                    row.packed += 1;
                    false
                }
                Err(why) => {
                    if table.declares(ty) {
                        row.rejected += 1;
                    } else {
                        row.undeclared += 1;
                    }
                    report.reject(ty, site.offset, access, why, store, site.base.0);
                    false
                }
            }
        });
        self.accesses = accesses;
        // Both sides have what the evidence gives them, so only now can one
        // view stand for both.
        for (caller, callee) in std::mem::take(&mut self.links) {
            let [a, b] = [caller, callee].map(|base| self.root(base));
            if self.types.get(&a) == self.types.get(&b) {
                self.forward(caller, callee);
            }
        }
        (report, table.clone())
    }

    /// Parts of each type that the program uses and the table leaves out.
    fn usage(&mut self, table: &crate::owners::Table) -> Parts {
        let mut out = Parts::new();
        let accesses = std::mem::take(&mut self.accesses);
        for &(site, access, store, _) in &accesses {
            let root = self.root(site.base);
            let Some(ty) = self.types.get(&root) else {
                continue;
            };
            let open = table.resolve(ty, site.offset, access);
            if crate::owners::placeholder(ty) || open != Err(crate::owners::Reject::Undeclared) {
                continue;
            }
            let width = access.bits() / 8;
            let Some((_, ty, at)) = table.vacant(ty, site.offset, width) else {
                continue;
            };
            let parts = out.entry(ty.to_owned()).or_default();
            let part = parts.entry((at, width)).or_default();
            *if store {
                &mut part.writes
            } else {
                &mut part.reads
            } += 1;
            part.functions.insert(site.base.0);
        }
        self.accesses = accesses;
        // A word read here points to a record if every reader agrees on it.
        let mut targets = BTreeMap::<(String, u32), Option<String>>::new();
        for (site, loaded) in self.pointers.clone() {
            let (parent, Some(loaded)) = (self.root(site.base), loaded) else {
                continue;
            };
            let Some(ty) = self.types.get(&parent).cloned() else {
                continue;
            };
            let loaded = self.root(loaded);
            let held = self.types.get(&loaded).cloned();
            let Some((_, ty, at)) = table.vacant(&ty, site.offset, 4) else {
                continue;
            };
            targets
                .entry((ty.to_owned(), at))
                .and_modify(|t| *t = t.take().filter(|t| Some(t) == held.as_ref()))
                .or_insert(held);
        }
        for (ty, parts) in &mut out {
            table.settle_usage(ty, parts);
            for (&(offset, width), part) in parts {
                if width == 4 {
                    part.pointee = targets.remove(&(ty.clone(), offset)).flatten();
                }
            }
        }
        out
    }

    /// What the pass makes of one access.
    fn visit(
        &mut self,
        table: &crate::owners::Table,
        trace: &flow::Trace,
        usage: &Parts,
        locals: &[locals::Local],
        &(spot, width, store): &(flow::Spot, u32, bool),
    ) -> crate::owners::Visit {
        use crate::owners::Reject;
        let (mut ty, mut at, mut source) = (None, 0, None);
        let mut rule = "";
        let mut stepped = None;
        let declared = |name: &str, offset| match table.resolve_bytes(name, offset, width) {
            Ok(_) => "field",
            Err(Reject::Undeclared) => {
                let place = table.vacant(name, offset, width);
                let part = place.and_then(|(_, ty, at)| usage.get(ty)?.get(&(at, width)));
                match part {
                    Some(part) => part.declined.unwrap_or("declared from usage"),
                    None => "undeclared field",
                }
            }
            Err(Reject::Device) => "device memory",
            Err(Reject::Opaque) => "union range",
            Err(Reject::Packed) => crate::owners::PACKED,
            Err(Reject::Width) => "other width",
            Err(Reject::OutsideOwner) => "past base: derived or interior",
            Err(Reject::Ambiguous | Reject::Union) => "undecided union",
        };
        let outcome = match spot {
            flow::Spot::Local(place) => {
                let mut parts = locals
                    .iter()
                    .filter_map(|l| Some((l, l.part(place, width)?)));
                match parts.next() {
                    Some((local, offset)) => {
                        (ty, at, rule) = (Some(local.ty.clone()), offset, "frame");
                        declared(&local.ty, offset)
                    }
                    None => "stack",
                }
            }
            flow::Spot::Global(_) => "global",
            flow::Spot::Unknown => "computed",
            flow::Spot::At(base, offset) => {
                let root = self.root(base);
                let inner = trace.inner(table, root, offset);
                at = offset;
                rule = trace.rules.get(&root).copied().unwrap_or("declared");
                let known = self.types.get(&root).or(inner.map(|i| i.0));
                if known.is_some_and(|ty| table.unnamed(ty)) {
                    rule = "unnamed record";
                }
                if let Some(name) = self.types.get(&root) {
                    ty = Some(name.clone());
                    declared(name, offset)
                } else if let Some((name, inside)) = inner {
                    ty = Some(name.clone());
                    at = inside;
                    if trace.strides.contains_key(&root) && !table.unnamed(name) {
                        rule = "element";
                    }
                    "inside a record"
                } else if let Some((name, start, step)) = trace.strides.get(&root)
                    && *step == width
                    && offset == 0
                    && !table.unnamed(name)
                {
                    // Every word of a part, one after another.
                    (ty, at, rule) = (Some(name.clone()), *start, "run");
                    "run of words"
                } else if trace.frames.contains(&root) {
                    "stack"
                } else {
                    let origin = trace.origins.get(&root);
                    let start = trace.strides.get(&root).map(|s| s.1);
                    stepped = start.map(|start| start.wrapping_add(offset));
                    source = trace.roots.get(&root).cloned();
                    origin.map_or("no source", |o| o.describe())
                }
            }
        };
        crate::owners::Visit {
            width,
            store,
            ty,
            offset: at,
            outcome,
            source,
            rule,
            stepped,
        }
    }

    /// Follow the fields that a package outside the program makes larger.
    fn extended(
        &mut self,
        table: &crate::owners::Table,
        bodies: &[(u32, Function, Plan)],
        visits: BTreeMap<u32, flow::Visits>,
        trace: &flow::Trace,
    ) -> widen::Widened {
        let types: BTreeMap<_, _> = (table.types.keys())
            .enumerate()
            .map(|(n, ty)| (ty.as_str(), n))
            .collect();
        let mut place = |spot| match spot {
            flow::Spot::Local(at) => widen::Place::Local(at),
            flow::Spot::Global(at) => widen::Place::Global(at),
            flow::Spot::Unknown => widen::Place::Unknown,
            flow::Spot::At(base, offset) => {
                let root = self.root(base);
                let (ty, offset) = match trace.inner(table, root, offset) {
                    Some((ty, at)) => (Some(ty), at),
                    None => (self.types.get(&root), offset),
                };
                match ty.and_then(|ty| Some((*types.get(ty.as_str())?, table.types[ty].size))) {
                    // An index known in advance moves by whole records.
                    Some((ty, Some(size))) => {
                        let at = i64::from(offset as i32).rem_euclid(size.into());
                        widen::Place::Field(ty, at as u32)
                    }
                    Some((ty, None)) => widen::Place::Field(ty, offset),
                    None => widen::Place::Unknown,
                }
            }
        };
        let mut places = BTreeMap::new();
        for (id, v) in visits {
            let body = widen::Body {
                accesses: v.accesses.iter().map(|a| place(a.0)).collect(),
                calls: v.calls,
            };
            places.insert(id, body);
        }
        let fields: Vec<_> = (table.extended.iter())
            .map(|(ty, f)| (format!("{ty}.{}", f.name), types[ty.as_str()], f.clone()))
            .collect();
        widen::Widened {
            takers: widen::takers(&places, &fields),
            uses: widen::find(bodies, &places, &fields),
        }
    }

    fn resolve_pointers(&mut self, layouts: &mut BTreeMap<Base, Layout>) {
        // Only compare roots after all directly linked arguments have been
        // processed. Never unify two records just because their offsets fit.
        let mut targets = BTreeMap::new();
        for (site, loaded) in std::mem::take(&mut self.pointers) {
            let field = (self.root(site.base), site.offset);
            let target = loaded.map(|base| self.root(base));
            let prior = targets.entry(field).or_insert(target);
            if *prior != target {
                *prior = None;
            }
        }
        for ((parent, offset), target) in targets {
            let Some(target) = target else { continue };
            let Some(child) = layouts.get(&target) else {
                continue;
            };
            let name = child.name(target);
            // Shared types cannot depend on a private view.
            if layouts.get(&parent).is_some_and(|l| l.nominal.is_some()) && child.nominal.is_none()
            {
                continue;
            }
            if let Some(layout) = layouts.get_mut(&parent) {
                let Some(field) = layout.fields.get(&offset) else {
                    continue;
                };
                let getter = format!("{}_view", field.name);
                if layout.fields.values().any(|f| f.name == getter) {
                    continue;
                }
                layout.fields.get_mut(&offset).unwrap().pointee = Some(name);
            }
        }
    }
}

type Parts = BTreeMap<String, BTreeMap<(u32, u32), crate::owners::Usage>>;

/// Offset and width chosen for each field of a named type.
#[derive(Default)]
struct Kept(BTreeMap<Base, BTreeMap<u32, Type>>);

impl Kept {
    fn accepts(&self, base: Base, offset: u32, ty: Type) -> bool {
        self.0
            .get(&base)
            .is_none_or(|fields| fields.get(&offset) == Some(&ty))
    }
}

impl Evidence {
    /// Gather every base of one named type into a single layout. Bodies can
    /// disagree about a union or an array. The most used width wins, and the
    /// other accesses stay as plain guest reads and writes.
    fn join_types(
        &mut self,
        layouts: &mut BTreeMap<Base, Layout>,
        owners: Option<&crate::owners::Table>,
    ) -> Kept {
        let mut kept = Kept::default();
        let mut first = BTreeMap::<String, Base>::new();
        let bases: Vec<_> = self.parents.keys().copied().collect();
        for base in bases {
            let root = self.root(base);
            let Some(ty) = self.types.get(&root) else {
                continue;
            };
            let head = *first.entry(ty.clone()).or_insert(root);
            self.parents.insert(root, head);
        }
        for (name, &head) in &first {
            layouts.entry(head).or_default().nominal = Some(name.clone());
        }
        let mut counts = BTreeMap::<Base, Vec<(u32, Type, usize)>>::new();
        for i in 0..self.accesses.len() {
            let (site, ty, ..) = self.accesses[i];
            let root = self.root(site.base);
            if layouts.contains_key(&root) {
                let rows = counts.entry(root).or_default();
                match rows.iter_mut().find(|r| (r.0, r.1) == (site.offset, ty)) {
                    Some(row) => row.2 += 1,
                    None => rows.push((site.offset, ty, 1)),
                }
            }
        }
        for (base, mut rows) in counts {
            let named = owners.zip(layouts[&base].nominal.as_deref());
            let declared =
                |offset, ty| named.is_some_and(|(t, n)| t.resolve(n, offset, ty).is_ok());
            rows.sort_by_key(|&(offset, ty, n)| {
                let rank = (!declared(offset, ty), std::cmp::Reverse(n));
                (rank, offset, ty.bits())
            });
            let fields = kept.0.entry(base).or_default();
            for (offset, ty, _) in rows {
                let end = |offset: u32, ty: Type| u64::from(offset) + u64::from(ty.bits() / 8);
                if offset <= i32::MAX as u32
                    && fields.iter().all(|(&at, &other)| {
                        end(at, other) <= u64::from(offset) || end(offset, ty) <= u64::from(at)
                    })
                {
                    fields.insert(offset, ty);
                }
            }
        }
        kept
    }
}

pub(super) fn children(body: &Block, plan: &mut Plan, mut visit: impl FnMut(&Block, &mut Plan)) {
    children_with_slots(body, plan, |b, p, _| visit(b, p));
}

// Only the continuation inherits the new slots of a join. Visiting the arms
// with those slots would shift the indices of every load local to an arm.
pub(super) fn children_with_slots(
    body: &Block,
    plan: &mut Plan,
    mut visit: impl FnMut(&Block, &mut Plan, usize),
) {
    match &body.exit {
        Exit::Branch { yes, no, .. } | Exit::Join { yes, no, .. } => {
            visit(yes, &mut plan.children[0], 0);
            visit(no, &mut plan.children[1], 0);
            if let Exit::Join { next, .. } = &body.exit {
                visit(next, &mut plan.children[2], body.exit.child_slots());
            }
        }
        Exit::Loop { body: next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            visit(next, &mut plan.children[0], body.exit.child_slots())
        }
        _ => {}
    }
}

#[derive(Default)]
struct Layout {
    inference: Option<LayoutInference>,
    returned: BTreeSet<u32>,
    steps: BTreeMap<u32, BTreeSet<counter::Action>>,
    functions: BTreeSet<u32>,
    fields: BTreeMap<u32, RecoveredField>,
    readers: BTreeSet<u32>,
    memory: BTreeSet<u32>,
    conflict: bool,
    record: Option<Record>,
    nominal: Option<String>,
    /// Field names come from an owner table.
    declared: bool,
}

impl Layout {
    fn add(&mut self, site: Site, ty: Type, store: bool, reader: bool) {
        let offset = site.offset;
        self.functions.insert(site.base.0);
        let f = self.fields.entry(offset).or_insert(RecoveredField {
            name: field_name(None, offset, false),
            offset,
            ty,
            pointee: None,
            reads: 0,
            writes: 0,
            readers: BTreeSet::new(),
            writers: BTreeSet::new(),
        });
        self.conflict |= f.ty != ty;
        if store {
            f.writes += 1;
            f.writers.insert(site.base.0);
        } else {
            f.reads += 1;
            f.readers.insert(site.base.0);
            if reader {
                self.readers.insert(offset);
            } else {
                self.memory.insert(offset);
            }
        }
    }

    fn compatible(&self) -> bool {
        let mut end = 0;
        !self.conflict
            && self.fields.len() >= if self.nominal.is_some() { 1 } else { 2 }
            && self.fields.values().all(|f| {
                if f.offset < end || f.offset > i32::MAX as u32 {
                    return false;
                }
                end = f.offset + f.ty.bits() / 8;
                true
            })
    }

    fn accepts(&self, record: Record) -> bool {
        let mut names = BTreeSet::new();
        let mut offsets = BTreeSet::new();
        record.name.starts_with(|c: char| c.is_ascii_uppercase())
            && record.name.bytes().all(|c| c.is_ascii_alphanumeric())
            && !record.name.starts_with("View")
            && !matches!(
                record.name,
                "Self"
                    | "Extended"
                    | "Float32"
                    | "GuestHandle"
                    | "GuestTable"
                    | "FnMut"
                    | "FnOnce"
                    | "Host"
                    | "Memory"
                    | "Transfer"
                    | "Result"
                    | "Ok"
                    | "Err"
                    | "E"
            )
            && record.fields.iter().all(|&(offset, _, name)| {
                symbols::local_name(name)
                    && !name.starts_with("set_")
                    && !name.starts_with("read_")
                    && names.insert(name)
                    && offsets.insert(offset)
            })
            && self.fields.iter().all(|(&offset, field)| {
                record
                    .fields
                    .iter()
                    .any(|&(o, t, _)| offset == o && field.ty == t)
            })
    }

    fn name(&self, base: Base) -> String {
        if let Some(name) = &self.nominal {
            return name.clone();
        }
        self.inference
            .as_ref()
            .and_then(LayoutInference::type_name)
            .unwrap_or_else(|| self.record.map_or_else(|| base.name(), |r| r.name.into()))
    }

    fn render(self, base: Base) -> RecoveredStruct {
        let name = self.name(base);
        let mut source = format!("#[derive(Clone, Copy)]\nstruct {name}(u32);\n\nimpl {name} {{\n");
        for (&offset, f) in &self.fields {
            let field = &f.name;
            let ty = f.ty.rust();
            let width = f.ty.bits() / 8;
            let address = if offset == 0 {
                "self.0".into()
            } else {
                format!("self.0.wrapping_add({offset:#x})")
            };
            let cast = if f.ty == Type::U32 {
                String::new()
            } else {
                format!(".map(|v| v as {ty})")
            };
            if self.readers.contains(&offset) {
                writeln!(source, "    fn read_{field}<E>(self, read: impl FnOnce(u32, u8) -> Result<u32, E>) -> Result<{ty}, E> {{\n        read({address}, {width}){cast}\n    }}").unwrap();
                if let Some(child) = &f.pointee {
                    writeln!(source, "    fn read_{field}_view<E>(self, read: impl FnOnce(u32, u8) -> Result<u32, E>) -> Result<{child}, E> {{\n        self.read_{field}(read).map({child})\n    }}").unwrap();
                }
            }
            if self.memory.contains(&offset) {
                writeln!(source, "    fn {field}<E>(self, memory: &mut impl Memory<Error = E>) -> Result<{ty}, E> {{\n        memory.read({address}, {width}){cast}\n    }}").unwrap();
                if let Some(child) = &f.pointee {
                    writeln!(source, "    fn {field}_view<E>(self, memory: &mut impl Memory<Error = E>) -> Result<{child}, E> {{\n        self.{field}(memory).map({child})\n    }}").unwrap();
                }
            }
            if f.writes != 0 {
                let word = if f.ty == Type::U32 {
                    "value"
                } else {
                    "u32::from(value)"
                };
                writeln!(source, "    fn set_{field}<E>(self, memory: &mut impl Memory<Error = E>, value: {ty}) -> Result<(), E> {{\n        memory.write({address}, {width}, {word})\n    }}").unwrap();
            }
            for &action in self.steps.get(&offset).into_iter().flatten() {
                let method = action.method(field);
                let op = action.arithmetic();
                writeln!(source, "    fn {method}<E>(self, memory: &mut impl Memory<Error = E>) -> Result<{ty}, E> {{").unwrap();
                if action.writes() {
                    writeln!(source, "        let count = self.{field}(memory)?.{op}(1);\n        self.set_{field}(memory, count)?;\n        Ok(count)").unwrap();
                } else {
                    writeln!(source, "        Ok(self.{field}(memory)?.{op}(1))").unwrap();
                }
                writeln!(source, "    }}").unwrap();
            }
        }
        source.push('}');
        RecoveredStruct {
            name,
            inference: self.inference,
            functions: self.functions.into_iter().collect(),
            fields: self.fields.into_values().collect(),
            source,
        }
    }
}

pub(super) fn recover(
    bodies: &mut [(u32, Function, Plan)],
    symbols: Option<&Symbols>,
    report: &mut Option<crate::owners::Report>,
) -> Vec<RecoveredStruct> {
    // Learned roles come from the tool's own recovery alone. Run it without
    // signatures, so no symbol can reach a network, then carry them over.
    let learned = symbols.filter(|s| s.signatures.is_some()).map(|s| {
        let mut copy = bodies.to_vec();
        let symbols = Symbols {
            signatures: None,
            owners: None,
            ..s.clone()
        };
        recover(&mut copy, Some(&symbols), &mut None);
        copy
    });
    let owners = symbols.and_then(|s| s.owners.as_deref());
    let mut evidence = Evidence {
        flow: owners.map(|_| Flow::default()),
        ..Evidence::default()
    };
    // Discovery supplies callee-first order, so forwarding can follow any
    // number of direct links without traversing the guest graph recursively.
    for (id, f, plan) in bodies.iter_mut() {
        if plan.transform.is_some() {
            continue;
        }
        let mut inputs: Vec<_> = f
            .inputs
            .iter()
            .enumerate()
            .map(|(slot, (_, ty))| {
                let stack = plan
                    .frame
                    .as_ref()
                    .is_some_and(|frame| frame.offset(Value::Slot(slot)).is_some());
                (*ty == Type::U32 && !stack).then_some(Site {
                    typed_pointer: false,
                    role: None,
                    repeated: false,
                    base: Base(*id, slot),
                    record: None,
                    slot,
                    offset: 0,
                })
            })
            .map(Known::new)
            .collect();
        if let Some(flow) = &mut evidence.flow {
            flow.enter(*id, &mut inputs);
        }
        if let (Some(symbols), Some(flow)) = (symbols, &mut evidence.flow) {
            let ways = choices::ways(*id, &plan.arrangements, |shape| {
                contracts::record_handle(shape, symbols).map(str::to_owned)
            });
            flow.choose(ways);
        }
        if let Some(symbols) = symbols
            && let Some(contract) = &plan.contract
        {
            for (slot, input) in inputs.iter().enumerate() {
                if input.site.is_some()
                    && let Some(p) = contract.register(slot)
                    && let Some(ty) = contracts::record_handle(&p.shape, symbols)
                {
                    evidence.types.insert(Base(*id, slot), ty.to_owned());
                    if let Some(flow) = evidence.flow.as_mut().filter(|_| contract.placed) {
                        flow.placed.insert(Base(*id, slot));
                    }
                }
            }
            if let Some(flow) = &mut evidence.flow {
                if let Some(ty) = contracts::record_handle(&contract.result, symbols)
                    && !crate::owners::placeholder(ty)
                {
                    flow.declare(ty);
                }
                for p in &contract.parameters {
                    if contracts::record_handle(&p.shape, symbols).is_none() {
                        flow.close(&p.place);
                    }
                }
            }
        }
        let reader = !plan.writes && !plan.calls && !plan.wide;
        evidence.scan(
            &f.body,
            plan,
            &inputs,
            &mut Base(*id, inputs.len()),
            reader,
            symbols,
            BTreeMap::new(),
        );
        if let Some(flow) = &mut evidence.flow {
            flow.leave();
        }
    }
    let mut described = None;
    if let Some(table) = owners {
        let (found, table) = evidence.apply_owners(table, bodies);
        *report = Some(found);
        described = Some(table);
    }
    let owners = described.as_ref();
    let mut layouts = BTreeMap::<Base, Layout>::new();
    let kept = evidence.join_types(&mut layouts, owners);
    for (s, ty, store, reader) in std::mem::take(&mut evidence.accesses) {
        let root = evidence.root(s.base);
        if !kept.accepts(root, s.offset, ty) {
            if let (Some(report), Some(name)) = (&mut *report, evidence.types.get(&root))
                && owners.is_some_and(|t| t.resolve(name, s.offset, ty).is_ok())
            {
                let row = report.sites.entry(s.base.0).or_default();
                (row.typed, row.rejected) = (row.typed - 1, row.rejected + 1);
                let why = crate::owners::Reject::Union;
                report.reject(name, s.offset, ty, why, store, s.base.0);
            }
            continue;
        }
        layouts
            .entry(evidence.root(s.base))
            .or_default()
            .add(s, ty, store, reader);
    }
    layouts.retain(|_, layout| layout.compatible());
    for layout in layouts.values_mut() {
        let Some((table, name)) = owners.zip(layout.nominal.as_deref()) else {
            continue;
        };
        layout.declared = true;
        let mut taken = BTreeSet::new();
        for f in layout.fields.values_mut() {
            f.name = match table.resolve(name, f.offset, f.ty) {
                Ok(place) => place.name,
                Err(_) => match table.vacant(name, f.offset, f.ty.bits() / 8) {
                    Some((path, _, at)) => path + &crate::owners::usage_name(at),
                    None => crate::owners::usage_name(f.offset),
                },
            };
            // `a_1` can be a field and also the second element of `a`.
            if !taken.insert(f.name.clone()) {
                write!(f.name, "_at_{:x}", f.offset).unwrap();
                taken.insert(f.name.clone());
            }
        }
    }
    if let Some(symbols) = symbols {
        for base in std::mem::take(&mut evidence.returned) {
            if let Some(layout) = layouts.get_mut(&evidence.root(base)) {
                layout.returned.insert(base.0);
            }
        }
        let mut hints = BTreeMap::<Base, BTreeSet<_>>::new();
        for (id, f, _) in bodies.iter() {
            for i in 0..f.inputs.len() {
                if symbols.records.contains_key(&(*id, i)) {
                    hints
                        .entry(evidence.root(Base(*id, i)))
                        .or_default()
                        .insert((*id, i));
                }
            }
        }
        let mut taken: BTreeSet<&str> = symbols
            .signatures
            .iter()
            .flat_map(|t| t.types.keys().map(String::as_str))
            .collect();
        for (&base, keys) in &hints {
            let Some(layout) = layouts.get_mut(&base) else {
                continue;
            };
            let record = symbols.records[keys.first().unwrap()];
            if keys.iter().all(|k| symbols.records[k] == record)
                && layout.accepts(record)
                && taken.insert(record.name)
            {
                layout.record = Some(record);
                for &(offset, _, name) in record.fields {
                    if let Some(f) = layout.fields.get_mut(&offset) {
                        f.name = name.into();
                    }
                }
            }
        }
        let mut proposals = BTreeMap::new();
        let mut counts = BTreeMap::<String, usize>::new();
        for (&base, layout) in &layouts {
            if hints.contains_key(&base) || layout.nominal.is_some() {
                continue;
            }
            if let Some(inference) =
                symbols
                    .layouts
                    .infer(&layout.functions, &layout.returned, &layout.fields)
            {
                if let Some(name) = inference.type_name() {
                    *counts.entry(name).or_default() += 1;
                }
                proposals.insert(base, inference);
            }
        }
        for (base, inference) in proposals {
            if let Some(name) = inference.type_name()
                && (counts[&name] != 1 || taken.contains(name.as_str()))
            {
                continue;
            }
            let layout = layouts.get_mut(&base).unwrap();
            for (field, label) in layout.fields.values_mut().zip(&inference.fields) {
                field.name.clone_from(label);
            }
            layout.inference = Some(inference);
        }
    }
    fn apply(
        body: &Block,
        plan: &mut Plan,
        evidence: &mut Evidence,
        layouts: &BTreeMap<Base, Layout>,
    ) {
        plan.fields.retain(|&index, s| {
            s.base = evidence.root(s.base);
            let Some(layout) = layouts.get(&s.base) else {
                return false;
            };
            let access = match body.ops[index] {
                Op::Load { ty, .. } => ty,
                Op::Store {
                    value: Value::Slot(i),
                    ..
                } => plan.types[i],
                Op::Store {
                    value: Value::Literal(ty, _),
                    ..
                } => ty,
                _ => return false,
            };
            if layout.fields.get(&s.offset).is_none_or(|f| f.ty != access) {
                return false;
            }
            if let Some(name) = &layout.nominal {
                plan.labels.insert(
                    index,
                    Label {
                        owner: Some(name.clone()),
                        stem: None,
                        field: layout
                            .declared
                            .then(|| layout.fields[&s.offset].name.clone()),
                    },
                );
                return true;
            }
            s.record = layout.record;
            if let Some(hint) = &layout.inference {
                plan.labels.insert(
                    index,
                    Label {
                        owner: hint.type_name(),
                        stem: hint.owner.clone(),
                        field: (!hint.fields.is_empty())
                            .then(|| layout.fields[&s.offset].name.clone()),
                    },
                );
            }
            true
        });
        children(body, plan, |child, p| apply(child, p, evidence, layouts));
        plan.count_uses(body);
    }
    for (_, f, plan) in bodies.iter_mut() {
        apply(&f.body, plan, &mut evidence, &layouts);
    }
    if symbols.is_some() {
        let roles = match &learned {
            Some(learned) => naming::carry(bodies, learned),
            None => naming::annotate(bodies),
        };
        for ((base, offset), (role, repeated)) in roles {
            if layouts[&base].record.is_some()
                || layouts[&base].declared
                || layouts[&base]
                    .inference
                    .as_ref()
                    .is_some_and(|i| !i.fields.is_empty())
            {
                continue;
            }
            let field = layouts
                .get_mut(&base)
                .unwrap()
                .fields
                .get_mut(&offset)
                .unwrap();
            field.name = field_name(Some(role), offset, repeated);
        }
        fn steps(body: &Block, plan: &mut Plan, layouts: &mut BTreeMap<Base, Layout>) {
            counter::recover(body, plan);
            for step in &plan.steps {
                let site = plan.fields[&step.store];
                layouts
                    .get_mut(&site.base)
                    .unwrap()
                    .steps
                    .entry(site.offset)
                    .or_default()
                    .insert(step.action);
            }
            children(body, plan, |b, p| steps(b, p, layouts));
        }
        for (_, f, plan) in bodies.iter_mut() {
            steps(&f.body, plan, &mut layouts);
        }
    }
    evidence.resolve_pointers(&mut layouts);
    fn mark_pointers(body: &Block, plan: &mut Plan, layouts: &BTreeMap<Base, Layout>) {
        for site in plan.fields.values_mut() {
            site.typed_pointer = layouts[&site.base].fields[&site.offset].pointee.is_some();
        }
        children(body, plan, |b, p| mark_pointers(b, p, layouts));
    }
    for (_, f, plan) in bodies.iter_mut() {
        mark_pointers(&f.body, plan, &layouts);
    }
    layouts
        .into_iter()
        .map(|(base, layout)| layout.render(base))
        .collect()
}
