//! Infer field offsets from address provenance. A view holds only a guest
//! address. Every getter and setter performs exactly one adapter operation.
use super::{validate::Plan, *};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Base(u32, usize);

impl Base {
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
            let a = self.root(caller);
            let b = self.root(callee);
            self.parents.insert(a.min(b), a.min(b));
            self.parents.insert(a.max(b), a.min(b));
        }
    }

    fn scan(
        &mut self,
        body: &Block,
        plan: &mut Plan,
        outer: &[Option<Site>],
        next: &mut Base,
        reader: bool,
    ) {
        let mut scope = outer.to_vec();
        for (index, &op) in body.ops.iter().enumerate() {
            let get = |v| match v {
                Value::Slot(i) => scope[i],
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
            let value = match op {
                Op::Wide { store: Some(_), .. }
                | Op::Store { .. }
                | Op::CheckFrame { .. }
                | Op::CheckTarget { .. }
                | Op::StoreFence => continue,
                Op::Intrinsic(op, _) if !op.produces_value() => continue,
                Op::Load { ty: Type::U32, .. } => {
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
                    Some(s)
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
            scope.push(value);
        }
        if let Exit::Return(Value::Slot(slot))
        | Exit::ReturnWithStack {
            value: Value::Slot(slot),
            ..
        } = body.exit
            && let Some(Site {
                base, offset: 0, ..
            }) = scope[slot]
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
                    }) = scope[slot]
                {
                    self.forward(base, Base(link.target, i));
                }
            }
        }
        let outer = scope.len();
        children_with_slots(body, plan, |child, p, slots| {
            scope.resize(outer + slots, None);
            self.scan(child, p, &scope, next, reader)
        });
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
            if let Some(layout) = layouts.get_mut(&parent) {
                let getter = format!("{}_view", layout.fields[&offset].name);
                if layout.fields.values().any(|f| f.name == getter) {
                    continue;
                }
                layout.fields.get_mut(&offset).unwrap().pointee = Some(name);
            }
        }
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
            && self.fields.len() >= 2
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
) -> Vec<RecoveredStruct> {
    let mut evidence = Evidence::default();
    // Discovery supplies callee-first order, so forwarding can follow any
    // number of direct links without traversing the guest graph recursively.
    for (id, f, plan) in bodies.iter_mut() {
        if plan.transform.is_some() {
            continue;
        }
        let inputs: Vec<_> = f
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
            .collect();
        let reader = !plan.writes && !plan.calls && !plan.wide;
        evidence.scan(&f.body, plan, &inputs, &mut Base(*id, inputs.len()), reader);
    }
    let mut layouts = BTreeMap::<Base, Layout>::new();
    for (s, ty, store, reader) in std::mem::take(&mut evidence.accesses) {
        layouts
            .entry(evidence.root(s.base))
            .or_default()
            .add(s, ty, store, reader);
    }
    layouts.retain(|_, layout| layout.compatible());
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
        let mut taken = BTreeSet::new();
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
            if hints.contains_key(&base) {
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
        for ((base, offset), (role, repeated)) in naming::annotate(bodies) {
            if layouts[&base].record.is_some()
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
