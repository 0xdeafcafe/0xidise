//! Apply symbol signatures at the interface of a finished body. Evidence is
//! gathered from the lifted IR first. A contradiction drops the signature for
//! that function and is reported, never repaired.
use super::{blocks, validate::Plan, *};
use crate::signatures::{Contract, Evidence, Origin, Shape};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

/// Both views of one function whose code disagrees with its symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict {
    pub symbol: String,
    pub code: String,
    /// The one placement of the declared parameters that explains the code.
    pub resolution: Option<String>,
}

/// One shared Rust type for a named guest type.
#[derive(Debug)]
pub struct Nominal {
    pub origin: Origin,
    /// Fields recovered through any parameter of this type.
    pub fields: Vec<RecoveredField>,
    /// Definition and accessors.
    pub source: String,
    /// Functions whose Rust mentions the type.
    pub functions: BTreeSet<u32>,
}

/// Where an incoming value lives on entry.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Register(usize),
    Word(u32),
}

/// Sources a finished function uses, and those it dereferences.
#[derive(Clone, Default)]
struct Uses {
    used: BTreeSet<Source>,
    addresses: BTreeSet<Source>,
    words: u32,
    /// The incoming value that each result still is on every return.
    kept: Option<Vec<Option<Source>>>,
}

impl Uses {
    fn returns(&mut self, values: Vec<Option<Source>>) {
        self.kept = Some(match self.kept.take() {
            Some(kept) if kept.len() == values.len() => {
                let both = kept.into_iter().zip(values);
                both.map(|(a, b)| a.filter(|_| a == b)).collect()
            }
            // Returns that disagree about their results keep nothing.
            Some(_) => Vec::new(),
            None => values,
        });
    }
}

/// Track incoming values through constant displacements, spills and calls.
/// A register that is only saved, restored or returned was never an argument.
struct Scan<'a> {
    known: &'a BTreeMap<u32, Uses>,
    seen: Uses,
    /// Slot and value of the block's number in a loop over basic blocks.
    block: Option<(usize, u32)>,
    /// What each way back gives the next pass of the innermost loop.
    back: Vec<Pass>,
    depth: usize,
}

/// Incoming values in the slots of a loop and in the frame, and the number of
/// the block that reads them.
#[derive(Clone, PartialEq)]
struct Pass {
    block: Option<u32>,
    slots: Vec<Option<Source>>,
    spills: Spills,
}

/// Known contents of frame words, by byte offset from the return slot.
type Spills = BTreeMap<i32, Option<Source>>;

/// Loops inside each other to follow.
const NESTED: usize = 3;

impl Pass {
    /// Keep the values that both ways in agree on.
    fn meet(&self, other: &Self) -> Self {
        let slots = self.slots.iter().zip(&other.slots);
        let words = self.spills.keys().chain(other.spills.keys());
        Self {
            block: self.block,
            slots: slots.map(|(&a, &b)| a.filter(|_| a == b)).collect(),
            spills: words
                .map(|at| {
                    let (a, b) = (self.spills.get(at), other.spills.get(at));
                    (*at, a.copied().flatten().filter(|_| a == b))
                })
                .collect(),
        }
    }
}

/// Slot in the lifter's register order holding the stack pointer.
const STACK: usize = 4;

impl Scan<'_> {
    fn block(&mut self, body: &Block, plan: &Plan, outer: &[Option<Source>], mut spills: Spills) {
        let mut scope = outer.to_vec();
        let offset = |v| plan.frame.as_ref().and_then(|f| f.offset(v));
        for &op in &body.ops {
            if op.produces_value() && !op.has_effect() && plan.uses[scope.len()] == 0 {
                scope.push(None);
                continue;
            }
            let root = |v| match v {
                Value::Slot(i) => scope[i],
                _ => None,
            };
            let mut result = None;
            let mut operands = Vec::new();
            match op {
                Op::Load { address, ty } => {
                    if let Some(at) = offset(address) {
                        if let Some(&spill) = spills.get(&(at & !3)) {
                            result = spill;
                        } else if at >= 4 {
                            let n = at as u32 / 4;
                            self.seen.words = self.seen.words.max(n);
                            self.seen.used.insert(Source::Word(n));
                            result = (ty == Type::U32).then_some(Source::Word(n));
                        }
                    }
                    self.seen.addresses.extend(root(address));
                }
                Op::Wide { address, store, .. } => {
                    self.seen.addresses.extend(root(address));
                    operands.extend(store);
                }
                Op::Store { address, value } => {
                    self.seen.addresses.extend(root(address));
                    if let Some(at) = offset(address) {
                        spills.insert(at & !3, root(value));
                    } else {
                        operands.push(value);
                    }
                }
                Op::Binary(Binary::Add | Binary::Sub, v, Value::Literal(..))
                | Op::Binary(Binary::Add, Value::Literal(..), v) => result = root(v),
                // Writing a low byte or word keeps the rest of the register.
                Op::Binary(Binary::And, _, Value::Literal(Type::U32, n))
                | Op::Binary(Binary::And, Value::Literal(Type::U32, n), _)
                    if matches!(n as u32, 0xffff_ff00 | 0xffff_00ff | 0xffff_0000) => {}
                // Zeroing and all-ones idioms do not depend on the old value.
                Op::Binary(Binary::Xor | Binary::Sub, a, b) if a == b => {}
                Op::Binary(Binary::Or, _, Value::Literal(Type::U32, n))
                | Op::Binary(Binary::Or, Value::Literal(Type::U32, n), _)
                    if n as u32 == u32::MAX => {}
                Op::Binary(_, a, b) => operands.extend([a, b]),
                Op::Unary(_, v) | Op::Cast(_, v, _) => operands.push(v),
                Op::Select { condition, yes, no } => operands.extend([condition, yes, no]),
                Op::Divide {
                    high, low, divisor, ..
                } => operands.extend([high, low, divisor]),
                Op::Intrinsic(kind, values) => {
                    let mut values = &values[..kind.operands()];
                    if let Intrinsic::Atomic(..) = kind {
                        self.seen.addresses.extend(root(values[0]));
                        if let Some(at) = offset(values[0]) {
                            spills.insert(at & !3, None);
                        }
                        values = &values[1..];
                    }
                    operands.extend(values);
                }
                Op::CheckFrame { .. } | Op::CheckTarget { .. } | Op::StoreFence => {}
            }
            self.seen.used.extend(operands.into_iter().filter_map(root));
            if op.produces_value() {
                scope.push(result);
            }
        }
        let mut results = Vec::new();
        if let Exit::Call {
            target, arguments, ..
        }
        | Exit::CallMany {
            target, arguments, ..
        }
        | Exit::TailCall {
            target, arguments, ..
        } = &body.exit
        {
            let root = |v| match v {
                Value::Slot(i) => scope[i],
                _ => None,
            };
            self.seen.addresses.extend(root(*target));
            let base = arguments.get(STACK).and_then(|&v| offset(v));
            let word = |n: u32| *spills.get(&(base? + 4 * n as i32))?;
            if let Some(callee) = plan.link.as_ref().and_then(|l| self.known.get(&l.target)) {
                // A register that the callee saves comes back as a result.
                let kept = callee.kept.iter().flatten();
                results.extend(kept.map(|&source| match source? {
                    Source::Register(i) => root(*arguments.get(i)?),
                    Source::Word(n) => word(n),
                }));
                for (from, to) in [
                    (&callee.used, &mut self.seen.used),
                    (&callee.addresses, &mut self.seen.addresses),
                ] {
                    to.extend(from.iter().filter_map(|&source| match source {
                        Source::Register(i) => root(*arguments.get(i)?),
                        Source::Word(n) => word(n),
                    }));
                }
            } else if let Some(&Value::Literal(_, cleanup)) = arguments.get(9) {
                // The host contract states how many words the callee removes.
                self.seen
                    .used
                    .extend((1..=cleanup.min(128) as u32 / 4).filter_map(word));
            }
            // A callee may overwrite its arguments and anything below them.
            if let Some(base) = base {
                spills.retain(|&at, _| at > base);
            } else {
                spills.clear();
            }
        }
        let list = |values: &[Value]| {
            let root = |&v| match v {
                Value::Slot(i) => scope[i],
                Value::Literal(..) => None,
            };
            values.iter().map(root).collect::<Vec<_>>()
        };
        match &body.exit {
            Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                self.seen.returns(list(&[*value]));
            }
            Exit::ReturnMany { values, .. } => self.seen.returns(list(values)),
            Exit::TailCall { .. } => self.seen.returns(results.clone()),
            _ => {}
        }
        let start = scope.len();
        if let Some((slot, block)) = self.block
            && let Exit::Branch { yes, no, .. } = &body.exit
            && let Some(test) = blocks::chosen(body, start, slot)
        {
            let (arm, plan) = match test.holds(block) {
                true => (yes, &plan.children[0]),
                false => (no, &plan.children[1]),
            };
            return self.block(arm, plan, &scope, spills);
        }
        let pass = |values: &[Value], spills| Pass {
            block: match values.last() {
                Some(&Value::Literal(_, n)) => Some(n as u32),
                _ => None,
            },
            slots: list(values),
            spills,
        };
        match &body.exit {
            Exit::Loop { initial, body } => {
                let first = pass(initial, spills);
                return self.repeat(body, &plan.children[0], scope, first);
            }
            Exit::Continue(values) => return self.back.push(pass(values, spills)),
            _ => {}
        }
        let mut visit = |child: &Block, p: &Plan, extra: usize, spills| {
            scope.resize(start + extra, None);
            self.block(child, p, &scope, spills);
        };
        match &body.exit {
            Exit::Branch { yes, no, .. } | Exit::Join { yes, no, .. } => {
                visit(yes, &plan.children[0], 0, spills.clone());
                visit(no, &plan.children[1], 0, spills.clone());
                if let Exit::Join { next, .. } = &body.exit {
                    // Either arm can have changed the frame.
                    let kept = spills.keys().map(|&at| (at, None)).collect();
                    visit(next, &plan.children[2], body.exit.child_slots(), kept);
                }
            }
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                // The places agree only if every result is listed.
                let count = body.exit.child_slots();
                if results.len() != count {
                    results = vec![None; count];
                }
                scope.truncate(start);
                scope.extend(results);
                self.block(next, &plan.children[0], &scope, spills);
            }
            _ => {}
        }
    }

    /// Find what each pass of a loop starts with, then read each once.
    fn repeat(&mut self, body: &Block, plan: &Plan, mut scope: Vec<Option<Source>>, first: Pass) {
        let (outer, count) = (scope.len(), first.slots.len());
        let numbered = first.block.is_some() && blocks::numbered(body, outer, count);
        let around = (self.block, std::mem::take(&mut self.back));
        let seen = self.seen.clone();
        self.depth += 1;
        let mut first = first;
        if self.depth > NESTED {
            first.slots.fill(None);
            first.spills.values_mut().for_each(|word| *word = None);
        }
        let key = |pass: &Pass| pass.block.filter(|_| numbered);
        let mut read = |scan: &mut Self, pass: &Pass| {
            scan.block = key(pass).map(|block| (outer + count - 1, block));
            scope.truncate(outer);
            scope.extend(&pass.slots);
            scan.block(body, plan, &scope, pass.spills.clone());
            std::mem::take(&mut scan.back)
        };
        let mut work = BTreeSet::from([key(&first)]);
        let mut passes = BTreeMap::from([(key(&first), first)]);
        // Each round leaves fewer values, or is the last.
        while let Some(next) = work.pop_first() {
            let pass = passes[&next].clone();
            for way in read(self, &pass) {
                let to = key(&way);
                let new = passes.get(&to).map_or(way.clone(), |old| old.meet(&way));
                if passes.get(&to) != Some(&new) {
                    passes.insert(to, new);
                    work.insert(to);
                }
            }
        }
        // The first rounds believed more than what holds in the end.
        self.seen = seen;
        for pass in passes.values() {
            read(self, pass);
        }
        self.depth -= 1;
        (self.block, self.back) = around;
    }
}

/// Registers that hold data on entry, in the frontend's fixed order.
const DATA: [usize; 7] = [0, 1, 2, 3, 5, 6, 7];

fn gather(bodies: &[(u32, Function, Plan)]) -> BTreeMap<u32, Uses> {
    let mut known = BTreeMap::new();
    // Bodies arrive callee first, so a direct callee is already known.
    for (id, f, plan) in bodies {
        let roots: Vec<_> = (0..f.inputs.len())
            .map(|i| DATA.contains(&i).then_some(Source::Register(i)))
            .collect();
        let mut scan = Scan {
            known: &known,
            seen: Uses::default(),
            block: None,
            back: Vec::new(),
            depth: 0,
        };
        scan.block(&f.body, plan, &roots, BTreeMap::new());
        let mut seen = scan.seen;
        seen.used.extend(&seen.addresses);
        known.insert(*id, seen);
    }
    known
}

fn attach(plan: &mut Plan, contract: &Arc<Contract>) {
    plan.contract = Some(contract.clone());
    for child in &mut plan.children {
        attach(child, contract);
    }
}

fn attach_words(plan: &mut Plan, words: &Arc<Contract>) {
    plan.stack_words = Some(words.clone());
    for child in &mut plan.children {
        attach_words(child, words);
    }
}

/// Compare every signature with its body and keep the ones that agree.
pub(super) fn settle(
    graph: &mut LinkedGraph,
    bodies: &mut [(u32, Function, Plan)],
    symbols: &Symbols,
) {
    let Some(table) = &symbols.signatures else {
        return;
    };
    let uses = gather(bodies);
    for (id, _, plan) in bodies {
        let Some(contract) = table.contracts.get(id) else {
            continue;
        };
        let Uses {
            used,
            addresses,
            words,
            ..
        } = &uses[id];
        let registers = |set: &BTreeSet<Source>| {
            set.iter()
                .filter_map(|s| match *s {
                    Source::Register(i) => Some(i),
                    Source::Word(_) => None,
                })
                .collect()
        };
        let seen = Evidence {
            cleanup: symbols.cleanups.get(id).copied(),
            float_result: plan.outputs.contains(&Type::F80),
            stack_words: *words,
            registers: registers(addresses),
            used_registers: registers(used),
            addresses: addresses
                .iter()
                .filter_map(|s| match *s {
                    Source::Word(n) => Some(n),
                    Source::Register(_) => None,
                })
                .collect(),
        };
        let mut contract = contract.clone();
        let applies = match contract.check(&seen) {
            Ok(()) => true,
            Err((symbol, code)) => {
                let resolution = contract.relocate(&seen);
                let applies = resolution.is_some();
                graph.conflicts.insert(
                    *id,
                    Conflict {
                        symbol,
                        code,
                        resolution,
                    },
                );
                applies
            }
        };
        if applies {
            let contract = Arc::new(contract);
            attach(plan, &contract);
            graph.contracts.insert(*id, contract);
        } else {
            if let Some(words) = contract.stack_only(&seen) {
                attach_words(plan, &Arc::new(words));
            }
            if symbols.owners.is_some() {
                plan.arrangements = contract.arrangements(&seen);
            }
        }
    }
}

/// Input slots emitted with a shared type instead of a bare word.
pub(super) fn typed_inputs(f: &Function, plan: &Plan) -> BTreeMap<usize, String> {
    let Some(contract) = &plan.contract else {
        return BTreeMap::new();
    };
    // Loops reassign parameters, and scalar maths shadows them as floats.
    let scalar = f.body.ops.iter().all(|op| !op.has_effect()) && !f.body.ops.is_empty();
    if flow::loops(plan) || plan.transform.is_some() || scalar {
        return BTreeMap::new();
    }
    (0..f.inputs.len())
        .filter(|&i| plan.uses[i] != 0 && f.inputs[i].1 == Type::U32)
        .filter_map(|i| {
            let name = contract.register(i)?.shape.nominal()?;
            Some((i, name.to_owned()))
        })
        .collect()
}

/// Drop conversions such as `T(name.0)` where `name` already is a `T`.
pub(super) fn tidy(mut source: String, inputs: &BTreeMap<String, String>) -> String {
    let mut bindings = inputs
        .iter()
        .map(|(name, ty)| (name.clone(), Some(ty.clone())))
        .collect::<BTreeMap<_, _>>();
    for line in source.lines() {
        let Some((name, value)) = line
            .trim_start()
            .strip_prefix("let ")
            .and_then(|s| s.split_once(" = "))
        else {
            continue;
        };
        for name in name.split(|c: char| c != '_' && !c.is_ascii_alphanumeric()) {
            let ty = value
                .split_once('(')
                .map(|p| p.0)
                .filter(|ty| ty.starts_with(|c: char| c.is_ascii_uppercase()) && !ty.contains(':'))
                .map(str::to_owned);
            bindings
                .entry(name.to_owned())
                .and_modify(|old| {
                    if *old != ty {
                        *old = None;
                    }
                })
                .or_insert(ty);
        }
    }
    for (name, ty) in bindings {
        if let Some(ty) = ty {
            for (before, after) in [("(", "("), (" ", " ")] {
                source = source.replace(
                    &format!("{before}{ty}({name}.0)"),
                    &format!("{after}{name}"),
                );
            }
        }
    }
    source
}

/// Shared types mentioned in emitted Rust, ignoring its documentation.
pub(super) fn mentioned<'a>(
    source: &str,
    types: &'a BTreeMap<String, Nominal>,
) -> BTreeSet<&'a str> {
    source
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .flat_map(|l| l.split(|c: char| c != '_' && !c.is_ascii_alphanumeric()))
        .filter(|w| w.starts_with(|c: char| c.is_ascii_uppercase()))
        .filter_map(|w| types.get_key_value(w).map(|(k, _)| k.as_str()))
        .collect()
}

fn definition(name: &str, origin: &Origin) -> String {
    let doc = if let Some((_, doc)) = crate::signatures::PRIMITIVES.iter().find(|p| p.0 == name) {
        (*doc).to_owned()
    } else if origin.enumeration {
        format!("Guest `enum {}`.", origin.path)
    } else {
        format!("Address of a guest `{}`.", origin.path)
    };
    format!(
        "/// {doc}\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct {name}(pub u32);\n"
    )
}

/// Collect one definition for each shared type used by the emitted bodies.
/// Typed views recovered from parameters supply the accessors.
pub(super) fn define_types(graph: &mut LinkedGraph, symbols: &Symbols) {
    let Some(table) = &symbols.signatures else {
        return;
    };
    graph.homes.clone_from(&table.subsystems);
    graph.crates.clone_from(&table.crates);
    graph.sides.clone_from(&table.sides);
    let mut views = BTreeMap::new();
    let mut rest = Vec::new();
    for view in std::mem::take(&mut graph.structs) {
        if table.types.contains_key(&view.name) {
            views.insert(view.name.clone(), view);
        } else {
            rest.push(view);
        }
    }
    graph.structs = rest;
    let mut used = BTreeSet::new();
    for contract in graph.contracts.values() {
        used.extend(contract.class.clone());
        for shape in contract
            .parameters
            .iter()
            .map(|p| &p.shape)
            .chain([&contract.result])
        {
            used.extend(shape.nominal().map(str::to_owned));
        }
    }
    used.extend(views.keys().cloned());
    for view in views.values().chain(&graph.structs) {
        used.extend(
            view.fields
                .iter()
                .filter_map(|f| f.pointee.clone())
                .filter(|name| table.types.contains_key(name)),
        );
    }
    for name in used {
        let origin = table.types.get(&name).cloned().unwrap_or_else(|| Origin {
            path: name.clone(),
            enumeration: false,
        });
        let mut source = definition(&name, &origin);
        let mut fields = Vec::new();
        if let Some(view) = views.remove(&name) {
            // The definition above replaces the private one.
            let body = view.source.split_once("\n\n").map_or("", |p| p.1);
            write!(source, "\n{}\n", body.replace("\n    fn ", "\n    pub fn ")).unwrap();
            fields = view.fields;
        }
        graph.types.insert(
            name,
            Nominal {
                origin,
                fields,
                source,
                functions: BTreeSet::new(),
            },
        );
    }
}

/// Record which functions mention each type once all bodies are rendered.
pub(super) fn index_users(graph: &mut LinkedGraph) {
    let mut users = Vec::new();
    for (&id, f) in &graph.functions {
        for name in mentioned(&f.source, &graph.types) {
            users.push((name.to_owned(), id));
        }
    }
    for (name, id) in users {
        graph.types.get_mut(&name).unwrap().functions.insert(id);
    }
}

impl LinkedGraph {
    /// Functions whose symbol and code agree, with their settled interface.
    pub fn signature(&self, id: u32) -> Option<&Contract> {
        self.contracts.get(&id).map(|c| &**c)
    }

    /// Original C++ spelling of every Rust type, module and function name.
    pub fn rename_report(&self, symbols: &crate::signatures::Table) -> String {
        let mut out = String::from("kind\toriginal\trust\tentry\n");
        for (name, ty) in &self.types {
            if name != &ty.origin.path {
                writeln!(out, "type\t{}\t{name}\t", ty.origin.path).unwrap();
            }
        }
        let emitted = || {
            symbols
                .contracts
                .iter()
                .filter_map(|(id, c)| Some((*id, c, self.functions.get(id)?)))
        };
        let modules: BTreeSet<_> = emitted()
            .filter(|(_, c, _)| c.class.is_none())
            .map(|(_, c, _)| (&c.unit, &c.module))
            .collect();
        for (unit, module) in modules {
            writeln!(out, "module\t{unit}\t{module}\t").unwrap();
        }
        for (id, c, f) in emitted() {
            writeln!(out, "function\t{}\t{}\t{id:08x}", c.original, f.symbol).unwrap();
        }
        out
    }

    /// One row per rejected signature. The code's view was kept.
    pub fn conflict_report(&self, symbols: &crate::signatures::Table) -> String {
        let mut out = String::from("entry\tsymbol\tcode\tresolution\tsignature\n");
        for (id, c) in &self.conflicts {
            writeln!(
                out,
                "{id:08x}\t{}\t{}\t{}\t{}",
                c.symbol,
                c.code,
                c.resolution.as_deref().unwrap_or("unresolved"),
                symbols.contracts[id].text
            )
            .unwrap();
        }
        out
    }
}

/// Handle type of a parameter that is safe to share fields through.
pub(super) fn record_handle<'a>(shape: &'a Shape, symbols: &Symbols) -> Option<&'a str> {
    let Shape::Handle(name) = shape else {
        return None;
    };
    symbols
        .signatures
        .as_ref()?
        .types
        .contains_key(name)
        .then_some(name)
}
