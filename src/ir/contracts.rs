//! Apply symbol signatures at the interface of a finished body. Evidence is
//! gathered from the lifted IR first. A contradiction drops the signature for
//! that function and is reported, never repaired.
use super::{validate::Plan, *};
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
    writes_memory: bool,
    unknown_call: bool,
}

/// Track incoming values through constant displacements, spills and calls.
/// A register that is only saved, restored or returned was never an argument.
struct Scan<'a> {
    known: &'a BTreeMap<u32, Uses>,
    seen: Uses,
    count_return: bool,
}

/// Slot in the lifter's register order holding the stack pointer.
const STACK: usize = 4;

impl Scan<'_> {
    fn stack_read(&mut self, at: i32, bytes: u32) {
        let last = i64::from(at) + i64::from(bytes) - 1;
        if last >= 4 {
            let first = at.max(4) as u32 / 4;
            let last = last as u32 / 4;
            self.seen.words = self.seen.words.max(last);
            self.seen.used.extend((first..=last).map(Source::Word));
        }
    }

    fn memory_write(&mut self, at: Option<i32>, bytes: u32) {
        // A store to the return slot, incoming arguments, or an unknown base
        // can affect the caller. Only stores fully below entry ESP are private.
        self.seen.writes_memory |= at.is_none_or(|at| i64::from(at) + i64::from(bytes) > 0);
    }

    fn block(
        &mut self,
        body: &Block,
        plan: &Plan,
        outer: &[Option<Source>],
        // Known contents of frame words, by byte offset from the return slot.
        mut spills: BTreeMap<i32, Option<Source>>,
    ) {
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
            // The entry stack pointer is implicit for ordinary frame accesses.
            let address_root = |address| {
                root(address).filter(|source| {
                    *source != Source::Register(STACK) || offset(address).is_none()
                })
            };
            let mut result = None;
            let mut operands = Vec::new();
            match op {
                Op::Load { address, ty } => {
                    if let Some(at) = offset(address) {
                        if let Some(&spill) = spills.get(&(at & !3)) {
                            result = spill;
                        } else if at >= 4 {
                            self.stack_read(at, ty.bits() / 8);
                            result = (ty == Type::U32).then_some(Source::Word(at as u32 / 4));
                        }
                    }
                    self.seen.addresses.extend(address_root(address));
                }
                Op::Wide {
                    address,
                    lane,
                    store,
                    ..
                } => {
                    let at = offset(address).and_then(|at| at.checked_add(i32::from(lane) * 4));
                    self.seen.addresses.extend(address_root(address));
                    if let Some(value) = store {
                        self.memory_write(at, 4);
                        operands.push(value);
                    } else if let Some(at) = at {
                        if let Some(&spill) = spills.get(&(at & !3)) {
                            result = spill;
                        } else {
                            self.stack_read(at, 4);
                        }
                    }
                }
                Op::Store { address, value } => {
                    self.seen.addresses.extend(address_root(address));
                    let at = offset(address);
                    let ty = match value {
                        Value::Slot(i) => plan.types[i],
                        Value::Literal(ty, _) => ty,
                    };
                    self.memory_write(at, ty.bits() / 8);
                    if let Some(at) = at {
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
                Op::FrameOffset { index, .. } => operands.push(index),
                Op::Select { condition, yes, no } => operands.extend([condition, yes, no]),
                Op::Divide {
                    high, low, divisor, ..
                } => operands.extend([high, low, divisor]),
                Op::Intrinsic(kind, values) => {
                    let mut values = &values[..kind.operands()];
                    if let Intrinsic::Atomic(_, ty) = kind {
                        self.seen.addresses.extend(address_root(values[0]));
                        let at = offset(values[0]);
                        self.memory_write(at, ty.bits() / 8);
                        if let Some(at) = at {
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
                self.seen.writes_memory |= callee.writes_memory;
                self.seen.unknown_call |= callee.unknown_call;
                for (from, to) in [
                    (&callee.used, &mut self.seen.used),
                    (&callee.addresses, &mut self.seen.addresses),
                ] {
                    to.extend(from.iter().filter_map(|&source| match source {
                        Source::Register(i) => root(*arguments.get(i)?),
                        Source::Word(n) => word(n),
                    }));
                }
            } else {
                self.seen.unknown_call = true;
                // The host contract states how many words the callee removes.
                if let Some(&Value::Literal(_, cleanup)) = arguments.get(9) {
                    self.seen
                        .used
                        .extend((1..=cleanup.min(128) as u32 / 4).filter_map(word));
                }
            }
            // A callee may overwrite its arguments and anything below them.
            if let Some(base) = base {
                spills.retain(|&at, _| at > base);
            } else {
                spills.clear();
            }
        }
        if self.count_return {
            let value = match &body.exit {
                Exit::Return(value) | Exit::ReturnWithStack { value, .. } => Some(value),
                Exit::ReturnMany { values, .. } => values.first(),
                Exit::Branch { condition, .. } | Exit::Join { condition, .. } => Some(condition),
                _ => None,
            };
            if let Some(Value::Slot(slot)) = value {
                self.seen.used.extend(scope[*slot]);
            }
        }
        let start = scope.len();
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
            Exit::Loop { body: next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. } => {
                visit(next, &plan.children[0], body.exit.child_slots(), spills)
            }
            _ => {}
        }
    }
}

/// Registers that hold data on entry, in the frontend's fixed order.
const DATA: [usize; 7] = [0, 1, 2, 3, 5, 6, 7];

fn gather(bodies: &[(u32, Function, Plan)]) -> BTreeMap<u32, Uses> {
    let mut known = BTreeMap::new();
    // Bodies arrive callee first, so a direct callee is already known.
    for (id, f, plan) in bodies {
        known.insert(*id, scan(f, plan, &known, false));
    }
    known
}

fn scan(f: &Function, plan: &Plan, known: &BTreeMap<u32, Uses>, count_return: bool) -> Uses {
    let roots: Vec<_> = (0..f.inputs.len())
        .map(|i| (DATA.contains(&i) || count_return).then_some(Source::Register(i)))
        .collect();
    let mut scan = Scan {
        known,
        seen: Uses::default(),
        count_return,
    };
    scan.block(&f.body, plan, &roots, BTreeMap::new());
    scan.seen.used.extend(&scan.seen.addresses);
    scan.seen
}

impl Uses {
    fn evidence(&self, cleanup: Option<u16>, float_result: bool) -> Evidence {
        let registers = |set: &BTreeSet<Source>| {
            set.iter()
                .filter_map(|s| match *s {
                    Source::Register(i) => Some(i),
                    Source::Word(_) => None,
                })
                .collect()
        };
        Evidence {
            cleanup,
            float_result,
            stack_words: self.words,
            registers: registers(&self.addresses),
            used_registers: registers(&self.used),
            addresses: self
                .addresses
                .iter()
                .filter_map(|s| match *s {
                    Source::Word(n) => Some(n),
                    Source::Register(_) => None,
                })
                .collect(),
        }
    }
}

pub(crate) struct ObservedInputs {
    pub inputs: Evidence,
    pub writes_memory: bool,
    pub unknown_call: bool,
}

/// Read stack, register and memory effects in callee-first order.
pub(crate) fn observed_inputs<'a>(
    bodies: impl IntoIterator<Item = (u32, &'a Function)>,
    layout: StackLayout,
) -> BTreeMap<u32, ObservedInputs> {
    let mut linker = Linker::default();
    let mut known = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (id, body) in bodies {
        let Ok(plan) = linker.register(id, body, Some(layout)) else {
            continue;
        };
        let used = scan(body, &plan, &known, true);
        out.insert(
            id,
            ObservedInputs {
                inputs: used.evidence(None, plan.outputs.contains(&Type::F80)),
                writes_memory: used.writes_memory,
                unknown_call: used.unknown_call,
            },
        );
        known.insert(id, used);
    }
    out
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
        let seen = uses[id].evidence(
            symbols.cleanups.get(id).copied(),
            plan.outputs.contains(&Type::F80),
        );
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
        } else if let Some(words) = contract.stack_only(&seen) {
            attach_words(plan, &Arc::new(words));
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
