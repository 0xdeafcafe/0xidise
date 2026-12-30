//! Recover a word calling convention from validated callee inputs.
use super::*;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// Use [Linker::link_from] to discover a graph from entry points,
/// [Linker::define_all] to link a complete batch, or register
/// individual definitions with [Linker::define]. Resolved literal targets
/// become Rust calls. Unresolved scalar transfers retain host dispatch.
/// Missing tuple calls require explicit [Linker::with_word_calls] support.
/// Place the definitions and callers in the same Rust module.
#[derive(Clone, Default)]
pub struct Linker {
    pub(super) learned_cleanup: bool,
    pub(super) early_exits: bool,
    pub(super) nested: bool,
    trace_views: bool,
    pub(super) structure: Option<std::sync::Arc<StringIndex>>,
    tail_loops: bool,
    /// Accept any argument types for a call whose definition isn't known yet.
    pub(super) unresolved: bool,
    host_signatures: BTreeSet<(u32, usize)>,
    host_arity: Option<usize>,
    pub(super) word_calls: bool,
    symbols: Symbols,
    definitions: BTreeMap<u32, Signature>,
}

impl Linker {
    /// For checking one body on its own, before its callees are defined.
    pub(super) fn unresolved() -> Self {
        Self {
            unresolved: true,
            ..Self::default()
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Signature {
    pub target: u32,
    pub symbol: String,
    pub from_module: bool,
    pub parameters: Vec<(usize, Type)>,
    pub nominal: BTreeMap<usize, String>,
    pub outputs: Vec<Type>,
    pub depth: usize,
    pub recursive: bool,
    pub reads: bool,
    pub writes: bool,
    pub calls: bool,
    pub word_calls: bool,
    pub wide: bool,
    pub machine: bool,
    pub divides: bool,
    pub checks_frame: bool,
    pub checks_target: bool,
    arity: usize,
}

impl Signature {
    fn of(id: u32, body: &Function, plan: &validate::Plan, recursive: bool) -> Result<Self, Error> {
        if plan.outputs[0] != Type::U32
            || body
                .inputs
                .iter()
                .any(|(_, ty)| !matches!(ty, Type::Bool | Type::U32 | Type::F80))
        {
            return Err(link_error(
                "linked functions require bool, u32 or extended inputs and a u32 result",
            ));
        }
        Ok(Self {
            target: id,
            nominal: BTreeMap::new(),
            symbol: format!("sub_{id:08x}"),
            from_module: false,
            outputs: plan.outputs.clone(),
            depth: if recursive { 0 } else { plan.link_depth() },
            recursive,
            parameters: body
                .inputs
                .iter()
                .zip(&plan.uses)
                .enumerate()
                .filter(|(_, (_, uses))| **uses != 0)
                .map(|(i, ((_, ty), _))| (i, *ty))
                .collect(),
            reads: plan.reads,
            writes: plan.writes,
            calls: plan.calls,
            word_calls: plan.word_calls,
            wide: plan.wide,
            machine: plan.machine,
            divides: plan.divides,
            checks_frame: plan.checks_frame,
            checks_target: plan.checks_target,
            arity: body.inputs.len(),
        })
    }

    fn provisional(id: u32, body: &Function, shape: &validate::Plan) -> Result<Self, Error> {
        let mut signature = Self::of(id, body, shape, true)?;
        signature.parameters.clear();
        signature.reads = false;
        signature.writes = false;
        signature.calls = false;
        signature.word_calls = false;
        signature.wide = false;
        signature.machine = false;
        signature.divides = false;
        signature.checks_frame = false;
        signature.checks_target = false;
        Ok(signature)
    }

    pub fn name(&self) -> String {
        self.symbol.clone()
    }
}

pub(crate) struct ResultGroup {
    pub members: Vec<u32>,
    /// Within a cycle, each member's callers, indexed in member order.
    callers: Vec<Vec<usize>>,
}

#[derive(Default)]
pub(crate) struct ResultBodies(BTreeMap<u32, CachedBody>);

struct CachedBody {
    layout: Option<StackLayout>,
    analysis: validate::BodyAnalysis,
    /// The body with its zeroing idioms cleared, if it has any.
    cleared: Option<Block>,
}

#[derive(Clone, Copy)]
pub(crate) struct ResultBody<'a> {
    function: &'a Function,
    analysis: &'a validate::BodyAnalysis,
    /// What result demand counts: the body without its zeroing idioms.
    counted: &'a Block,
}

/// `x ^ x` and `x - x` are zero whatever `x` holds, and simplify folds them
/// to zero, so a register cleared this way is written, not read. Counting
/// them as reads made a caller that clears a callee's scratch registers
/// (`xor ecx, ecx` after the call) demand all of them back. Each idiom
/// keeps its slot, so the plan of the original body counts this one.
fn cleared(body: &Block) -> Option<Block> {
    fn idiom(op: &Op) -> bool {
        matches!(op, Op::Binary(Binary::Xor | Binary::Sub, x @ Value::Slot(_), y) if x == y)
    }
    fn any(b: &Block) -> bool {
        b.ops.iter().any(idiom)
            || match &b.exit {
                Exit::Join { yes, no, next, .. } => any(yes) || any(no) || any(next),
                Exit::Branch { yes, no, .. } => any(yes) || any(no),
                Exit::Loop { body: next, .. }
                | Exit::Call { next, .. }
                | Exit::CallMany { next, .. } => any(next),
                _ => false,
            }
    }
    if !any(body) {
        return None;
    }
    let mut body = body.clone();
    let mut work = vec![&mut body];
    while let Some(b) = work.pop() {
        for op in &mut b.ops {
            if idiom(op) {
                let zero = Value::Literal(Type::U32, 0);
                *op = Op::Binary(Binary::Xor, zero, zero);
            }
        }
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&mut **yes, &mut **no, &mut **next]),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, &mut **no]),
            Exit::Loop { body: next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
    Some(body)
}

impl ResultBodies {
    pub(crate) fn extend(&mut self, other: Self) {
        self.0.extend(other.0);
    }

    /// The caller invalidates an entry when its function is edited or replaced.
    pub(crate) fn prepare<'a>(
        &'a mut self,
        id: u32,
        f: &'a Function,
        layout: Option<StackLayout>,
    ) -> ResultBody<'a> {
        let analyse = || CachedBody {
            layout,
            analysis: validate::BodyAnalysis::new(f, layout),
            cleared: cleared(&f.body),
        };
        let cached = self.0.entry(id).or_insert_with(&analyse);
        if cached.layout != layout {
            *cached = analyse();
        }
        ResultBody {
            function: f,
            analysis: &cached.analysis,
            counted: cached.cleared.as_ref().unwrap_or(&f.body),
        }
    }

    pub(crate) fn invalidate(&mut self, id: u32) {
        self.0.remove(&id);
    }

    /// Both bodies are available at replacement, so a cache entry needs no copy.
    pub(crate) fn replacing(&mut self, id: u32, previous: &Function, next: &Function) {
        if let std::collections::btree_map::Entry::Occupied(entry) = self.0.entry(id)
            && previous != next
        {
            entry.remove();
        }
    }
}

/// Newly emitted functions and the dispatch sites left in their bodies.
#[derive(Debug, Default)]
pub struct LinkedGraph {
    /// Evidence for shared address views inferred in this batch.
    pub relations: Vec<Relation>,
    pub functions: BTreeMap<u32, RustFunction>,
    pub boundaries: Vec<HostBoundary>,
    /// Caller and site of each surviving call with the reserved word ABI.
    /// The final literal argument identifies the site even if the target folded.
    pub host_sites: BTreeSet<(u32, u32)>,
    /// Emit these address views once in the same module as the functions.
    pub structs: Vec<RecoveredStruct>,
    /// Memory accesses of each function in body order, if requested.
    pub(crate) accesses: BTreeMap<u32, Vec<accesses::AccessView>>,
    /// Interfaces whose symbol agrees with the lifted code.
    pub contracts: BTreeMap<u32, std::sync::Arc<crate::signatures::Contract>>,
    /// Signatures rejected because the code disagrees.
    pub conflicts: BTreeMap<u32, Conflict>,
    /// Shared types named by signatures, with accessors recovered from uses.
    pub types: BTreeMap<String, Nominal>,
    /// What the owner table reached, if there was one.
    pub owners: Option<crate::owners::Report>,
    /// Subsystem directory of each module named by a symbol.
    pub homes: BTreeMap<String, String>,
    /// Crate chosen for each module by a layout file.
    pub crates: BTreeMap<String, String>,
    pub(crate) sides: BTreeMap<String, String>,
    /// Lines of functions that fit in one crate, if not 100,000.
    pub crate_lines: Option<usize>,
    /// Lines above which a function is reported as too long, if not 30,000.
    pub function_lines: Option<usize>,
    /// Module of each function and what settled it. Empty without signatures.
    pub placements: BTreeMap<u32, (String, homes::Placement)>,
    /// Rows for code that no chosen crate can claim.
    pub(crate) unplaced: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostBoundary {
    pub caller: u32,
    pub kind: Transfer,
    pub target: HostTarget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostTarget {
    Indirect,
    Missing(u32),
    Recursive(u32),
    /// A host ABI selected explicitly even if a Rust definition exists.
    Explicit(u32),
}

#[derive(Clone, Copy)]
struct Edge {
    kind: Transfer,
    target: Value,
    arity: usize,
    many: bool,
    last: Option<Value>,
}

impl Edge {
    fn direct(&self, linker: &Linker) -> Option<u32> {
        let Value::Literal(Type::U32, n) = self.target else {
            return None;
        };
        let id = n as u32;
        (!linker.is_host(id, self.arity)).then_some(id)
    }
}

fn refuse_link(
    refused: &mut Option<&mut BTreeMap<u32, String>>,
    id: u32,
    error: Error,
) -> Result<(), (u32, Error)> {
    let Some(refused) = refused.as_deref_mut() else {
        return Err((id, error));
    };
    refused.insert(id, format!("link at {id:#x}: {error}"));
    Ok(())
}

fn link_dependency(to: u32) -> String {
    format!("calls {to:08x}, which is refused")
}

fn reject_link_callers(
    graph: &LinkedGraph,
    bodies: &[(u32, Function, validate::Plan)],
    refused: &mut BTreeMap<u32, String>,
) {
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    for (&id, function) in &graph.functions {
        for &to in &function.linked_targets {
            callers.entry(to).or_default().push(id);
        }
    }
    for (id, _, plan) in bodies {
        let mut work = vec![plan];
        while let Some(plan) = work.pop() {
            if let Some(to) = &plan.link {
                callers.entry(to.target).or_default().push(*id);
            }
            work.extend(&plan.children);
        }
    }
    for edge in &graph.boundaries {
        if let HostTarget::Recursive(to) = edge.target {
            callers.entry(to).or_default().push(edge.caller);
        }
    }
    let mut lost: Vec<_> = refused.keys().copied().collect();
    while let Some(to) = lost.pop() {
        for &id in callers.get(&to).into_iter().flatten() {
            if let std::collections::btree_map::Entry::Vacant(entry) = refused.entry(id) {
                entry.insert(link_dependency(to));
                lost.push(id);
            }
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct TransferShape {
    tail: bool,
    target: Option<u32>,
    arity: usize,
    many: bool,
    site: Option<u32>,
}

/// Compare surviving guest transfers independently of their lexical order.
pub(super) fn transfer_shape(block: &Block) -> Vec<TransferShape> {
    let literal = |v| match v {
        Value::Literal(Type::U32, n) => Some(n as u32),
        _ => None,
    };
    let mut edges = Vec::new();
    transfers(block, &mut edges);
    let mut shape: Vec<_> = edges
        .into_iter()
        .map(|edge| TransferShape {
            tail: edge.kind == Transfer::Tail,
            target: literal(edge.target),
            arity: edge.arity,
            many: edge.many,
            site: if edge.many {
                edge.last.and_then(literal)
            } else {
                None
            },
        })
        .collect();
    shape.sort_unstable();
    shape
}

// The block tree has already passed the control-flow nesting limit.
fn transfers(block: &Block, out: &mut Vec<Edge>) {
    match &block.exit {
        // Join arms contain only operations and other joins. Only the continuation can call.
        Exit::Loop { body, .. } | Exit::Join { next: body, .. } => transfers(body, out),
        Exit::Branch { yes, no, .. } => {
            transfers(yes, out);
            transfers(no, out);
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
            out.push(Edge {
                kind: Transfer::Call,
                target: *target,
                arity: arguments.len(),
                last: if state_arity(arguments.len()) {
                    arguments.get(11).copied()
                } else {
                    arguments.last().copied()
                },
                many: matches!(block.exit, Exit::CallMany { .. }),
            });
            transfers(next, out);
        }
        Exit::TailCall {
            target, arguments, ..
        } => out.push(Edge {
            kind: Transfer::Tail,
            target: *target,
            arity: arguments.len(),
            last: None,
            many: false,
        }),
        _ => {}
    }
}

/// Argument counts of the wide [WordHost] form. Linked x86 calls use 8 words,
/// or 42 to 44 with vector lanes and x87 values.
pub(crate) fn state_arity(arity: usize) -> bool {
    matches!(arity, 14..=38 | 47..=71) && (arity - 14).is_multiple_of(3)
}

/// Argument counts that mark a host call. A linked signature must avoid them.
pub(crate) fn reserved_arity(arity: usize) -> bool {
    matches!(arity, 10..=12) || state_arity(arity)
}

type Definition<'a> = (Cow<'a, Function>, Option<StackLayout>);

#[derive(Clone, Copy, PartialEq)]
enum Style {
    Raw,
    Views,
    Named,
}

impl Linker {
    /// Recover shared views using ordered callback, string and data references.
    pub fn with_structural_recovery(mut self, index: &StringIndex) -> Self {
        self.structure = Some(std::sync::Arc::new(index.clone()));
        self
    }

    /// Break out of blocks and loops as soon as the text allows it.
    pub fn with_early_exits(mut self) -> Self {
        self.early_exits = true;
        self
    }

    /// Let a bundled classifier propose checked vector idioms during emission.
    pub fn with_learned_cleanup(mut self) -> Self {
        self.learned_cleanup = true;
        self
    }

    /// Keep every branch as `if` and `else`, for a reader that merges the code
    /// they share. Guards hide where two branches end alike.
    pub(crate) fn keep_nesting(&mut self) {
        self.nested = true;
    }

    /// Also report which view each access goes through.
    pub(crate) fn trace_views(&mut self) {
        self.trace_views = true;
    }

    /// A frontend can use a separate host ABI for individual calls to a
    /// translated target. Ordinary calls to that address still link.
    pub(crate) fn host_signature(&mut self, target: u32, arity: usize) {
        self.host_signatures.insert((target, arity));
    }

    // A runtime target can fold to a literal during simplification. Keep
    // calls using the frontend's reserved ABI on the host in either case.
    pub(crate) fn reserve_host_arity(&mut self, arity: usize) {
        self.host_arity = Some(arity);
    }

    // The wide form starts with the same words and is always reserved too.
    fn reserved(&self, arity: usize) -> bool {
        self.host_arity == Some(arity) || (self.host_arity.is_some() && state_arity(arity))
    }

    fn is_host(&self, id: u32, arity: usize) -> bool {
        self.reserved(arity) || self.host_signatures.contains(&(id, arity))
    }

    /// Allow unresolved calls with u32 tuple results through [WordHost].
    pub fn with_word_calls(mut self) -> Self {
        self.word_calls = true;
        self
    }

    /// Supply domain names for [Self::link_named]. Use [LinkedGraph::source]
    /// to assemble the resulting modules.
    pub fn with_symbols(mut self, symbols: Symbols) -> Self {
        self.symbols = symbols;
        self
    }

    /// Treat a direct tail jump back to this function as a loop. Enable
    /// only when re-entry needs no host effects. Limited to non-stack
    /// definitions with word inputs.
    pub fn with_tail_loops(mut self) -> Self {
        self.tail_loops = true;
        self
    }

    fn can_loop(&self, body: &Function, layout: Option<StackLayout>) -> bool {
        self.tail_loops && layout.is_none() && body.inputs.iter().all(|(_, t)| *t == Type::U32)
    }

    /// Resolve only the functions reachable from the supplied guest addresses.
    /// The resolver returns None for an unavailable target, or an error to
    /// abort the whole link. Each address is requested at most once.
    /// Missing and already defined roots are errors. Previously defined
    /// dependencies are reused. The linker is unchanged on failure.
    pub fn link_from(
        &mut self,
        roots: impl IntoIterator<Item = u32>,
        mut resolve: impl FnMut(u32) -> Result<Option<(Function, Option<StackLayout>)>, Error>,
    ) -> Result<LinkedGraph, (u32, Error)> {
        self.discover(roots, Style::Raw, None, |id| {
            Ok(resolve(id)?.map(|(f, layout)| (Cow::Owned(f), layout)))
        })
    }

    /// Like [Self::link_from], with typed accessors for compatible fields
    /// discovered across the new definitions. See [LinkedGraph::structs].
    pub fn link_with_views(
        &mut self,
        roots: impl IntoIterator<Item = u32>,
        mut resolve: impl FnMut(u32) -> Result<Option<(Function, Option<StackLayout>)>, Error>,
    ) -> Result<LinkedGraph, (u32, Error)> {
        self.discover(roots, Style::Views, None, |id| {
            Ok(resolve(id)?.map(|(f, layout)| (Cow::Owned(f), layout)))
        })
    }

    /// Infer role names for loads, shared fields and functions. Uses the same
    /// validation and address views as [Self::link_with_views]. Use
    /// [RustFunction::symbol] to reference a generated entry point.
    pub fn link_named(
        &mut self,
        roots: impl IntoIterator<Item = u32>,
        mut resolve: impl FnMut(u32) -> Result<Option<(Function, Option<StackLayout>)>, Error>,
    ) -> Result<LinkedGraph, (u32, Error)> {
        self.discover(roots, Style::Named, None, |id| {
            Ok(resolve(id)?.map(|(f, layout)| (Cow::Owned(f), layout)))
        })
    }

    /// Link a batch by guest address, following direct calls after simplification.
    /// On error the original definitions remain unchanged.
    pub fn define_all(
        &mut self,
        batch: &BTreeMap<u32, (Function, Option<StackLayout>)>,
    ) -> Result<BTreeMap<u32, RustFunction>, (u32, Error)> {
        self.discover(batch.keys().copied(), Style::Raw, None, |id| {
            Ok(batch
                .get(&id)
                .map(|(f, layout)| (Cow::Borrowed(f), *layout)))
        })
        .map(|graph| graph.functions)
    }

    /// Link a clean batch once, keeping the refusal of each failed function.
    pub(crate) fn link_clean(
        &mut self,
        batch: &BTreeMap<u32, Function>,
        named: bool,
    ) -> Result<(LinkedGraph, BTreeMap<u32, String>), (u32, Error)> {
        let style = if named { Style::Named } else { Style::Raw };
        let mut refused = BTreeMap::new();
        let graph = self.discover(batch.keys().copied(), style, Some(&mut refused), |id| {
            Ok(batch.get(&id).map(|f| (Cow::Borrowed(f), None)))
        })?;
        Ok((graph, refused))
    }

    fn discover<'a>(
        &mut self,
        roots: impl IntoIterator<Item = u32>,
        style: Style,
        mut refused: Option<&mut BTreeMap<u32, String>>,
        mut resolve: impl FnMut(u32) -> Result<Option<Definition<'a>>, Error>,
    ) -> Result<LinkedGraph, (u32, Error)> {
        let roots: BTreeSet<_> = roots.into_iter().collect();
        let mut pending = self.clone();
        let mut first = self.clone();
        first.unresolved = true;
        let mut graph = LinkedGraph::default();
        let mut bodies = Vec::new();
        let mut definitions = BTreeMap::new();
        let mut calls = BTreeMap::new();
        let mut edges = BTreeMap::new();
        let mut seen = BTreeSet::new();
        enum Work {
            Visit(u32),
            Finish(u32),
        }
        let mut work: Vec<_> = roots.iter().rev().copied().map(Work::Visit).collect();
        let mut active = BTreeSet::new();
        let mut order = Vec::new();
        let mut cyclic = false;
        while let Some(step) = work.pop() {
            let id = match step {
                Work::Visit(id) => id,
                Work::Finish(id) => {
                    active.remove(&id);
                    order.push(id);
                    continue;
                }
            };
            cyclic |= active.contains(&id);
            if !seen.insert(id) {
                continue;
            }
            if self.definitions.contains_key(&id) {
                if roots.contains(&id) {
                    return Err((id, link_error("duplicate link target")));
                }
                continue;
            }
            let Some((function, layout)) = resolve(id).map_err(|e| (id, e))? else {
                if roots.contains(&id) {
                    return Err((id, link_error("missing link root")));
                }
                continue;
            };
            let plan = match validate::analyse(&function, layout, &first, false) {
                Ok(plan) => plan,
                Err(error) => {
                    refuse_link(&mut refused, id, error)?;
                    continue;
                }
            };
            let body = simplify::run(&function, &plan);
            let mut transfers_from = Vec::new();
            transfers(&body.body, &mut transfers_from);
            let loop_tail = pending.can_loop(&body, layout);
            let targets: Vec<_> = transfers_from
                .iter()
                .filter(|edge| {
                    !(loop_tail && edge.kind == Transfer::Tail && edge.direct(&pending) == Some(id))
                })
                .filter_map(|edge| edge.direct(&pending))
                .collect();
            active.insert(id);
            work.push(Work::Finish(id));
            work.extend(targets.iter().rev().copied().map(Work::Visit));
            calls.insert(id, targets.into_iter().collect::<BTreeSet<_>>());
            edges.insert(id, transfers_from);
            definitions.insert(id, (body, layout));
        }
        let groups = if cyclic {
            super::components(&calls, &definitions.keys().copied().collect())
        } else {
            order.into_iter().map(|id| vec![id]).collect()
        };
        for group in groups {
            if let Some(refused) = refused.as_deref_mut()
                && let Some(to) = group.iter().flat_map(|id| &edges[id])
                    .filter_map(|edge| edge.direct(&pending))
                    .find(|to| refused.contains_key(to))
            {
                for &id in &group {
                    refused.insert(id, link_dependency(to));
                }
                continue;
            }
            let recursive = group.len() > 1 || calls[&group[0]].contains(&group[0]);
            let plans = match pending.settle_group(
                &group,
                recursive,
                |id| {
                    let (f, layout) = &definitions[&id];
                    (f, *layout)
                },
                |linker, id, f, layout| linker.plan(id, f, layout),
            ) {
                Ok(plans) => plans,
                Err((failed, error)) => {
                    refuse_link(&mut refused, failed, error)?;
                    for id in group {
                        pending.definitions.remove(&id);
                        if id != failed && let Some(refused) = refused.as_deref_mut() {
                            refused.insert(id, link_dependency(failed));
                        }
                    }
                    continue;
                }
            };
            for (id, plan) in group.into_iter().zip(plans) {
                let (body, layout) = definitions.remove(&id).unwrap();
                for edge in edges.remove(&id).unwrap() {
                    let target = match edge.target {
                        Value::Literal(_, n)
                            if edge.many
                                && state_arity(edge.arity)
                                && pending.reserved(edge.arity)
                                && edge.last == Some(0u32.into()) =>
                        {
                            HostTarget::Explicit(n as u32)
                        }
                        _ if edge.many && pending.reserved(edge.arity) => {
                            if let Some(Value::Literal(Type::U32, site)) = edge.last {
                                graph.host_sites.insert((id, site as u32));
                            }
                            HostTarget::Indirect
                        }
                        Value::Slot(_) => HostTarget::Indirect,
                        Value::Literal(_, n) if pending.is_host(n as u32, edge.arity) => {
                            HostTarget::Explicit(n as u32)
                        }
                        Value::Literal(_, n) => {
                            let to = n as u32;
                            if pending.definitions.contains_key(&to)
                                || to == id
                                    && edge.kind == Transfer::Tail
                                    && pending.can_loop(&body, layout)
                            {
                                continue;
                            }
                            HostTarget::Missing(to)
                        }
                    };
                    graph.boundaries.push(HostBoundary {
                        caller: id,
                        kind: edge.kind,
                        target,
                    });
                }
                if style == Style::Raw {
                    graph.functions.insert(
                        id,
                        emit::render(&body, &plan, &pending.definitions[&id].name()),
                    );
                } else {
                    bodies.push((id, body, plan));
                }
            }
        }
        if let Some(refused) = refused.filter(|refused| !refused.is_empty()) {
            // A recursive host edge can reach an ancestor that failed after its caller.
            reject_link_callers(&graph, &bodies, refused);
            pending
                .definitions
                .retain(|id, _| !refused.contains_key(id));
            graph.functions.retain(|id, _| !refused.contains_key(id));
            graph
                .boundaries
                .retain(|edge| !refused.contains_key(&edge.caller));
            graph.host_sites.retain(|(id, _)| !refused.contains_key(id));
            bodies.retain(|(id, _, _)| !refused.contains_key(id));
        }
        if style != Style::Raw {
            if style == Style::Named {
                contracts::settle(&mut graph, &mut bodies, &self.symbols);
            }
            graph.structs = views::recover(
                &mut bodies,
                (style == Style::Named).then_some(&self.symbols),
                &mut graph.owners,
            );
            if style == Style::Named {
                if let Some(context) = &self.structure {
                    relations::recover(&mut graph, &mut bodies, &pending.symbols, context);
                    tables::recover(&mut graph, &mut bodies, &pending.symbols);
                }
                contracts::define_types(&mut graph, &self.symbols);
                if let Some(table) = &self.symbols.signatures {
                    (graph.placements, graph.unplaced) =
                        homes::place(&bodies, &graph, table, &self.symbols.units);
                    // A module without a signature has no subsystem to go in.
                    for (module, _) in graph.placements.values() {
                        if !graph.homes.contains_key(module) {
                            let folder = if table.crates.is_empty() { module } else { "" };
                            graph.homes.insert(module.clone(), folder.to_owned());
                        }
                    }
                }
                let mut used: BTreeSet<_> =
                    self.definitions.values().map(Signature::name).collect();
                for (id, body, plan) in &mut bodies {
                    let prefix = naming::function(body, plan);
                    let path = pending.symbols.path(*id, body, plan, prefix);
                    let symbol = match path {
                        Some(path) if used.insert(path.clone()) => path,
                        Some(path)
                            if self.symbols.signed(*id)
                                || plan.transfer.is_some()
                                    && (path.ends_with("::copy_fields")
                                        || path.ends_with("::write_record")) =>
                        {
                            let mut unique = format!("{path}_{id:08x}");
                            while !used.insert(unique.clone()) {
                                unique.push('_');
                            }
                            unique
                        }
                        _ => format!("{prefix}_{id:08x}"),
                    };
                    let given = self.symbols.names.get(id);
                    let symbol = match graph.placements.get(id) {
                        Some((module, _)) if !self.symbols.signed(*id) => {
                            let stem = symbol.rsplit("::").next().unwrap();
                            let stem = given.map_or(stem, String::as_str);
                            let mut name = format!("{module}::{stem}");
                            if !used.insert(name.clone()) {
                                name = format!("{name}_{id:08x}");
                                used.insert(name.clone());
                            }
                            name
                        }
                        None if let Some(name) = given => {
                            let mut name = name.clone();
                            if !used.insert(name.clone()) {
                                name = format!("{name}_{id:08x}");
                                used.insert(name.clone());
                            }
                            name
                        }
                        _ => symbol,
                    };
                    self.symbols
                        .annotate(&body.body, plan, symbol.contains("::"));
                    let definition = pending.definitions.get_mut(id).unwrap();
                    definition.symbol = symbol;
                    plan.nominal = contracts::typed_inputs(body, plan);
                    definition.nominal.clone_from(&plan.nominal);
                }
            }
            for (id, body, mut plan) in bodies {
                // In a cycle a caller can precede its callee during naming.
                pending.name_links(&mut plan);
                if self.trace_views {
                    let mut out = Vec::new();
                    accesses::list(&body.body, &mut plan, &mut out);
                    graph.accesses.insert(id, out);
                }
                graph.functions.insert(
                    id,
                    emit::render(&body, &plan, &pending.definitions[&id].name()),
                );
            }
            contracts::index_users(&mut graph);
        }
        *self = pending;
        Ok(graph)
    }

    /// Emit and register a function with a primary word result. Each original input
    /// corresponds to a word at the call site. A nonzero word means true.
    /// No narrowing, register clobbers or stack adjustments are implicit.
    pub fn define(
        &mut self,
        target: u32,
        function: &Function,
        layout: Option<StackLayout>,
    ) -> Result<RustFunction, Error> {
        let plan = validate::analyse(function, layout, self, false)?;
        let body = simplify::run(function, &plan);
        let plan = self.register(target, &body, layout)?;
        Ok(emit::render(
            &body,
            &plan,
            &self.definitions[&target].name(),
        ))
    }

    pub(super) fn register(
        &mut self,
        target: u32,
        body: &Function,
        layout: Option<StackLayout>,
    ) -> Result<validate::Plan, Error> {
        if self.definitions.contains_key(&target) {
            return Err(link_error("duplicate link target"));
        }
        let plan = self.plan(target, body, layout)?;
        let signature = Signature::of(target, body, &plan, false)?;
        self.definitions.insert(target, signature);
        Ok(plan)
    }

    fn name_links(&self, plan: &mut validate::Plan) {
        if let Some(link) = &mut plan.link {
            let callee = &self.definitions[&link.target];
            link.symbol.clone_from(&callee.symbol);
            link.nominal.clone_from(&callee.nominal);
        }
        for child in &mut plan.children {
            self.name_links(child);
        }
    }

    fn plan(
        &self,
        id: u32,
        f: &Function,
        layout: Option<StackLayout>,
    ) -> Result<validate::Plan, Error> {
        let mut plan = validate::analyse(f, layout, self, true)?;
        plan.transform = transforms::recover(f, &plan).map(Box::new);
        if self.can_loop(f, layout) {
            flow::tail_loops(&f.body, &mut plan, id, f.inputs.len())?;
        }
        Ok(plan)
    }

    /// The result types of a cycle are available before its inputs and effects.
    /// Start those empty and propagate uses and effects to every caller in the
    /// cycle. Depth counts finite links into or out of a cycle, so it cannot
    /// grow as the group is checked.
    fn settle_group<'a>(
        &mut self,
        group: &[u32],
        recursive: bool,
        definition: impl Fn(u32) -> (&'a Function, Option<StackLayout>),
        plan: impl Fn(&Self, u32, &Function, Option<StackLayout>) -> Result<validate::Plan, Error>,
    ) -> Result<Vec<validate::Plan>, (u32, Error)> {
        if recursive {
            let mut first = Self::unresolved();
            first.word_calls = self.word_calls;
            for &id in group {
                let (f, layout) = definition(id);
                let shape = validate::analyse(f, layout, &first, false).map_err(|e| (id, e))?;
                let signature = Signature::provisional(id, f, &shape).map_err(|e| (id, e))?;
                self.definitions.insert(id, signature);
            }
        }
        loop {
            let mut changed = false;
            let mut plans = Vec::with_capacity(group.len());
            for &id in group {
                let (f, layout) = definition(id);
                let mut checked = plan(self, id, f, layout).map_err(|e| (id, e))?;
                checked.recursive = recursive;
                let signature = Signature::of(id, f, &checked, recursive).map_err(|e| (id, e))?;
                let old = self.definitions.insert(id, signature);
                changed |= old.as_ref() != self.definitions.get(&id);
                plans.push(checked);
            }
            if !recursive || !changed {
                return Ok(plans);
            }
        }
    }

    /// Rebind call sites to the current signatures before narrowing inputs
    /// to the results that this pass needs. The cached body has no links.
    fn result_plan(
        &self,
        id: u32,
        body: ResultBody<'_>,
        outputs: &[bool],
        recursive: bool,
        settled_demands: bool,
        visible: impl Fn(u32) -> bool,
    ) -> Result<(Signature, Vec<(u32, usize)>), Error> {
        fn count(
            b: &Block,
            p: &mut validate::Plan,
            outputs: &[bool],
            after: &mut dyn FnMut(&Block, &validate::Plan),
        ) {
            views::children(b, p, |child, plan| count(child, plan, outputs, after));
            p.count_live(b, outputs);
            after(b, p);
        }

        let f = body.function;
        let mut plan = body.analysis.link(&f.body, self, visible)?;
        // The signature keeps the full-output effects.
        let mut signature = Signature::of(id, f, &plan, recursive)?;
        let mut demands = Vec::new();
        let mut demand = |target, index| demands.push((target, index));
        let counted = body.counted;
        if settled_demands {
            count(counted, &mut plan, outputs, &mut |_, _| {});
            Self::result_demands(counted, &mut plan, &mut demand);
        } else {
            count(counted, &mut plan, outputs, &mut |b, p| {
                Self::result_demand(b, p, &mut demand)
            });
        }
        signature.parameters.retain(|&(i, _)| plan.uses[i] != 0);
        Ok((signature, demands))
    }

    fn result_demands(
        body: &Block,
        plan: &mut validate::Plan,
        demand: &mut impl FnMut(u32, usize),
    ) {
        views::children(body, plan, |b, p| Self::result_demands(b, p, demand));
        Self::result_demand(body, plan, demand);
    }

    fn result_demand(
        body: &Block,
        plan: &validate::Plan,
        demand: &mut impl FnMut(u32, usize),
    ) {
        if let Some(link) = &plan.link {
            for i in 0..body.exit.call_results().len() {
                if plan.children[0].uses[plan.slots + i] != 0 {
                    demand(link.target, i);
                }
            }
        }
    }

    /// Track a callee whose dependencies already have their signatures.
    pub(crate) fn track_results(
        &mut self,
        id: u32,
        body: ResultBody<'_>,
        outputs: &[bool],
        settled_demands: bool,
        visible: impl Fn(u32) -> bool,
        mut demand: impl FnMut(u32, usize),
    ) -> Result<bool, Error> {
        let (signature, demands) =
            self.result_plan(id, body, outputs, false, settled_demands, visible)?;
        let changed = self.definitions.get(&id) != Some(&signature);
        self.definitions.insert(id, signature);
        for (callee, index) in demands {
            demand(callee, index);
        }
        Ok(changed)
    }

    /// Components of the result graph, with each external callee before its callers.
    pub(crate) fn result_groups(&self, functions: &BTreeMap<u32, Function>) -> Vec<ResultGroup> {
        let calls: BTreeMap<_, BTreeSet<_>> = functions
            .iter()
            .map(|(&id, f)| {
                let mut edges = Vec::new();
                transfers(&f.body, &mut edges);
                (
                    id,
                    edges.iter().filter_map(|edge| edge.direct(self)).collect(),
                )
            })
            .collect();
        let nodes = functions.keys().copied().collect();
        super::components(&calls, &nodes)
            .into_iter()
            .map(|members| {
                let recursive = members.len() > 1 || calls[&members[0]].contains(&members[0]);
                let mut callers = Vec::new();
                if recursive {
                    callers.resize_with(members.len(), Vec::new);
                    for (i, id) in members.iter().enumerate() {
                        for callee in &calls[id] {
                            if let Ok(j) = members.binary_search(callee) {
                                callers[j].push(i);
                            }
                        }
                    }
                }
                ResultGroup { members, callers }
            })
            .collect()
    }

    /// Recompute a component against the live signatures of its callees.
    /// Recursive signatures start with just the return shape so a removed
    /// use cannot be kept alive solely by a back edge.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn track_result_group<'a>(
        &mut self,
        group: &ResultGroup,
        functions: &BTreeMap<u32, Function>,
        bodies: &mut ResultBodies,
        layout: impl Fn(u32) -> Option<StackLayout>,
        outputs: impl Fn(u32) -> &'a [bool],
        settled_demands: bool,
        mut demand: impl FnMut(u32, u32, usize),
    ) -> (bool, Vec<(u32, Error)>) {
        if group.callers.is_empty() {
            let id = group.members[0];
            let body = bodies.prepare(id, &functions[&id], layout(id));
            return match self.track_results(
                id,
                body,
                outputs(id),
                settled_demands,
                |_| true,
                |callee, index| demand(id, callee, index),
            ) {
                Ok(changed) => (changed, Vec::new()),
                Err(error) => (self.definitions.remove(&id).is_some(), vec![(id, error)]),
            };
        }

        let before: Vec<_> = group
            .members
            .iter()
            .map(|id| self.definitions.remove(id))
            .collect();
        for &id in &group.members {
            let body = bodies.prepare(id, &functions[&id], layout(id));
            if let Some(shape) = body.analysis.shape()
                && let Ok(signature) = Signature::provisional(id, body.function, shape)
            {
                self.definitions.insert(id, signature);
            }
        }
        // Keep the original sweep order, but only recount members whose
        // callees changed. A skipped member still contributes its last demands.
        let mut work: BTreeSet<_> = (0..group.members.len()).map(|i| (0, i)).collect();
        let mut demands = vec![Vec::new(); group.members.len()];
        while let Some(&(round, _)) = work.first() {
            let mut errors = Vec::new();
            while let Some(&(next, i)) = work.first() {
                if next != round {
                    break;
                }
                work.pop_first();
                let id = group.members[i];
                let body = bodies.prepare(id, &functions[&id], layout(id));
                match self.result_plan(id, body, outputs(id), true, settled_demands, |_| true) {
                    Ok((signature, edges)) => {
                        if self.definitions.get(&id) != Some(&signature) {
                            self.definitions.insert(id, signature);
                            work.extend(
                                group.callers[i]
                                    .iter()
                                    .map(|&j| (round + usize::from(j <= i), j)),
                            );
                        }
                        demands[i] = edges;
                    }
                    Err(error) => errors.push((id, error)),
                }
            }
            if !errors.is_empty() {
                for id in &group.members {
                    self.definitions.remove(id);
                }
                return (before.iter().any(Option::is_some), errors);
            }
        }
        for (&id, edges) in group.members.iter().zip(demands) {
            for (callee, index) in edges {
                demand(id, callee, index);
            }
        }
        let changed = group
            .members
            .iter()
            .zip(&before)
            .any(|(id, old)| self.definitions.get(id) != old.as_ref());
        (changed, Vec::new())
    }

    /// Compile a root against the definitions in this linker without exporting it.
    pub fn compile(
        &self,
        function: &Function,
        layout: Option<StackLayout>,
    ) -> Result<RustFunction, Error> {
        let plan = validate::analyse(function, layout, self, false)?;
        let body = simplify::run(function, &plan);
        let mut plan = validate::analyse(&body, layout, self, true)?;
        plan.transform = transforms::recover(&body, &plan).map(Box::new);
        Ok(emit::render(&body, &plan, "candidate"))
    }

    pub(super) fn resolve(
        &self,
        target: Value,
        arity: usize,
        visible: impl Fn(u32) -> bool,
    ) -> Result<Option<&Signature>, &'static str> {
        let Value::Literal(Type::U32, n) = target else {
            return Ok(None);
        };
        if self.is_host(n as u32, arity) || !visible(n as u32) {
            return Ok(None);
        }
        let signature = self.definitions.get(&(n as u32));
        if signature.is_some_and(|s| s.arity != arity) {
            return Err("linked call argument count differs from callee inputs");
        }
        Ok(signature)
    }
}

fn link_error(message: &'static str) -> Error {
    Error {
        path: vec![],
        operation: None,
        message,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Value::Slot;

    #[test]
    fn a_call_in_a_loop_only_returns_what_the_next_iteration_reads() {
        let leaf = Function {
            inputs: vec![],
            body: Block {
                ops: vec![],
                exit: Exit::ReturnMany {
                    values: vec![1u32.into(), 2u32.into()],
                    pointer: None,
                },
            },
        };
        for (result, settled, wanted) in [
            (0u32.into(), false, &[(2, 1)][..]),
            (0u32.into(), true, &[][..]),
            (Slot(1), true, &[(2, 1)][..]),
        ] {
            let body = Block {
                ops: vec![],
                exit: Exit::CallMany {
                    target: 2u32.into(),
                    arguments: vec![],
                    results: vec![Type::U32; 2],
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Branch {
                            condition: Slot(0),
                            yes: Box::new(Block {
                                ops: vec![],
                                exit: Exit::Continue(vec![Slot(3)]),
                            }),
                            no: Box::new(Block::returning(result)),
                        },
                    }),
                },
            };
            let caller = Function {
                inputs: vec![("again".into(), Type::Bool)],
                body: Block {
                    ops: vec![],
                    exit: Exit::Loop {
                        initial: vec![0u32.into()],
                        body: Box::new(body),
                    },
                },
            };
            let mut bodies = ResultBodies::default();
            let mut links = Linker::default();
            links
                .track_results(
                    2,
                    bodies.prepare(2, &leaf, None),
                    &[true, true],
                    settled,
                    |_| true,
                    |_, _| {},
                )
                .unwrap();
            let mut seen = Vec::new();
            links
                .track_results(
                    1,
                    bodies.prepare(1, &caller, None),
                    &[true],
                    settled,
                    |_| true,
                    |callee, index| seen.push((callee, index)),
                )
                .unwrap();
            assert_eq!(seen.as_slice(), wanted);
        }
    }

    #[test]
    fn a_result_cleared_by_the_caller_is_not_read() {
        // The callee returns three words; the caller returns them all after
        // clearing the second with `x ^ x` and the third with `x - x`.
        let leaf = Function {
            inputs: vec![("word".into(), Type::U32)],
            body: Block {
                ops: vec![],
                exit: Exit::ReturnMany {
                    values: vec![Slot(0), 2u32.into(), 3u32.into()],
                    pointer: None,
                },
            },
        };
        let make = |clear: Binary| Function {
            inputs: vec![("word".into(), Type::U32)],
            body: Block {
                ops: vec![],
                exit: Exit::CallMany {
                    target: 2u32.into(),
                    arguments: vec![Slot(0)],
                    results: vec![Type::U32; 3],
                    next: Box::new(Block {
                        ops: vec![
                            Op::Binary(Binary::Xor, Slot(2), Slot(2)),
                            Op::Binary(clear, Slot(3), Slot(3)),
                        ],
                        exit: Exit::ReturnMany {
                            values: vec![Slot(1), Slot(4), Slot(5)],
                            pointer: None,
                        },
                    }),
                },
            },
        };
        for (clear, wanted) in [
            (Binary::Sub, &[(2, 0)][..]),
            (Binary::Add, &[(2, 0), (2, 2)][..]),
        ] {
            let caller = make(clear);
            for settled in [false, true] {
                let mut bodies = ResultBodies::default();
                let mut links = Linker::default();
                links
                    .track_results(
                        2,
                        bodies.prepare(2, &leaf, None),
                        &[true; 3],
                        settled,
                        |_| true,
                        |_, _| {},
                    )
                    .unwrap();
                let mut seen = Vec::new();
                links
                    .track_results(
                        1,
                        bodies.prepare(1, &caller, None),
                        &[true; 3],
                        settled,
                        |_| true,
                        |callee, index| seen.push((callee, index)),
                    )
                    .unwrap();
                assert_eq!(seen.as_slice(), wanted, "{clear:?} settled={settled}");
                // Kept unchanged for everything that is not result demand.
                assert_eq!(caller.body, make(clear).body);
            }
        }
    }

    #[test]
    fn result_tracking_reports_independent_failures_in_one_pass() {
        let good = Function {
            inputs: Vec::new(),
            body: Block::returning(1u32.into()),
        };
        let mut bad = good.clone();
        bad.inputs.push(("return".into(), Type::U32));
        let functions = BTreeMap::from([(1, bad.clone()), (2, good), (3, bad)]);
        let mut linker = Linker::default();
        let mut bodies = ResultBodies::default();
        let mut failed = Vec::new();
        for group in linker.result_groups(&functions) {
            let (_, errors) = linker.track_result_group(
                &group,
                &functions,
                &mut bodies,
                |_| None,
                |_| &[true],
                false,
                |_, _, _| unreachable!(),
            );
            failed.extend(errors.into_iter().map(|(id, _)| id));
        }
        assert_eq!(failed, [1, 3]);
        assert!(linker.definitions.contains_key(&2));
    }

    #[test]
    fn result_cache_refreshes_after_body_and_layout_changes() {
        let mut f = Function {
            inputs: vec![("word".into(), Type::U32)],
            body: Block::returning(0u32.into()),
        };
        let mut bodies = ResultBodies::default();
        let mut links = Linker::default();
        let mut track = |bodies: &mut ResultBodies, f: &Function, layout| {
            let body = bodies.prepare(1, f, layout);
            links.track_results(1, body, &[true], false, |_| true, |_, _| {})
        };
        assert!(track(&mut bodies, &f, None).unwrap());

        let next = Function {
            inputs: f.inputs.clone(),
            body: Block::returning(Slot(0)),
        };
        bodies.replacing(1, &f, &next);
        f = next;
        assert!(track(&mut bodies, &f, None).unwrap());
        assert!(!track(&mut bodies, &f, None).unwrap());

        let layout = StackLayout {
            pointer: 0,
            first_argument: 4,
            argument_stride: 4,
        };
        let error = track(&mut bodies, &f, Some(layout)).unwrap_err();
        assert_eq!(error.message, "return requires a stack pointer");
        assert_eq!(track(&mut bodies, &f, Some(layout)).unwrap_err(), error);
        assert!(!track(&mut bodies, &f, None).unwrap());
    }

    #[test]
    fn cached_result_plans_rebind_after_a_cycle_member_changes() {
        let back = |target, word| Exit::TailCall {
            target: Value::from(target),
            arguments: vec![word],
            pointer: None,
        };
        let f = |target| Function {
            inputs: vec![("word".into(), Type::U32)],
            body: Block {
                ops: Vec::new(),
                exit: back(target, Slot(0)),
            },
        };
        let mut functions = BTreeMap::from([(1, f(2u32)), (2, f(1u32))]);
        let mut linker = Linker::default();
        let mut bodies = ResultBodies::default();
        let groups = linker.result_groups(&functions);
        let [group] = &groups[..] else {
            panic!("expected one cycle")
        };
        let track = |linker: &mut Linker, bodies: &mut ResultBodies, functions: &BTreeMap<_, _>| {
            let (changed, errors) = linker.track_result_group(
                group,
                functions,
                bodies,
                |_| None,
                |_| &[true],
                false,
                |_, _, _| unreachable!(),
            );
            assert!(errors.is_empty(), "{errors:?}");
            changed
        };
        assert!(track(&mut linker, &mut bodies, &functions));
        assert!(linker.definitions[&1].parameters.is_empty());

        let next = Function {
            inputs: vec![("flag".into(), Type::Bool)],
            body: Block {
                ops: Vec::new(),
                exit: Exit::Branch {
                    condition: Slot(0),
                    yes: Box::new(Block::returning(7u32.into())),
                    no: Box::new(Block {
                        ops: Vec::new(),
                        exit: back(1u32, 0u32.into()),
                    }),
                },
            },
        };
        bodies.replacing(2, &functions[&2], &next);
        functions.insert(2, next);
        assert!(track(&mut linker, &mut bodies, &functions));
        assert_eq!(linker.definitions[&1].parameters, [(0, Type::U32)]);
        assert_eq!(linker.definitions[&2].parameters, [(0, Type::Bool)]);
        assert!(!track(&mut linker, &mut bodies, &functions));
    }

    #[test]
    fn a_cycle_keeps_result_demands_from_members_skipped_in_later_rounds() {
        let tail = |target: u32, argument| Exit::TailCall {
            target: target.into(),
            arguments: vec![argument],
            pointer: None,
        };
        let word = |body| Function {
            inputs: vec![("word".into(), Type::U32)],
            body,
        };
        let functions = BTreeMap::from([
            (
                1,
                word(Block {
                    ops: vec![Op::Binary(Binary::Eq, Slot(0), 0u32.into())],
                    exit: Exit::Branch {
                        condition: Slot(1),
                        yes: Box::new(Block::returning(Slot(0))),
                        no: Box::new(Block {
                            ops: vec![],
                            exit: tail(2, 0u32.into()),
                        }),
                    },
                }),
            ),
            (
                2,
                word(Block {
                    ops: vec![],
                    exit: tail(3, Slot(0)),
                }),
            ),
            (
                3,
                word(Block {
                    ops: vec![],
                    exit: Exit::CallMany {
                        target: 4u32.into(),
                        arguments: vec![],
                        results: vec![Type::U32; 2],
                        next: Box::new(Block {
                            ops: vec![Op::Binary(Binary::Add, Slot(0), Slot(2))],
                            exit: tail(1, Slot(3)),
                        }),
                    },
                }),
            ),
            (
                4,
                Function {
                    inputs: vec![],
                    body: Block {
                        ops: vec![],
                        exit: Exit::ReturnMany {
                            values: vec![1u32.into(), 2u32.into()],
                            pointer: None,
                        },
                    },
                },
            ),
        ]);
        let mut linker = Linker::default();
        let groups = linker.result_groups(&functions);
        let mut bodies = ResultBodies::default();
        let visits = std::cell::Cell::new(0);
        let mut demands = Vec::new();
        for group in &groups {
            let (_, errors) = linker.track_result_group(
                group,
                &functions,
                &mut bodies,
                |id| {
                    if id == 3 {
                        visits.set(visits.get() + 1);
                    }
                    None
                },
                |_| &[true],
                true,
                |caller, callee, index| demands.push((caller, callee, index)),
            );
            assert!(errors.is_empty(), "{errors:?}");
        }
        assert_eq!(linker.definitions[&2].parameters, [(0, Type::U32)]);
        assert_eq!(demands, [(3, 4, 1)]);
        assert_eq!(visits.get(), 2); // Provisional signature and one analysis.
    }

    #[test]
    fn cached_body_checks_keep_the_first_error_in_call_order() {
        let caller = Function {
            inputs: vec![],
            body: Block {
                ops: vec![],
                exit: Exit::CallMany {
                    target: 2u32.into(),
                    arguments: vec![],
                    results: vec![Type::U32; 2],
                    next: Box::new(Block::returning(Slot(2))),
                },
            },
        };
        let callee = Function {
            inputs: vec![],
            body: Block {
                ops: vec![],
                exit: Exit::ReturnMany {
                    values: vec![0u32.into(), 0u32.into()],
                    pointer: None,
                },
            },
        };
        let mut bodies = ResultBodies::default();
        let mut links = Linker::default();
        links
            .track_results(
                2,
                bodies.prepare(2, &callee, None),
                &[true; 2],
                false,
                |_| true,
                |_, _| {},
            )
            .unwrap();
        let caller = bodies.prepare(1, &caller, None);
        let mut error = |visible| {
            links
                .track_results(1, caller, &[true], false, |_| visible, |_, _| {})
                .unwrap_err()
                .message
        };
        assert_eq!(error(false), "tuple call requires a linked target");
        assert_eq!(error(true), "slot is not defined on this path");
    }

    #[test]
    fn clean_link_keeps_unrelated_functions_and_names_refused_callees() {
        let call = |to: u32, result: Value| Function {
            inputs: vec![],
            body: Block {
                ops: vec![],
                exit: Exit::Call {
                    target: to.into(),
                    arguments: vec![],
                    next: Box::new(Block::returning(result)),
                },
            },
        };
        let leaf = |value| Function {
            inputs: vec![],
            body: Block::returning(value),
        };
        let batch = BTreeMap::from([
            (1, call(2, Slot(0))),
            (2, leaf(Slot(7))),
            (3, call(4, Value::Literal(Type::U8, 1))),
            (4, call(3, Slot(0))),
            (5, call(4, Slot(0))),
            (6, leaf(7u32.into())),
        ]);

        for named in [false, true] {
            let (graph, refused) = Linker::default().link_clean(&batch, named).unwrap();
            assert_eq!(graph.functions.keys().copied().collect::<Vec<_>>(), [6]);
            assert_eq!(refused[&1], "calls 00000002, which is refused");
            assert!(refused[&2].starts_with("link at 0x2"));
            assert!(refused[&3].starts_with("link at 0x3"));
            assert_eq!(refused[&4], "calls 00000003, which is refused");
            assert_eq!(refused[&5], "calls 00000004, which is refused");
            assert!(graph.boundaries.is_empty());
        }
    }

    #[test]
    fn named_link_recovers_both_arms_and_one_call_after_the_join() {
        // Slot 3 names a private address in each arm. The continuation
        // reuses the number for the selected word, not either address.
        let arm = |offset: u32| {
            Box::new(Block {
                ops: vec![
                    Op::Binary(Binary::Add, Slot(0), offset.into()),
                    Op::Load {
                        address: Slot(3),
                        ty: Type::U32,
                    },
                ],
                exit: Exit::Yield(vec![Slot(4)]),
            })
        };
        let root = Function {
            inputs: vec![("base".into(), Type::U32), ("key".into(), Type::U32)],
            body: Block {
                ops: vec![Op::Binary(Binary::Eq, Slot(1), 0u32.into())],
                exit: Exit::Join {
                    condition: Slot(2),
                    yes: arm(4),
                    no: arm(8),
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Call {
                            target: 2u32.into(),
                            arguments: vec![Slot(3)],
                            next: Box::new(Block::returning(Slot(4))),
                        },
                    }),
                },
            },
        };
        let leaf = Function {
            inputs: vec![("value".into(), Type::U32)],
            body: Block::returning(Slot(0)),
        };
        let mut batch = BTreeMap::from([(1, root), (2, leaf)]);
        let graph = Linker::default()
            .link_named([1], |id| Ok(batch.remove(&id).map(|f| (f, None))))
            .unwrap();
        let caller = &graph.functions[&1];
        assert_eq!(caller.linked_targets, [2]);
        assert_eq!(caller.used_inputs, [0, 1]);
        assert!(!caller.calls_host);
        assert!(caller.reads_memory);
        assert_eq!(graph.structs.len(), 1);
        let offsets: Vec<_> = graph.structs[0].fields.iter().map(|f| f.offset).collect();
        assert_eq!(offsets, [4, 8]);
    }
}
