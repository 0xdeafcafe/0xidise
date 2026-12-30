//! Compute the state consumed by the clean export.
use super::lift_cache::{Dependencies, State, SurveyLift};
use super::{Binding, closed, fixed, machine, singles, virtuals};
use crate::binary::discover::Discovery;
use crate::binary::image::Image;
use crate::binary::methods::passed::{self, Passed};
use crate::binary::{Externals, Profile, STACK, calls, methods, regions, shape};
use crate::ir::{self, Function, Op, Symbols};
use crate::signatures::{Place, Shape, Table};
use iced_x86::FlowControl;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const ROUNDS: usize = 4;

/// A parameter or result of the finished function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) enum Scalar {
    Unit,
    Bool,
    Integer { bits: u8, signed: bool },
    Float,
}

pub(super) const WORD: Scalar = Scalar::Integer {
    bits: 32,
    signed: false,
};

impl Scalar {
    pub(super) fn new(shape: &Shape) -> Option<Self> {
        Some(match shape {
            Shape::Unit => Self::Unit,
            Shape::Bool => Self::Bool,
            Shape::Integer { bits, signed } => Self::Integer {
                bits: *bits,
                signed: *signed,
            },
            Shape::Float => Self::Float,
            Shape::Handle(_) => WORD,
            Shape::Enum(_) => Self::Integer {
                bits: 32,
                signed: true,
            },
            Shape::Double | Shape::Record(_) => return None,
        })
    }

    pub(super) fn words(self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Integer { bits: 64, .. } => 2,
            _ => 1,
        }
    }

    pub(super) fn rust(self) -> String {
        match self {
            Self::Unit => "()".into(),
            Self::Bool => "bool".into(),
            Self::Integer { bits, signed } => {
                format!("{}{bits}", if signed { "i" } else { "u" })
            }
            Self::Float => "f32".into(),
        }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Parameter {
    pub(super) name: String,
    pub(super) kind: Scalar,
    /// The lifted input holding each word, if the code reads it.
    pub(super) words: Vec<Option<String>>,
    /// Register or stack word each arrives in.
    pub(super) places: Vec<Place>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Interface {
    pub(super) parameters: Vec<Parameter>,
    pub(super) result: Scalar,
}

/// Arithmetic on 64-bit integers that Microsoft's compiler calls by name.
/// Shifts take the value in EDX:EAX and the count in CL. The others take both
/// operands on the stack. All return EDX:EAX.
fn helper(name: &str) -> Option<Interface> {
    let wide = |signed| Scalar::Integer { bits: 64, signed };
    let (signed, names, shift) = match name.trim_start_matches('_') {
        "allmul" => (true, ["a", "b"], false),
        "alldiv" | "allrem" => (true, ["dividend", "divisor"], false),
        "aulldiv" | "aullrem" => (false, ["dividend", "divisor"], false),
        "allshl" | "allshr" => (true, ["value", "count"], true),
        "aullshr" => (false, ["value", "count"], true),
        _ => return None,
    };
    let second = if shift {
        Scalar::Integer {
            bits: 8,
            signed: false,
        }
    } else {
        wide(signed)
    };
    let places = if shift {
        [
            vec![Place::Register(0), Place::Register(2)],
            vec![Place::Register(1)],
        ]
    } else {
        [
            vec![Place::Stack(1), Place::Stack(2)],
            vec![Place::Stack(3), Place::Stack(4)],
        ]
    };
    let kinds = [wide(signed), second];
    let parameters = names.into_iter().zip(kinds).zip(places);
    Some(Interface {
        parameters: parameters
            .map(|((name, kind), places)| Parameter {
                name: name.into(),
                kind,
                words: Vec::new(),
                places,
            })
            .collect(),
        result: wide(signed),
    })
}

/// The entries that the code of a function calls or jumps to. Another entry can
/// lie inside its body, so its code does not end at the next one.
fn near(d: &Discovery, id: u32, external: &BTreeSet<u32>) -> BTreeSet<u32> {
    let end = d.entries.range(id + 1..).next().copied();
    // Cases of a switch are not followed, but mostly lie before the next entry.
    let listed = d.code.range(id..end.unwrap_or(u32::MAX));
    let mut work: Vec<u32> = listed.map(|(&at, _)| at).collect();
    let (mut seen, mut out) = (BTreeSet::new(), BTreeSet::new());
    while let Some(at) = work.pop() {
        if external.contains(&at) || !seen.insert(at) {
            continue;
        }
        let Some(i) = d.code.get(&at) else { continue };
        let to = i.near_branch_target() as u32;
        let flow = i.flow_control();
        if d.entries.contains(&to) {
            if !external.contains(&to) {
                out.insert(to);
            }
        } else if to != 0 && flow != FlowControl::Call {
            work.push(to);
        }
        let ends = [
            FlowControl::UnconditionalBranch,
            FlowControl::IndirectBranch,
            FlowControl::Return,
            FlowControl::Exception,
        ];
        if !ends.contains(&flow) {
            work.push(i.next_ip() as u32);
        }
    }
    out
}

/// Direct calls and jumps between the known functions.
fn direct(d: &Discovery, external: &BTreeSet<u32>) -> BTreeMap<u32, BTreeSet<u32>> {
    let calls = |&id: &u32| {
        let mut to = near(d, id, external);
        to.remove(&id);
        (id, to)
    };
    d.entries.difference(external).map(calls).collect()
}

/// Whether both halves of a possible EDX:EAX result can be written.
pub(in crate::binary) fn writes_integer_pair(f: &Function) -> bool {
    use super::walk::{Graph, Root, Source, What};

    let graph = Graph::new(f);
    [0, 2].into_iter().all(|register| {
        let mut work: Vec<_> = graph
            .roots
            .iter()
            .filter_map(|&(source, root)| (root == Root::Returned(register)).then_some(source))
            .collect();
        let mut seen = BTreeSet::new();
        while let Some(source) = work.pop() {
            match source {
                Source::Literal(_, n) if n != u64::from(methods::CLOBBERED) => return true,
                Source::Node(n) if n != register && seen.insert(n) => {
                    let node = &graph.nodes[n];
                    work.extend(match node.what {
                        What::Phi => &node.from[..],
                        What::Op(Op::Select { .. }) => &node.from[1..],
                        _ => return true,
                    });
                }
                // A return can legitimately reuse the incoming half.
                _ => {}
            }
        }
        false
    })
}

pub(super) fn declared(
    binding: Option<&Binding>,
    signatures: Option<&Table>,
    id: &u32,
) -> Option<Option<Scalar>> {
    let table = signatures;
    if let Some(c) = table.and_then(|t| t.contracts.get(id)) {
        return Some(Scalar::new(&c.result));
    }
    // A caller that reads another register after all is refused below.
    let bits = *binding?.results.get(id)?;
    let signed = false;
    Some(Some(Scalar::Integer { bits, signed }))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<&Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
    surveyed: bool,
    supplied: &super::finished::Boundaries,
    list_plain: bool,
    externals_check: &mut Option<String>,
) -> Result<State, String> {
    let mut survey = surveyed.then(SurveyLift::default);
    let mut image = Image::parse(bytes)?;
    crate::tick("start");
    let closed = binding.map(|b| &b.closed);
    // Virtual methods that lead to one function each.
    let single = match binding {
        Some(b) => virtuals::classify(b, signatures)?.0.direct,
        None => Default::default(),
    };
    let table_targets: BTreeSet<_> = closed
        .into_iter()
        .flat_map(closed::Closed::entries)
        .chain(single.values().copied())
        .collect();
    for &id in entries.union(&table_targets) {
        image.seed(id);
    }
    let externals = match binding {
        Some(b) if !b.externals.is_empty() => Externals::from_toml(&b.externals)?,
        _ => Externals::default(),
    };
    externals.seed(&mut image)?;
    let discovery = image.discover(&profile.analysis)?;
    let original_entries = list_plain.then(|| discovery.entries.clone());
    let mut listings = original_entries
        .as_ref()
        .map_or_else(BTreeMap::new, |known| {
            super::plain::read(&image, &discovery, known, known)
        });
    let mut slots = externals.resolve(&image, profile, &discovery)?;
    *externals_check = crate::binary::externals::check(&mut slots, &discovery, &image, profile)?;
    let external: BTreeSet<_> = slots.values().filter_map(|sig| sig.entry).collect();
    let wanted: BTreeSet<_> = entries.difference(&external).copied().collect();
    let entries = &wanted;
    for sig in slots.values_mut() {
        sig.clean = true;
    }
    let imports = image.imports().unwrap_or_default();
    if let Some(survey) = &mut survey {
        survey.calls = direct(&discovery, &external);
        for &id in entries {
            survey.calls.entry(id).or_default();
        }
    }
    // The helpers and declared results hold even when no caller reads them.
    let declared = |id: &u32| declared(binding, signatures, id);
    let helpers: BTreeMap<_, _> = names
        .iter()
        .filter_map(|(&id, name)| Some((id, helper(name)?)))
        .collect();
    let declared_entries: BTreeSet<_> = signatures
        .iter()
        .flat_map(|t| t.contracts.keys().copied())
        .chain(binding.into_iter().flat_map(|b| b.results.keys().copied()))
        .chain(helpers.keys().copied())
        .collect();
    let clean_results = calls::CleanResults {
        table_targets,
        wide: declared_entries
            .iter()
            .copied()
            .filter(|id| {
                helpers.contains_key(id)
                    || declared(id)
                        .flatten()
                        .is_some_and(|result| result.words() == 2)
            })
            .collect(),
        floats: declared_entries
            .iter()
            .copied()
            .filter(|id| declared(id) == Some(Some(Scalar::Float)))
            .collect(),
        declared: declared_entries,
        trim_x87: binding.is_some(),
    };
    let mut lowering = *profile;
    lowering.analysis.recover_frames = false;
    lowering.analysis.drop_results = false;
    crate::tick("lower");
    // Keep callers outside the requested export in the result analysis.
    // Declared platform entries are filtered by the lowerer.
    let mut batch = calls::lower_clean(&discovery, &lowering, &slots, &image, &clean_results)?;
    if let Some(mut known) = original_entries {
        // The lifter can admit more entry points. Read their original bytes too.
        let added: BTreeSet<_> = batch
            .functions
            .keys()
            .filter(|id| !known.contains(*id))
            .copied()
            .collect();
        let mut reread = added.clone();
        for id in &added {
            // A new start can also shorten the preceding listing.
            reread.extend(known.range(..*id).next_back().copied());
        }
        known.extend(added);
        listings.extend(super::plain::read(&image, &discovery, &known, &reread));
    }
    if !slots.is_empty() || !imports.is_empty() {
        for f in batch.functions.values() {
            for target in regions::targets(&f.body) {
                if !batch.functions.contains_key(&target)
                    && crate::binary::externals::entry_at(&slots, target).is_none()
                    && (slots.contains_key(&target) || imports.contains_key(&target))
                {
                    batch.skipped.insert(target, "import has no guest body");
                }
            }
        }
    }
    // Code before a loop comes out of it first, or the loop keeps the frame.
    for f in batch.functions.values_mut() {
        crate::binary::peel::settle(f);
    }
    // One function whose results cannot be followed is refused; the rest go on.
    batch.tolerant = binding.is_some();
    if binding.is_some() {
        // The export tree omits callers elsewhere in the image.
        calls::clean_results(&mut batch, profile)?;
    }
    if let Some(binding) = binding {
        let methods: BTreeMap<_, _> = binding
            .imports
            .iter()
            .chain(&binding.external_entries)
            .map(|(&target, &method)| (target, method))
            .collect();
        if !methods.is_empty() {
            for f in batch.functions.values_mut() {
                methods::imports(&mut f.body, &methods);
            }
        }
    }
    let mut closed_objects = BTreeMap::new();
    if let Some((binding, closed)) = binding.zip(closed).filter(|(_, c)| !c.is_empty()) {
        closed_objects = closed.check(&image, &discovery, &binding.globals)?;
        let results = batch.extra_registers.iter();
        let results = results.map(|(&id, names)| (id, 1 + names.len())).collect();
        for id in closed.settle(&mut batch.functions, &results)? {
            batch.extra_registers.insert(id, Vec::new());
        }
    }
    if let Some(binding) = binding {
        batch.extents = binding.extents();
    }
    if let Some(survey) = &mut survey {
        batch.tolerant = true;
        let slots = image.pointer_slots(&discovery, entries.iter().copied());
        let named = batch.address_taken.intersection(entries).map(|&id| {
            let table = batch
                .clean
                .as_ref()
                .is_some_and(|c| c.table_targets.contains(&id));
            let why = if table || slots.contains(&id) {
                "known pointer slot"
            } else {
                "possible pointer value in the image"
            };
            (id, why)
        });
        let unknown = calls::results::called_from_unknown_code(&discovery, &image, &batch);
        survey.roots = (unknown.into_iter())
            .map(|id| (id, "called from code that is not decoded"))
            .chain(named)
            .filter(|(id, _)| entries.contains(id))
            .collect();
    }
    crate::tick("export");
    // The functions that a place in a table can lead to. Which type the
    // object has shows only later.
    let mut through = BTreeSet::new();
    let mut dependencies = Dependencies::default();
    let mut gather = |single: &virtuals::Direct| {
        let mut tree = BTreeSet::new();
        let mut work: Vec<_> = entries.iter().copied().collect();
        while let Some(id) = work.pop() {
            if let Some(f) = batch.functions.get(&id)
                && tree.insert(id)
            {
                let direct = dependencies.direct.entry(id).or_insert_with(|| {
                    let mut callees = Vec::new();
                    regions::callees(&f.body, &batch.functions, &mut callees);
                    // The rules below can turn a call in host form into a plain one.
                    if binding.is_some() {
                        callees.extend(regions::targets(&f.body));
                    }
                    callees.into_iter().collect()
                });
                work.extend(direct.iter().copied());
                if single.is_empty() {
                    continue;
                }
                let places = methods::places(f);
                for (key, &to) in single {
                    let arguments = binding.map_or(0, |b| b.methods[key].arguments);
                    if places.contains(&(key.0, u64::from(arguments * 4))) {
                        through.insert(to);
                        dependencies.virtuals.entry(id).or_default().insert(to);
                        work.push(to);
                    }
                }
            }
        }
        tree
    };
    // Everything the wanted functions call.
    let plain = gather(&virtuals::Direct::new());
    let mut tree = match single.is_empty() {
        true => plain.clone(),
        false => gather(&single),
    };
    // These come along only if a function here does call them.
    let extra: BTreeSet<u32> = tree.difference(&plain).copied().collect();
    if let Some(survey) = &mut survey {
        for (&id, f) in &batch.functions {
            let mut to = regions::targets(&f.body);
            to.remove(&id);
            survey.calls.entry(id).or_default().extend(to);
        }
    }
    // Check the symbols against the original frame accesses.
    let mut contracts = BTreeMap::new();
    if let Some(table) = &signatures {
        let cleanups = tree
            .iter()
            .filter(|id| table.contracts.contains_key(id))
            .filter_map(|&id| {
                Some((
                    id,
                    calls::return_cleanup(&discovery, id, &lowering, &image, &slots)?,
                ))
            })
            .collect();
        let symbols = Symbols {
            cleanups,
            signatures: Some(Arc::new(crate::signatures::Table::clone(table))),
            ..Symbols::default()
        };
        let mut left = tree.clone();
        let graph = loop {
            let mut functions: BTreeMap<_, _> = left
                .iter()
                .map(|id| (*id, batch.functions[id].clone()))
                .collect();
            let linked = calls::linker(&lowering, &batch.host_reasons, &batch.stack_results)
                .with_symbols(symbols.clone())
                .link_named(left.iter().copied(), |id| {
                    let layout = (!batch.stack_results.contains(&id)).then_some(STACK);
                    Ok(functions.remove(&id).map(|f| (f, layout)))
                });
            match linked {
                Ok(graph) => break graph,
                Err((id, e)) => {
                    let why = format!("link at {id:#x}: {e}");
                    if survey.is_none() || !left.remove(&id) {
                        return Err(why);
                    }
                    // Its symbol stays unchecked.
                    batch.failed.insert(id, why);
                }
            }
        };
        contracts = graph.contracts;
    }
    // Some host calls have no lift at all. Give Direct::new and the
    // ordinary frame pass the declared registers and stack loads before
    // rewriting the call. Do this after checking actual guest bodies.
    for (&id, spec) in supplied {
        if batch.functions.contains_key(&id) || external.contains(&id)
            || !(entries.contains(&id) || batch.bridges.contains_key(&id)
                || dependencies.direct.values().any(|targets| targets.contains(&id))) {
            continue;
        }
        if let Some(f) = declaration(&spec.names) {
            batch.functions.insert(id, f);
            batch.extra_registers.insert(id, vec![]);
            batch.skipped.insert(id, DECLARATION);
            tree.insert(id);
        }
    }
    let shared: BTreeSet<u32> = batch.stack_results.clone();

    let blocks: BTreeSet<u32> = batch.frame_blocks.keys().copied().collect();
    let mut passed = Passed::new();
    let mut result_bodies = ir::ResultBodies::default();
    if let Some(binding) = binding {
        // Callers outside the tree still need their registers. Recompute the
        // needs of callers in the tree as frames and call sites change.
        batch.external_readers = batch
            .result_readers
            .iter()
            .filter_map(|(&result, callers)| {
                let caller = callers.iter().find(|id| !tree.contains(*id))?;
                Some((result, *caller))
            })
            .collect();
        batch.functions.retain(|id, _| tree.contains(id));
        let constants = fixed::Fixed::new(&image, &discovery);
        for f in batch.functions.values_mut() {
            machine::plain(f);
            constants.fold(f);
        }
        let directs: methods::Directs = batch
            .functions
            .iter()
            .filter(|(id, _)| !shared.contains(id) && !blocks.contains(id))
            .filter_map(|(&id, f)| {
                let extra = batch.extra_registers.get(&id);
                let mut names = extra.cloned().unwrap_or_default();
                if batch.clean.as_ref().is_some_and(|c| c.wide.contains(&id)) {
                    names
                        .iter_mut()
                        .filter(|n| **n == "edx")
                        .for_each(|n| *n = "");
                }
                Some((id, methods::Direct::new(f, &names)?))
            })
            .collect();
        // Unproven recursive edges still use a checked host contract.
        let cyclic: BTreeSet<_> = batch
            .host_reasons
            .iter()
            .filter(|(_, why)| **why == "recursive call")
            .map(|((from, _), _)| *from)
            .collect();
        let none = methods::Directs::new();
        let rewrite = |batch: &mut calls::Batch, passed: &Passed| {
            for (id, f) in &mut batch.functions {
                let known = if cyclic.contains(id) { &none } else { &directs };
                methods::rewrite(
                    f,
                    &binding.methods,
                    &binding.imports,
                    &binding.held,
                    passed,
                    known,
                );
                shape::unroll(f);
            }
        };
        batch.instructions.clear();
        batch
            .functions
            .values_mut()
            .for_each(|f| methods::clear(&mut f.body));
        // What lies behind an argument shows once the frames are gone. Start
        // again from the original bodies with that knowledge. A function that
        // hands its argument on can follow when its callee takes values.
        let original = (batch.functions.clone(), batch.extra_registers.clone());
        let mixed: BTreeSet<u32> = cyclic
            .iter()
            .filter_map(|id| batch.functions.get(id))
            .flat_map(|f| {
                let mut all = Vec::new();
                regions::callees(&f.body, &batch.functions, &mut all);
                all
            })
            .collect();
        for _ in 0..ROUNDS {
            rewrite(&mut batch, &passed);
            // This round's recovered bodies will be replaced by the originals.
            calls::recover_frames(&mut batch, profile, true, &mut ir::ResultBodies::default())?;
            let typed = |id: u32, name: &str| binding.inputs.contains_key(&(id, name.to_owned()));
            let mut found = passed::find(&batch.functions, typed);
            // Calls in a cycle keep the form of the host.
            for (id, regions) in &mut found {
                // A call through a table hands over the pointer itself.
                regions.retain(|r| {
                    !cyclic.contains(id)
                        && !through.contains(id)
                        && (r.result() || !mixed.contains(id))
                });
            }
            (batch.functions, batch.extra_registers) = original.clone();
            let mut more = false;
            for (id, regions) in found.into_iter().filter(|(_, r)| !r.is_empty()) {
                let known: &mut Vec<_> = passed.entry(id).or_default();
                for region in regions {
                    if known.iter().all(|r| r.argument != region.argument)
                        && passed::fit(known, &region)
                    {
                        known.push(region);
                        more = true;
                    }
                }
            }
            for (id, regions) in &passed {
                let names = batch.extra_registers.entry(*id).or_default();
                methods::pass_values(batch.functions.get_mut(id).unwrap(), names, regions);
            }
            if !more {
                break;
            }
        }
        rewrite(&mut batch, &passed);
        // Shows which registers come back unchanged. The one below uses it.
        calls::recover_frames(&mut batch, profile, true, &mut result_bodies)?;
    }
    calls::recover_frames(&mut batch, profile, true, &mut result_bodies)?;
    drop(result_bodies);
    let mut singles = singles::Singles::new();
    if binding.is_some() {
        let calls::Batch {
            functions,
            extra_registers,
            failed,
            outside,
            address_taken,
            external_readers,
            ..
        } = &mut batch;
        let closed = |id| {
            !outside.contains(&id)
                && !address_taken.contains(&id)
                && !external_readers.contains_key(&(id, "st0"))
        };
        let extended: BTreeSet<_> = extra_registers.iter()
            .filter_map(|(&id, names)| names.contains(&"st0").then_some(id)).collect();
        let wanted = |id| {
            let fixed = shared.contains(&id) || blocks.contains(&id) || failed.contains_key(&id);
            if !fixed && let Some(spec) = supplied.get(&id) {
                match spec.result.as_deref() {
                    Some("f32") => return Some(true),
                    // Let the ordinary x87 observer analysis decide whether
                    // every consumer rounds this result immediately.
                    Some("f64") if closed(id) && extended.contains(&id) => return Some(true),
                    _ => {}
                }
            }
            match declared(&id) {
                _ if fixed => None,
                Some(Some(Scalar::Float)) => Some(true),
                None => (!outside.contains(&id) && !address_taken.contains(&id)).then_some(false),
                Some(_) => None,
            }
        };
        singles = singles::settle(functions, extra_registers, wanted, closed);
    }
    let mut order = regions::callee_first(&batch.functions);
    order.retain(|id| tree.contains(id));
    Ok(State {
        batch,
        closed_objects,
        tree,
        extra,
        shared,
        blocks,
        contracts,
        helpers,
        singles,
        order,
        survey,
        plain: listings,
        external,
        externals_check: externals_check.clone(),
        dependencies,
    })
}

pub(super) const DECLARATION: &str = "provided by a typed implementation";

/// Dependency IR only. Refuse an ABI we cannot describe, particularly x87
/// stack values. A declaration has no executable body or replay reference.
fn declaration(names: &[String]) -> Option<Function> {
    use crate::ir::{Binary, Block, Exit, Type, Value};
    let mut inputs = crate::binary::lift::INPUTS.map(|n| (n.to_owned(), Type::U32)).to_vec();
    let mut slots = Vec::new();
    let mut words = Vec::new();
    for name in names {
        if let Some(index) = inputs.iter().position(|(n, _)| n == name) {
            slots.push(index);
        } else if let Some(n) = name.strip_prefix("arg_") {
            let word = n.parse::<u32>().ok()?;
            if word == 0 { return None; }
            words.push(word.checked_mul(4)?);
        } else {
            let (r,l) = name.strip_prefix("xmm")?.split_once('_')?;
            if r.parse::<u8>().ok()? >= 8 || l.parse::<u8>().ok()? >= 4 { return None; }
            slots.push(inputs.len());
            inputs.push((name.clone(), Type::U32));
        }
    }
    let mut ops = Vec::new();
    let stack = Value::Slot(4);
    for offset in words {
        ops.push(Op::Binary(Binary::Add, stack, offset.into()));
        let address = Value::Slot(inputs.len() + ops.len() - 1);
        ops.push(Op::Load { address, ty: Type::U32 });
        slots.push(inputs.len() + ops.len() - 1);
    }
    let mut values = slots.into_iter().map(Value::Slot);
    let mut value = values.next().unwrap_or(0u32.into());
    for v in values {
        ops.push(Op::Binary(Binary::Or, value, v));
        value = Value::Slot(inputs.len() + ops.len() - 1);
    }
    let exit = Exit::ReturnWithStack { value, pointer: stack };
    Some(Function { inputs, body: Block { ops, exit } })
}
