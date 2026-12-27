//! Export functions whose whole call tree only computes: ordinary parameters,
//! one result, no guest memory, host or stack pointer. Anything else is
//! refused with a reason.
pub mod bind;
mod emit;
mod flow;
mod names;
mod own;
mod read;
mod surface;
mod words;
use super::image::Image;
use super::lift::INPUTS;
use super::{Externals, Profile, STACK, calls, frames, methods, regions, shape};
use crate::ir::{self, Binary, Block, Cast, Exit, Function, Op, Symbols, Type, Value};
use crate::signatures::{Contract, Place, Shape, Table};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

pub struct Clean {
    pub entry: u32,
    pub name: String,
    /// The Rust signature on one line.
    pub signature: String,
    /// Path below `src`.
    pub file: String,
    pub source: String,
    /// Places the parameters for [super::replay] if there is no symbol to do it.
    pub adapter: Option<String>,
}

/// What the guest's own objects are, so accesses to them become fields.
pub struct Binding {
    pub owners: crate::owners::Table,
    pub globals: Vec<bind::Global>,
    pub methods: methods::Methods,
    /// Type a pointer input leads to, by entry and lifted name.
    pub inputs: BTreeMap<(u32, String), String>,
    /// Names for inputs that nothing in the code explains.
    pub names: BTreeMap<(u32, String), String>,
    /// What a pointer to one of several types may lead to.
    pub variants: BTreeMap<String, Vec<String>>,
}

#[derive(Default)]
pub struct Export {
    pub functions: Vec<Clean>,
    /// Types of a bound group and a program that replays it: path, text.
    pub extra: Vec<(String, String)>,
    pub refused: BTreeMap<u32, String>,
}

/// A parameter or result of the finished function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scalar {
    Unit,
    Bool,
    Integer { bits: u8, signed: bool },
    Float,
}

const WORD: Scalar = Scalar::Integer {
    bits: 32,
    signed: false,
};

impl Scalar {
    fn new(shape: &Shape) -> Option<Self> {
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

    fn words(self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Integer { bits: 64, .. } => 2,
            _ => 1,
        }
    }

    fn rust(self) -> String {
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

struct Parameter {
    name: String,
    kind: Scalar,
    /// The lifted input holding each word, if the code reads it.
    words: Vec<Option<String>>,
    /// Register or stack word each arrives in.
    places: Vec<Place>,
}

struct Interface {
    parameters: Vec<Parameter>,
    result: Scalar,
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

/// Why a body cannot stand alone, if it cannot.
fn obstacle(
    f: &Function,
    known: &BTreeMap<u32, Function>,
    refused: &BTreeMap<u32, String>,
    bound: bool,
) -> Option<String> {
    let mut work = vec![&f.body];
    while let Some(b) = work.pop() {
        for op in &b.ops {
            match op {
                Op::Load { .. } | Op::Store { .. } if bound => {}
                Op::Load { .. } | Op::Store { .. } | Op::Wide { .. } => {
                    return Some("reads or writes memory".into());
                }
                Op::Intrinsic(kind, _) => return Some(format!("needs the machine: {kind:?}")),
                _ => {}
            }
        }
        let call = |target: &Value, arguments: &[Value]| match *target {
            Value::Literal(_, id)
                if known.contains_key(&(id as u32)) && !ir::reserved_arity(arguments.len()) =>
            {
                None
            }
            Value::Literal(_, id) if refused.contains_key(&(id as u32)) => {
                Some(format!("calls {id:08x}, which is refused"))
            }
            Value::Literal(_, id) => Some(format!("calls {id:08x} through the host")),
            Value::Slot(_) => Some("calls through a pointer".into()),
        };
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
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
                if let Some(why) = call(target, arguments) {
                    return Some(why);
                }
                work.push(next);
            }
            Exit::TailCall {
                target, arguments, ..
            } => {
                if let Some(why) = call(target, arguments) {
                    return Some(why);
                }
            }
            _ => {}
        }
    }
    None
}

/// The stack is balanced, so no return needs the pointer.
fn forget_pointer(b: &mut Block) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        if let Exit::ReturnWithStack { value, .. } = b.exit {
            b.exit = Exit::Return(value);
            continue;
        }
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&mut **yes, no, next]),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            Exit::ReturnMany { pointer, .. } | Exit::TailCall { pointer, .. } => *pointer = None,
            _ => {}
        }
    }
}

/// Keep only the bits of a word that its type holds.
fn narrow(ops: &mut Vec<Op>, slots: &mut usize, v: Value, kind: Scalar) -> Value {
    let mut emit = |op| {
        ops.push(op);
        *slots += 1;
        Value::Slot(*slots - 1)
    };
    match kind {
        Scalar::Bool => {
            let byte = emit(Op::Cast(Cast::Truncate, v, Type::U8));
            let set = emit(Op::Binary(Binary::Ne, byte, Value::Literal(Type::U8, 0)));
            emit(Op::Cast(Cast::ZeroExtend, set, Type::U32))
        }
        Scalar::Integer { bits, .. } if bits < 32 => {
            let ty = if bits == 8 { Type::U8 } else { Type::U16 };
            let part = emit(Op::Cast(Cast::Truncate, v, ty));
            emit(Op::Cast(Cast::ZeroExtend, part, Type::U32))
        }
        _ => v,
    }
}

fn narrow_result(b: &mut Block, slots: usize, kind: Scalar) {
    let mut work = vec![(b, slots)];
    while let Some((b, mut slots)) = work.pop() {
        slots += b.ops.iter().filter(|op| op.produces_value()).count();
        let after = slots + b.exit.child_slots();
        match &mut b.exit {
            // An arm of a join yields, so it never returns.
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push((&mut **next, after)),
            Exit::Branch { yes, no, .. } => work.extend([(&mut **yes, after), (&mut **no, after)]),
            Exit::Return(v) => {
                *v = if kind == Scalar::Unit {
                    0u32.into()
                } else {
                    narrow(&mut b.ops, &mut slots, *v, kind)
                };
            }
            _ => {}
        }
    }
}

/// Narrow each parameter once on entry and use that everywhere.
fn narrow_inputs(f: &mut Function, kinds: &[(usize, Scalar)]) {
    let count = f.inputs.len();
    let mut slots = count;
    let mut ops = Vec::new();
    let mut env: Vec<_> = (0..count).map(Value::Slot).collect();
    for &(i, kind) in kinds {
        env[i] = narrow(&mut ops, &mut slots, Value::Slot(i), kind);
    }
    frames::renumber(&mut f.body, env, slots, &BTreeMap::new());
    ops.append(&mut f.body.ops);
    f.body.ops = ops;
}

fn interface(
    f: &Function,
    names: &[&'static str],
    contract: Option<&Contract>,
    known: Option<Interface>,
    declared: Option<Scalar>,
) -> Result<Interface, String> {
    let uses = ir::checked_inputs(f, None).map_err(|e| e.to_string())?;
    if uses[4] != 0 {
        return Err("uses the stack pointer".into());
    }
    let used = |name: &str| {
        let at = f.inputs.iter().position(|(n, _)| n == name);
        at.filter(|&i| uses[i] != 0).map(|_| name.to_owned())
    };
    let word = |place: &Place| match *place {
        Place::Register(r) => used(INPUTS[r]),
        Place::Stack(at) => used(&format!("arg_{at}")),
    };
    if let Some(mut face) = known {
        for p in &mut face.parameters {
            p.words = p.places.iter().map(word).collect();
        }
        return Ok(face);
    }
    let mut parameters = Vec::new();
    let result;
    if let Some(c) = contract {
        for p in &c.parameters {
            let kind = Scalar::new(&p.shape)
                .ok_or_else(|| format!("takes {} by value", p.shape.rust()))?;
            let places: Vec<_> = (0..kind.words() as u32)
                .map(|n| match p.place {
                    Place::Stack(at) => Place::Stack(at + n),
                    Place::Register(r) => Place::Register(r),
                })
                .collect();
            parameters.push(Parameter {
                name: p.name.clone(),
                kind,
                words: places.iter().map(word).collect(),
                places,
            });
        }
        result = Scalar::new(&c.result).ok_or("returns a double or a record")?;
    } else {
        let live = |name: &str| used(name).is_some();
        let mut places: Vec<_> = (0..8)
            .filter(|&r| r != 4 && live(INPUTS[r]))
            .map(Place::Register)
            .collect();
        let stack = f.inputs.iter().enumerate().filter_map(|(i, (name, _))| {
            let n = name.strip_prefix("arg_")?.parse().ok()?;
            (uses[i] != 0).then_some(Place::Stack(n))
        });
        places.extend(stack);
        for place in places {
            parameters.push(Parameter {
                name: String::new(),
                kind: WORD,
                words: vec![word(&place)],
                places: vec![place],
            });
        }
        result = match names {
            _ if declared.is_some() => declared.unwrap(),
            // It never sets EAX, so there is nothing to return.
            [] if keeps_eax(&f.body) => Scalar::Unit,
            [] => WORD,
            ["edx"] => Scalar::Integer {
                bits: 64,
                signed: false,
            },
            _ => return Err(format!("also returns {}", names.join(", "))),
        };
    }

    Ok(Interface { parameters, result })
}

/// Every return hands back the caller's own EAX.
fn keeps_eax(b: &Block) -> bool {
    match &b.exit {
        Exit::Return(v) => *v == Value::Slot(0),
        Exit::Branch { yes, no, .. } => keeps_eax(yes) && keeps_eax(no),
        Exit::Join { next, .. }
        | Exit::Call { next, .. }
        | Exit::CallMany { next, .. }
        | Exit::Loop { body: next, .. } => keeps_eax(next),
        Exit::Continue(_) => true,
        _ => false,
    }
}

/// The module of the object file holding this address, when the nearest named
/// functions on both sides agree.
fn module(entry: u32, table: Option<&Table>) -> String {
    let modules = table.map(|t| &t.contracts);
    let of = |c: &Contract| {
        let last = c.unit.rsplit(['/', '\\']).next().unwrap_or_default();
        crate::signatures::snake(last.split('.').next().unwrap_or_default())
    };
    let found = modules.and_then(|m| {
        if let Some(c) = m.get(&entry) {
            return Some(of(c));
        }
        let before = of(m.range(..entry).next_back()?.1);
        let after = of(m.range(entry..).next()?.1);
        (before == after).then_some(before)
    });
    found
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| "unplaced".into())
}

/// Names from a table may end in the address to keep them unique.
fn plain_name(name: &str, entry: u32) -> String {
    let name = crate::signatures::snake(name);
    let name = name.trim_start_matches('_');
    name.strip_suffix(&format!("_{entry:08x}"))
        .unwrap_or(name)
        .to_owned()
}

/// The wanted entries and every entry their code names, directly or not. An
/// entry's code runs up to the next entry, and may jump to a later one.
fn reached(d: &super::discover::Discovery, wanted: &BTreeSet<u32>) -> BTreeSet<u32> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<_> = wanted.iter().copied().collect();
    while let Some(id) = work.pop() {
        if !d.entries.contains(&id) || !seen.insert(id) {
            continue;
        }
        let end = d
            .entries
            .range(id + 1..)
            .next()
            .copied()
            .unwrap_or(u32::MAX);
        for i in d.code.range(id..end).map(|(_, i)| i) {
            if i.near_branch_target() != 0 {
                work.push(i.near_branch_target() as u32);
            }
        }
    }
    seen
}

pub fn clean(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
) -> Result<Export, String> {
    let mut image = Image::parse(bytes)?;
    for &id in entries {
        image.seed(id);
    }
    let slots = Externals::default().resolve(&image, profile)?;
    let mut discovery = image.discover(&profile.analysis)?;
    if binding.is_some() {
        discovery.entries = reached(&discovery, entries);
    }
    let mut lowering = *profile;
    lowering.analysis.recover_frames = false;
    let mut batch = calls::lower(&discovery, &lowering, &slots, &image)?;
    // These are written for direct callers in Rust. A register that only a call
    // by address could read is no result here.
    batch.outside = calls::outside(&discovery, &batch, None);
    let mut export = Export::default();
    // Everything the wanted functions call.
    let mut tree = BTreeSet::new();
    let mut work: Vec<_> = entries.iter().copied().collect();
    while let Some(id) = work.pop() {
        if let Some(f) = batch.functions.get(&id)
            && tree.insert(id)
        {
            regions::callees(&f.body, &batch.functions, &mut work);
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
                    calls::return_cleanup(&discovery, id, &lowering, &image)?,
                ))
            })
            .collect();
        let symbols = Symbols {
            cleanups,
            signatures: Some(Arc::new(table.clone())),
            ..Symbols::default()
        };
        let mut functions: BTreeMap<_, _> = tree
            .iter()
            .map(|id| (*id, batch.functions[id].clone()))
            .collect();
        let graph = calls::linker(&lowering, &batch.host_reasons, &batch.stack_results)
            .with_symbols(symbols)
            .link_named(tree.iter().copied(), |id| {
                let layout = (!batch.stack_results.contains(&id)).then_some(STACK);
                Ok(functions.remove(&id).map(|f| (f, layout)))
            })
            .map_err(|(id, e)| format!("link at {id:#x}: {e}"))?;
        contracts = graph.contracts;
    }
    let shared: BTreeSet<u32> = batch.stack_results.clone();
    let blocks: BTreeSet<u32> = batch.frame_blocks.keys().copied().collect();
    // The helpers and the symbols say what these return, whoever reads it.
    let helpers: BTreeMap<_, _> = tree
        .iter()
        .filter_map(|id| Some((*id, helper(names.get(id)?)?)))
        .collect();
    let declared = |id: &u32| {
        let c = signatures.as_ref()?.contracts.get(id)?;
        Some(Scalar::new(&c.result))
    };
    let mut pinned: BTreeSet<_> = helpers.keys().copied().collect();
    pinned.extend(tree.iter().filter(|id| {
        declared(id)
            .flatten()
            .is_some_and(|result| result.words() == 2)
    }));
    let mut outs = methods::Outs::new();
    if let Some(binding) = binding {
        // Callers outside the tree would still expect today's interface.
        batch.functions.retain(|id, _| tree.contains(id));
        let directs: methods::Directs = batch
            .functions
            .iter()
            .filter(|(id, _)| !shared.contains(id) && !blocks.contains(id))
            .filter_map(|(&id, f)| {
                let extra = batch.extra_registers.get(&id);
                let mut names = extra.cloned().unwrap_or_default();
                if pinned.contains(&id) {
                    names
                        .iter_mut()
                        .filter(|n| **n == "edx")
                        .for_each(|n| *n = "");
                }
                Some((id, methods::Direct::new(f, &names)?))
            })
            .collect();
        // The linker needs callees first, so a cycle stays with the host.
        let cyclic: BTreeSet<_> = batch
            .host_reasons
            .iter()
            .filter(|(_, why)| **why == "recursive call")
            .map(|((from, _), _)| *from)
            .collect();
        let none = methods::Directs::new();
        let rewrite = |batch: &mut calls::Batch, outs: &methods::Outs| {
            for (id, f) in &mut batch.functions {
                let known = if cyclic.contains(id) { &none } else { &directs };
                methods::rewrite(f, &binding.methods, outs, known);
                shape::unroll(f);
            }
        };
        batch.instructions.clear();
        batch
            .functions
            .values_mut()
            .for_each(|f| methods::clear(&mut f.body));
        // What a function only writes through shows once the frames are gone.
        // Start again from the original bodies with that knowledge.
        let original = (batch.functions.clone(), batch.extra_registers.clone());
        rewrite(&mut batch, &outs);
        calls::recover_frames(&mut batch, profile, &pinned, true)?;
        for (&id, f) in &batch.functions {
            let found = methods::outputs(f);
            if !found.is_empty() && !cyclic.contains(&id) {
                outs.insert(id, found);
            }
        }
        (batch.functions, batch.extra_registers) = original;
        for (id, found) in &outs {
            let names = batch.extra_registers.entry(*id).or_default();
            methods::return_outputs(batch.functions.get_mut(id).unwrap(), names, found);
        }
        rewrite(&mut batch, &outs);
        // Shows which registers come back unchanged. The one below uses it.
        calls::recover_frames(&mut batch, profile, &pinned, true)?;
    }
    calls::recover_frames(&mut batch, profile, &pinned, binding.is_some())?;
    let mut helpers = helpers;

    let mut order = regions::callee_first(&batch.functions);
    order.retain(|id| tree.contains(id));
    let mut done = BTreeMap::<u32, Function>::new();
    let mut faces = BTreeMap::<u32, Interface>::new();
    let mut keep = BTreeMap::new();
    for id in order {
        let mut f = batch.functions[&id].clone();
        let extra = batch
            .extra_registers
            .get(&id)
            .map_or(&[][..], Vec::as_slice);
        // Without a reader the high half may never have been lifted.
        let known = helpers.remove(&id).filter(|_| extra.contains(&"edx"));
        let returns = declared(&id);
        let made = (|| {
            if shared.contains(&id) || blocks.contains(&id) {
                return Err("runs in its caller's frame".to_owned());
            }
            if returns.is_some_and(|r| r.is_none_or(|r| r == Scalar::Float)) {
                return Err("returns a floating-point value or a record".into());
            }
            forget_pointer(&mut f.body);
            if let Some(why) = obstacle(&f, &done, &export.refused, binding.is_some()) {
                return Err(why);
            }
            // Results the interface leaves out must not matter to a caller.
            let face = {
                let mut probe = f.clone();
                let all = 1 + extra.len();
                let wide = match &known {
                    Some(face) => Some(face.result.words()),
                    None => returns.flatten().map(Scalar::words),
                };
                let flags: Vec<_> = (0..all)
                    .map(|n| {
                        n == 0
                            || extra[n - 1].starts_with("out_")
                            || match wide {
                                Some(words) => words == 2 && extra[n - 1] == "edx",
                                None => extra[n - 1] == "edx" && all == 2,
                            }
                    })
                    .collect();
                if wide.is_none() && flags.contains(&false) {
                    return Err(format!("also returns {}", extra.join(", ")));
                }
                if wide == Some(2) && flags.iter().filter(|f| **f).count() != 2 {
                    return Err("never sets the high half of its result".into());
                }
                keep.insert(id, flags);
                frames::drop_results(&mut probe, id, &keep);
                f = probe;
                let mut lost = None;
                calls_read(&f, &mut |callee, index| {
                    if keep
                        .get(&callee)
                        .is_some_and(|k: &Vec<bool>| !k.get(index).copied().unwrap_or(false))
                    {
                        lost = Some(callee);
                    }
                });
                if let Some(callee) = lost {
                    return Err(format!("reads another register from {callee:08x}"));
                }
                let contract = contracts.get(&id).map(|c| &**c);
                // What it writes through a pointer comes back beside these.
                let own: Vec<_> = extra
                    .iter()
                    .copied()
                    .filter(|n| !n.starts_with("out_"))
                    .collect();
                interface(&f, &own, contract, known, returns.flatten())?
            };
            if face.result.words() < 2 {
                narrow_result(&mut f.body, f.inputs.len(), face.result);
            }
            let kinds: Vec<_> = face
                .parameters
                .iter()
                .filter_map(|p| {
                    if p.words.len() != 1 {
                        return None;
                    }
                    let name = p.words[0].as_ref()?;
                    let at = f.inputs.iter().position(|(n, _)| n == name)?;
                    Some((at, p.kind))
                })
                .collect();
            narrow_inputs(&mut f, &kinds);
            Ok(face)
        })();
        match made {
            Ok(face) => {
                faces.insert(id, face);
                done.insert(id, f);
            }
            Err(why) => {
                export.refused.insert(id, why);
            }
        }
    }

    // Nothing here needs a frame, so the bodies link as plain functions.
    let mut functions = done.clone();
    let mut resolve = |id| Ok(functions.remove(&id).map(|f| (f, None)));
    let mut linker = ir::Linker::default();
    let graph = if binding.is_some() {
        linker.keep_nesting();
        linker.link_from(done.keys().copied(), &mut resolve)
    } else {
        linker.link_named(done.keys().copied(), &mut resolve)
    }
    .map_err(|(id, e)| format!("link at {id:#x}: {e}"))?;
    for (&id, f) in &graph.functions {
        if f.source.contains(&format!("{:#x}", methods::CLOBBERED)) {
            let why = "reads a register that a call left undefined";
            export.refused.insert(id, why.into());
        }
    }
    let mut taken = BTreeSet::new();
    let mut homes = BTreeMap::new();
    for &id in done.keys() {
        let named = signatures
            .as_ref()
            .and_then(|t| t.contracts.get(&id))
            .map(|c| c.name.clone())
            .or_else(|| names.get(&id).map(|n| plain_name(n, id)))
            .filter(|n| syn::parse_str::<syn::Ident>(n).is_ok())
            .unwrap_or_else(|| format!("sub_{id:08x}"));
        let module = module(id, signatures.as_ref());
        let mut name = named.clone();
        if !taken.insert((module.clone(), name.clone())) {
            name = format!("{named}_{id:08x}");
            taken.insert((module.clone(), name.clone()));
        }
        homes.insert(id, (module, name));
    }
    if let Some(binding) = binding {
        group(&mut export, binding, &graph, &homes)?;
        missing(&mut export, entries, &batch);
        return Ok(export);
    }
    // The simplified body may no longer read everything it was given.
    for (id, face) in &mut faces {
        let inputs = &done[id].inputs;
        let used = graph.functions[id].used_inputs.iter();
        let used: BTreeSet<_> = used.map(|&i| inputs[i].0.as_str()).collect();
        for word in face.parameters.iter_mut().flat_map(|p| &mut p.words) {
            word.take_if(|w| !used.contains(w.as_str()));
        }
        let owned: BTreeSet<_> = face
            .parameters
            .iter()
            .flat_map(|p| p.words.iter().flatten().map(String::as_str))
            .collect();
        if let Some(name) = used.difference(&owned).next() {
            let why = format!("reads {name}, which is no parameter");
            export.refused.insert(*id, why);
        }
        if !contracts.contains_key(id) && face.parameters.iter().all(|p| p.name.is_empty()) {
            face.parameters.retain(|p| p.words[0].is_some());
            let count = face.parameters.len();
            for (n, p) in face.parameters.iter_mut().enumerate() {
                p.name = if count == 1 {
                    "value".into()
                } else {
                    // Nothing in the image names them.
                    char::from(b'a' + n as u8).to_string()
                };
            }
        }
    }
    let symbols: BTreeMap<String, u32> = graph
        .functions
        .iter()
        .map(|(&id, f)| (f.symbol.rsplit("::").next().unwrap().to_owned(), id))
        .collect();
    let mut tighter = Vec::new();
    for (&id, f) in &graph.functions {
        let world = surface::World {
            symbols: &symbols,
            faces: &faces,
            homes: &homes,
        };
        if !contracts.contains_key(&id)
            && !export.refused.contains_key(&id)
            && let Ok((_, source)) = surface::finish(id, &f.source, &world)
        {
            tighter.push((id, surface::tighter(&source, &faces[&id])));
        }
    }
    for (id, kinds) in tighter {
        for (n, kind) in kinds {
            faces.get_mut(&id).unwrap().parameters[n].kind = kind;
        }
    }
    let world = surface::World {
        symbols: &symbols,
        faces: &faces,
        homes: &homes,
    };
    for (&id, f) in &graph.functions {
        if export.refused.contains_key(&id) {
            continue;
        }
        match surface::finish(id, &f.source, &world) {
            Ok((signature, source)) => {
                let (module, name) = &homes[&id];
                let symbol = contracts.contains_key(&id);
                export.functions.push(Clean {
                    entry: id,
                    name: name.clone(),
                    signature,
                    file: format!("{module}/{name}.rs"),
                    source,
                    adapter: (!symbol).then(|| surface::adapter(name, &faces[&id])),
                });
            }
            Err(why) => {
                export.refused.insert(id, why);
            }
        }
    }
    // A callee comes along only for an exported caller.
    let mut wanted = BTreeSet::new();
    let mut work: Vec<_> = export
        .functions
        .iter()
        .map(|f| f.entry)
        .filter(|id| entries.contains(id))
        .collect();
    while let Some(id) = work.pop() {
        if wanted.insert(id) {
            work.extend(&graph.functions[&id].linked_targets);
        }
    }
    export.functions.retain(|f| wanted.contains(&f.entry));
    missing(&mut export, entries, &batch);
    Ok(export)
}

fn missing(export: &mut Export, entries: &BTreeSet<u32>, batch: &calls::Batch) {
    for id in entries {
        if let Some(why) = batch.skipped.get(id) {
            export.refused.insert(*id, why.to_string());
        } else if !batch.functions.contains_key(id) {
            export.refused.insert(*id, "no function starts here".into());
        }
    }
}

/// Write a closed group on the program's own types.
fn group(
    export: &mut Export,
    binding: &Binding,
    graph: &ir::LinkedGraph,
    homes: &BTreeMap<u32, (String, String)>,
) -> Result<(), String> {
    let mut raw = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut lifted = String::from("use crate::{Float32, Memory};\n");
    for (&id, f) in &graph.functions {
        if export
            .refused
            .get(&id)
            .is_some_and(|w| !w.starts_with("reads a register"))
        {
            continue;
        }
        let f: syn::ItemFn =
            syn::parse_str(&f.source).map_err(|e| format!("cannot parse {id:#x}: {e}"))?;
        symbols.insert(f.sig.ident.to_string(), id);
        lifted.push_str(&flow::text(&f));
        lifted.push('\n');
        raw.insert(id, f);
    }
    let mut functions = raw.clone();
    functions.values_mut().for_each(flow::simplify);
    let tables = own::Tables {
        owners: &binding.owners,
        globals: &binding.globals,
        methods: &binding.methods,
        inputs: &binding.inputs,
        variants: &binding.variants,
        names: &binding.names,
    };
    let (known, bound) = own::group(&tables, &symbols, &mut functions);
    let mut good = BTreeMap::new();
    for (id, result) in bound {
        match result {
            Ok(f) => {
                export.refused.remove(&id);
                good.insert(id, f);
            }
            Err(why) => _ = export.refused.insert(id, why),
        }
    }
    // A caller goes with a callee that cannot be written.
    loop {
        let lost = good.iter().find_map(|(&id, f)| {
            let to = emit::callees(&f.block, &symbols);
            let gone = to.into_iter().find(|to| !good.contains_key(to))?;
            Some((id, format!("calls {gone:08x}, which is refused")))
        });
        let Some((id, why)) = lost else { break };
        good.remove(&id);
        export.refused.insert(id, why);
    }
    let emit = emit::Emit {
        tables: &tables,
        known: &known,
    };
    let owners = emit.owners();
    let mut list = String::new();
    let mut names = BTreeMap::new();
    for (&id, f) in &good {
        let (module, name) = &homes[&id];
        names.insert(id, name.clone());
        let mut block = f.block.clone();
        let to = emit::call_by_name(&mut block, &symbols, homes);
        let uses: String = to
            .iter()
            .map(|to| {
                let (home, name) = &homes[to];
                format!("use crate::{home}::{name};\n")
            })
            .collect();
        let head = emit.signature(name, f);
        let source = format!(
            "use crate::owners::*;\n{uses}\n{head} {}\n",
            flow::text(&block)
        );
        emit::instrument(id, &mut block);
        let uses: String = to
            .iter()
            .map(|to| format!("use crate::{0}::{0};\n", homes[to].1))
            .collect();
        export.extra.push((
            format!("replay/src/{name}.rs"),
            format!(
                "use crate::owners::*;\n{uses}\n{head} {}\n",
                flow::text(&block)
            ),
        ));
        _ = writeln!(list, "mod {name};");
        export.functions.push(Clean {
            entry: id,
            name: name.clone(),
            signature: head.trim_start_matches("pub ").to_owned(),
            file: format!("{module}/{name}.rs"),
            source,
            adapter: None,
        });
    }
    let main = emit.replay(&names, &raw, &good);
    let cargo = "[package]\nname = \"replay\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[workspace]\n\n[profile.dev]\ndebug = false\nopt-level = 1\n";
    for (path, text) in [
        ("src/owners.rs", owners.clone()),
        ("replay/src/owners.rs", owners),
        ("replay/src/raw.rs", lifted),
        ("replay/src/list.rs", list),
        ("replay/src/main.rs", main),
        ("replay/Cargo.toml", cargo.to_owned()),
    ] {
        export.extra.push((path.into(), text));
    }
    Ok(())
}

/// Every call result that some later operation reads.
fn calls_read(f: &Function, seen: &mut dyn FnMut(u32, usize)) {
    let mut from = BTreeMap::<usize, (u32, usize)>::new();
    let mut reads = BTreeSet::new();
    let mut work = vec![(&f.body, f.inputs.len())];
    while let Some((b, mut slots)) = work.pop() {
        let mut read = |v: Value| {
            if let Value::Slot(i) = v {
                reads.insert((i, from.get(&i).copied()));
            }
        };
        for &op in &b.ops {
            let mut op = op;
            op.map_values(&mut |v| {
                read(v);
                v
            });
            slots += usize::from(op.produces_value());
        }
        let after = slots + b.exit.child_slots();
        match &b.exit {
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                read(*condition);
                work.extend([(&**next, after), (&**no, slots), (&**yes, slots)]);
            }
            Exit::Branch { condition, yes, no } => {
                read(*condition);
                work.extend([(&**no, slots), (&**yes, slots)]);
            }
            Exit::Loop { initial, body } => {
                initial.iter().copied().for_each(&mut read);
                work.push((body, after));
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
                arguments.iter().copied().for_each(&mut read);
                if let Value::Literal(_, id) = target {
                    for i in slots..after {
                        from.insert(i, (*id as u32, i - slots));
                    }
                }
                work.push((next, after));
            }
            Exit::TailCall { arguments, .. } => arguments.iter().copied().for_each(&mut read),
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => read(*v),
            Exit::ReturnMany { values, .. } | Exit::Yield(values) | Exit::Continue(values) => {
                values.iter().copied().for_each(&mut read);
            }
        }
    }
    for (_, origin) in reads {
        if let Some((id, index)) = origin {
            seen(id, index);
        }
    }
}
