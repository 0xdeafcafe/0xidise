//! Write a closed group on the program's own types, with a crate that replays
//! it against the lifted code.

use super::super::image::Image;
use super::closed::Closed;
use super::locals::Local;
use super::{
    Binding, Clean, Export, absent, callbacks, context, declared, emit, flags, floats, flow,
    handles, hoist, idioms, kinds, loops, names, options, own, polish, states, surface, tidy,
    total, tree, unfinished, unnamed, virtuals, wide,
};
use crate::signatures::{Place, Table, snake};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A generated import calls its registered typed adapter. The comparison
/// crate separately records the call, just like other cross-crate edges.
fn provided_body(id: u32, head: &mut String, templates: &BTreeMap<String, String>) -> Result<String, String> {
    use quote::quote;
    use syn::{FnArg, Pat};
    let mut sig = syn::parse_str::<syn::Signature>(head.trim_start_matches("pub "))
        .map_err(|e| format!("provider {id:08x}: {e}: {head}"))?;
    // The element field of a specialized array is a Vec<T>. Pass the
    // original header by reference and dispatch on its concrete type.
    let mut specialized = false;
    for (n, arg) in sig.inputs.iter_mut().enumerate() {
        if let FnArg::Typed(a) = arg
            && let syn::Type::Reference(r) = &mut *a.ty
            && r.mutability.is_none() && r.lifetime.is_none()
            && let syn::Type::Path(p) = &*r.elem
            && let Some(name) = p.path.get_ident()
            && templates.values().any(|t| name == t.as_str())
        {
            let header = quote::format_ident!("Header{n}");
            sig.generics.params.push(syn::parse_quote!(#header: 'static));
            *r.elem = syn::parse_quote!(#header);
            specialized = true;
        }
    }
    if specialized {
        *head = quote!(pub #sig).to_string();
    }
    let mut args = Vec::new();
    let mut types = Vec::new();
    let mut lives: Vec<_> = sig.generics.lifetimes().map(|l| l.lifetime.clone()).collect();
    let mut result = sig.output;
    for arg in sig.inputs {
        match arg {
            FnArg::Typed(a) => {
                let Pat::Ident(p) = *a.pat else { return Err(format!("provider {id:08x}: expected a named input")) };
                args.push(p.ident);
                types.push(*a.ty);
            }
            FnArg::Receiver(r) => {
                args.push(syn::Ident::new("self", r.self_token.span));
                let mut ty: syn::Type = match r.kind {
                    syn::ReceiverKind::Reference(_, life, mutable) => syn::parse_quote!(& #life #mutable Self),
                    syn::ReceiverKind::Typed(_, ty) => *ty,
                    _ => syn::parse_quote!(Self),
                };
                // The lifetime elision rule for a method does not apply
                // to the free function pointer used by its adapter.
                if let syn::Type::Reference(reference) = &mut ty
                    && reference.lifetime.is_none()
                {
                    let life: syn::Lifetime = syn::parse_quote!('__receiver);
                    lives.push(life.clone());
                    reference.lifetime = Some(life);
                    struct Returned;
                    impl syn::visit_mut::VisitMut for Returned {
                        fn visit_type_reference_mut(&mut self, r: &mut syn::TypeReference) {
                            if r.lifetime.is_none() {
                                r.lifetime = Some(syn::parse_quote!('__receiver));
                            }
                        }
                    }
                    syn::visit_mut::VisitMut::visit_return_type_mut(&mut Returned, &mut result);
                }
                types.push(ty);
            }
        }
    }
    let bind = (!lives.is_empty()).then(|| quote!(for<#(#lives),*>));
    Ok(quote!({
        Provided::adapter::<#bind fn(#(#types),*) #result>(#id)(#(#args),*)
    }).to_string())
}

/// The words of a source text.
pub(super) fn words(source: &str) -> Vec<&str> {
    source
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|word| !word.is_empty())
        .collect()
}

/// What is known about the functions of a group beside their code.
pub(super) struct Around<'a> {
    pub signatures: Option<&'a Table>,
    pub image: Option<&'a Image<'a>>,
    /// Module and name of each function.
    pub homes: &'a BTreeMap<u32, (String, String)>,
    /// The names of all functions of the program.
    pub program: &'a BTreeMap<u32, String>,
    /// The declared integers, and every function that returns a float.
    pub results: &'a BTreeMap<u32, String>,
    /// Functions with exactly EAX and EDX as integer results.
    pub edx_eax: &'a BTreeSet<u32>,
    /// What each function passes from its frame.
    pub locals: &'a BTreeMap<u32, Vec<Local>>,
    /// Functions that are only wanted if another one calls them.
    pub extra: &'a BTreeSet<u32>,
}

/// Pack file bytes once, skipping the ranges simulated by declared objects.
fn replay_image(binding: &Binding, image: Option<&Image<'_>>, main: &mut String) -> Vec<u8> {
    let globals = binding.globals.iter().map(|g| (g.address, g.bytes));
    let dispatch = binding.held.tables.iter().map(|t| (t.address, t.bytes()));
    let mut objects: Vec<_> = globals
        .chain(dispatch)
        .filter(|&(_, size)| size != 0)
        .collect();
    objects.sort_unstable();
    let mut ranges: Vec<(u32, u32, usize)> = Vec::new();
    let mut bytes = Vec::new();
    for section in image.into_iter().flat_map(|image| &image.sections) {
        if section.writable && !section.code {
            continue;
        }
        let mut start = section.base;
        let end = section.base + section.bytes.len() as u32;
        let mut copy = |start, stop| {
            if start >= stop {
                return;
            }
            if let Some(last) = ranges.last_mut() && last.1 == start {
                last.1 = stop;
            } else {
                ranges.push((start, stop, bytes.len()));
            }
            bytes.extend_from_slice(
                &section.bytes[(start - section.base) as usize..(stop - section.base) as usize],
            );
        };
        for &(at, size) in objects.iter().take_while(|&&(at, _)| at < end) {
            copy(start, at);
            start = start.max(at.saturating_add(size)).min(end);
        }
        copy(start, end);
    }
    let contents = if bytes.is_empty() {
        "&[]"
    } else {
        "include_bytes!(\"../image.bin\")"
    };
    _ = writeln!(
        main,
        "const IMAGE_BYTES: &[u8] = {contents};\nconst IMAGE_RANGES: &[(u32, u32, usize)] = &{ranges:?};"
    );
    bytes
}

/// What a file that imports the owners can name: their types, constants and
/// functions.
fn declared(owners: &str) -> BTreeSet<&str> {
    let kinds = [
        "struct", "enum", "const", "trait", "type", "fn", "mod", "static", "union",
    ];
    (words(owners).windows(2))
        .filter(|pair| kinds.contains(&pair[0]))
        .map(|pair| pair[1])
        .collect()
}

/// The first thing that keeps each function from a clean form. `stubs` have a
/// reason already, and a body that stands for nothing. `floats` return one.
pub(super) fn reasons(
    binding: &Binding,
    closed: &Closed,
    signatures: Option<&Table>,
    sources: &BTreeMap<u32, String>,
    stubs: BTreeSet<u32>,
    locals: &BTreeMap<u32, Vec<Local>>,
    floats: BTreeSet<u32>,
) -> Result<BTreeMap<u32, String>, String> {
    let (mut symbols, mut functions) = (BTreeMap::new(), BTreeMap::new());
    let mut refused = BTreeMap::new();
    for (&id, source) in sources {
        let mut f: syn::ItemFn = match syn::parse_str(source) {
            Ok(f) => f,
            Err(error) => {
                refused.insert(id, format!("cannot parse {id:#x}: {error}"));
                continue;
            }
        };
        super::prepare::memory(&mut f);
        super::returns::clock(&mut f);
        symbols.insert(f.sig.ident.to_string(), id);
        flow::simplify(&mut f);
        functions.insert(id, f);
    }
    let tables = own::Tables {
        stubs,
        floats,
        locals: locals.clone(),
        ..tables(binding, closed, signatures)?
    };
    let mut out = own::reasons(&tables, &symbols, &mut functions);
    out.retain(|id, _| !tables.stubs.contains(id));
    out.extend(refused);
    Ok(out)
}

pub(super) fn tables<'a>(
    binding: &'a Binding,
    closed: &'a Closed,
    signatures: Option<&Table>,
) -> Result<own::Tables<'a>, String> {
    let known = virtuals::settle(binding, signatures)?;
    Ok(own::Tables {
        split: known.split,
        boxes: known.boxes,
        traits: known.traits,
        direct: known.direct,
        arguments: known.arguments,
        argument_names: known.argument_names,
        closed,
        owners: &binding.owners,
        globals: own::Globals::new(&binding.globals),
        methods: &binding.methods,
        opaque_external_args: &binding.opaque_external_args,
        inputs: &binding.inputs,
        variants: &binding.variants,
        places: &binding.tree.places,
        buffers: &binding.buffers,
        positions: &binding.positions,
        constants: &binding.constants,
        templates: &binding.templates,
        parents: &binding.parents,
        callbacks: &binding.callbacks,
        dispatch: &binding.held.tables,
        enums: &binding.enums,
        locals: BTreeMap::new(),
        floats: BTreeSet::new(),
        stubs: BTreeSet::new(),
        bridge: BTreeMap::new(),
        forced: BTreeSet::new(),
        required: BTreeSet::new(),
        scalars: BTreeMap::new(),
        changed: BTreeSet::new(),
        pointees: signatures.map(own::pointees).unwrap_or_default(),
    })
}

/// A lifted function starts with the same local bytes as the typed replay.
fn started(mut f: syn::ItemFn, locals: &[Local]) -> syn::ItemFn {
    let memory =
        |a: &syn::FnArg| matches!(a, syn::FnArg::Typed(t) if flow::text(&t.pat) == "memory");
    if f.sig.inputs.iter().any(memory) {
        let observe = locals.iter().map(|l| {
            let (at, bytes) = (l.address, l.bytes);
            syn::parse_quote!(memory.observe_local(#at, #bytes);)
        });
        super::locals::on_return(&mut f.block, 0, observe.collect());
        let clear = locals.iter().map(|l| -> syn::Stmt {
            let (at, bytes) = (l.address, l.bytes.next_multiple_of(4));
            syn::parse_quote!(memory.clear(#at, #bytes);)
        });
        f.block.stmts.splice(0..0, clear);
    }
    f
}

/// Count the function as one more call of a case.
fn enter(f: &mut syn::ItemFn) {
    f.block.stmts.insert(
        0,
        syn::parse_quote! {
            let __oxidise_call = crate::replay_limit::enter();
        },
    );
}

/// The lifted crate's text for a function that did not link. Its calls go
/// through the memory.
pub(super) fn alone(mut f: syn::ItemFn) -> Result<String, String> {
    if let Some(name) = super::whole::processor(&f) {
        return Err(format!("needs `{name}` of the processor"));
    }
    enter(&mut f);
    Ok(flow::text(&f))
}

/// What the tables and symbols explicitly call the values around each call.
fn spoken(
    binding: &Binding,
    tables: &own::Tables<'_>,
    around: &Around<'_>,
    good: &BTreeMap<u32, own::Owned>,
) -> unnamed::Declared {
    let mut out = unnamed::Declared::default();
    for (&id, f) in good {
        let contract = around.signatures.and_then(|t| t.contracts.get(&id));
        let mut inputs = vec![None; f.owners];
        for (name, _) in f.inputs.iter().skip(f.owners) {
            let said = binding.names.get(&(id, f.lifted_inputs[name].clone()));
            inputs.push(said.map(|name| snake(name)));
        }
        out.inputs.insert(id, inputs);
        let name = (binding.tree.places.get(&id).map(|p| p.name.clone()))
            .or_else(|| contract.map(|c| c.name.clone()))
            .or_else(|| around.program.get(&id).map(|n| super::plain_name(n, id)));
        if let Some(name) = name {
            out.results.insert(id, unnamed::result(&name));
        }
        if f.context {
            out.contexts.insert(id, f.owners);
        }
    }
    for (key, names) in &tables.argument_names {
        let known = out.methods.entry(tables.methods[key].name.clone());
        let known = known.or_insert_with(|| names.clone());
        if known.as_slice() != names.as_slice() {
            // Methods of one name that do not agree say nothing.
            known.iter_mut().for_each(|name| *name = None);
        }
    }
    out
}

fn spelling(binding: &Binding, closed: &Closed, around: &Around<'_>) -> names::Spelling {
    let mut out = names::Spelling::from_homes(around.homes);
    out.given.clone_from(&binding.names);
    if let Some(signatures) = around.signatures {
        for (&id, contract) in &signatures.contracts {
            for p in &contract.parameters {
                let lifted = match p.place {
                    Place::Register(n) => super::INPUTS[n].to_owned(),
                    Place::Stack(n) => format!("arg_{n}"),
                };
                out.fallback.insert((id, lifted), p.name.clone());
            }
        }
    }
    for (file, name) in around.homes.values() {
        out.reserved.insert(tree::short(name, "", file));
    }
    for place in binding.tree.places.values() {
        out.reserve(&place.file);
        out.reserve(&place.owner);
        out.reserve(&place.name);
    }
    for (from, (name, file)) in &binding.tree.types {
        out.reserve(from);
        out.reserve(name);
        out.reserve(file);
    }
    for view in &binding.tree.views {
        out.reserve(&view.name);
        out.reserve(&view.input);
    }
    for bundle in &binding.tree.bundles {
        out.reserve(&bundle.name);
        out.reserve(&bundle.input);
    }
    out.reserved.extend(binding.owners.types.keys().cloned());
    out.reserved
        .extend(binding.enums.values().map(|e| e.name.clone()));
    for callback in binding.callbacks.iter() {
        out.reserved.insert(callback.interface.clone());
        out.reserved.insert(format!("Held{}", callback.interface));
    }
    let closed = closed.declare().source();
    out.reserved
        .extend(declared(&closed).into_iter().map(str::to_owned));
    out
}

/// The names that a type has without its unnamed fields.
fn taken(binding: &Binding, ty: &str) -> BTreeSet<String> {
    let owner = binding.owners.types.get(ty);
    let fields = owner.into_iter().flat_map(|o| &o.fields).map(|f| &f.name);
    let globals = binding.globals.iter().filter(|g| g.owner == ty);
    let buffers = binding.buffers.keys().filter(|(owner, _)| owner == ty);
    fields
        .chain(globals.map(|g| &g.field))
        .chain(buffers.map(|(_, name)| name))
        .cloned()
        .chain([own::METHODS.to_owned()])
        .collect()
}

/// Count callers, including multiple readers of the same callee. Use the
/// final refusals so a caller can name a callee that failed later in binding.
pub(super) fn register_refusals(export: &Export) -> String {
    const PREFIX: &str = "reads another register from ";
    let clean: BTreeSet<_> = export.functions.iter().map(|f| f.entry).collect();
    let mut counts = BTreeMap::new();
    let (mut total, mut refused, mut nested) = (0, 0, 0);
    for why in export.refused.values() {
        let Some(target) = why.strip_prefix(PREFIX) else { continue };
        let Ok(id) = u32::from_str_radix(target, 16) else { continue };
        total += 1;
        let reason = if let Some(reason) = export.refused.get(&id) {
            refused += 1;
            nested += usize::from(reason.starts_with(PREFIX));
            reason.as_str()
        } else if let Some(reason) = export.outside.get(&id) {
            reason.as_str()
        } else if clean.contains(&id) && !export.todo.contains_key(&id) {
            "clean callee"
        } else {
            "no recorded callee refusal"
        };
        *counts.entry(reason).or_insert(0usize) += 1;
    }
    let mut report = format!(
        "reads another register: {total} callers, {refused} with a refused callee ({nested} also read another register)\n"
    );
    let mut rows: Vec<_> = counts.into_iter().collect();
    rows.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    for (reason, count) in rows {
        _ = writeln!(report, "  callee reason: {count:5}  {reason}");
    }
    report
}

/// Remove callers and functions that store a refused function in a field.
pub(super) fn refuse_callers<T>(
    functions: &mut BTreeMap<u32, T>,
    links: &BTreeMap<u32, BTreeSet<u32>>,
    refused: &mut BTreeMap<u32, String>,
) {
    let mut lost: Vec<_> = (links.keys().copied())
        .filter(|id| !functions.contains_key(id))
        .collect();
    if lost.is_empty() {
        return;
    }
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    for (&id, links) in links {
        for &to in links {
            callers.entry(to).or_default().push(id);
        }
    }
    while let Some(to) = lost.pop() {
        for &id in callers.get(&to).into_iter().flatten() {
            if functions.remove(&id).is_some() {
                refused.insert(id, format!("depends on {to:08x}, which is refused"));
                lost.push(id);
            }
        }
    }
}

/// `sources` holds the lifted function of each entry.
pub(super) fn group(
    binding: &Binding,
    closed: &Closed,
    sources: &BTreeMap<u32, (&str, &str)>,
    around: &Around<'_>,
    export: &mut Export,
) -> Result<(), String> {
    let (homes, program, results) = (around.homes, around.program, around.results);
    let locals = around.locals;
    let mut raw = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut lifted = emit::lifted();
    // The lifted form of each function, kept apart until the placeholders are
    // known: the lifted callers of one call the recorder instead.
    let mut lifted_parts = BTreeMap::new();
    let mut original_blocks = BTreeMap::new();
    crate::tick("parse");
    for (&id, &(symbol, source)) in sources {
        let mut f: syn::ItemFn = match syn::parse_str(source) {
            Ok(f) => f,
            Err(error) => {
                let name = symbol.rsplit("::").next().unwrap();
                symbols.insert(name.to_owned(), id);
                export
                    .refused
                    .insert(id, format!("cannot parse {id:#x}: {error}"));
                continue;
            }
        };
        super::prepare::memory(&mut f);
        symbols.insert(f.sig.ident.to_string(), id);
        let mut start = f.clone();
        if export.bridge.supplied.contains(&id) {
            // The import dependency expression is not an executable reference.
            // A recorder replaces this body when its ABI is representable.
            start.block = syn::parse_quote!({ panic!("external implementation required") });
        }
        original_blocks.insert(id, emit::instrument_original(id, &mut start.block));
        let mut start = started(start, locals.get(&id).map_or(&[][..], Vec::as_slice));
        enter(&mut start);
        lifted_parts.insert(id, flow::text(&emit::concrete(start)));
        super::returns::clock(&mut f);
        raw.insert(id, f);
    }
    crate::tick("simplify");
    let mut functions = raw.clone();
    functions.values_mut().for_each(flow::simplify);
    let floats = results.iter().filter(|(_, ty)| *ty == "f32");
    let bridge = std::mem::take(&mut export.bridge);
    let frames = bridge.frames;
    let mut tables = own::Tables {
        locals: locals.clone(),
        floats: floats.map(|(&id, _)| id).collect(),
        bridge: bridge.answers,
        forced: bridge.forced,
        required: bridge.required,
        scalars: bridge.scalars,
        changed: bridge.changed,
        ..tables(binding, closed, around.signatures)?
    };
    crate::tick("own-group");
    let mut spelling = spelling(binding, closed, around);
    let (mut known, bound) = own::group(&tables, &symbols, &mut functions, results, &spelling);
    let mut good = BTreeMap::new();
    // Functions that clean callers call through their declared signature.
    // Each stays refused and is written with its body left to do.
    let mut stubs: BTreeSet<u32> = BTreeSet::new();
    for (id, result) in bound {
        // Even a stand-in made during binding has the inputs and return
        // slots of its linked body. Relink it from the declaration so
        // callers can pass just those inputs and read the hook's words.
        if tables.bridge.contains_key(&id)
            && !tables.forced.contains(&id)
            && !binding.outside.contains(&id)
            && let Some(why) = result.as_ref().err().or_else(|| known.stubbed.get(&id))
        {
            export.bridge.late.insert(id, binding.unnamed.original(why));
        }
        match result {
            Ok(f) => {
                if tables.forced.contains(&id) {
                    stubs.insert(id);
                } else if let Some(why) = known.stubbed.get(&id) {
                    stubs.insert(id);
                    export.refused.insert(id, why.clone());
                }
                good.insert(id, f);
            }
            Err(why) => _ = export.refused.insert(id, why),
        }
    }
    // A function refused from here on keeps its bound signature, if it may.
    let bridged = |id: u32,
                   why: String,
                   good: &mut BTreeMap<u32, own::Owned>,
                   stubs: &mut BTreeSet<u32>,
                   refused: &mut BTreeMap<u32, String>| {
        if tables.bridge.contains_key(&id) && good.contains_key(&id) {
            good.get_mut(&id).unwrap().block = own::stand_in_block();
            stubs.insert(id);
        } else {
            good.remove(&id);
        }
        refused.insert(id, why);
    };
    let peek = |at: &str, good: &BTreeMap<u32, own::Owned>| {
        if let Some(id) = std::env::var("OXIDISE_PEEK").ok().and_then(|s| u32::from_str_radix(&s, 16).ok())
            && let Some(f) = good.get(&id)
        {
            eprintln!("PEEK {at}: {:?} {}", f.inputs, flow::text(&f.block));
        }
    };
    peek("bound", &good);
    for id in absent::settle(&mut good, &symbols) {
        let why = "uses an object that a call may not have found";
        bridged(id, why.into(), &mut good, &mut stubs, &mut export.refused);
    }
    // A caller goes with a callee that cannot be written, and so does what
    // keeps such a function in a field.
    crate::tick("lost-loop");
    loop {
        let lost = good.iter().find_map(|(&id, f)| {
            if stubs.contains(&id) {
                return None;
            }
            let to = emit::callees(&f.block, &symbols);
            let gone = to.into_iter().find(|to| !good.contains_key(to));
            let why = match gone {
                Some(gone) => Some(format!("calls {gone:08x}, which is refused")),
                None => binding.callbacks.unfit(f, &good, &raw, results),
            };
            Some((id, why?))
        });
        let Some((id, why)) = lost else { break };
        bridged(id, why, &mut good, &mut stubs, &mut export.refused);
    }
    // Of what came along, only what something calls or keeps after all is
    // written.
    crate::tick("called");
    let mut called = BTreeSet::new();
    let mut work: Vec<u32> = (good.keys().copied())
        .filter(|id| !around.extra.contains(id) && !stubs.contains(id))
        .collect();
    while let Some(id) = work.pop() {
        if let Some(f) = good.get(&id)
            && called.insert(id)
        {
            let block = &f.block;
            work.extend(emit::callees(block, &symbols));
            work.extend(callbacks::kept(block).into_iter().map(|(_, to)| to));
        }
    }
    good.retain(|id, _| called.contains(id));
    let written = |id: &u32| called.contains(id) || !around.extra.contains(id);
    known.inputs.retain(|(id, _), _| written(id));
    known.roots.retain(|id, _| written(id));
    let known = known;
    let emit = emit::Emit {
        tables: &tables,
        known: &known,
        shared: None,
        handles: None,
        flags: None,
        placed: None,
        options: None,
        states: None,
        names: None,
    };
    crate::tick("settles");
    loops::settle(&mut good, &|owner, field| emit.field_type(owner, field));
    peek("loops", &good);
    total::settle(&mut good, &symbols, &emit.lengths(), &emit.kinds());
    let readers = kinds::settle(&mut good, &emit.kinds(), |kind, field| {
        emit.reader(kind, field)
    });
    let found = context::lookups(&mut good, |types, e| {
        surface::type_of(e, types).as_deref() == Some("u32")
    });
    let handles = handles::settle(
        &mut good,
        &symbols,
        &found,
        &emit.words("u32"),
        &emit.objects(),
        program,
        |owner, field| emit.element(owner, field),
    );
    handles::arguments(&mut good, &binding.methods, &handles);
    let mut bytes = emit.words("u8");
    // These are read by kind, as a number.
    let by_kind: BTreeSet<&String> = (readers.values())
        .flat_map(|r| r.cases.iter().map(|(_, field, _)| field))
        .filter(|field| unnamed::index(field).is_some())
        .collect();
    bytes.retain(|name| !readers.contains_key(name) && !by_kind.contains(name));
    peek("handles", &good);
    let flags = flags::settle(&mut good, &symbols, &bytes);
    peek("flags", &good);
    declared::settle(&mut good, &symbols, results);
    let sums = floats::settle(&mut good, &symbols, &emit.floats());
    // A view leaves out what nothing uses.
    crate::tick("roots");
    let roots = emit.roots();
    let mut tree = binding.tree.clone();
    for v in &mut tree.views {
        v.fields.retain(|(_, owner)| roots.contains(owner));
    }
    let place = !tree.is_empty() || !tree.bundles.is_empty();
    let shared = if !place {
        context::settle(&mut good, &symbols)
    } else {
        None
    };
    peek("floats", &good);
    good.values_mut().for_each(context::once);
    good.values_mut().for_each(tidy::settle);
    peek("tidy", &good);
    hoist::settle(&mut good, &symbols);
    let units: BTreeSet<u32> = (good.iter())
        .filter(|(_, f)| f.stops && f.results.is_empty() && f.answer == own::Answer::Unit)
        .map(|(&id, _)| id)
        .collect();
    let unit =
        |e: &syn::Expr| super::words::callee(e, &symbols).is_some_and(|id| units.contains(&id));
    good.values_mut().for_each(|f| tidy::last(f, &unit));
    crate::tick("options");
    let options = options::settle(&mut good, &symbols);
    let mut used: BTreeMap<u32, Vec<_>> = (good.iter_mut())
        .map(|(&id, f)| {
            let types = context::locals(f);
            let inputs: BTreeSet<_> = f.inputs.iter().map(|(name, _)| name.as_str()).collect();
            let used = idioms::settle(&mut f.block, &types, &|name| inputs.contains(name));
            (id, used)
        })
        .collect();
    peek("idioms", &good);
    let groups = tidy::groups(&mut good, &emit.groups());
    good.values_mut().for_each(|f| closed.name(&mut f.block));
    let states = states::settle(
        &mut good,
        &binding.enums,
        &|ty, field| emit.field_type(ty, field),
        homes,
    );
    let local_aliases = polish::settle(&mut good, &symbols, &spelling.called);
    peek("polish", &good);
    let mut spoken = spoken(binding, &tables, around, &good);
    wide::settle(
        &mut good,
        &symbols,
        &raw,
        around.edx_eax,
        &mut spoken.inputs,
        &spelling.reserved,
    );
    let handles_declared = handles.declare(&found);
    let find_methods =
        context::methods(&found, &handles, |owner, field| emit.element(owner, field));
    let kind_methods = kinds::methods(&readers, false);
    virtuals::retain_called(&mut tables.boxes, good.values_mut().map(|f| &mut f.block));
    // The trait of an owner is named after it, and goes to the same file.
    for ty in &tables.boxes {
        if let Some((name, file)) = tree.types.get(ty).cloned() {
            let new = (own::interface(&name), file);
            tree.types.entry(own::interface(ty)).or_insert(new);
        }
    }
    let tree = place.then_some(&tree);
    // The fields without a name get one from the finished code.
    let fields = {
        let uses = unnamed::uses(&good, &symbols, &spoken);
        let mut written: Vec<_> = good.values().map(|f| flow::text(&f.block)).collect();
        written.push(handles_declared.source() + &find_methods.source());
        written.push(kind_methods.source());
        if !closed.is_empty() {
            written.extend(closed.fields().map(str::to_owned));
        }
        // Read from the links directly: the tables are being changed here.
        let ways = known.links.iter().filter(|(id, _)| good.contains_key(*id));
        written.extend(ways.flat_map(|(_, all)| {
            let tails = all.values().map(|link| link.tail.clone());
            tails.filter(|tail| !tail.is_empty())
        }));
        let written = written.iter().map(String::as_str);
        unnamed::Names::new(&binding.unnamed, &uses, written, |ty| taken(binding, ty))
    };
    // Placement can turn a named call into a method call.
    let mut links: BTreeMap<_, BTreeSet<_>> = good
        .iter()
        .map(|(&id, f)| {
            let mut to = emit::callees(&f.block, &symbols);
            to.extend(callbacks::kept(&f.block).into_iter().map(|(_, to)| to));
            (id, to)
        })
        .collect();
    crate::tick("emit2");
    let emit = emit::Emit {
        tables: &tables,
        known: &known,
        placed: None,
        options: Some(&options),
        states: Some(&states),
        shared: shared.as_ref(),
        handles: Some(&handles),
        flags: Some(&flags),
        names: Some(&fields),
    };
    let mut owners = emit.owners(good.values().any(|f| f.stops));
    if !sums.is_empty() {
        owners.push("SseFloat", floats::DECLARED);
    }
    for (name, source) in floats::ORIGINAL {
        if good.values().any(|f| flow::names(&f.block, name)) {
            owners.push(name, format!("\n{source}\n"));
        }
    }
    owners.extend(states.declare());
    owners.extend(closed.declare());
    owners.extend(groups);
    // A placeholder runs the lifted code of its function where it can.
    let mut bridged = BTreeSet::new();
    for &id in &stubs {
        let Some(f) = good.get_mut(&id) else { continue };
        let made = unfinished::placeholder(id, f, &raw[&id], frames.get(&id), &|ty| handles.is(ty));
        match made {
            Ok(placeholder) => {
                f.block = placeholder.block;
                lifted_parts.insert(id, flow::text(&placeholder.lifted));
                bridged.insert(id);
            }
            Err(why) => _ = export.unfinished.insert(id, why),
        }
    }
    let placed = tree
        .map(|t| {
            let source = owners.source()
                + &handles_declared.source()
                + &find_methods.source()
                + &kind_methods.source();
            tree::settle(t, closed, &mut good, &symbols, homes, &declared(&source))
        })
        .transpose()?;
    let emit = emit::Emit {
        placed: placed.as_ref(),
        ..emit
    };
    owners.extend(emit.cleared(&good));
    owners.extend(handles_declared);
    owners.extend(find_methods);
    if let Some(placed) = &placed {
        owners.extend(placed.declare());
        let more = placed.missing(&declared(&owners.source()));
        owners.extend(more);
    }
    let owner_source = owners.source() + &kind_methods.source();
    let declared = declared(&owner_source);
    spelling
        .reserved
        .extend(declared.iter().map(|name| (*name).to_owned()));
    let mut replay = BTreeMap::new();
    let mut local_initializers = BTreeMap::new();
    let mut functions = BTreeMap::new();
    let reference_arguments = emit.reference_arguments();
    for (&id, f) in &good {
        let (module, name) = &homes[&id];
        let mut block = f.block.clone();
        let mut to = emit::call_by_name(&mut block, &symbols, homes);
        to.remove(&id);
        let inputs = match (&placed, f.context) {
            (Some(p), _) => p.placed[&id]
                .inputs(f)
                .into_iter()
                .map(|(name, _)| name)
                .collect(),
            (None, true) => std::iter::once(context::NAME.to_owned())
                .chain(f.inputs[f.owners..].iter().map(|(name, _)| name.clone()))
                .collect::<Vec<_>>(),
            (None, false) => f.inputs.iter().map(|(name, _)| name.clone()).collect(),
        };
        names::finish(&mut block, inputs, &spelling.reserved);
        let mut plain = block.clone();
        super::locals::addresses(&mut plain, |_, _, _| Vec::new());
        let filled = binding.callbacks.try_fill(&mut plain, |c, id| {
            let given = |name: &str, ty: &str, word: &str| emit.given(id, name, ty, word);
            let call = |args: &[String]| match &placed {
                Some(placed) => {
                    placed.placed[&id].call(|_| String::new(), |_| String::new(), args)
                }
                None => format!("{}({})", homes[&id].1, args.join(", ")),
            };
            callbacks::closure(c, &raw[&id], &good[&id], given, call, &spelling.reserved)
        });
        if let Err(why) = filled {
            if !tables.bridge.contains_key(&id) {
                export.refused.insert(id, why);
                continue;
            }
            export.refused.insert(id, why);
            stubs.insert(id);
            bridged.remove(&id);
            let late = "it became a placeholder after its callers were placed";
            export.unfinished.insert(id, late.into());
            plain = own::stand_in_block();
            block = own::stand_in_block();
            to.clear();
        }
        // It names the functions that it keeps as well.
        let kept = callbacks::kept(&f.block).into_iter().map(|(_, to)| to);
        let kept = kept.filter(|_| !stubs.contains(&id));
        let named: BTreeSet<u32> = (to.iter().copied())
            .chain(kept.filter(|to| *to != id))
            .collect();
        let uses: String = named
            .iter()
            .map(|to| {
                let (home, name) = &homes[to];
                format!("use crate::{home}::{name};\n")
            })
            .collect();
        let head = emit.signature(name, f);
        // A registered function pointer cannot return an unconstrained
        // lifetime. With no lending input its provider owns the referent.
        let head = if bridge.supplied.contains(&id)
            && let own::Answer::Object { root, .. } = &f.answer
            && root == super::closed::LENT
        {
            match head.split_once(" -> ") {
                Some((inputs, result)) => format!("{inputs} -> {}", result.replacen("&'t ", "&'static ", 1)),
                None => head,
            }
        } else {
            head
        };
        let mut head = match &placed {
            Some(placed) => placed.signature(id, f, &head),
            None => closed.signature(&head, false),
        };
        let supplied = bridge.supplied.contains(&id);
        let body = if supplied {
            provided_body(id, &mut head, &binding.templates)?
        } else {
            flow::text(&plain)
        };
        let function = format!("{head} {body}");
        let owned = words(&function).iter().any(|word| declared.contains(word));
        let owned = if owned { "use crate::owners::*;\n" } else { "" };
        let needs_host = bridged.contains(&id) || words(&body).contains(&"Unfinished");
        let hook = if supplied { "use crate::guest_memory::Provided;\n" }
            else if needs_host { unfinished::USE } else { "" };
        let source = format!("{owned}{uses}{hook}\n{head} {body}\n");
        functions.insert(id, function);
        // The replay has to know which function a field holds.
        binding.callbacks.fill(&mut block, &mut |c, id| {
            let held = quote::format_ident!("Held{}", c.interface);
            syn::parse_quote!(Box::new(crate::#held(#id)))
        });
        closed.note(&mut block);
        emit::instrument(id, &mut block);
        local_initializers.insert(id, emit.replay_locals(id, &mut block, &reference_arguments));
        if let Some(addresses) = local_aliases.get(&id) {
            let pairs = addresses.iter().map(|(from, to)| quote::quote!((#from, #to)));
            let scope = syn::parse_quote! {
                let __oxidise_frame = crate::virtual_arguments::alias_frame(&[#(#pairs),*]);
            };
            block.stmts.insert(0, scope);
        }
        block.stmts.insert(
            0,
            syn::parse_quote! {
                let __oxidise_call = ::lifted::replay_limit::enter();
            },
        );
        let uses: String = to
            .iter()
            .map(|to| format!("use crate::{0}::{0};\n", homes[to].1))
            .collect();
        replay.insert(id, {
            let function = format!("{head} {}", flow::text(&block));
            let function = match &placed {
                Some(placed) => placed.wrap(id, &function),
                None => function,
            };
            let hook = if needs_host { unfinished::USE } else { "" };
            // A placed call names a function of no owner by its final name,
            // which the crate root brings in from its module.
            let free = if placed.is_some() { "use crate::*;\n" } else { "" };
            format!("use crate::owners::*;\n{free}{uses}{hook}\n{function}\n")
        });
        if stubs.contains(&id) {
            export.todo.insert(id, 0);
        } else {
            export.refused.remove(&id);
        }
        export.functions.push(Clean {
            entry: id,
            name: name.clone(),
            signature: head.trim_start_matches("pub ").to_owned(),
            file: format!("{module}/{name}.rs"),
            source,
            adapter: None,
            idioms: used.remove(&id).unwrap_or_default(),
            placed: false,
            owner: String::new(),
        });
    }
    let replay_at = export.extra.len();
    if !binding.enums.is_empty() {
        let report = states.report(&binding.enums);
        // For whoever makes the tables, so with the names there.
        let report = binding.unnamed.original(&report);
        export.extra.push(("states.tsv".into(), report));
    }
    let layout_at = export.extra.len();
    for id in &stubs {
        links.insert(*id, BTreeSet::new());
    }
    refuse_callers(&mut functions, &links, &mut export.refused);
    export.functions.retain(|f| functions.contains_key(&f.entry));
    let mut declarations = owners.clone();
    declarations.extend(kind_methods);
    if let (Some(placed), Some(tree)) = (&placed, tree) {
        for f in &mut export.functions {
            let p = &placed.placed[&f.entry].place;
            f.file = format!("{}.rs", p.file);
            f.name = p.name.clone();
            f.signature = tree.rename(&f.signature);
            f.owner = tree.rename(&p.owner);
            f.placed = true;
        }
        let mut files = placed.files(
            &mut functions,
            &mut declarations,
            &mut export.refused_types,
            &mut export.refused,
            &links,
        )?;
        // A placeholder takes the hook from beside the memory.
        for (_, text) in &mut files {
            if words(text).contains(&"Provided") && !text.contains("use crate::guest_memory::Provided;") {
                text.insert_str(0, "use crate::guest_memory::Provided;\n");
            }
            if words(text).contains(&"Unfinished") && !text.contains(unfinished::USE) {
                text.insert_str(0, unfinished::USE);
            }
        }
        for f in export
            .functions
            .iter_mut()
            .filter(|f| functions.contains_key(&f.entry))
        {
            let path = format!("src/{}", f.file);
            let whole = files.iter().find(|(name, _)| *name == path);
            f.source = whole.map(|(_, text)| text.clone()).unwrap_or_default();
        }
        export.extra.extend(files);
        export
            .extra
            .push(("footprint.tsv".into(), placed.footprint(homes)));
        export
            .extra
            .push(("aliases.tsv".into(), placed.aliases(homes)));
        export
            .extra
            .push(("unnamed.tsv".into(), tree::unnamed(&good, placed)));
    }
    let layout = emit.layout(&export.refused_types);
    let layout = match tree {
        Some(tree) => tree.rename(&layout),
        None => layout,
    };
    export
        .extra
        .insert(layout_at, ("types-layout.tsv".into(), layout));
    export
        .functions
        .retain(|f| functions.contains_key(&f.entry));
    good.retain(|id, _| functions.contains_key(id));
    export.todo.retain(|id, _| functions.contains_key(id));
    for (caller, to) in &links {
        if functions.contains_key(caller) && !export.todo.contains_key(caller) {
            for callee in to {
                if let Some(callers) = export.todo.get_mut(callee) {
                    *callers += 1;
                }
            }
        }
    }
    let mut list = String::new();
    let mut names = BTreeMap::new();
    let replay = replay
        .into_iter()
        .filter(|(id, _)| functions.contains_key(id));
    let replay = replay.map(|(id, source)| {
        let name = &homes[&id].1;
        names.insert(id, name.clone());
        _ = writeln!(list, "mod {name};");
        // A function of no owner is called by its name alone.
        if placed
            .as_ref()
            .is_some_and(|p| p.placed[&id].place.owner.is_empty())
        {
            _ = writeln!(list, "use {name}::*;");
        }
        let source = match tree {
            Some(tree) => tree.rename(&source),
            None => source,
        };
        (format!("replay/src/{name}.rs"), source)
    });
    export.extra.splice(replay_at..replay_at, replay);
    // The replay counts what is found, to tell how far a case got.
    let mut noted_methods = kinds::methods(&readers, true);
    noted_methods.retain(&export.refused_types);
    owners.retain(&export.refused_types);
    let mut noted = owners
        .source()
        .replace(
            ".ok_or(Outside::Index)",
            ".inspect(|_| crate::step_on()).ok_or(Outside::Index)",
        )
        .replace("=> Ok(it)", "=> { crate::step_on(); Ok(it) }")
        + &noted_methods.source();
    if !noted.contains("pub enum Outside") && !export.refused_types.contains_key("Outside") {
        // The replay names it also when no function here can stop.
        noted.push_str(total::OUTSIDE);
    }
    let mut main = emit.replay(&names, &raw, &good, &export.refused_types, &stubs);
    let original_blocks: Vec<_> = good.keys().map(|&id| (id, original_blocks[&id])).collect();
    _ = writeln!(
        main,
        "const ORIGINAL_BLOCKS: &[(u32, usize)] = &{original_blocks:?};"
    );
    export.replay_image = replay_image(binding, around.image, &mut main);
    let mut local_initializers: BTreeMap<_, _> = local_initializers
        .into_iter()
        .filter(|(id, _)| good.contains_key(id))
        .flat_map(|(_, initializers)| initializers)
        .collect();
    for (id, pairs) in &local_aliases {
        if !good.contains_key(id) {
            continue;
        }
        let all = locals.get(id).map_or(&[][..], Vec::as_slice);
        for (from, to) in pairs {
            if let Some((_, init)) = local_initializers.get(from).cloned()
                && let Some(local) = all.iter().find(|l| l.address == *to)
            {
                local_initializers.insert(*to, (local.bytes, init));
            }
        }
    }
    main.push_str("\nfn local_layout(at: u32) -> Option<(u32, LocalInitializer)> {\nmatch at {\n");
    for (at, (bytes, init)) in local_initializers {
        _ = writeln!(
            main,
            "{at} => Some(({bytes}, |at, bytes, seed| initialized_local(at, bytes, seed, || {init}))),"
        );
    }
    main.push_str("_ => None,\n}\n}\n");
    if let Some(tree) = tree {
        main = tree.rename(&main);
        noted = tree.rename(&noted);
    }
    let cargo = "[package]\nname = \"replay\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nlifted = { path = \"lifted\" }\n\n[workspace]\n\n[profile.dev]\ndebug = false\nopt-level = 1\n\n[profile.dev.package.lifted]\nopt-level = 0\n";
    if placed.is_none() {
        export
            .extra
            .push(("src/owners.rs".into(), declarations.source()));
    }
    // Only what is still written: a function refused since is no loss.
    bridged.retain(|id| functions.contains_key(id));
    export.unfinished.retain(|id, _| functions.contains_key(id));
    lifted.push_str(unfinished::LIFTED);
    for part in lifted_parts.values() {
        lifted.push_str(part);
        lifted.push('\n');
    }
    // Without the lifted bodies nothing else declares the hook.
    let clock = functions.values().any(|body| body.contains("read_ticks"));
    if (!bridged.is_empty() || !bridge.supplied.is_empty() || clock) && !binding.all {
        let path = "src/guest_memory.rs";
        if !export.extra.iter().any(|(p, _)| p == path) {
            let mut source = unfinished::DECLARED.to_owned();
            if !bridge.supplied.is_empty() { source.push_str(include_str!("provided.rs.txt")); }
            export.extra.push((path.into(), source));
        }
    }
    for (path, text) in [
        ("replay/src/owners.rs", noted),
        ("replay/lifted/src/lib.rs", lifted),
        (
            "replay/lifted/Cargo.toml",
            "[package]\nname = \"lifted\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n".into(),
        ),
        ("replay/src/list.rs", list),
        ("replay/src/main.rs", main),
        ("replay/Cargo.toml", cargo.to_owned()),
    ] {
        export.extra.push((path.into(), text));
    }
    for f in &mut export.functions {
        f.source = fields.settle(&f.source);
        f.signature = fields.settle(&f.signature);
    }
    for (path, text) in &mut export.extra {
        if !path.starts_with("replay/lifted/") {
            *text = fields.settle(text);
        }
    }
    for why in export.refused.values_mut() {
        *why = binding.unnamed.original(why);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn register_refusals_count_each_reader_against_its_direct_callee() {
        let mut export = Export::default();
        export.refused = [
            (1, "reads another register from 0000000a".into()),
            (2, "reads another register from 0000000a".into()),
            (3, "reads another register from 00000001".into()),
            (4, "reads another register from 000000ff".into()),
            (10, "no typed base in a".into()),
        ].into();
        let report = register_refusals(&export);
        assert!(report.contains("4 callers, 3 with a refused callee (1 also"));
        assert!(report.contains("2  no typed base in a"));
        assert!(report.contains("1  reads another register from 0000000a"));
        assert!(report.contains("1  no recorded callee refusal"));
    }

    #[test]
    fn replay_harness_packs_file_backed_image_bytes_around_globals() {
        use super::super::super::image::Section;

        let section = |base, bytes, size, code, writable| Section {
            base,
            bytes,
            size,
            code,
            writable,
        };
        let image = Image::new(
            "fixture",
            vec![
                section(0x1000, &[1, 2, 3, 4, 5, 6], 8, true, false),
                section(0x1008, &[7, 8], 2, false, false),
                section(0x100a, &[9, 10], 2, false, false),
                section(0x100c, &[11, 12], 2, false, true),
            ],
        )
        .unwrap();
        let binding = Binding {
            globals: vec![super::super::bind::Global {
                address: 0x1002,
                bytes: 2,
                owner: "World".into(),
                field: "counter".into(),
                kind: String::new(),
                array: None,
                rust_type: "u16".into(),
            }],
            ..Binding::default()
        };
        let mut main = String::new();
        assert_eq!(
            replay_image(&binding, Some(&image), &mut main),
            [1, 2, 5, 6, 7, 8, 9, 10]
        );
        assert!(
            main.contains("&[(4096, 4098, 0), (4100, 4102, 2), (4104, 4108, 4)]"),
            "{main}"
        );
    }

    #[test]
    fn a_lifted_store_fence_compiles_in_replay() {
        use crate::ir::{Block, Exit, Function, Op};

        let code = Function {
            inputs: vec![],
            body: Block {
                ops: vec![Op::StoreFence],
                exit: Exit::Return(0u32.into()),
            },
        }
        .compile()
        .unwrap();
        let mut export = Export::default();
        group(
            &Binding::default(),
            &Closed::default(),
            &[(1, ("candidate", code.source.as_str()))].into(),
            &Around {
                signatures: None,
                image: None,
                homes: &[(1, ("workshop".into(), "candidate".into()))].into(),
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &BTreeSet::new(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
            &mut export,
        )
        .unwrap();

        let replay: BTreeMap<_, _> = export
            .extra
            .into_iter()
            .filter_map(|(path, source)| Some((path.strip_prefix("replay/")?.to_owned(), source)))
            .collect();
        assert!(replay["lifted/src/lib.rs"].contains("memory . store_fence () ?"));
        super::super::crates::check_workspace("replay-store-fence", &replay);
    }

    /// A callee that cannot be bound, with and without leave to call it
    /// through its declared signature.
    /// How the group knows the callee that cannot be bound.
    #[derive(Clone, Copy, PartialEq)]
    enum Callee {
        /// Not to be called through its declared signature.
        Refused,
        /// Called through it, with nothing known of its lifted code.
        Unknown,
        /// Called through it, and its placeholder runs its lifted code.
        Lifted,
        /// The same, but refused before binding: its body is only its inputs.
        Forced,
        /// A relinked signature keeping the first and third result words.
        Words,
    }

    fn bridged_group(callee: Callee) -> Export {
        let homes = ["peek", "ask"]
            .into_iter()
            .enumerate()
            .map(|(n, name)| (n as u32 + 1, ("oven".into(), name.into())))
            .collect();
        let around = Around {
            signatures: None,
            image: None,
            homes: &homes,
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            edx_eax: &BTreeSet::new(),
            locals: &BTreeMap::new(),
            extra: &BTreeSet::new(),
        };
        let (peek, ask) = match callee {
            Callee::Words => (
                "pub fn peek(ecx: u32) -> (u32, u32) { (ecx, ecx) }",
                "pub fn ask(ecx: u32) -> u32 { let (a, b) = peek(ecx); a.wrapping_add(b) }",
            ),
            Callee::Forced => (
                "pub fn peek(ecx: u32) -> u32 { ecx }",
                "pub fn ask(ecx: u32) -> u32 { let v = peek(ecx); v.wrapping_add(1u32) }",
            ),
            _ => (
                "pub fn peek<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> { let v = memory.read(ecx.wrapping_add(4u32), 4u32)?; Ok(v) }",
                "pub fn ask<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> { let v = peek(ecx, memory)?; Ok(v.wrapping_add(1u32)) }",
            ),
        };
        let sources = [(1, ("peek", peek)), (2, ("ask", ask))].into();
        let mut export = Export::default();
        if callee != Callee::Refused {
            export.bridge.answers.insert(1, own::Answer::Word);
        }
        if matches!(callee, Callee::Lifted | Callee::Forced | Callee::Words) {
            let frame = unfinished::Frame {
                inputs: vec!["ecx".into()],
                other: None,
                passed: BTreeSet::new(),
                kept: if callee == Callee::Words {
                    vec![true, false, true]
                } else {
                    vec![true]
                },
            };
            export.bridge.frames.insert(1, frame);
        }
        if matches!(callee, Callee::Forced | Callee::Words) {
            export.bridge.forced.insert(1);
        }
        group(
            &Binding::default(),
            &Closed::default(),
            &sources,
            &around,
            &mut export,
        )
        .unwrap();
        export
    }

    #[test]
    fn a_callee_that_cannot_be_bound_takes_its_caller_unless_called_by_signature() {
        let alone = bridged_group(Callee::Refused);
        assert!(
            alone.refused[&2].contains("00000001, which is refused"),
            "{:?}",
            alone.refused
        );
        assert!(alone.functions.is_empty() && alone.todo.is_empty());

        let bridged = bridged_group(Callee::Unknown);
        assert!(!bridged.refused.contains_key(&2), "{:?}", bridged.refused);
        assert!(bridged.refused.contains_key(&1), "{:?}", bridged.refused);
        assert_eq!(bridged.todo, [(1, 1)].into());
        let names: Vec<_> = bridged.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["peek", "ask"]);
        let ask = bridged.functions[1].source.replace(' ', "");
        assert!(ask.contains("peek(a)") && !ask.contains("memory"), "{ask}");
        let peek = bridged.functions[0].source.replace(' ', "");
        assert!(peek.contains("todo!") && !peek.contains("memory"), "{peek}");
        assert_eq!(bridged.unfinished[&1], "its lifted code is not known");
    }

    /// Build the replay of a group and run it.
    fn replayed(export: &Export, name: &str) -> String {
        let root = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
        for (path, text) in &export.extra {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let program = root.join("replay.exe");
        let library = root.join("liblifted.rlib");
        let rustc = |from: &str, to: &std::path::Path, more: &[&str]| {
            let built = std::process::Command::new("rustc")
                .args(["--edition", "2024"])
                .args(more)
                .args([std::path::Path::new("-o"), to, &root.join(from)])
                .output()
                .unwrap();
            let why = String::from_utf8_lossy(&built.stderr);
            assert!(built.status.success(), "{why}");
        };
        let lifted = ["--crate-type", "rlib", "--crate-name", "lifted"];
        rustc("replay/lifted/src/lib.rs", &library, &lifted);
        let library_at = format!("lifted={}", library.display());
        rustc("replay/src/main.rs", &program, &["--extern", &library_at]);
        let output = std::process::Command::new(program).output().unwrap();
        let why = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{why}");
        std::fs::remove_dir_all(root).unwrap();
        String::from_utf8(output.stdout).unwrap()
    }

    #[test]
    fn a_placeholder_runs_the_lifted_code_and_its_caller_replays_equal() {
        for (callee, name) in [
            (Callee::Lifted, "lifted"),
            (Callee::Forced, "forced"),
            (Callee::Words, "words"),
        ] {
            let export = bridged_group(callee);
            assert_eq!(export.todo, [(1, 1)].into(), "{name}");
            assert!(export.unfinished.is_empty(), "{name}: {:?}", export.unfinished);
            let peek = export.functions[0].source.replace(char::is_whitespace, "");
            let count = if callee == Callee::Words { 3 } else { 1 };
            if callee == Callee::Words {
                assert!(peek.contains("(words[0],words[2])"), "{peek}");
            }
            assert!(
                peek.contains(&format!("Unfinished::call::<{count}>(0x00000001,&[a])"))
                    && peek.contains("usecrate::guest_memory::Unfinished;")
                    && !peek.contains("todo!")
                    && !peek.replace("guest_memory", "").contains("memory"),
                "{name}: {peek}"
            );
            let ask = export.functions[1].source.replace(' ', "");
            assert!(ask.contains("peek(a)") && !ask.contains("Unfinished"), "{name}: {ask}");
            // Without the lifted bodies the hook is declared on its own.
            let guest = export.extra.iter().find(|(p, _)| p == "src/guest_memory.rs");
            assert!(guest.is_some_and(|(_, text)| text.contains("pub struct Unfinished;")));

            let text = replayed(&export, &format!("placeholder-{name}"));
            assert!(!text.lines().any(|l| l.starts_with("00000001\t")), "{name}: {text}");
            let ask = text.lines().find(|l| l.starts_with("00000002\t")).unwrap_or_else(|| panic!("{text}"));
            let (same, total) = ask.split('\t').nth(1).unwrap().split_once('/').unwrap();
            assert!(same == total && total != "0", "{name}: {text}");
        }
    }

    /// A placeholder that hands its caller's word over wrongly is told apart.
    #[test]
    fn replay_tells_a_placeholder_that_hands_over_the_wrong_word() {
        let mut export = bridged_group(Callee::Lifted);
        for (path, text) in &mut export.extra {
            if path == "replay/src/peek.rs" {
                *text = text.replace("& [a]", "& [a ^ 1]");
                assert!(text.contains("a ^ 1"), "{text}");
            }
        }
        let text = replayed(&export, "placeholder-wrong");
        let ask = text.lines().find(|l| l.starts_with("00000002\t")).unwrap_or_else(|| panic!("{text}"));
        let (same, _) = ask.split('\t').nth(1).unwrap().split_once('/').unwrap();
        assert_eq!(same, "0", "{text}");
    }

    #[test]
    fn a_bad_lifted_function_leaves_an_unrelated_function_in_the_group() {
        let homes = ["read", "ask", "weigh"]
            .into_iter()
            .enumerate()
            .map(|(n, name)| (n as u32 + 1, ("oven".into(), name.into())))
            .collect();
        let around = Around {
            signatures: None,
            image: None,
            homes: &homes,
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            edx_eax: &BTreeSet::new(),
            locals: &BTreeMap::new(),
            extra: &BTreeSet::new(),
        };
        let sources = [
            (1, ("read", "fn read( {")),
            (2, ("ask", "fn ask() -> u32 { read() }")),
            (3, ("weigh", "fn weigh() -> u32 { 7u32 }")),
        ]
        .into();
        let mut export = Export::default();
        group(
            &Binding::default(),
            &Closed::default(),
            &sources,
            &around,
            &mut export,
        )
        .unwrap();

        assert!(export.refused[&1].contains("cannot parse"));
        assert!(export.refused[&2].contains("00000001"));
        assert_eq!(export.functions.len(), 1);
        assert_eq!(export.functions[0].name, "weigh");
    }

    #[test]
    fn a_rejected_caller_cannot_change_a_receivers_fields() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource
Gauge\tgauge\t8\t\t\tt
Valve\tvalve\t8\t\t\tt
";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Gauge\to0\t0\t4\tu32\t\tt
Gauge\to4\t4\t4\tu32\t\tt
Valve\topen\t0\t4\tu32\t\tt
";
        let places = "entry\tfile\towner\tname
00000001\tgauge\tGauge\treset
";
        let mut binding = Binding {
            owners: crate::owners::Table::from_tsv(owners, fields).unwrap(),
            inputs: [
                ((1, "ecx".into()), "Gauge".into()),
                ((2, "ecx".into()), "Valve".into()),
            ]
            .into(),
            tree: tree::Tree::from_tsv(places, "", "", "").unwrap(),
            ..Binding::default()
        };
        binding.mark();
        let reset =
            "pub fn reset<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(ecx, 4u32, 0u32)?;
            Ok(0u32)
        }";
        let caller =
            "pub fn caller<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            let _ = reset(ecx, memory)?;
            Ok(0u32)
        }";
        let sources = [(1, ("reset", reset)), (2, ("caller", caller))].into();
        let homes = [
            (1, ("gauge".into(), "reset".into())),
            (2, ("valve".into(), "caller".into())),
        ]
        .into();
        let mut export = Export::default();
        group(
            &binding,
            &Closed::default(),
            &sources,
            &Around {
                signatures: None,
                image: None,
                homes: &homes,
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &BTreeSet::new(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
            &mut export,
        )
        .unwrap();
        assert!(
            export.refused[&2].contains("passes Valve"),
            "{:?}",
            export.refused
        );
        assert_eq!(export.functions.len(), 1);
        assert_eq!(export.functions[0].signature, "fn reset(&mut self)");
        let source = export.functions[0].source.replace(char::is_whitespace, "");
        let (_, declaration) = source.split_once("structGauge{").unwrap();
        let (fields, _) = declaration.split_once('}').unwrap();
        assert!(
            fields.contains("pub(crate)unknown_1:u32,") && !fields.contains("unknown_2"),
            "{source}"
        );
        assert!(source.contains("self.unknown_1=0"), "{source}");
    }

    #[test]
    fn a_bound_getter_and_setter_keep_one_value_in_the_method_signatures() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource
Pocket\tpocket\t8\ta\tb\tt
";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Pocket\tserial\t0\t8\tu64\t\tt
";
        let places = "entry\tfile\towner\tname
00000001\tpocket\tPocket\tget_serial
00000002\tpocket\tPocket\tset_serial
";
        let binding = Binding {
            owners: crate::owners::Table::from_tsv(owners, fields).unwrap(),
            inputs: [(1, "ecx"), (2, "ecx")]
                .map(|(id, name)| ((id, name.into()), "Pocket".into()))
                .into(),
            tree: tree::Tree::from_tsv(places, "", "", "").unwrap(),
            ..Binding::default()
        };
        let getter = "pub fn get_serial<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<(u32, u32), E> {
            let low = memory.read(ecx, 4u32)?;
            let high = memory.read(ecx.wrapping_add(4u32), 4u32)?;
            Ok((low, high))
        }";
        let setter = "pub fn set_serial<E>(ecx: u32, arg_1: u32, arg_2: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(ecx, 4u32, arg_1)?;
            memory.write(ecx.wrapping_add(4u32), 4u32, arg_2)?;
            Ok(0u32)
        }";
        let sources = [(1, ("get_serial", getter)), (2, ("set_serial", setter))].into();
        let homes = [
            (1, ("pocket".into(), "get_serial".into())),
            (2, ("pocket".into(), "set_serial".into())),
        ]
        .into();
        let mut export = Export::default();
        group(
            &binding,
            &Closed::default(),
            &sources,
            &Around {
                signatures: None,
                image: None,
                homes: &homes,
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &[1].into(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
            &mut export,
        )
        .unwrap();
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        assert_eq!(export.functions[0].signature, "fn get_serial(&self) -> u64");
        assert_eq!(
            export.functions[1].signature,
            "fn set_serial(&mut self, serial: u64)"
        );
        let source = export.functions[0].source.replace(char::is_whitespace, "");
        assert!(source.contains("->u64{self.serial}"), "{source}");
        assert!(source.contains("{self.serial=serial;}"), "{source}");
    }

    #[test]
    fn a_wide_bundle_skips_the_name_of_an_unplaced_owner_type() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource
Pocket\tpocket\t12\ta\tb\tt
Filter2\tfilter2\t4\ta\tb\tt
";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Pocket\tserial\t0\t8\tu64\t\tt
Pocket\tother\t8\t4\tFilter2\t\tt
Filter2\ttag\t0\t4\tu32\t\tt
";
        let places = "entry\tfile\towner\tname
00000001\tpocket\tPocket\tset_serial
00000002\tpocket\tPocket\tset_tag
";
        let bundles = "struct\tinput\tfield\tparameter
Filter\tselection\titem\targ_1
";
        let binding = Binding {
            owners: crate::owners::Table::from_tsv(owners, fields).unwrap(),
            inputs: [(1, "ecx"), (2, "ecx")]
                .map(|(id, name)| ((id, name.into()), "Pocket".into()))
                .into(),
            names: [
                ((1, "arg_1".into()), "serial_low".into()),
                ((1, "arg_2".into()), "serial_high".into()),
                ((2, "arg_1".into()), "serial_low".into()),
            ]
            .into(),
            tree: tree::Tree::from_tsv(places, "", "", bundles).unwrap(),
            ..Binding::default()
        };
        let wide = "pub fn set_serial<E>(ecx: u32, arg_1: u32, arg_2: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(ecx, 4u32, arg_1)?;
            memory.write(ecx.wrapping_add(4u32), 4u32, arg_2)?;
            Ok(0u32)
        }";
        let narrow = "pub fn set_tag<E>(ecx: u32, arg_1: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            memory.write(ecx.wrapping_add(8u32), 4u32, arg_1)?;
            Ok(0u32)
        }";
        let homes = [
            (1, ("pocket".into(), "set_serial".into())),
            (2, ("pocket".into(), "set_tag".into())),
        ]
        .into();
        let sources = [(1, ("set_serial", wide)), (2, ("set_tag", narrow))].into();
        let mut export = Export::default();
        group(
            &binding,
            &Closed::default(),
            &sources,
            &Around {
                signatures: None,
                image: None,
                homes: &homes,
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &BTreeSet::new(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
            &mut export,
        )
        .unwrap();
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        assert_eq!(
            export.functions[0].signature,
            "fn set_serial(&mut self, selection: Filter3)"
        );
        assert_eq!(
            export.functions[1].signature,
            "fn set_tag(&mut self, selection: Filter)"
        );
        let (_, owners) = export
            .extra
            .iter()
            .find(|(path, _)| path == "replay/src/owners.rs")
            .unwrap();
        assert_eq!(owners.matches("pub struct Filter2 {").count(), 1);
        assert!(
            owners.contains("pub struct Filter3 {\npub item: u64,"),
            "{owners}"
        );
    }

    #[test]
    fn spelling_reserves_ownerless_placement_names_before_the_calls_are_written() {
        let mut binding = Binding::default();
        binding.tree.places.insert(
            1,
            tree::Place {
                file: "output/imports".into(),
                owner: String::new(),
                name: "draw".into(),
            },
        );
        let homes = [
            (1, ("paint".into(), "paint_draw".into())),
            (2, ("paint".into(), "paint_finish".into())),
        ].into();
        let around = Around {
            signatures: None,
            image: None,
            homes: &homes,
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            edx_eax: &BTreeSet::new(),
            locals: &BTreeMap::new(),
            extra: &BTreeSet::new(),
        };
        let reserved = spelling(&binding, &Closed::default(), &around).reserved;
        for name in ["draw", "finish", "output", "imports", "paint_draw"] {
            assert!(reserved.contains(name), "{name}");
        }
    }
}
