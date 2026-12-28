//! Write a closed group on the program's own types, with a crate that replays
//! it against the lifted code.

use super::closed::Closed;
use super::locals::Local;
use super::{
    Binding, Clean, Export, absent, callbacks, context, declared, emit, flags, floats, flow,
    handles, hoist, idioms, kinds, loops, options, own, polish, states, surface, tidy, total, tree,
    unnamed, virtuals, wide,
};
use crate::signatures::{Table, snake};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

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

/// What a file that imports the owners can name: their types, constants and
/// functions.
fn declared(owners: &str) -> BTreeSet<&str> {
    let kinds = ["struct", "enum", "const", "trait", "type", "fn"];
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
    for (&id, source) in sources {
        let mut f: syn::ItemFn =
            syn::parse_str(source).map_err(|e| format!("cannot parse {id:#x}: {e}"))?;
        super::prepare::memory(&mut f);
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
        closed,
        owners: &binding.owners,
        globals: &binding.globals,
        methods: &binding.methods,
        inputs: &binding.inputs,
        variants: &binding.variants,
        names: &binding.names,
        buffers: &binding.buffers,
        positions: &binding.positions,
        constants: &binding.constants,
        parents: &binding.parents,
        callbacks: &binding.callbacks,
        dispatch: &binding.held.tables,
        enums: &binding.enums,
        locals: BTreeMap::new(),
        floats: BTreeSet::new(),
        stubs: BTreeSet::new(),
    })
}

/// A lifted function that starts with zeros in its locals, as the variables of
/// the typed one do. The original finds there what was left behind.
fn started(f: &syn::ItemFn, locals: &[Local]) -> syn::ItemFn {
    let mut f = f.clone();
    let memory =
        |a: &syn::FnArg| matches!(a, syn::FnArg::Typed(t) if flow::text(&t.pat) == "memory");
    if f.sig.inputs.iter().any(memory) {
        let clear = locals.iter().map(|l| -> syn::Stmt {
            let (at, bytes) = (l.address, l.bytes.next_multiple_of(4));
            syn::parse_quote!(memory.clear(#at, #bytes);)
        });
        f.block.stmts.splice(0..0, clear);
    }
    f
}

/// What the tables and symbols call the values around each call. `raw` has the
/// inputs in the order of the finished functions.
fn spoken(
    binding: &Binding,
    tables: &own::Tables<'_>,
    around: &Around<'_>,
    raw: &BTreeMap<u32, syn::ItemFn>,
    good: &BTreeMap<u32, own::Owned>,
) -> unnamed::Declared {
    let mut out = unnamed::Declared::default();
    for (&id, f) in good {
        let contract = around.signatures.and_then(|t| t.contracts.get(&id));
        let typed = contract.map(|c| c.typed_words()).unwrap_or_default();
        let mut inputs = vec![None; f.owners];
        let lifted = raw[&id].sig.inputs.iter().filter_map(|i| match i {
            syn::FnArg::Typed(t) => Some(flow::text(&t.pat)).filter(|name| name != "memory"),
            syn::FnArg::Receiver(_) => None,
        });
        for (name, (given, _)) in lifted.zip(f.inputs.iter().skip(f.owners)) {
            let word = name.strip_prefix("arg_").and_then(|n| n.parse::<u32>().ok());
            let key = (id, name);
            let said = (binding.names.get(&key))
                .or_else(|| typed.get(&word?))
                .or_else(|| binding.inputs.contains_key(&key).then_some(given));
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
    for (key, arguments) in &tables.arguments {
        let names = arguments.iter().map(|(name, _)| {
            let says = !name.starts_with("argument");
            says.then(|| name.clone())
        });
        let names: Vec<_> = names.collect();
        let known = out.methods.entry(tables.methods[key].name.clone());
        let known = known.or_insert_with(|| names.clone());
        if *known != names {
            // Methods of one name that do not agree say nothing.
            known.iter_mut().for_each(|name| *name = None);
        }
    }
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

/// `sources` holds the lifted function of each entry.
pub(super) fn group(
    binding: &Binding,
    closed: &Closed,
    sources: &BTreeMap<u32, String>,
    around: &Around<'_>,
) -> Result<Export, String> {
    let (homes, program, results) = (around.homes, around.program, around.results);
    let locals = around.locals;
    let mut export = Export::default();
    let mut raw = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut lifted = String::from(emit::LIFTED);
    crate::tick("parse");
    for (&id, source) in sources {
        let mut f: syn::ItemFn =
            syn::parse_str(source).map_err(|e| format!("cannot parse {id:#x}: {e}"))?;
        super::prepare::memory(&mut f);
        symbols.insert(f.sig.ident.to_string(), id);
        let start = started(&f, locals.get(&id).map_or(&[][..], Vec::as_slice));
        lifted.push_str(&flow::text(&emit::concrete(start)));
        lifted.push('\n');
        raw.insert(id, f);
    }
    crate::tick("simplify");
    let mut functions = raw.clone();
    functions.values_mut().for_each(flow::simplify);
    let floats = results.iter().filter(|(_, ty)| *ty == "f32");
    let mut tables = own::Tables {
        locals: locals.clone(),
        floats: floats.map(|(&id, _)| id).collect(),
        ..tables(binding, closed, around.signatures)?
    };
    crate::tick("own-group");
    let (mut known, bound) = own::group(&tables, &symbols, &mut functions, results);
    let mut good = BTreeMap::new();
    for (id, result) in bound {
        match result {
            Ok(f) => _ = good.insert(id, f),
            Err(why) => _ = export.refused.insert(id, why),
        }
    }
    let peek = |at: &str, good: &BTreeMap<u32, own::Owned>| {
        if let Some(id) = std::env::var("OXIDISE_PEEK").ok().and_then(|s| u32::from_str_radix(&s, 16).ok())
            && let Some(f) = good.get(&id)
        {
            eprintln!("PEEK {at}: {:?} {}", f.inputs, flow::text(&f.block));
        }
    };
    peek("bound", &good);
    for id in absent::settle(&mut good, &symbols) {
        good.remove(&id);
        let why = "uses an object that a call may not have found";
        export.refused.insert(id, why.into());
    }
    // A caller goes with a callee that cannot be written, and so does what
    // keeps such a function in a field.
    crate::tick("lost-loop");
    loop {
        let lost = good.iter().find_map(|(&id, f)| {
            let to = emit::callees(&f.block, &symbols);
            let gone = to.into_iter().find(|to| !good.contains_key(to));
            let why = match gone {
                Some(gone) => Some(format!("calls {gone:08x}, which is refused")),
                None => binding.callbacks.unfit(f, &good, &raw, results),
            };
            Some((id, why?))
        });
        let Some((id, why)) = lost else { break };
        good.remove(&id);
        export.refused.insert(id, why);
    }
    // Of what came along, only what something calls or keeps after all is
    // written.
    crate::tick("called");
    let mut called = BTreeSet::new();
    let mut work: Vec<u32> = (good.keys().copied())
        .filter(|id| !around.extra.contains(id))
        .collect();
    while let Some(id) = work.pop() {
        if called.insert(id) {
            let block = &good[&id].block;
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
    let shared = if tree.is_empty() {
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
    let states = states::settle(&mut good, &binding.enums, &binding.owners, homes);
    polish::settle(&mut good, &symbols);
    peek("polish", &good);
    let mut spoken = spoken(binding, &tables, around, &raw, &good);
    wide::settle(
        &mut good,
        &symbols,
        &raw,
        around.edx_eax,
        &mut spoken.inputs,
    );
    let found_by = handles.declare(&found)
        + &context::methods(&found, &handles, |owner, field| emit.element(owner, field));
    virtuals::retain_called(&mut tables.boxes, good.values_mut().map(|f| &mut f.block));
    // The trait of an owner is named after it, and goes to the same file.
    for ty in &tables.boxes {
        if let Some((name, file)) = tree.types.get(ty).cloned() {
            let new = (own::interface(&name), file);
            tree.types.entry(own::interface(ty)).or_insert(new);
        }
    }
    let tree = Some(&tree).filter(|t| !t.is_empty());
    // The fields without a name get one from the finished code.
    let fields = {
        let uses = unnamed::uses(&good, &symbols, &spoken);
        let mut written: Vec<_> = good.values().map(|f| flow::text(&f.block)).collect();
        written.push(found_by.clone());
        written.push(kinds::methods(&readers, false));
        if !closed.is_empty() {
            written.extend(closed.fields().map(str::to_owned));
        }
        let written = written.iter().map(String::as_str);
        unnamed::Names::new(&binding.unnamed, &uses, written, |ty| taken(binding, ty))
    };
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
        owners.push_str(floats::DECLARED);
    }
    for (name, source) in floats::ORIGINAL {
        if good.values().any(|f| flow::names(&f.block, name)) {
            _ = writeln!(owners, "\n{source}");
        }
    }
    owners.push_str(&states.declare());
    owners.push_str(&closed.declare());
    owners.push_str(&groups);
    let methods = handles.declare(&found)
        + &context::methods(&found, &handles, |owner, field| emit.element(owner, field));
    let placed = tree.map(|t| {
        let mut reserved = declared(&owners);
        reserved.extend(declared(&methods));
        tree::settle(t, closed, &mut good, &symbols, homes, &reserved)
    });
    owners.push_str(&emit.cleared(&good));
    owners.push_str(&methods);
    let emit = emit::Emit {
        placed: placed.as_ref(),
        ..emit
    };
    if let Some(placed) = &placed {
        owners.push_str(&placed.declare());
        let more = placed.missing(&declared(&owners));
        owners.push_str(&more);
    }
    // The replay counts what is found, to tell how far a case got.
    let mut noted = owners
        .replace(
            ".ok_or(Outside::Index)",
            ".inspect(|_| crate::step_on()).ok_or(Outside::Index)",
        )
        .replace("=> Ok(it)", "=> { crate::step_on(); Ok(it) }")
        + &kinds::methods(&readers, true);
    if !noted.contains("pub enum Outside") {
        // The replay names it also when no function here can stop.
        noted.push_str(total::OUTSIDE);
    }
    owners.push_str(&kinds::methods(&readers, false));
    let declared = declared(&owners);
    let mut list = String::new();
    let mut names = BTreeMap::new();
    let mut functions = BTreeMap::new();
    let reference_arguments = emit.reference_arguments();
    for (&id, f) in &good {
        let (module, name) = &homes[&id];
        names.insert(id, name.clone());
        let mut block = f.block.clone();
        let to = emit::call_by_name(&mut block, &symbols, homes);
        let mut plain = block.clone();
        super::locals::addresses(&mut plain, |_, _, _| Vec::new());
        let mut lost = None;
        binding.callbacks.fill(&mut plain, &mut |c, id| {
            let given = |name: &str, ty: &str, word: &str| emit.given(id, name, ty, word);
            let call = |args: &[String]| match &placed {
                Some(placed) => {
                    placed.placed[&id].call(|_| String::new(), |_| String::new(), args)
                }
                None => format!("{}({})", homes[&id].1, args.join(", ")),
            };
            callbacks::closure(c, &raw[&id], &good[&id], given, call).unwrap_or_else(|why| {
                lost.get_or_insert(why);
                syn::parse_quote!(())
            })
        });
        if let Some(why) = lost {
            return Err(format!("{id:08x}: {why}"));
        }
        // It names the functions that it keeps as well.
        let kept = callbacks::kept(&f.block).into_iter().map(|(_, to)| to);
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
        let head = match &placed {
            Some(placed) => placed.signature(id, f, &head),
            None => closed.signature(&head, false),
        };
        let body = flow::text(&plain);
        let owned = words(&format!("{head} {body}"))
            .iter()
            .any(|word| declared.contains(word));
        let owned = if owned { "use crate::owners::*;\n" } else { "" };
        let source = format!("{owned}{uses}\n{head} {body}\n");
        if placed.is_some() {
            functions.insert(id, format!("{head} {body}"));
        }
        // The replay has to know which function a field holds.
        binding.callbacks.fill(&mut block, &mut |c, id| {
            let held = quote::format_ident!("Held{}", c.interface);
            syn::parse_quote!(Box::new(crate::#held(#id)))
        });
        closed.note(&mut block);
        emit::instrument(id, &mut block);
        emit.replay_locals(&mut block, &reference_arguments);
        let uses: String = to
            .iter()
            .map(|to| format!("use crate::{0}::{0};\n", homes[to].1))
            .collect();
        export.extra.push((format!("replay/src/{name}.rs"), {
            let function = format!("{head} {}", flow::text(&block));
            let function = match &placed {
                Some(placed) => placed.wrap(id, &function),
                None => function,
            };
            format!("use crate::owners::*;\n{uses}\n{function}\n")
        }));
        _ = writeln!(list, "mod {name};");
        // A function of no owner is called by its name alone.
        if placed.as_ref().is_some_and(|p| p.placed[&id].place.owner.is_empty()) {
            _ = writeln!(list, "use {name}::*;");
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
    if !binding.enums.is_empty() {
        let report = states.report(&binding.enums);
        // For whoever makes the tables, so with the names there.
        let report = binding.unnamed.original(&report);
        export.extra.push(("states.tsv".into(), report));
    }
    // `layout.tsv` says where the functions are.
    let layout = emit.layout();
    let layout = tree.map_or_else(|| layout.clone(), |t| t.rename(&layout));
    export.extra.push(("types-layout.tsv".into(), layout));
    let mut main = emit.replay(&names, &raw, &good);
    if let (Some(placed), Some(tree)) = (&placed, tree) {
        let files = placed.files(&functions, &owners)?;
        for f in &mut export.functions {
            let p = &placed.placed[&f.entry].place;
            f.file = format!("{}.rs", p.file);
            let path = format!("src/{}", f.file);
            let whole = files.iter().find(|(name, _)| *name == path);
            f.source = whole.map(|(_, text)| text.clone()).unwrap_or_default();
            f.name = p.name.clone();
            f.signature = tree.rename(&f.signature);
            f.owner = tree.rename(&p.owner);
            f.placed = true;
        }
        main = tree.rename(&main);
        noted = tree.rename(&noted);
        for (path, text) in &mut export.extra {
            if path.starts_with("replay/src/") {
                *text = tree.rename(text);
            }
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
            .push(("unnamed.tsv".into(), tree::unnamed(&good, homes)));
    }
    let cargo = "[package]\nname = \"replay\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nlifted = { path = \"lifted\" }\n\n[workspace]\n\n[profile.dev]\ndebug = false\nopt-level = 1\n\n[profile.dev.package.lifted]\nopt-level = 0\n";
    if placed.is_none() {
        export.extra.push(("src/owners.rs".into(), owners));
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
    Ok(export)
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let sources = [(1, getter.into()), (2, setter.into())].into();
        let homes = [
            (1, ("pocket".into(), "get_serial".into())),
            (2, ("pocket".into(), "set_serial".into())),
        ]
        .into();
        let export = group(
            &binding,
            &Closed::default(),
            &sources,
            &Around {
                signatures: None,
                homes: &homes,
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &[1].into(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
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
Filter\tselection\titem\tserial_low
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
        let export = group(
            &binding,
            &Closed::default(),
            &[(1, wide.into()), (2, narrow.into())].into(),
            &Around {
                signatures: None,
                homes: &homes,
                program: &BTreeMap::new(),
                results: &BTreeMap::new(),
                edx_eax: &BTreeSet::new(),
                locals: &BTreeMap::new(),
                extra: &BTreeSet::new(),
            },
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
}
