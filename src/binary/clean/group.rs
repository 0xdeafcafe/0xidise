//! Write a closed group on the program's own types, with a crate that replays
//! it against the lifted code.

use super::closed::Closed;
use super::locals::Local;
use super::{
    Binding, Clean, Export, absent, callbacks, context, declared, emit, flags, floats, flow,
    handles, hoist, idioms, kinds, loops, options, own, polish, states, surface, tidy, total, tree,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// The words of a source text.
pub(super) fn words(source: &str) -> Vec<&str> {
    source
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|word| !word.is_empty())
        .collect()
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
/// reason already, and a body that stands for nothing.
pub(super) fn reasons(
    binding: &Binding,
    closed: &Closed,
    sources: &BTreeMap<u32, String>,
    stubs: BTreeSet<u32>,
    locals: &BTreeMap<u32, Vec<Local>>,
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
        locals: locals.clone(),
        ..tables(binding, closed)?
    };
    let mut out = own::reasons(&tables, &symbols, &mut functions);
    out.retain(|id, _| !tables.stubs.contains(id));
    Ok(out)
}

pub(super) fn tables<'a>(
    binding: &'a Binding,
    closed: &'a Closed,
) -> Result<own::Tables<'a>, String> {
    let (split, traits) = own::split(binding)?;
    Ok(own::Tables {
        split,
        traits,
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

/// `sources` holds the lifted function of each entry, `homes` its module and
/// name. `program` has the names of all functions, `results` the declared
/// integers and floats, and `locals` what each function passes from its frame.
pub(super) fn group(
    binding: &Binding,
    closed: &Closed,
    sources: &BTreeMap<u32, String>,
    homes: &BTreeMap<u32, (String, String)>,
    program: &BTreeMap<u32, String>,
    results: &BTreeMap<u32, String>,
    locals: &BTreeMap<u32, Vec<Local>>,
) -> Result<Export, String> {
    let mut export = Export::default();
    let mut raw = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut lifted = String::from(emit::LIFTED);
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
    let mut functions = raw.clone();
    functions.values_mut().for_each(flow::simplify);
    let tables = own::Tables {
        locals: locals.clone(),
        ..tables(binding, closed)?
    };
    let (known, bound) = own::group(&tables, &symbols, &mut functions, results);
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
    let emit = emit::Emit {
        tables: &tables,
        known: &known,
        shared: None,
        handles: None,
        flags: None,
        placed: None,
        options: None,
        states: None,
    };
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
    bytes.retain(|name| !readers.contains_key(name));
    peek("handles", &good);
    let flags = flags::settle(&mut good, &symbols, &bytes);
    peek("flags", &good);
    declared::settle(&mut good, &symbols, results);
    let sums = floats::settle(&mut good, &symbols, &emit.floats());
    // A view leaves out what nothing uses.
    let roots = emit.roots();
    let mut tree = binding.tree.clone();
    for v in &mut tree.views {
        v.fields.retain(|(_, owner)| roots.contains(owner));
    }
    // The trait of an owner is named after it, and goes to the same file.
    for ty in &tables.split {
        if let Some((name, file)) = tree.types.get(ty).cloned() {
            let new = (own::interface(&name), file);
            tree.types.entry(own::interface(ty)).or_insert(new);
        }
    }
    let tree = Some(&tree).filter(|t| !t.is_empty());
    let shared = match tree {
        Some(_) => None,
        None => context::settle(&mut good, &symbols),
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
    let placed = tree.map(|t| tree::settle(t, closed, &mut good, &symbols, homes));
    let emit = emit::Emit {
        placed: placed.as_ref(),
        options: Some(&options),
        states: Some(&states),
        shared: shared.as_ref(),
        handles: Some(&handles),
        flags: Some(&flags),
        ..emit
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
    owners.push_str(&emit.cleared(&good));
    owners.push_str(&handles.declare(&found));
    owners.push_str(&context::methods(&found, &handles, |owner, field| {
        emit.element(owner, field)
    }));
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
    for (&id, f) in &good {
        let (module, name) = &homes[&id];
        names.insert(id, name.clone());
        let mut block = f.block.clone();
        let to = emit::call_by_name(&mut block, &symbols, homes);
        let mut plain = block.clone();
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
        export.extra.push(("states.tsv".into(), report));
    }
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
    Ok(export)
}
