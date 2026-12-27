//! Write a closed group on the program's own types, with a crate that replays
//! it against the lifted code.

use super::{
    Binding, Clean, Export, absent, context, declared, emit, flags, floats, flow, handles, idioms,
    kinds, own, surface, tidy, total,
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

/// `sources` holds the lifted function of each entry, `homes` its module and
/// name. `program` has the names of all functions, `results` the declared integers.
pub(super) fn group(
    binding: &Binding,
    sources: &BTreeMap<u32, String>,
    homes: &BTreeMap<u32, (String, String)>,
    program: &BTreeMap<u32, String>,
    results: &BTreeMap<u32, String>,
) -> Result<Export, String> {
    let mut export = Export::default();
    let mut raw = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut lifted = String::from(emit::LIFTED);
    for (&id, source) in sources {
        let f: syn::ItemFn =
            syn::parse_str(source).map_err(|e| format!("cannot parse {id:#x}: {e}"))?;
        symbols.insert(f.sig.ident.to_string(), id);
        lifted.push_str(&flow::text(&emit::concrete(f.clone())));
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
            Ok(f) => _ = good.insert(id, f),
            Err(why) => _ = export.refused.insert(id, why),
        }
    }
    for id in absent::settle(&mut good, &symbols) {
        good.remove(&id);
        let why = "uses an object that a call may not have found";
        export.refused.insert(id, why.into());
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
        shared: None,
        handles: None,
        flags: None,
    };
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
    let mut bytes = emit.words("u8");
    // These are read by kind, as a number.
    bytes.retain(|name| !readers.contains_key(name));
    let flags = flags::settle(&mut good, &symbols, &bytes);
    declared::settle(&mut good, &symbols, results);
    let sums = floats::settle(&mut good, &symbols, &emit.floats());
    let shared = context::settle(&mut good, &symbols);
    good.values_mut().for_each(context::once);
    good.values_mut().for_each(tidy::settle);
    let mut used: BTreeMap<u32, Vec<_>> = (good.iter_mut())
        .map(|(&id, f)| {
            let types = f.inputs.iter().cloned().collect();
            (id, idioms::settle(&mut f.block, &types))
        })
        .collect();
    let groups = tidy::groups(&mut good, &emit.groups());
    let emit = emit::Emit {
        shared: shared.as_ref(),
        handles: Some(&handles),
        flags: Some(&flags),
        ..emit
    };
    let mut owners = emit.owners(good.values().any(|f| f.stops));
    if !sums.is_empty() {
        owners.push_str(floats::DECLARED);
    }
    owners.push_str(&groups);
    owners.push_str(&handles.declare(&found));
    owners.push_str(&context::methods(&found, &handles, |owner, field| {
        emit.element(owner, field)
    }));
    // The replay counts what is found, to tell how far a case got.
    let noted = owners
        .replace(
            ".ok_or(Outside::Index)",
            ".inspect(|_| crate::step_on()).ok_or(Outside::Index)",
        )
        .replace("=> Ok(it)", "=> { crate::step_on(); Ok(it) }")
        + &kinds::methods(&readers, true);
    owners.push_str(&kinds::methods(&readers, false));
    let declared = declared(&owners);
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
        let body = flow::text(&block);
        let owned = words(&format!("{head} {body}"))
            .iter()
            .any(|word| declared.contains(word));
        let owned = if owned { "use crate::owners::*;\n" } else { "" };
        let source = format!("{owned}{uses}\n{head} {body}\n");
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
            idioms: used.remove(&id).unwrap_or_default(),
        });
    }
    let main = emit.replay(&names, &raw, &good);
    let cargo = "[package]\nname = \"replay\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nlifted = { path = \"lifted\" }\n\n[workspace]\n\n[profile.dev]\ndebug = false\nopt-level = 1\n";
    for (path, text) in [
        ("src/owners.rs", owners),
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
