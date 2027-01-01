//! Every function in its final place, also those without a clean form.
//!
//! Such a function goes where its clean form would, with its name and the
//! types that the tables have for its inputs. Its body stays as it was lifted
//! and works on the memory of the original program, which comes as the last
//! input.

use super::flow::{names, text};
use super::group::words;
use super::tree::{Place, Tree, distinct, short};
use super::{Binding, Export, crates, own};
use crate::signatures::{Table, snake};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, FnArg, GenericArgument, ImplItem, Item, Pat, PathArguments, Type};

/// How the comment above each of them starts.
pub(super) const NOTE: &str = "NOT CLEAN:";
/// The file that declares the memory they work on.
const GUEST: &str = "guest_memory";
const PRIMITIVES: [&str; 8] = ["bool", "u8", "i8", "u16", "i16", "u32", "i32", "f32"];

const DECLARED: &str = concat!(
    include_str!("guest.rs.txt"),
    include_str!("guest_calls.rs.txt"),
    include_str!("unfinished.rs.txt"),
    include_str!("../../ir/memory_errors.rs"),
    include_str!("../../ir/float32.rs"),
    "\n",
    include_str!("../../ir/division.rs"),
    "\n"
);

const MACHINE: &str = include_str!("../../ir/machine.rs");

/// A function without a clean form.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lifted {
    pub entry: u32,
    pub name: String,
    pub signature: String,
    /// Like the file of a clean function. Empty if it has no lifted body
    /// either, so that nothing is written.
    pub file: String,
    pub owner: String,
    /// The crate that the tables have for it, if any.
    pub krate: String,
    pub why: String,
}

/// A type or trait of the finished files.
struct Declared {
    file: String,
    lives: usize,
    object: bool,
}

impl Declared {
    /// The type as an input or `impl` names it.
    fn whole(&self, name: &str) -> String {
        let object = if self.object { "dyn " } else { "" };
        match self.lives {
            0 => format!("{object}{name}"),
            n => format!("{object}{name}<{}>", vec!["'_"; n].join(", ")),
        }
    }
}

/// An input with a type in the tables.
struct Input {
    name: String,
    /// The type or, for a list, what it holds.
    of: String,
    /// How the signature has it, without the reference.
    ty: String,
}

fn is_name(name: &str) -> bool {
    syn::parse_str::<syn::Ident>(name).is_ok()
}

/// The owner of the class that the symbol of a function names.
fn class(id: u32, binding: &Binding, signatures: Option<&Table>) -> Option<String> {
    let table = signatures?;
    let class = table.contracts.get(&id)?.class.as_ref()?;
    let path = table.types.get(class).map(|origin| &origin.path);
    let originals = &binding.owners.originals;
    let found = path.and_then(|path| originals.get(path));
    found.or_else(|| originals.get(class)).cloned()
}

/// The row of `places.tsv`, or else a method of the class in the symbol, or
/// else a free function. `home` is the module and plain name.
fn place(
    id: u32,
    binding: &Binding,
    signatures: Option<&Table>,
    (module, name): &(String, String),
) -> Place {
    if let Some(place) = binding.tree.places.get(&id) {
        let mut place = place.clone();
        if !is_name(&place.name) {
            place.name.clone_from(name);
        }
        return place;
    }
    let owner = class(id, binding, signatures).unwrap_or_default();
    Place {
        file: module.clone(),
        name: short(name, &owner, module),
        owner,
    }
}

/// The crate of each module in a table with the columns `module` and `crate`.
fn modules(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut lines = text.lines();
    let Some(header) = lines.next() else {
        return Ok(BTreeMap::new());
    };
    let column = |name| header.split('\t').position(|c| c == name);
    let (Some(module), Some(krate)) = (column("module"), column("crate")) else {
        return Err("modules.tsv: expected the columns `module` and `crate`".into());
    };
    let row = |line: &str| {
        let cell = |at| {
            line.split('\t')
                .nth(at)
                .unwrap_or_default()
                .trim()
                .to_owned()
        };
        (cell(module), cell(krate))
    };
    Ok(lines
        .map(row)
        .filter(|(_, krate)| !krate.is_empty())
        .collect())
}

/// The crate of a free function, by its file, class or object file.
fn crate_of(
    id: u32,
    module: &str,
    modules: &BTreeMap<String, String>,
    table: Option<&Table>,
) -> String {
    let contract = table.and_then(|t| t.contracts.get(&id));
    let more = contract.map(|c| [c.module.clone(), snake(&c.unit)]);
    let mut keys = [module.to_owned()]
        .into_iter()
        .chain(more.into_iter().flatten());
    keys.find_map(|key| modules.get(&key).cloned())
        .unwrap_or_default()
}

/// The last name of the type that an `impl` is for.
pub(super) fn self_name(ty: &Type) -> Option<String> {
    let path = match ty {
        Type::Path(p) => &p.path,
        Type::TraitObject(t) => t.bounds.iter().find_map(|b| match b {
            syn::TypeParamBound::Trait(t) => Some(&t.path),
            _ => None,
        })?,
        _ => return None,
    };
    Some(path.segments.last()?.ident.to_string())
}

/// The type that an `impl` is about if neither its type nor its trait is of
/// the program: `TargetError` in `impl From<TargetError> for ()`.
pub(super) fn argument(i: &syn::ItemImpl) -> Option<String> {
    let last = i.trait_.as_ref()?.0.segments.last()?;
    let PathArguments::AngleBracketed(all) = &last.arguments else {
        return None;
    };
    all.args.iter().find_map(|a| match a {
        GenericArgument::Type(ty) => self_name(ty),
        _ => None,
    })
}

fn lives(item: &Item) -> usize {
    let generics = match item {
        Item::Struct(i) => &i.generics,
        Item::Enum(i) => &i.generics,
        Item::Union(i) => &i.generics,
        Item::Trait(i) => &i.generics,
        Item::Type(i) => &i.generics,
        _ => return 0,
    };
    generics.lifetimes().count()
}

/// A reason as the text of a comment.
fn plain(why: &str) -> String {
    let why = why.replace(['\n', '\r', '\t'], " ").replace("//", "/ /");
    why.replace(['"', '\\'], "'")
}

/// The function as it stands in its file, below a comment that says why it is
/// not clean, and its signature. An input in `inputs` gets its type there, and
/// the body asks the memory for the address of the object.
fn wrap(
    f: &syn::ItemFn,
    name: &str,
    owner: &str,
    inputs: &BTreeMap<String, Input>,
    why: &str,
    renames: &Tree,
) -> (String, String) {
    let body = text(&f.block);
    let changes = |word: &&str| {
        let starts = ["write", "dispatch", "atomic", "clear_words", "save_x87"];
        starts.iter().any(|start| word.starts_with(start))
    };
    let by = match words(&body).iter().any(changes) {
        true => "&mut ",
        false => "&",
    };
    let mut access = None;
    let mut receiver = None;
    let mut list = Vec::new();
    let mut first = String::new();
    for a in &f.sig.inputs {
        let FnArg::Typed(t) = a else { continue };
        let Pat::Ident(p) = &*t.pat else { continue };
        let lifted = p.ident.to_string();
        let ty = text(&t.ty);
        if ty.contains("dyn Memory") {
            access = Some(lifted);
            continue;
        }
        let mutable = if p.mutability.is_some() { "mut " } else { "" };
        let Some(input) = inputs.get(&lifted) else {
            let ty = renames.rename(&ty);
            list.push(format!("{mutable}{lifted}: {ty}"));
            continue;
        };
        let own = !owner.is_empty() && input.of == owner && !input.ty.starts_with('[');
        let from = if own && receiver.is_none() {
            receiver = Some(format!("{by}self"));
            "self"
        } else {
            list.push(format!("{}: {by}{}", input.name, input.ty));
            input.name.as_str()
        };
        _ = write!(
            first,
            "let {mutable}{lifted}: u32 = memory.place(std::ptr::from_ref({from}).cast()); "
        );
    }
    let used = access.is_some() || !first.is_empty();
    if let Some(access) = access.filter(|name| name != "memory") {
        _ = write!(first, "let {access} = memory; ");
    }
    let last = if used { "memory" } else { "_memory" };
    let memory = renames.rename("Memory");
    let last = format!("{last}: &mut dyn {memory}");
    let all: Vec<_> = receiver.into_iter().chain(list).chain([last]).collect();
    let arrow = match &f.sig.output {
        syn::ReturnType::Default => String::new(),
        syn::ReturnType::Type(_, ty) => {
            let ty = renames.rename(&text(ty));
            format!(" -> {}", ty.replace(' ', "").replace(',', ", "))
        }
    };
    let signature = format!("fn {name}({}){arrow}", all.join(", "));
    let rest = body.strip_prefix('{').unwrap_or(&body);
    let source = format!(
        "/// {NOTE} {}\npub {signature} {{ {first}{rest}",
        plain(why)
    );
    (signature, source)
}

/// Call the function itself by its new name.
fn call_itself(f: &mut syn::ItemFn, id: u32, path: &str) {
    struct Calls {
        symbols: BTreeMap<String, u32>,
        path: Expr,
        /// It had no memory to hand on.
        bare: bool,
    }
    impl VisitMut for Calls {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            if super::words::callee(e, &self.symbols).is_some()
                && let Expr::Call(c) = e
            {
                *c.func = self.path.clone();
                if self.bare {
                    c.args.push(syn::parse_quote!(_memory));
                }
            }
        }
    }
    let mut calls = Calls {
        symbols: [(f.sig.ident.to_string(), id)].into(),
        path: syn::parse_str(path).expect("a path to a function"),
        bare: !text(&f.sig.inputs).contains("dyn Memory"),
    };
    calls.visit_block_mut(&mut f.block);
}

/// A processor operation for which replay has no model, if any.
pub(super) fn processor(f: &syn::ItemFn) -> Option<String> {
    struct Asks(Option<String>);
    impl<'a> Visit<'a> for Asks {
        fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
            syn::visit::visit_expr_method_call(self, m);
            let name = m.method.to_string();
            if MACHINE.contains(&format!("    fn {name}(")) && !super::emit::models(&name) {
                self.0 = Some(name);
            }
        }
    }
    let mut asks = Asks(None);
    asks.visit_item_fn(f);
    asks.0
}

/// The file that declares the memory. `used` has words from the lifted signatures and bodies.
fn guest(used: &BTreeSet<String>) -> Result<Vec<Item>, String> {
    let parse = |source: &str| syn::parse_file(source).map_err(|e| format!("{GUEST}: {e}"));
    let mut items = parse(DECLARED)?.items;
    if used.contains("Extended") {
        items.extend(parse(crate::ir::EXTENDED_SOURCE)?.items);
    }
    // Processor state is part of the memory if a body asks for any.
    let source = MACHINE.replace("Self::Error", "()");
    let machine = parse(&source)?.items;
    let methods: Vec<syn::TraitItem> = (machine.iter())
        .filter_map(|item| match item {
            Item::Trait(t) => Some(t.items.clone()),
            _ => None,
        })
        .flatten()
        .collect();
    let named = |m: &syn::TraitItem| match m {
        syn::TraitItem::Fn(f) => used.contains(&f.sig.ident.to_string()),
        _ => false,
    };
    if methods.iter().any(named) {
        for item in &mut items {
            if let Item::Trait(t) = item && t.ident == "Memory" {
                t.items.extend(methods.iter().cloned());
            }
        }
        let rest = machine.into_iter();
        items.extend(rest.filter(|item| !matches!(item, Item::Trait(_))));
    }
    Ok(items)
}

/// What the finished files have.
#[derive(Default)]
struct Files {
    parsed: BTreeMap<String, Vec<Item>>,
    invalid: BTreeMap<String, String>,
    types: BTreeMap<String, Declared>,
    /// File and name of everything that is no method.
    free: BTreeSet<(String, String)>,
    /// Type and name of every method.
    methods: BTreeSet<(String, String)>,
    /// New functions by file and owner.
    added: BTreeMap<String, BTreeMap<String, Vec<syn::ItemFn>>>,
    /// What each file needs from another: its file and name.
    needs: BTreeMap<String, BTreeSet<(String, String)>>,
}

impl Files {
    fn new(extra: &[(String, String)]) -> Self {
        let mut out = Self::default();
        for (path, source) in extra {
            let file = path
                .strip_prefix("src/")
                .and_then(|p| p.strip_suffix(".rs"));
            let Some(file) = file else { continue };
            let parsed = match syn::parse_file(source) {
                Ok(parsed) => parsed,
                Err(error) => {
                    out.invalid.insert(file.into(), format!("{path}: {error}"));
                    continue;
                }
            };
            let mut taken = Vec::new();
            for item in &parsed.items {
                out.note(file, item);
                if let Item::Use(u) = item
                    && let Err(why) = crates::imports(&u.tree, &[], &mut taken)
                {
                    out.invalid.insert(file.into(), why);
                }
            }
            // A new function of that name would hide what the file imports.
            let taken = taken.into_iter().filter_map(|(_, name)| name);
            out.free.extend(taken.map(|name| (file.to_owned(), name)));
            out.parsed.insert(file.to_owned(), parsed.items);
        }
        out
    }

    fn note(&mut self, file: &str, item: &Item) {
        if let Some((name, ty)) = crates::named(item) {
            self.free.insert((file.to_owned(), name.clone()));
            if ty {
                let declared = Declared {
                    file: file.to_owned(),
                    lives: lives(item),
                    object: matches!(item, Item::Trait(_)),
                };
                self.types.insert(name, declared);
            }
        }
        if let Item::Impl(i) = item
            && let Some(ty) = self_name(&i.self_ty)
        {
            for item in &i.items {
                if let ImplItem::Fn(f) = item {
                    self.methods.insert((ty.clone(), f.sig.ident.to_string()));
                }
            }
        }
    }

    /// Declare a type that no clean function uses.
    fn declare(&mut self, name: &str, file: &str) {
        if self.types.contains_key(name) {
            return;
        }
        let ident = super::surface::ident(name);
        let item: Item = syn::parse_quote! {
            #[doc = " No clean function uses what it holds."]
            pub struct #ident;
        };
        self.note(file, &item);
        self.parsed.entry(file.to_owned()).or_default().push(item);
        self.added.entry(file.to_owned()).or_default();
    }

    fn type_home<'a>(&self, preferred: &'a str, fallback: &'a str) -> &'a str {
        if self.invalid.contains_key(preferred) {
            fallback
        } else {
            preferred
        }
    }

    fn need(&mut self, file: &str, name: &str) {
        let home = self.types[name].file.clone();
        let need = (home, name.to_owned());
        self.needs.entry(file.to_owned()).or_default().insert(need);
    }

    /// The new text of each file that something was added to.
    fn texts(mut self) -> Result<Vec<(String, String)>, String> {
        let mut out = Vec::new();
        for (file, added) in self.added {
            let mut items = self.parsed.remove(&file).unwrap_or_default();
            for (owner, functions) in added {
                if owner.is_empty() {
                    items.extend(functions.into_iter().map(Item::Fn));
                    continue;
                }
                let mine = |item: &Item| {
                    matches!(item, Item::Impl(i) if i.trait_.is_none()
                        && self_name(&i.self_ty).as_ref() == Some(&owner))
                };
                let at = match items.iter().rposition(mine) {
                    Some(at) => at,
                    None => {
                        let head = self.types[&owner].whole(&owner);
                        let new = syn::parse_str(&format!("impl {head} {{}}"));
                        items.push(new.map_err(|e| format!("{file}: {owner}: {e}"))?);
                        items.len() - 1
                    }
                };
                let Item::Impl(block) = &mut items[at] else {
                    unreachable!()
                };
                block.items.extend(functions.into_iter().map(|f| {
                    ImplItem::Fn(syn::ImplItemFn {
                        attrs: f.attrs,
                        vis: f.vis,
                        modifiers: f.modifiers,
                        sig: f.sig,
                        block: *f.block,
                    })
                }));
            }
            let mut taken = Vec::new();
            for item in &items {
                if let Item::Use(u) = item {
                    crates::imports(&u.tree, &[], &mut taken)?;
                }
            }
            let mut known: BTreeSet<String> =
                taken.into_iter().filter_map(|(_, name)| name).collect();
            known.extend(items.iter().filter_map(crates::named).map(|(name, _)| name));
            let mut uses = BTreeMap::<&str, Vec<&str>>::new();
            for (home, name) in self.needs.get(&file).into_iter().flatten() {
                if home != &file && !known.contains(name) {
                    uses.entry(home).or_default().push(name);
                }
            }
            let mut source = String::new();
            for (home, names) in uses {
                let home = home.replace('/', "::");
                _ = writeln!(source, "use crate::{home}::{{{}}};", names.join(", "));
            }
            for item in &items {
                _ = writeln!(source, "{}\n", text(item));
            }
            out.push((file, source));
        }
        Ok(out)
    }
}

/// Add the functions of `wanted`, each with the reason that it is not clean,
/// to the files of the clean ones. `homes` has the module and plain name of
/// each, `bodies` the lifted function if there is one.
pub(super) fn write(
    export: &mut Export,
    binding: &Binding,
    signatures: Option<&Table>,
    wanted: &BTreeMap<u32, String>,
    homes: &BTreeMap<u32, (String, String)>,
    mut bodies: BTreeMap<u32, syn::ItemFn>,
) -> Result<(), String> {
    let tree = &binding.tree;
    let modules = modules(&binding.modules)?;
    let mut files = Files::new(&export.extra);
    let unreadable = |file: &str| {
        let module = file.trim_end_matches(".rs");
        files
            .invalid
            .get(module)
            .filter(|_| !files.parsed.contains_key(module))
    };
    export
        .extra
        .retain(|(path, _)| path.strip_prefix("src/").and_then(unreadable).is_none());
    export.functions.retain(|f| {
        let Some(why) = unreadable(&f.file) else {
            return true;
        };
        export.refused.insert(f.entry, why.clone());
        false
    });

    let mut used = BTreeSet::new();
    for f in bodies.values() {
        let signature = text(&f.sig);
        let body = text(&f.block);
        used.extend(
            words(&signature)
                .into_iter()
                .chain(words(&body))
                .map(str::to_owned),
        );
    }
    let mut guest = guest(&used)?;
    if !export.supplied.is_empty() {
        guest.extend(syn::parse_file(include_str!("provided.rs.txt")).map_err(|e| e.to_string())?.items);
    }
    // A type of the program keeps its name.
    let mut renames = Tree::default();
    let mut provided = BTreeSet::new();
    for (name, _) in guest.iter().filter_map(crates::named).filter(|(_, ty)| *ty) {
        let mine = files.types.contains_key(&name)
            || binding
                .owners
                .types
                .keys()
                .any(|ty| tree.rename(ty) == name);
        let new = if mine {
            format!("Guest{name}")
        } else {
            name.clone()
        };
        if mine {
            renames.types.insert(name, (new.clone(), String::new()));
        }
        provided.insert(new);
    }
    for item in guest {
        let item: Item =
            syn::parse_str(&renames.rename(&text(&item))).map_err(|e| format!("{GUEST}: {e}"))?;
        files.note(GUEST, &item);
        files.parsed.entry(GUEST.into()).or_default().push(item);
    }

    let mut aliases = String::new();
    let mut unnamed = String::new();
    for (&id, why) in wanted {
        let Some((module, old)) = homes.get(&id) else {
            let why = format!("{why}. No module or name for the lifted body");
            export.refused.insert(id, why.clone());
            export.lifted.push(Lifted {
                entry: id,
                why,
                ..Lifted::default()
            });
            continue;
        };
        let place = place(id, binding, signatures, &homes[&id]);
        let owner = tree.rename(&place.owner);
        let krate = match binding.owners.types.get(&place.owner) {
            Some(owner) => owner.krate.clone(),
            None => crate_of(id, &homes[&id].0, &modules, signatures),
        };
        let mut out = Lifted {
            entry: id,
            name: place.name.clone(),
            owner: owner.clone(),
            krate,
            why: why.clone(),
            ..Lifted::default()
        };
        let Some(mut f) = bodies.remove(&id) else {
            export.refused.entry(id).or_insert_with(|| why.clone());
            export.lifted.push(out);
            continue;
        };
        if let Some(reason) = export.refused_types.get(&place.owner) {
            let why =
                format!("{why}. Cannot place the lifted body on refused type {owner}: {reason}");
            export.refused.insert(id, why.clone());
            out.why = why;
            export.lifted.push(out);
            continue;
        }
        let file = &place.file;
        if let Some(reason) = files.invalid.get(file) {
            out.why = format!("{why}. Cannot place the lifted body in {file}: {reason}");
            export.refused.insert(id, out.why.clone());
            export.lifted.push(out);
            continue;
        }
        let home = |ty: &str| {
            tree.types
                .get(ty)
                .map(|(_, file)| file.clone())
                .filter(|f| !f.is_empty() && f.split('/').all(is_name))
        };
        if !is_name(&out.name)
            || !owner.is_empty() && !is_name(&owner)
            || !file.split('/').all(is_name)
        {
            let why = format!(
                "{why}. Invalid placement for lifted function {} in {file}",
                out.name
            );
            export.refused.insert(id, why.clone());
            out.why = why;
            export.lifted.push(out);
            continue;
        }
        if !owner.is_empty() {
            let preferred = home(&place.owner);
            let home = files.type_home(preferred.as_deref().unwrap_or(file), file);
            files.declare(&owner, home);
            files.need(file, &owner);
        }
        out.name = distinct(id, &out.name, |name| {
            let name = name.trim_start_matches("r#").to_owned();
            if owner.is_empty() {
                files.free.insert((file.clone(), name))
            } else {
                files.methods.insert((owner.clone(), name))
            }
        });

        // A call of itself has only words to hand on.
        let symbol = f.sig.ident.to_string();
        let again = names(&f.block, &symbol);
        if again {
            let within = if owner.is_empty() { "" } else { "Self::" };
            call_itself(&mut f, id, &format!("{within}{}", out.name));
        }
        if !renames.types.is_empty() {
            let block = renames.rename(&text(&f.block));
            match syn::parse_str(&block) {
                Ok(block) => *f.block = block,
                Err(error) => {
                    let why = format!("{why}. Cannot parse lifted {}: {error}", out.name);
                    export.refused.insert(id, why.clone());
                    out.why = why;
                    export.lifted.push(out);
                    continue;
                }
            }
        }
        let mut inputs = BTreeMap::new();
        let words_in = f.sig.inputs.iter().filter_map(|a| match a {
            FnArg::Typed(t) if text(&t.ty) == "u32" => match &*t.pat {
                Pat::Ident(p) => Some(p.ident.to_string()),
                _ => None,
            },
            _ => None,
        });
        let words_in: Vec<String> = words_in.collect();
        let mut hidden: BTreeSet<String> = words_in.iter().cloned().collect();
        hidden.insert("memory".into());
        for lifted in words_in.iter().filter(|_| !again) {
            let key = (id, lifted.clone());
            let Some(given) = binding.inputs.get(&key) else {
                continue;
            };
            let element = own::element(given);
            let old = element.unwrap_or(given);
            if export.refused_types.contains_key(old) {
                continue;
            }
            let of = tree.rename(old);
            let whole = if PRIMITIVES.contains(&old) {
                of.clone()
            } else if is_name(&of) && of.starts_with(|c: char| c.is_ascii_uppercase()) {
                let preferred = home(old);
                let home = files.type_home(preferred.as_deref().unwrap_or("owners"), file);
                files.declare(&of, home);
                let ty = &files.types[&of];
                if ty.object && element.is_some() {
                    continue;
                }
                ty.whole(&of)
            } else {
                continue;
            };
            if !PRIMITIVES.contains(&old) {
                files.need(file, &of);
            }
            let given = binding.names.get(&key).filter(|name| is_name(name));
            let mut name = match given {
                Some(name) => name.clone(),
                None if PRIMITIVES.contains(&old) => format!("{lifted}_at"),
                None => own::snake(&of),
            };
            while !is_name(&name) || hidden.contains(&name) || names(&f.block, &name) {
                name.push_str("_object");
            }
            hidden.insert(name.clone());
            let ty = match element {
                Some(_) => format!("[{whole}]"),
                None => whole,
            };
            inputs.insert(lifted.clone(), Input { name, of, ty });
        }

        let (signature, source) = wrap(&f, &out.name, &owner, &inputs, why, &renames);
        let function = match syn::parse_str(&source) {
            Ok(function) => function,
            Err(error) => {
                let why = format!("{why}. Cannot parse lifted {}: {error}", out.name);
                export.refused.insert(id, why.clone());
                out.why = why;
                export.lifted.push(out);
                continue;
            }
        };
        let body = text(&f.block);
        for name in words(&signature)
            .into_iter()
            .chain(words(&body))
            .filter(|w| provided.contains(*w))
        {
            files.need(file, name);
        }
        let blocks = files.added.entry(file.clone()).or_default();
        blocks.entry(owner).or_default().push(function);
        out.signature = signature;
        out.file = format!("{file}.rs");
        let path = file.replace('/', "::");
        let owner = if out.owner.is_empty() {
            String::new()
        } else {
            format!("{}::", out.owner)
        };
        _ = writeln!(
            aliases,
            "{id:08x}\t{module}::{old}\t{path}::{owner}{}",
            out.name
        );
        if place.name != out.name {
            _ = writeln!(unnamed, "{id:08x}\t{0}\t{0}", out.name);
        }
        export.lifted.push(out);
    }

    // A placeholder needs the hook beside the memory even with nothing added.
    if files.added.is_empty() && export.todo.is_empty() && export.supplied.is_empty() {
        return Ok(());
    }
    report(export, "aliases.tsv", "entry\told\tpath\n", &aliases);
    report(export, "blockers-all.tsv", "entry\tblocker\n", &super::own::blocker_rows());
    if !unnamed.is_empty() {
        report(export, "unnamed.tsv", "entry\tfunction\tname\n", &unnamed);
    }
    files.added.entry(GUEST.into()).or_default();
    for (file, source) in files.texts()? {
        let path = format!("src/{file}.rs");
        match export.extra.iter_mut().find(|(p, _)| *p == path) {
            Some((_, old)) => *old = source,
            None => export.extra.push((path, source)),
        }
    }
    Ok(())
}

fn report(export: &mut Export, name: &str, header: &str, row: &str) {
    let reports = &mut export.extra;
    match reports.iter_mut().find(|(path, _)| path == name) {
        Some((_, text)) => text.push_str(row),
        None => reports.push((name.into(), format!("{header}{row}"))),
    }
}

/// Columns `entry crate file owner name state`, for every function that was
/// wanted. The paths of the clean and lifted functions start below `base`.
pub fn layout(export: &Export, binding: &Binding, base: &str) -> String {
    let types = binding.owners.types.iter();
    let table: BTreeMap<String, &str> = types
        .map(|(ty, owner)| (binding.tree.rename(ty), owner.krate.as_str()))
        .collect();
    // In a workspace the path has it, as crates can have become one.
    let within = |file: &str, declared: &str| {
        let krate = file.strip_prefix("crates/").and_then(|f| f.split_once('/'));
        krate.map_or(declared, |(krate, _)| krate).to_owned()
    };
    let mut rows = BTreeMap::new();
    for f in &export.functions {
        let declared = table.get(&f.owner).copied().unwrap_or_default();
        let krate = within(&f.file, declared);
        let row = format!("{krate}\t{base}{}\t{}\t{}\tclean", f.file, f.owner, f.name);
        rows.insert(f.entry, row);
    }
    for f in &export.lifted {
        let krate = within(&f.file, &f.krate);
        let (file, state) = match f.file.is_empty() {
            true => (String::new(), "missing"),
            false => (format!("{base}{}", f.file), "lifted"),
        };
        rows.insert(
            f.entry,
            format!("{krate}\t{file}\t{}\t{}\t{state}", f.owner, f.name),
        );
    }
    let mut out = String::from("entry\tcrate\tfile\towner\tname\tstate\n");
    for (id, row) in rows {
        _ = writeln!(out, "{id:08x}\t{row}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource
Barn\tc_barn\t16\tfarm\tb\tt
Hen\ts_hen\t8\tbirds\tb\tt
";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource
Barn\thens\t0\t4\tu32\t\tt
Hen\tage\t0\t4\tu32\t\tt
";
    const SYMBOLS: &str = "entry\tmodule\tmangled\tsignature
00000001\tyard\ta\tvoid __thiscall c_barn::open(int)
00000002\tyard\tb\tvoid __thiscall c_cart::pull(int)
00000003\tyard\tc\tint __stdcall sweep(int)
";
    const PLACES: &str = "entry\tfile\towner\tname\n00000004\tfarm/barn\tBarn\tclose\n";

    fn binding() -> Binding {
        Binding {
            owners: crate::owners::Table::from_tsv(OWNERS, FIELDS).unwrap(),
            tree: Tree::from_tsv(PLACES, "", "", "").unwrap(),
            modules: "module\tcrate\nyard\tgrounds\n".into(),
            ..Binding::default()
        }
    }

    fn placed(id: u32, name: &str) -> (String, String, String) {
        let table = Table::from_tsv(SYMBOLS).unwrap();
        let home = ("yard".to_owned(), name.to_owned());
        let p = place(id, &binding(), Some(&table), &home);
        (p.file, p.owner, p.name)
    }

    fn own(a: &str, b: &str, c: &str) -> (String, String, String) {
        (a.into(), b.into(), c.into())
    }

    #[test]
    fn a_row_in_the_table_says_where_a_function_goes() {
        assert_eq!(placed(4, "other"), own("farm/barn", "Barn", "close"));
    }

    #[test]
    fn without_a_row_the_class_in_the_symbol_does() {
        assert_eq!(placed(1, "open"), own("yard", "Barn", "open"));
    }

    #[test]
    fn anything_else_is_a_free_function_of_its_module() {
        // The table has no owner for this class.
        assert_eq!(placed(2, "pull"), own("yard", "", "pull"));
        assert_eq!(placed(3, "sweep"), own("yard", "", "sweep"));
        assert_eq!(placed(9, "sub_00000009"), own("yard", "", "sub_00000009"));
        let modules = modules(&binding().modules).unwrap();
        assert_eq!(crate_of(9, "yard", &modules, None), "grounds");
        assert_eq!(crate_of(9, "other", &modules, None), "");
    }

    fn lifted(source: &str) -> syn::ItemFn {
        syn::parse_str(source).unwrap()
    }

    fn close(source: &str) -> String {
        source.replace(char::is_whitespace, "")
    }

    #[test]
    fn a_lifted_body_stays_as_it_is() {
        let f = lifted(
            "pub fn sub_1(mut arg_1: u32, host: &mut dyn Memory<Error = ()>) -> Result<(u32, u32), ()> { let [a, b] = host.dispatch_words::<2>(16u32, &[arg_1])?; Ok((a, b)) }",
        );
        let why = "calls 00000010 \"through\" the host";
        let (signature, source) = wrap(&f, "sweep", "", &BTreeMap::new(), why, &Tree::default());
        assert_eq!(
            signature,
            "fn sweep(mut arg_1: u32, memory: &mut dyn Memory) -> Result<(u32, u32), ()>"
        );
        assert!(
            source.starts_with("/// NOT CLEAN: calls 00000010 'through' the host\npub fn sweep("),
            "{source}"
        );
        assert!(
            close(&source).ends_with(
                "{lethost=memory;let[a,b]=host.dispatch_words::<2>(16u32,&[arg_1])?;Ok((a,b))}"
            ),
            "{source}"
        );
        lifted(&source);

        // One that only computes ignores the memory.
        let f = lifted("pub fn sub_2(eax: u32) -> u32 { eax }");
        let (signature, source) = wrap(&f, "same", "", &BTreeMap::new(), "", &Tree::default());
        assert_eq!(
            signature,
            "fn same(eax: u32, _memory: &mut dyn Memory) -> u32"
        );
        assert!(close(&source).ends_with("->u32{eax}"), "{source}");
    }

    #[test]
    fn an_input_with_a_type_is_an_object_in_the_signature() {
        let f = lifted(
            "pub fn sub_1(ecx: u32, arg_1: u32, memory: &mut dyn Memory<Error = ()>) -> Result<u32, ()> { memory.write(ecx, 4, arg_1)?; Ok(0u32) }",
        );
        let input = |name: &str, ty: &str| Input {
            name: name.into(),
            of: ty.trim_matches(['[', ']']).into(),
            ty: ty.into(),
        };
        let inputs = [
            ("ecx".to_owned(), input("barn", "Barn")),
            ("arg_1".to_owned(), input("hens", "[Hen]")),
        ]
        .into();
        let (signature, source) = wrap(&f, "fill", "Barn", &inputs, "", &Tree::default());
        assert_eq!(
            signature,
            "fn fill(&mut self, hens: &mut [Hen], memory: &mut dyn Memory) -> Result<u32, ()>"
        );
        assert!(
            close(&source).contains(
                "{letecx:u32=memory.place(std::ptr::from_ref(self).cast());letarg_1:u32=memory.place(std::ptr::from_ref(hens).cast());memory.write(ecx,4,arg_1)?;"
            ),
            "{source}"
        );
        syn::parse_str::<syn::ImplItemFn>(&source).unwrap();
    }

    /// A finished file with one clean method, and lifted functions to add.
    fn written() -> Export {
        let mut binding = binding();
        binding.all = true;
        (binding.inputs).insert((4, "ecx".into()), "Barn".into());
        (binding.inputs).insert((3, "arg_1".into()), "Hen".into());
        let table = Table::from_tsv(SYMBOLS).unwrap();
        let barn = "pub struct Barn { pub hens: u32, }\nimpl Barn { pub fn count(&self) -> u32 { self.hens } }";
        let mut export = Export {
            extra: vec![("src/farm/barn.rs".into(), barn.into())],
            ..Export::default()
        };
        let bodies = [
            (1, "pub fn sub_1(ecx: u32) -> u32 { sub_1(ecx) }"),
            (
                3,
                "pub fn sub_3(arg_1: u32, memory: &mut dyn Memory<Error = ()>) -> Result<u32, ()> {
                if arg_1 < 4 { return Err(FrameError { expected: 4, actual: arg_1 }.into()); }
                Ok(Float32::add(memory.read(arg_1, 4)?, 1u32))
            }",
            ),
            (
                4,
                "pub fn sub_4(ecx: u32, memory: &mut dyn Memory<Error = ()>) -> Result<u32, ()> {
                let expected = 8;
                if ecx < expected { return Err(FrameError { expected, actual: ecx }.into()); }
                if ecx > expected { return Err(TargetError { expected, actual: ecx }.into()); }
                let word = DivideError::unsigned(0, ecx, expected)? as u32;
                memory.write(ecx, 4, word)?;
                Ok(0u32)
            }",
            ),
        ]
        .map(|(id, source)| (id, lifted(source)));
        let names = [(1, "open"), (3, "sweep"), (4, "x"), (9, "gone")];
        let homes = names.map(|(id, name)| (id, ("yard".to_owned(), name.to_owned())));
        let wanted = names.map(|(id, _)| (id, "a reason".to_owned())).into();
        write(
            &mut export,
            &binding,
            Some(&table),
            &wanted,
            &homes.into(),
            bodies.into(),
        )
        .unwrap();
        export
    }

    #[test]
    fn functions_join_the_block_of_their_owner() {
        let export = written();
        let file = |path: &str| {
            let found = export.extra.iter().find(|(p, _)| p == path);
            close(&found.unwrap_or_else(|| panic!("no {path}")).1)
        };
        let barn = file("src/farm/barn.rs");
        assert_eq!(barn.matches("implBarn{").count(), 1, "{barn}");
        assert!(
            barn.contains("usecrate::guest_memory::{DivideError,FrameError,Memory,TargetError};"),
            "{barn}"
        );
        assert!(barn.contains("pubfncount(&self)->u32{self.hens}"), "{barn}");
        assert!(
            barn.contains("pubfnclose(&mutself,memory:&mutdynMemory)"),
            "{barn}"
        );
        let yard = file("src/yard.rs");
        assert!(yard.contains("implBarn{"), "{yard}");
        assert!(
            yard.contains("pubfnopen(ecx:u32,_memory:&mutdynMemory)->u32{Self::open(ecx,_memory)}"),
            "{yard}"
        );
        assert!(yard.contains("pubfnsweep(hen:&Hen,memory:"), "{yard}");
        assert!(
            yard.contains("usecrate::guest_memory::{Float32,FrameError,Memory};"),
            "{yard}"
        );
        // Nothing clean uses this type, so it is declared for the signature.
        assert!(file("src/owners.rs").contains("pubstructHen;"));
        assert!(file("src/guest_memory.rs").contains("pubtraitMemory{"));

        let table = layout(&export, &binding(), "src/");
        let rows: Vec<_> = table.lines().skip(1).collect();
        assert_eq!(
            rows,
            [
                "00000001\tfarm\tsrc/yard.rs\tBarn\topen\tlifted",
                "00000003\tgrounds\tsrc/yard.rs\t\tsweep\tlifted",
                "00000004\tfarm\tsrc/farm/barn.rs\tBarn\tclose\tlifted",
                "00000009\tgrounds\t\t\tgone\tmissing",
            ]
        );
    }

    #[test]
    fn a_refused_owner_explains_why_its_lifted_body_is_missing() {
        let mut binding = binding();
        binding.all = true;
        let table = Table::from_tsv(SYMBOLS).unwrap();
        let mut export = Export::default();
        export
            .refused_types
            .insert("Barn".into(), "unclosed bracket".into());
        let wanted = [
            (1, "needs clean work".into()),
            (3, "needs clean work".into()),
        ]
        .into();
        let homes = [
            (1, ("yard".into(), "open".into())),
            (3, ("yard".into(), "sweep".into())),
        ]
        .into();
        let bodies = [
            (1, lifted("pub fn sub_1() -> u32 { 1 }")),
            (3, lifted("pub fn sub_3() -> u32 { 3 }")),
        ]
        .into();
        write(&mut export, &binding, Some(&table), &wanted, &homes, bodies).unwrap();

        let [open, sweep] = &export.lifted[..] else {
            panic!("expected both entries")
        };
        assert!(open.file.is_empty());
        assert_eq!(open.why, export.refused[&1]);
        assert!(open.why.contains("refused type Barn: unclosed bracket"));
        assert!(!sweep.file.is_empty());
        assert!(
            export
                .extra
                .iter()
                .all(|(_, source)| !source.contains("struct Barn"))
        );
    }

    #[test]
    fn a_workspace_has_them_in_the_crates_of_the_tables() {
        let mut export = written();
        crates::split(&mut export, &binding()).unwrap();
        let files: Vec<_> = export.lifted.iter().map(|f| f.file.as_str()).collect();
        assert_eq!(
            files,
            [
                "crates/farm/src/yard.rs",
                "crates/grounds/src/yard.rs",
                "crates/farm/src/farm/barn.rs",
                ""
            ]
        );
        let shared = export
            .extra
            .iter()
            .find(|(p, _)| p == "crates/shared/src/guest_memory.rs");
        assert!(shared.is_some_and(|(_, text)| text.contains("trait Memory")));
        let table = layout(&export, &binding(), "");
        assert!(
            table.contains("00000003\tgrounds\tcrates/grounds/src/yard.rs\t\tsweep\tlifted\n"),
            "{table}"
        );
    }

    #[test]
    fn duplicate_functions_keep_distinct_names_in_the_workspace() {
        use super::super::{closed::Closed, group};

        let mut binding = binding();
        binding.all = true;
        binding.tree.places.extend([
            (1, ("yard", "", "check")),
            (2, ("yard", "", "check")),
            (3, ("farm/barn", "Barn", "inspect")),
            (4, ("farm/barn", "Barn", "inspect")),
            (5, ("yard", "", "check")),
            (6, ("farm/barn", "Barn", "inspect")),
        ].map(|(id, (file, owner, name))| (id, Place {
            file: file.into(), owner: owner.into(), name: name.into(),
        })));
        let homes: BTreeMap<_, _> = (1..=6)
            .map(|id| (id, ("yard".into(), format!("f_{id}"))))
            .collect();
        let sources = [
            (1, ("f_1", "pub fn f_1() -> u32 { 1 }")),
            (2, ("f_2", "pub fn f_2() -> u32 { 2 }")),
            (3, ("f_3", "pub fn f_3() -> u32 { 3 }")),
            (4, ("f_4", "pub fn f_4() -> u32 { 4 }")),
        ].into();
        let around = group::Around {
            signatures: None,
            image: None,
            homes: &homes,
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            edx_eax: &BTreeSet::new(),
            locals: &BTreeMap::new(),
            extra: &BTreeSet::new(),
        };
        let mut export = Export::default();
        group::group(&binding, &Closed::default(), &sources, &around, &mut export).unwrap();
        write(
            &mut export,
            &binding,
            None,
            &[(5, "a draft".into()), (6, "a draft".into())].into(),
            &homes,
            [(5, lifted("pub fn f_5() -> u32 { 5 }")), (6, lifted("pub fn f_6() -> u32 { 6 }"))].into(),
        ).unwrap();
        crates::split(&mut export, &binding).unwrap();
        let report = |name| &export.extra.iter().find(|(path, _)| path == name).unwrap().1;
        for (id, file, name) in [
            (2, "yard::check_00000002", "check_00000002"),
            (4, "farm::barn::Barn::inspect_00000004", "inspect_00000004"),
            (5, "yard::check_00000005", "check_00000005"),
            (6, "farm::barn::Barn::inspect_00000006", "inspect_00000006"),
        ] {
            assert!(report("aliases.tsv").contains(&format!("{id:08x}\tyard::f_{id}\t{file}\n")));
            assert!(report("unnamed.tsv").contains(&format!("{id:08x}\t{name}\t{name}\n")));
        }
        assert_eq!(export.functions.len(), 4);
        assert!(export.lifted.iter().all(|f| !f.file.is_empty()));
    }

    /// A placed caller of a placeholder, the placeholder and its lifted body
    /// all compile in the crates, and only the placeholder uses the hook.
    #[test]
    fn a_placeholder_takes_the_hook_from_beside_the_memory_in_the_crates() {
        use super::super::{closed::Closed, group, unfinished};

        let mut binding = binding();
        binding.all = true;
        binding.tree.places.extend([(1, "peek"), (2, "ask")].map(|(id, name)| {
            let place = Place {
                file: "yard".into(),
                owner: String::new(),
                name: name.into(),
            };
            (id, place)
        }));
        let homes: BTreeMap<_, _> = [(1, "peek"), (2, "ask")]
            .map(|(id, name)| (id, ("yard".to_owned(), name.to_owned())))
            .into();
        let peek = "pub fn peek<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> { let v = memory.read(ecx.wrapping_add(4u32), 4u32)?; Ok(v) }";
        let ask = "pub fn ask<E>(ecx: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> { let v = peek(ecx, memory)?; Ok(v.wrapping_add(1u32)) }";
        let sources = [(1, ("peek", peek)), (2, ("ask", ask))].into();
        let around = group::Around {
            signatures: None,
            image: None,
            homes: &homes,
            program: &BTreeMap::new(),
            results: &BTreeMap::new(),
            edx_eax: &BTreeSet::new(),
            locals: &BTreeMap::new(),
            extra: &BTreeSet::new(),
        };
        let mut export = Export::default();
        export.bridge.answers.insert(1, own::Answer::Word);
        let frame = unfinished::Frame {
            inputs: vec!["ecx".into()],
            kept: vec![true],
            ..unfinished::Frame::default()
        };
        export.bridge.frames.insert(1, frame);
        group::group(&binding, &Closed::default(), &sources, &around, &mut export).unwrap();
        assert_eq!(export.todo, [(1, 1)].into());
        let body = "pub fn peek_lifted(ecx: u32, memory: &mut dyn Memory) -> Result<u32, ()> { let v = memory.read(ecx.wrapping_add(4u32), 4u8)?; Ok(v) }";
        write(
            &mut export,
            &binding,
            None,
            &[(1, "it reads memory".into())].into(),
            &homes,
            [(1, lifted(body))].into(),
        )
        .unwrap();
        crates::split(&mut export, &binding).unwrap();
        assert!(export.refused.keys().all(|&id| id == 1), "{:?}", export.refused);
        let (_, yard) = (export.extra.iter())
            .find(|(path, source)| path.ends_with("/yard.rs") && source.contains("fn ask"))
            .unwrap();
        let yard = close(yard);
        assert!(yard.contains("guest_memory::{") || yard.contains("guest_memory::Unfinished"), "{yard}");
        assert!(yard.contains("Unfinished::call::<1>(0x00000001,&[a])"), "{yard}");
        assert!(!yard.contains("todo!"), "{yard}");
        crates::check_workspace(
            "placeholder",
            export.extra.iter().map(|(path, source)| (path, source)),
        );
    }

    #[test]
    fn the_whole_workspace_compiles_without_generated_macros() {
        let mut export = written();
        let barn = export
            .extra
            .iter_mut()
            .find(|(path, _)| path == "src/farm/barn.rs")
            .unwrap();
        barn.1.insert_str(0, "use crate::arithmetic::SseFloat;\n");
        barn.1.push_str("impl Barn { pub fn blend(&self, x: f32, y: f32) -> f32 { (SseFloat(x) + SseFloat(y)).0 } }\n");
        export.extra.push((
            "src/arithmetic.rs".into(),
            super::super::floats::DECLARED.into(),
        ));
        crates::split(&mut export, &binding()).unwrap();

        for (path, source) in export
            .extra
            .iter()
            .filter(|(path, _)| path.ends_with(".rs"))
        {
            let source = close(source);
            for entry in ["macro_rules", "__gap!(", "sse!(", "words!("] {
                assert!(!source.contains(entry), "{path} contains {entry}");
            }
        }
        crates::check_workspace(
            "whole",
            export.extra.iter().map(|(path, source)| (path, source)),
        );
    }

    #[test]
    fn a_type_of_the_program_keeps_its_name() {
        let mut binding = binding();
        binding
            .owners
            .types
            .insert("Memory".into(), Default::default());
        let mut export = Export::default();
        let f = lifted(
            "pub fn sub_9(memory: &mut dyn Memory<Error = ()>) -> Result<u32, ()> { Ok(memory.read(16u32, 4)?) }",
        );
        let homes = [(9, ("yard".to_owned(), "look".to_owned()))].into();
        write(
            &mut export,
            &binding,
            None,
            &[(9, String::new())].into(),
            &homes,
            [(9, f)].into(),
        )
        .unwrap();
        let yard = export
            .extra
            .iter()
            .find(|(p, _)| p == "src/yard.rs")
            .unwrap();
        assert!(
            close(&yard.1).contains("memory:&mutdynGuestMemory"),
            "{}",
            yard.1
        );
    }

    #[test]
    fn draft_extended_signatures_import_the_guest_type_in_each_crate() {
        let binding = binding();
        let mut export = Export {
            extra: vec![("src/owners.rs".into(), "pub struct Extended;".into())],
            ..Export::default()
        };
        let f = lifted(
            "pub fn retain_value(value: Extended) -> Result<Extended, ()> { Ok(value) }",
        );
        write(
            &mut export,
            &binding,
            None,
            &[(1, "a draft".into()), (2, "a draft".into())].into(),
            &[
                (1, ("commons".into(), "retain_value".into())),
                (2, ("yard".into(), "retain_value".into())),
            ]
            .into(),
            [(1, f.clone()), (2, f)].into(),
        )
        .unwrap();
        crates::split(&mut export, &binding).unwrap();

        for (path, root) in [
            ("crates/shared/src/commons.rs", "crate"),
            ("crates/grounds/src/yard.rs", "shared"),
        ] {
            let (_, source) = export.extra.iter().find(|(file, _)| file == path).unwrap();
            let source = close(source);
            assert!(
                source.contains(&format!("use{root}::guest_memory::{{GuestExtended,Memory}};")),
                "{path}: {source}"
            );
            assert!(
                source.contains("pubfnretain_value(value:GuestExtended,_memory:&mutdynMemory)->Result<GuestExtended,()>"),
                "{path}: {source}"
            );
        }
        crates::check_workspace("draft-extended", export.extra.iter().map(|(p, s)| (p, s)));
    }

    #[test]
    fn the_processor_is_part_of_the_memory_if_a_body_asks_for_it() {
        let all = |used: &[&str]| {
            let used = used.iter().map(|w| (*w).to_owned()).collect();
            guest(&used).unwrap().iter().map(text).collect::<String>()
        };
        assert!(!all(&["read"]).contains("timestamp"));
        let with = all(&["timestamp", "Extended"]);
        assert!(
            close(&with).contains("fntimestamp(&mutself)->Result<u64,()>;"),
            "{with}"
        );
        assert!(with.contains("enum X87Function") && with.contains("struct Extended"));
    }
}
