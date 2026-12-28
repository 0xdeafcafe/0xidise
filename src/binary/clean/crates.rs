//! Write a finished group as a workspace of small crates.
//!
//! The owners table says which crate each type belongs to. Its methods go with
//! it, as Rust wants. Everything else goes where it adds no dependency, and
//! crates that need each other become one.

use super::flow::text;
use super::{Binding, Export, layout};
use proc_macro2::{TokenStream, TokenTree};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::{self, Visit};
use syn::{Expr, ImplItem, Item, TraitItem, UseTree, parse_quote};

/// Types whose row names no crate, and what no single crate can hold.
const UNPLACED: &str = "unplaced";
/// What uses no type of the table.
const SHARED: &str = "shared";
/// Names that mean something else to Rust, or are packages here already.
const RESERVED: [&str; 9] = [
    "std",
    "core",
    "alloc",
    "test",
    "proc-macro",
    "clean",
    "replay",
    "lifted",
    SHARED,
];

/// A named item with all its impls. They cannot be apart.
#[derive(Debug, Default)]
struct Node {
    name: String,
    /// The file that declares it, below `src` and without `.rs`.
    file: String,
    /// The crate that the table says. None if it is free to go anywhere.
    krate: Option<String>,
    /// How many types, functions and methods it is.
    size: usize,
    uses: BTreeSet<usize>,
}

/// A crate that is part of another now.
#[derive(Debug, PartialEq, Eq)]
struct Merged {
    krate: String,
    into: String,
    size: usize,
    /// One thing on each side of the cycle.
    uses: String,
    used_by: String,
}

type Edges = BTreeMap<String, BTreeSet<String>>;

/// A cell of the table as the name of a package.
fn package(cell: &str) -> String {
    let plain = |c: char| match c.is_ascii_alphanumeric() {
        true => c.to_ascii_lowercase(),
        false => '-',
    };
    let name: String = cell.trim().chars().map(plain).collect();
    let name = name.trim_matches('-');
    if name.is_empty() {
        UNPLACED.into()
    } else if name.starts_with(|c: char| c.is_ascii_digit()) {
        format!("crate-{name}")
    } else if RESERVED.contains(&name) || syn::parse_str::<syn::Ident>(&library(name)).is_err() {
        format!("{name}-crate")
    } else {
        name.into()
    }
}

/// What Rust calls a package.
fn library(package: &str) -> String {
    package.replace('-', "_")
}

/// The crates of the table that an item leads to, through free items only.
fn reach(nodes: &[Node], from: usize) -> BTreeSet<&str> {
    let (mut out, mut seen) = (BTreeSet::new(), BTreeSet::new());
    let mut work: Vec<usize> = nodes[from].uses.iter().copied().collect();
    while let Some(n) = work.pop() {
        if !seen.insert(n) {
            continue;
        }
        match &nodes[n].krate {
            Some(krate) => _ = out.insert(krate.as_str()),
            None => work.extend(&nodes[n].uses),
        }
    }
    out
}

/// All that a crate depends on. It is there itself only in a cycle.
fn below(edges: &Edges, from: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut work: Vec<&String> = edges.get(from).into_iter().flatten().collect();
    while let Some(krate) = work.pop() {
        if out.insert(krate.clone()) {
            work.extend(edges.get(krate).into_iter().flatten());
        }
    }
    out
}

/// The crate of each item, with no two crates that need each other.
fn assign(nodes: &[Node]) -> (Vec<String>, Vec<Merged>) {
    let mut fixed = Edges::new();
    for (n, node) in nodes.iter().enumerate() {
        if let Some(krate) = &node.krate {
            let to = reach(nodes, n).into_iter().filter(|to| to != krate);
            let edges = fixed.entry(krate.clone()).or_default();
            edges.extend(to.map(str::to_owned));
        }
    }
    let under: Edges = (fixed.keys())
        .map(|krate| (krate.clone(), below(&fixed, krate)))
        .collect();
    let home = |(n, node): (usize, &Node)| {
        if let Some(krate) = &node.krate {
            return krate.clone();
        }
        let to = reach(nodes, n);
        if to.is_empty() {
            return SHARED.to_owned();
        }
        // In a crate that needs all the others already, it adds nothing.
        let holds = |k: &&&str| to.iter().all(|t| t == *k || under[**k].contains(*t));
        let found = to.iter().find(holds).copied();
        found.unwrap_or(UNPLACED).to_owned()
    };
    let mut homes: Vec<String> = nodes.iter().enumerate().map(home).collect();

    let mut edges = Edges::new();
    let mut sizes = BTreeMap::<String, usize>::new();
    for (n, node) in nodes.iter().enumerate() {
        *sizes.entry(homes[n].clone()).or_default() += node.size;
        let to = node.uses.iter().map(|&to| &homes[to]);
        let to = to.filter(|to| **to != homes[n]).cloned();
        edges.entry(homes[n].clone()).or_default().extend(to);
    }
    let under: Edges = (edges.keys())
        .map(|krate| (krate.clone(), below(&edges, krate)))
        .collect();
    let mut merged = Vec::new();
    for (krate, down) in &under {
        // Every crate on a cycle with this one, itself too.
        let cycle: Vec<&String> = down.iter().filter(|k| under[*k].contains(krate)).collect();
        let Some(into) = cycle.iter().max_by_key(|k| (sizes[**k], Reverse(**k))) else {
            continue;
        };
        if *into == krate {
            continue;
        }
        // The first use that leads from one side to the other.
        let link = |from: &dyn Fn(&String) -> bool, to: &dyn Fn(&String) -> bool| {
            let mut all = nodes.iter().enumerate().filter(|(n, _)| from(&homes[*n]));
            let found = all.find_map(|(n, node)| {
                let to = node.uses.iter().find(|&&t| to(&homes[t]))?;
                Some((n, *to))
            });
            found.map_or(String::new(), |(a, b)| {
                format!(
                    "{}::{} -> {}::{}",
                    homes[a], nodes[a].name, homes[b], nodes[b].name
                )
            })
        };
        let mine = |k: &String| k == krate;
        let other = |k: &String| k != krate && cycle.contains(&k);
        merged.push(Merged {
            krate: krate.clone(),
            into: (*into).clone(),
            size: sizes[krate],
            uses: link(&mine, &other),
            used_by: link(&other, &mine),
        });
    }
    for home in &mut homes {
        if let Some(m) = merged.iter().find(|m| m.krate == *home) {
            home.clone_from(&m.into);
        }
    }
    (homes, merged)
}

/// The name of an item, and whether it is a type. A macro is `name!`.
pub(super) fn named(item: &Item) -> Option<(String, bool)> {
    Some(match item {
        Item::Struct(i) => (i.ident.to_string(), true),
        Item::Enum(i) => (i.ident.to_string(), true),
        Item::Union(i) => (i.ident.to_string(), true),
        Item::Trait(i) => (i.ident.to_string(), true),
        Item::Type(i) => (i.ident.to_string(), true),
        Item::Const(i) => (i.ident.to_string(), false),
        Item::Static(i) => (i.ident.to_string(), false),
        Item::Fn(i) => (i.sig.ident.to_string(), false),
        Item::Macro(i) => (format!("{}!", i.ident.as_ref()?), false),
        _ => return None,
    })
}

/// The path and name of each import. None for all that a path has.
pub(super) fn imports(
    tree: &UseTree,
    path: &[String],
    out: &mut Vec<(Vec<String>, Option<String>)>,
) -> Result<(), String> {
    match tree {
        UseTree::Path(p) => {
            let path = [path, &[p.ident.to_string()]].concat();
            imports(&p.tree, &path, out)?;
        }
        UseTree::Name(n) => out.push((path.to_vec(), Some(n.ident.to_string()))),
        UseTree::Glob(_) => out.push((path.to_vec(), None)),
        UseTree::Group(g) => {
            for tree in &g.items {
                imports(tree, path, out)?;
            }
        }
        _ => return Err(format!("cannot follow the import {}", text(tree))),
    }
    Ok(())
}

fn upper(name: &str) -> bool {
    name.starts_with(char::is_uppercase)
}

/// Variables of a function. One of them can hide an item.
#[derive(Default)]
struct Bound(BTreeSet<String>);

impl<'a> Visit<'a> for Bound {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        let name = p.ident.to_string();
        // A constant in a pattern reads the same as a variable.
        if !upper(&name) {
            self.0.insert(name);
        }
        visit::visit_pat_ident(self, p);
    }
}

/// The names in scope that an item uses.
struct Uses<'a> {
    known: &'a dyn Fn(&str) -> bool,
    /// Traits that some type has, and their methods. A call needs the trait.
    traits: &'a BTreeMap<String, BTreeSet<String>>,
    bound: BTreeSet<String>,
    found: BTreeSet<String>,
    /// It names another module by its path, which may be in another crate.
    stray: bool,
}

impl Uses<'_> {
    fn note(&mut self, name: &str) {
        self.stray |= matches!(name, "crate" | "super");
        if (self.known)(name) {
            self.found.insert(name.to_owned());
        }
    }

    fn method(&mut self, method: &str) {
        let traits = self.traits;
        for (name, _) in traits.iter().filter(|(_, all)| all.contains(method)) {
            self.note(name);
        }
    }

    fn tokens(&mut self, stream: TokenStream) {
        let all: Vec<_> = stream.into_iter().collect();
        for (n, token) in all.iter().enumerate() {
            let before = |back: usize| match n.checked_sub(back).map(|n| &all[n]) {
                Some(TokenTree::Punct(p)) => p.as_char(),
                _ => ' ',
            };
            match token {
                TokenTree::Group(g) => self.tokens(g.stream()),
                TokenTree::Ident(i) => {
                    let name = i.to_string();
                    let called = matches!(all.get(n + 1), Some(TokenTree::Group(g))
                        if g.delimiter() == proc_macro2::Delimiter::Parenthesis);
                    match (before(2), before(1)) {
                        (':', ':') => {}
                        (back, '.') if back != '.' => self.method(&name),
                        _ if called || !self.bound.contains(&name) => self.note(&name),
                        _ => {}
                    }
                }
                _ => {}
            }
        }
    }

    /// Look at one function with its own variables.
    fn within(&mut self, bound: Bound, look: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.bound, bound.0);
        look(self);
        self.bound = outer;
    }
}

impl<'a> Visit<'a> for Uses<'_> {
    fn visit_attribute(&mut self, _: &'a syn::Attribute) {}

    fn visit_vis_restricted(&mut self, _: &'a syn::VisRestricted) {}

    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        let mut bound = Bound::default();
        bound.visit_item_fn(f);
        self.within(bound, |s| visit::visit_item_fn(s, f));
    }

    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        let mut bound = Bound::default();
        bound.visit_impl_item_fn(f);
        self.within(bound, |s| visit::visit_impl_item_fn(s, f));
    }

    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        let mut bound = Bound::default();
        bound.visit_trait_item_fn(f);
        self.within(bound, |s| visit::visit_trait_item_fn(s, f));
    }

    fn visit_path(&mut self, p: &'a syn::Path) {
        if p.leading_colon.is_none()
            && let Some(first) = p.segments.first()
        {
            let name = first.ident.to_string();
            if p.segments.len() > 1 || !self.bound.contains(&name) {
                self.note(&name);
            }
        }
        visit::visit_path(self, p);
    }

    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        let name = p.ident.to_string();
        if upper(&name) {
            self.note(&name);
        }
        visit::visit_pat_ident(self, p);
    }

    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        // A variable of the same name is no function.
        if let Expr::Path(p) = &*c.func
            && let Some(name) = p.path.get_ident()
        {
            self.note(&name.to_string());
        }
        visit::visit_expr_call(self, c);
    }

    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        self.method(&m.method.to_string());
        visit::visit_expr_method_call(self, m);
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.tokens(m.tokens.clone());
    }
}

/// Another crate can use all of it.
fn public(item: &mut Item) {
    let fields = |all: &mut syn::Fields| {
        all.iter_mut().for_each(|f| f.vis = parse_quote!(pub));
    };
    match item {
        Item::Struct(i) => {
            i.vis = parse_quote!(pub);
            fields(&mut i.fields);
        }
        Item::Enum(i) => i.vis = parse_quote!(pub),
        Item::Union(i) => i.vis = parse_quote!(pub),
        Item::Trait(i) => i.vis = parse_quote!(pub),
        Item::Type(i) => i.vis = parse_quote!(pub),
        Item::Const(i) => i.vis = parse_quote!(pub),
        Item::Static(i) => i.vis = parse_quote!(pub),
        Item::Fn(i) => i.vis = parse_quote!(pub),
        Item::Impl(i) if i.trait_.is_none() => {
            for item in &mut i.items {
                match item {
                    ImplItem::Fn(f) => f.vis = parse_quote!(pub),
                    ImplItem::Const(c) => c.vis = parse_quote!(pub),
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// One file of the single crate.
#[derive(Default)]
struct File {
    /// Each item, what it belongs to and the names it uses.
    items: Vec<(Item, usize, BTreeSet<String>)>,
    /// What each name in the file stands for.
    scope: BTreeMap<String, usize>,
    /// Imports from outside the program: name, path.
    outside: BTreeMap<String, String>,
}

#[derive(Debug, Default)]
struct Workspace {
    /// Path and text.
    files: BTreeMap<String, String>,
    crates: BTreeSet<String>,
    /// The crate for a file and the type or free function in it.
    places: BTreeMap<(String, String), String>,
    refused_files: BTreeMap<String, String>,
    refused_items: BTreeMap<(String, String), String>,
    refused_methods: BTreeMap<(String, String, String), String>,
    refused_types: BTreeMap<String, String>,
}

/// `files` has the text of each file by its path below `src` without `.rs`,
/// `table` the crate of each type that has a row, `free` the crate of a free
/// function, by its file and name, if the tables say one.
fn workspace(
    files: &BTreeMap<String, String>,
    table: &BTreeMap<String, String>,
    free: &BTreeMap<(String, String), String>,
) -> Result<Workspace, String> {
    let mut parsed = Vec::new();
    let mut nodes = Vec::<Node>::new();
    let mut declared = BTreeMap::<(&str, String), usize>::new();
    let mut bad = BTreeMap::<usize, String>::new();
    let mut types = BTreeSet::new();
    let mut out = Workspace::default();
    for (path, source) in files {
        if !path
            .split('/')
            .all(|part| syn::parse_str::<syn::Ident>(part).is_ok())
        {
            out.refused_files
                .insert(path.clone(), format!("{path} is not a module path"));
            continue;
        }
        let file = match syn::parse_file(source) {
            Ok(file) => file,
            Err(error) => {
                out.refused_files
                    .insert(path.clone(), format!("cannot parse {path}: {error}"));
                continue;
            }
        };
        for (name, ty) in file.items.iter().filter_map(named) {
            let key = (path.as_str(), name.clone());
            if let Some(&node) = declared.get(&key) {
                bad.insert(node, format!("{path} declares {name} twice"));
                if ty {
                    types.insert(node);
                }
                continue;
            }
            declared.insert(key, nodes.len());
            if ty {
                types.insert(nodes.len());
            }
            let row = match ty {
                true => table.get(&name),
                false => free.get(&(path.clone(), name.clone())),
            };
            nodes.push(Node {
                krate: row.map(|cell| package(cell)),
                file: path.clone(),
                name,
                ..Default::default()
            });
        }
        parsed.push((path, file.items));
    }

    // A call of a method needs the trait, unless it is on a trait object.
    let mut traits = BTreeMap::<String, BTreeSet<String>>::new();
    let all = || parsed.iter().flat_map(|(_, items)| items);
    let had: BTreeSet<String> = all()
        .filter_map(|item| match item {
            Item::Impl(i) => Some(i.trait_.as_ref()?.0.segments.last()?.ident.to_string()),
            _ => None,
        })
        .collect();
    for item in all() {
        if let Item::Trait(t) = item
            && had.contains(&t.ident.to_string())
        {
            let methods = t.items.iter().filter_map(|i| match i {
                TraitItem::Fn(f) => Some(f.sig.ident.to_string()),
                _ => None,
            });
            traits.insert(t.ident.to_string(), methods.collect());
        }
    }

    let mut read = BTreeMap::<&str, File>::new();
    for (path, items) in parsed {
        let mut file = File::default();
        let mut taken = Vec::new();
        let mut missing = BTreeMap::new();
        let mut invalid = None;
        for item in &items {
            if let Item::Use(u) = item
                && let Err(why) = imports(&u.tree, &[], &mut taken)
            {
                invalid = Some(why);
                break;
            }
        }
        for (from, name) in taken {
            let inside = from.first().is_some_and(|first| first == "crate");
            match name {
                Some(name) if inside => {
                    let home = from[1..].join("/");
                    // A module can hand on the function of the same name.
                    let within = format!("{home}/{name}");
                    let to = declared.get(&(home.as_str(), name.clone()));
                    let to = to.or_else(|| declared.get(&(within.as_str(), name.clone())));
                    if let Some(&to) = to {
                        file.scope.insert(name, to);
                    } else {
                        let why = format!("{path}: {home} has no {name}");
                        missing.insert(name, why);
                    }
                }
                None if inside => {
                    let home = from[1..].join("/");
                    if let Some(why) = out.refused_files.get(&home) {
                        invalid = Some(format!("{path}: needs {home}: {why}"));
                        break;
                    }
                    if !files.contains_key(&home) {
                        invalid = Some(format!("{path}: no module {home} to import"));
                        break;
                    }
                    let all = declared.iter().filter(|((f, _), _)| *f == home);
                    file.scope.extend(all.map(|((_, n), &to)| (n.clone(), to)));
                }
                Some(name) => {
                    let whole = format!("{}::{name}", from.join("::"));
                    file.outside.insert(name, whole);
                }
                None => {
                    invalid = Some(format!("{path}: imports all of {}", from.join("::")));
                    break;
                }
            }
        }
        if let Some(why) = invalid {
            for (_, node) in declared.iter().filter(|((file, _), _)| *file == path) {
                bad.insert(*node, why.clone());
            }
            out.refused_files.insert(path.clone(), why);
            continue;
        }
        // Its own items come before what it imports.
        let own = declared.iter().filter(|((f, _), _)| f == path);
        file.scope.extend(own.map(|((_, n), &to)| (n.clone(), to)));

        for mut item in items {
            let last = |p: &syn::Path| p.segments.last().map(|s| s.ident.to_string());
            let of = |name: Option<String>| name.and_then(|n| file.scope.get(&n).copied());
            let node = match &item {
                Item::Use(_) => continue,
                Item::Impl(i) => {
                    let ty = of(super::whole::self_name(&i.self_ty));
                    let ty = ty.or_else(|| of(i.trait_.as_ref().and_then(|(t, _)| last(t))));
                    ty.or_else(|| of(super::whole::argument(i)))
                }
                Item::Macro(m) if m.ident.is_none() => {
                    of(last(&m.mac.path).map(|name| format!("{name}!")))
                }
                item => of(named(item).map(|(name, _)| name)),
            };
            let Some(node) = node else {
                if let Item::Impl(i) = &item
                    && let Some(owner) = super::whole::self_name(&i.self_ty)
                {
                    let why = format!("{path}: no declaration for {owner}");
                    for part in &i.items {
                        if let ImplItem::Fn(f) = part {
                            let key = (path.clone(), owner.clone(), f.sig.ident.to_string());
                            out.refused_methods.insert(key, why.clone());
                        }
                    }
                }
                continue;
            };
            let known = |name: &str| {
                file.scope.contains_key(name)
                    || file.outside.contains_key(name)
                    || missing.contains_key(name)
            };
            let scan = || Uses {
                known: &known,
                traits: &traits,
                bound: BTreeSet::new(),
                found: BTreeSet::new(),
                stray: false,
            };
            let problem = |uses: &Uses<'_>| {
                if uses.stray {
                    return Some(format!("{path}: names another module by its path"));
                }
                if missing.is_empty() {
                    return None;
                }
                uses.found
                    .iter()
                    .find_map(|name| missing.get(name))
                    .cloned()
            };
            let mut uses = scan();
            uses.visit_item(&item);
            if problem(&uses).is_some()
                && let Item::Impl(i) = &mut item
                && i.trait_.is_none()
            {
                let owner = super::whole::self_name(&i.self_ty);
                i.items.retain(|part| {
                    let (Some(owner), ImplItem::Fn(f)) = (&owner, part) else {
                        return true;
                    };
                    let mut uses = scan();
                    uses.visit_impl_item_fn(f);
                    let Some(why) = problem(&uses) else {
                        return true;
                    };
                    let key = (path.clone(), owner.clone(), f.sig.ident.to_string());
                    out.refused_methods.insert(key, why);
                    false
                });
                if i.items.is_empty() {
                    continue;
                }
                uses = scan();
                uses.visit_item(&item);
            }
            if let Some(why) = problem(&uses) {
                bad.entry(node).or_insert(why);
            }
            let found = uses.found;
            nodes[node].size += match &item {
                Item::Impl(i) => i.items.len(),
                _ => 1,
            };
            let to = found
                .iter()
                .filter_map(|name| file.scope.get(name).copied());
            nodes[node].uses.extend(to.filter(|&to| to != node));
            file.items.push((item, node, found));
        }
        read.insert(path, file);
    }

    if !bad.is_empty() {
        let mut used_by = BTreeMap::<usize, Vec<usize>>::new();
        for (n, node) in nodes.iter().enumerate() {
            for &to in &node.uses {
                used_by.entry(to).or_default().push(n);
            }
        }
        let mut pending: Vec<_> = bad.keys().copied().collect();
        while let Some(n) = pending.pop() {
            for &user in used_by.get(&n).into_iter().flatten() {
                if let std::collections::btree_map::Entry::Vacant(slot) = bad.entry(user) {
                    slot.insert(format!("needs refused declaration {}", nodes[n].name));
                    pending.push(user);
                }
            }
        }
        for file in read.values_mut() {
            file.items.retain(|(_, node, _)| !bad.contains_key(node));
        }
        for (n, why) in bad {
            let node = &mut nodes[n];
            out.refused_items
                .insert((node.file.clone(), node.name.clone()), why.clone());
            if types.contains(&n) {
                out.refused_types.insert(node.name.clone(), why);
            }
            node.krate = None;
            node.size = 0;
            node.uses.clear();
        }
    }

    let (homes, merged) = assign(&nodes);
    let mut texts = BTreeMap::<&str, BTreeMap<&str, String>>::new();
    let mut needs = Edges::new();
    let modules = |krate: &str| -> BTreeMap<String, BTreeSet<String>> {
        let mut below = BTreeMap::<String, BTreeSet<String>>::new();
        for (path, file) in &read {
            if !file.items.iter().any(|(_, node, _)| homes[*node] == krate) {
                continue;
            }
            let mut parent = String::new();
            for part in path.split('/') {
                (below.entry(parent.clone()).or_default()).insert(part.to_owned());
                let gap = if parent.is_empty() { "" } else { "/" };
                parent = format!("{parent}{gap}{part}");
            }
        }
        below
    };
    let all: BTreeSet<&str> = homes.iter().map(String::as_str).collect();
    let mut lists: BTreeMap<&str, _> = (all.into_iter())
        .map(|krate| (krate, modules(krate)))
        .collect();
    for (&path, file) in &read {
        let here: BTreeSet<&str> = (file.items.iter())
            .map(|(_, node, _)| homes[*node].as_str())
            .collect();
        for krate in here {
            let mine = |(_, node, _): &&(Item, usize, _)| homes[*node] == krate;
            let children = lists
                .get_mut(krate)
                .unwrap()
                .remove(path)
                .unwrap_or_default();
            let mut uses = BTreeMap::<String, BTreeSet<&str>>::new();
            let mut source = String::new();
            for name in file
                .items
                .iter()
                .filter(mine)
                .flat_map(|(_, _, found)| found)
            {
                let Some(&node) = file.scope.get(name) else {
                    _ = writeln!(source, "use {};", file.outside[name]);
                    continue;
                };
                let (home, from) = (&homes[node], &nodes[node].file);
                if home == krate && from == path {
                    continue;
                }
                let root = if home == krate {
                    "crate".to_owned()
                } else {
                    (needs.entry(krate.to_owned()).or_default()).insert(home.clone());
                    let name = library(home);
                    // Something here has the name of the crate too.
                    let hidden = file.scope.contains_key(&name) || children.contains(&name);
                    format!("{}{name}", if hidden { "::" } else { "" })
                };
                let from = format!("{root}::{}", from.replace('/', "::"));
                uses.entry(from).or_default().insert(name);
            }
            // Two items can need one import.
            let once: BTreeSet<&str> = source.lines().collect();
            let mut source: String = once.iter().map(|line| format!("{line}\n")).collect();
            for (from, names) in uses {
                let names: Vec<_> = names.into_iter().collect();
                _ = writeln!(source, "use {from}::{{{}}};", names.join(", "));
            }
            for child in &children {
                _ = writeln!(source, "pub mod {child};");
            }
            for (item, node, _) in file.items.iter().filter(mine) {
                let mut item = item.clone();
                public(&mut item);
                _ = writeln!(source, "{}\n", text(&item));
                let key = (path.to_owned(), nodes[*node].name.clone());
                out.places.insert(key, krate.to_owned());
            }
            (texts.entry(krate).or_default()).insert(path, layout::mark(&source));
        }
    }

    for (krate, files) in texts {
        out.crates.insert(krate.to_owned());
        let root = format!("crates/{krate}");
        for (path, source) in files {
            out.files.insert(format!("{root}/src/{path}.rs"), source);
        }
        for (path, children) in &lists[krate] {
            let list: String = (children.iter())
                .map(|name| format!("pub mod {name};\n"))
                .collect();
            let file = match path.as_str() {
                "" => format!("{root}/src/lib.rs"),
                path => format!("{root}/src/{path}/mod.rs"),
            };
            out.files.insert(file, list);
        }
        let mut cargo = format!(
            "[package]\nname = \"{krate}\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\n"
        );
        for to in needs.get(krate).into_iter().flatten() {
            _ = writeln!(cargo, "{to} = {{ path = \"../{to}\" }}");
        }
        out.files.insert(format!("{root}/Cargo.toml"), cargo);
    }
    // By name, so a crate that an earlier run left there is no member.
    let members: String = (out.crates.iter())
        .map(|krate| format!("    \"crates/{krate}\",\n"))
        .collect();
    out.files.insert(
        "Cargo.toml".into(),
        format!("[workspace]\nresolver = \"3\"\nmembers = [\n{members}]\nexclude = [\"replay\"]\n"),
    );
    let mut table = String::from("crate\tinto\titems\tuses\tused_by\n");
    for m in &merged {
        _ = writeln!(
            table,
            "{}\t{}\t{}\t{}\t{}",
            m.krate, m.into, m.size, m.uses, m.used_by
        );
    }
    out.files.insert("merged.tsv".into(), table);
    Ok(out)
}

/// Turn the single crate of a bound group into a workspace. Afterwards the
/// path of each function starts at the output directory.
pub fn split(export: &mut Export, binding: &Binding) -> Result<(), String> {
    let mut files = BTreeMap::new();
    let extra = std::mem::take(&mut export.extra);
    for (path, text) in extra {
        let file = path
            .strip_prefix("src/")
            .and_then(|p| p.strip_suffix(".rs"));
        match file {
            Some(file) => _ = files.insert(file.to_owned(), text),
            None => export.extra.push((path, text)),
        }
    }
    for f in export.functions.iter().filter(|f| !f.placed) {
        files.insert(f.file.trim_end_matches(".rs").to_owned(), f.source.clone());
    }
    let types = binding.owners.types.iter();
    let table = types
        .map(|(ty, owner)| (binding.tree.rename(ty), owner.krate.clone()))
        .collect();
    // Only the lifted ones have a crate of their own without a type.
    let free = (export.lifted.iter())
        .filter(|f| f.owner.is_empty() && !f.file.is_empty() && !f.krate.is_empty())
        .map(|f| {
            let file = f.file.trim_end_matches(".rs").to_owned();
            ((file, f.name.clone()), f.krate.clone())
        })
        .collect();
    let made = workspace(&files, &table, &free)?;
    let place = |file: &str, owner: &str, name: &str| {
        let module = file.trim_end_matches(".rs");
        if let Some(why) = made.refused_files.get(module) {
            return Err(why.clone());
        }
        if let Some(why) = made
            .refused_methods
            .get(&(module.into(), owner.into(), name.into()))
        {
            return Err(why.clone());
        }
        let of = if owner.is_empty() { name } else { owner };
        let key = (module.to_owned(), of.to_owned());
        if let Some(why) = made.refused_items.get(&key) {
            return Err(why.clone());
        }
        let krate = (made.places.get(&key)).ok_or_else(|| format!("{name} is in no crate"))?;
        Ok::<_, String>(format!("crates/{krate}/src/{file}"))
    };
    let whole = !export.lifted.is_empty();
    export.functions.retain_mut(|f| {
        let file = match place(&f.file, &f.owner, &f.name) {
            Ok(file) => file,
            Err(why) => {
                export.refused.insert(f.entry, why);
                return false;
            }
        };
        f.file = file;
        // A copy for each function is too much if the files have everything.
        if whole {
            f.source.clear();
        } else {
            f.source.clone_from(&made.files[&f.file]);
        }
        f.placed = true;
        true
    });
    for f in export.lifted.iter_mut().filter(|f| !f.file.is_empty()) {
        match place(&f.file, &f.owner, &f.name) {
            Ok(file) => f.file = file,
            Err(why) => {
                f.why = format!("{}. Cannot place the lifted body: {why}", f.why);
                f.file.clear();
                export.refused.insert(f.entry, f.why.clone());
            }
        }
    }
    for (name, why) in &made.refused_types {
        let prior = binding.tree.types.iter().find(|(_, (ty, _))| ty == name);
        let name = prior.map_or(name, |(old, _)| old);
        export.refused_types.insert(name.clone(), why.clone());
    }
    for (path, text) in &mut export.extra {
        // The replay has to run even if a lifted function does not compile.
        if path == "replay/Cargo.toml" && !whole {
            // A module of the replay can have the name of a crate.
            let crates = made.crates.iter().map(|k| {
                format!("clean-{k} = {{ package = \"{k}\", path = \"../crates/{k}\" }}\n")
            });
            let head = "[dependencies]\n";
            *text = text.replacen(head, &format!("{head}{}", crates.collect::<String>()), 1);
        }
    }
    export.extra.extend(made.files);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Name, crate in the table, size and uses of each.
    fn nodes(all: &[(&str, Option<&str>, usize, &[usize])]) -> Vec<Node> {
        let node = |&(name, krate, size, uses): &(&str, Option<&str>, usize, &[usize])| Node {
            name: name.into(),
            file: "all".into(),
            krate: krate.map(str::to_owned),
            size,
            uses: uses.iter().copied().collect(),
        };
        all.iter().map(node).collect()
    }

    #[test]
    fn a_cell_becomes_the_name_of_a_package() {
        assert_eq!(package("farm-tools"), "farm-tools");
        assert_eq!(package("Farm_Tools"), "farm-tools");
        assert_eq!(package(" "), "unplaced");
        assert_eq!(package("core"), "core-crate");
        assert_eq!(package("shared"), "shared-crate");
        assert_eq!(package("loop"), "loop-crate");
        assert_eq!(package("3d"), "crate-3d");
    }

    #[test]
    fn a_free_item_goes_where_it_adds_no_dependency() {
        let all = nodes(&[
            ("Barn", Some("barn"), 1, &[1]),
            ("Tool", Some("tools"), 1, &[]),
            ("Outside", None, 1, &[]),
            ("sharpen", None, 1, &[1, 2]),
            ("tidy", None, 1, &[0, 3]),
            ("Hen", Some("birds"), 1, &[]),
            ("feed", None, 1, &[5, 1]),
        ]);
        let (homes, merged) = assign(&all);
        // `barn` needs `tools` already. Nothing needs both `birds` and `tools`.
        assert_eq!(
            homes,
            [
                "barn", "tools", "shared", "tools", "barn", "birds", "unplaced"
            ]
        );
        assert!(merged.is_empty());
    }

    #[test]
    fn a_use_through_a_free_item_counts() {
        // `Barn` calls `feed`, which takes a `Hen` and a `Barn`.
        let all = nodes(&[
            ("Barn", Some("barn"), 1, &[1]),
            ("feed", None, 1, &[0, 2]),
            ("Hen", Some("birds"), 1, &[]),
        ]);
        let (homes, merged) = assign(&all);
        assert_eq!(homes, ["barn", "barn", "birds"]);
        assert!(merged.is_empty());
    }

    #[test]
    fn the_smaller_of_two_that_need_each_other_joins_the_larger() {
        let all = nodes(&[
            ("Barn", Some("barn"), 5, &[1]),
            ("Hen", Some("birds"), 2, &[0]),
            ("Tool", Some("tools"), 9, &[0]),
        ]);
        let (homes, merged) = assign(&all);
        assert_eq!(homes, ["barn", "barn", "tools"]);
        let want = Merged {
            krate: "birds".into(),
            into: "barn".into(),
            size: 2,
            uses: "birds::Hen -> barn::Barn".into(),
            used_by: "barn::Barn -> birds::Hen".into(),
        };
        assert_eq!(merged, [want]);
    }

    #[test]
    fn a_longer_cycle_becomes_one_crate() {
        let all = nodes(&[
            ("A", Some("a"), 1, &[1]),
            ("B", Some("b"), 1, &[2]),
            ("C", Some("c"), 1, &[0]),
        ]);
        let (homes, merged) = assign(&all);
        assert_eq!(homes, ["a", "a", "a"]);
        let from: Vec<_> = merged.iter().map(|m| m.krate.as_str()).collect();
        assert_eq!(from, ["b", "c"]);
    }

    const OWNERS: &str = r#"
/// Why a function stopped.
#[derive(Clone, Copy, Debug)]
pub enum Outside { Index }
pub trait At<T> { fn at(&self, index: usize) -> Result<&T, Outside>; }
impl<T> At<T> for [T] {
    fn at(&self, index: usize) -> Result<&T, Outside> { self.get(index).ok_or(Outside::Index) }
}
#[derive(Clone, Copy, Debug)]
pub struct Weight(pub f32);
impl Weight { fn sum(a: f32, b: f32) -> Self { Self(a + b) } }
macro_rules! adds { ($($t:ident $n:ident),*) => {$(
    impl std::ops::$t for Weight {
        type Output = Self;
        fn $n(self, other: Self) -> Self { Self::sum(self.0, other.0) }
    }
)*}; }
adds!(Add add);
pub const FULL: u32 = 12;
#[derive(Clone, Debug)]
pub struct Tool { wear: u32, }
#[derive(Clone, Debug)]
pub struct Barn { pub tools: [Tool; 4], pub hens: u32, }
#[derive(Clone, Debug)]
pub struct Hen { pub weight: Weight, }
#[derive(Clone, Debug)]
pub struct Cart { pub load: u32, }
pub struct Yard<'a> { pub barn: &'a mut Barn, pub hen: &'a Hen, }
"#;

    fn example() -> Workspace {
        let files = [
            ("owners", OWNERS),
            (
                "tools/wear",
                "use crate::owners::*;\nimpl Tool { pub fn wear(&self) -> u32 { self.wear } }",
            ),
            (
                "barn/count",
                "use crate::owners::*;\npub fn count(barn: &Barn, tools: u32) -> Result<u32, Outside> { let wear = barn.tools.at(tools as usize)?.wear(); Ok(match wear { FULL => 0, wear => wear + barn.hens }) }",
            ),
            (
                "yard/total",
                "use crate::owners::*;\nuse crate::barn::count;\nimpl Yard<'_> { pub fn total(&mut self) -> Result<u32, Outside> { self.barn.hens += 1; let more = self.hen.weight + Weight(1.0); Ok(count(self.barn, 0)? + more.0 as u32) } }",
            ),
        ];
        let table = [
            ("Tool", "tools"),
            ("Barn", "barn"),
            ("Hen", "birds"),
            ("Cart", ""),
        ];
        let own = |(a, b): (&str, &str)| (a.to_owned(), b.to_owned());
        let free = BTreeMap::new();
        workspace(&files.map(own).into(), &table.map(own).into(), &free).unwrap()
    }

    #[test]
    fn each_crate_has_its_types_and_names_what_it_takes() {
        let made = example();
        let crates: Vec<_> = made.crates.iter().map(String::as_str).collect();
        assert_eq!(crates, ["barn", "birds", "shared", "tools", "unplaced"]);
        let file = |path: &str| made.files[path].replace(' ', "");
        assert!(file("crates/tools/src/owners.rs").contains("pubwear:u32"));
        assert!(file("crates/unplaced/src/owners.rs").contains("pubstructCart"));
        let count = file("crates/barn/src/barn/count.rs");
        assert!(count.contains("usecrate::owners::{Barn};"), "{count}");
        assert!(
            count.contains("useshared::owners::{At,FULL,Outside};"),
            "{count}"
        );
        let cargo = &made.files["crates/barn/Cargo.toml"];
        let (_, needs) = cargo.split_once("[dependencies]\n").unwrap();
        assert_eq!(
            needs,
            "shared = { path = \"../shared\" }\ntools = { path = \"../tools\" }\n"
        );
        assert_eq!(
            made.files["crates/barn/src/lib.rs"],
            "pub mod barn;\npub mod owners;\n"
        );
        assert_eq!(
            made.files["crates/barn/src/barn/mod.rs"],
            "pub mod count;\n"
        );
        assert_eq!(
            made.places[&("yard/total".to_owned(), "Yard".to_owned())],
            "unplaced"
        );
        assert_eq!(made.files["merged.tsv"].lines().count(), 1);
    }

    #[test]
    fn a_module_with_the_name_of_a_crate_does_not_hide_it() {
        let files = [
            ("a", "use crate::a::tools::*;\npub struct A { pub t: Tool }"),
            ("a/tools", "pub struct Tool;\npub struct Rack;"),
        ];
        let table = [("A", "main"), ("Tool", "tools"), ("Rack", "main")];
        let own = |(a, b): (&str, &str)| (a.to_owned(), b.to_owned());
        let free = BTreeMap::new();
        let made = workspace(&files.map(own).into(), &table.map(own).into(), &free).unwrap();
        let a = made.files["crates/main/src/a.rs"].replace(' ', "");
        assert!(a.contains("use::tools::a::tools::{Tool};"), "{a}");
        assert!(a.contains("pubmodtools;"), "{a}");
    }

    #[test]
    fn a_bad_item_leaves_the_other_items_in_the_workspace() {
        let files = BTreeMap::from([
            ("broken".into(), "pub struct Broken {".into()),
            (
                "bench".into(),
                r#"
                use crate::broken::Broken;
                pub struct Bench;
                pub struct Twin;
                pub struct Twin;
                pub fn broken_input(_: Broken) {}
                pub fn twin_input(_: Twin) {}
                pub fn healthy() -> u32 { 4 }
                impl Bench {
                    pub fn qualified(&self) -> u32 { crate::bench::healthy() }
                    pub fn safe(&self) -> u32 { healthy() }
                }
            "#
                .into(),
            ),
        ]);
        let made = workspace(&files, &BTreeMap::new(), &BTreeMap::new()).unwrap();
        let output = &made.files["crates/shared/src/bench.rs"];
        assert!(
            output.contains("pub fn healthy") && output.contains("pub fn safe"),
            "{output}"
        );
        for gone in ["Broken", "Twin", "broken_input", "twin_input", "qualified"] {
            assert!(!output.contains(gone), "{output}");
        }
        assert!(made.refused_files.contains_key("broken"));
        assert!(made.refused_types.contains_key("Twin"));
        assert!(
            made.refused_items[&("bench".into(), "broken_input".into())].contains("has no Broken")
        );
        assert!(
            made.refused_items[&("bench".into(), "twin_input".into())]
                .contains("needs refused declaration Twin")
        );
        assert!(made.refused_methods.contains_key(&(
            "bench".into(),
            "Bench".into(),
            "qualified".into()
        )));
    }

    #[test]
    fn every_crate_compiles() {
        let made = example();
        let name = format!("oxidise-crates-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        let mut sources = Vec::new();
        for (path, source) in &made.files {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, source).unwrap();
            if path.extension().is_some_and(|e| e == "rs") {
                // As the command does it.
                let status = std::process::Command::new("rustfmt")
                    .args(["--edition", "2024"])
                    .arg(&path)
                    .status()
                    .unwrap();
                assert!(status.success(), "{}", path.display());
                sources.push(path);
            }
        }
        for path in sources {
            let text = std::fs::read_to_string(&path).unwrap();
            std::fs::write(&path, layout::space(&text)).unwrap();
        }
        for krate in &made.crates {
            let out = std::process::Command::new(env!("CARGO"))
                .args(["check", "--offline", "--quiet", "-p", krate])
                .env("CARGO_TARGET_DIR", root.join("target"))
                .current_dir(&root)
                .output()
                .unwrap();
            let errors = String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{krate}: {errors}");
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}
