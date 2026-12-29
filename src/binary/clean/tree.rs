//! Functions become methods of the types that hold what they change.
//!
//! What each function reads and writes says which type that is. A table can
//! name the methods and files, and group owners that go together into a view,
//! a struct of references.

// before-save
use super::closed::{Closed, LENT};
use super::emit::callees;
use super::flow::{names, text};
use super::own::{Answer, Owned, snake};
use super::surface::{bare, number, path_name};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Member};

/// Where a function goes: its file, the type it belongs to and its name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub file: String,
    pub owner: String,
    pub name: String,
}

/// Owners that are passed on together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    pub name: String,
    /// What a function calls it.
    pub input: String,
    /// Field and owner type.
    pub fields: Vec<(String, String)>,
}

/// Inputs that travel together, as one small struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bundle {
    pub name: String,
    /// What a function calls it.
    pub input: String,
    /// Field and the lifted input it stands for.
    pub fields: Vec<(String, String)>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tree {
    pub bundles: Vec<Bundle>,
    pub places: BTreeMap<u32, Place>,
    pub views: Vec<View>,
    /// New name and file of a type.
    pub types: BTreeMap<String, (String, String)>,
}

impl Tree {
    /// Columns `entry file owner name`, `view input field owner`,
    /// `type name file` and `struct input field parameter`.
    pub fn from_tsv(places: &str, views: &str, types: &str, bundles: &str) -> Result<Self, String> {
        fn rows<const N: usize>(file: &str, text: &str) -> Result<Vec<[String; N]>, String> {
            let row = |(n, line): (usize, &str)| {
                let all: Vec<_> = line.split('\t').take(N).map(str::to_owned).collect();
                all.try_into()
                    .map_err(|_| format!("{file} line {}: too few columns", n + 2))
            };
            text.lines().skip(1).enumerate().map(row).collect()
        }
        let mut out = Self::default();
        for [entry, file, owner, name] in rows("places.tsv", places)? {
            let entry = u32::from_str_radix(&entry, 16)
                .map_err(|_| format!("places.tsv: {entry} is not an entry"))?;
            out.places.insert(entry, Place { file, owner, name });
        }
        for [name, input, field, owner] in rows("views.tsv", views)? {
            let at = out.views.iter().position(|v| v.name == name);
            let at = at.unwrap_or_else(|| {
                out.views.push(View {
                    name,
                    input,
                    fields: Vec::new(),
                });
                out.views.len() - 1
            });
            out.views[at].fields.push((field, owner));
        }
        for [name, input, field, parameter] in rows("bundles.tsv", bundles)? {
            let at = out.bundles.iter().position(|v| v.name == name);
            let at = at.unwrap_or_else(|| {
                out.bundles.push(Bundle {
                    name,
                    input,
                    fields: Vec::new(),
                });
                out.bundles.len() - 1
            });
            out.bundles[at].fields.push((field, parameter));
        }
        for [ty, name, file] in rows("types.tsv", types)? {
            out.types.insert(ty, (name, file));
        }
        Ok(out)
    }

    pub fn is_empty(&self) -> bool {
        self.places.is_empty()
    }

    // end before-save
    fn renamed<'a>(&'a self, ty: &'a str) -> &'a str {
        self.types.get(ty).map_or(ty, |(name, _)| name)
    }

    /// Give the types in a finished text their new names.
    pub fn rename(&self, source: &str) -> String {
        let mut out = String::with_capacity(source.len());
        let mut rest = source;
        let part = |c: char| c.is_alphanumeric() || c == '_';
        while !rest.is_empty() {
            let end = rest.find(|c| !part(c)).unwrap_or(rest.len());
            out.push_str(self.renamed(&rest[..end]));
            rest = &rest[end..];
            let next = rest.find(part).unwrap_or(rest.len());
            out.push_str(&rest[..next]);
            rest = &rest[next..];
        }
        out
    }
}

/// Keep the boundaries of generated declarations even if one has unbalanced tokens.
#[derive(Clone, Default)]
pub(super) struct Declarations(Vec<(String, String)>);

impl Declarations {
    pub fn push(&mut self, name: &str, source: impl Into<String>) {
        self.0.push((name.to_owned(), source.into()));
    }

    pub fn extend(&mut self, other: Self) {
        self.0.extend(other.0);
    }

    pub fn source(&self) -> String {
        self.0.iter().map(|(_, source)| source.as_str()).collect()
    }

    pub fn contains(&self, word: &str) -> bool {
        self.0.iter().any(|(_, source)| source.contains(word))
    }

    pub fn retain(&mut self, refused: &BTreeMap<String, String>) {
        self.0.retain(|(name, _)| !refused.contains_key(name));
    }

    pub fn items(
        &mut self,
        tree: &Tree,
        refused: &mut BTreeMap<String, String>,
    ) -> Result<Vec<syn::Item>, String> {
        let source = self.source();
        if let Ok(file) = syn::parse_file(&source) {
            return Ok(file.items);
        }

        let mut items = Vec::new();
        for (name, source) in &self.0 {
            let parsed = syn::parse_file(source);
            match parsed {
                Ok(file) => items.push((name.clone(), file.items)),
                Err(error) if name.is_empty() => return Err(format!("the owners: {error}")),
                Err(error) => {
                    let name_in_file = tree.renamed(name);
                    let why = format!("cannot parse declaration for {name_in_file}: {error}");
                    refused.entry(name.clone()).or_insert(why);
                }
            }
        }
        // A field, variant or bound can need a declaration that was dropped.
        loop {
            let count = refused.len();
            for (name, items) in &items {
                if name.is_empty() || refused.contains_key(name) {
                    continue;
                }
                let needs = items.iter().find_map(|item| {
                    let source = text(item);
                    refused_name(&source, refused).map(str::to_owned)
                });
                if let Some(needs) = needs {
                    let needs = tree.renamed(&needs);
                    refused.insert(name.clone(), format!("needs refused declaration {needs}"));
                }
            }
            if refused.len() == count {
                break;
            }
        }
        self.retain(refused);
        Ok(items
            .into_iter()
            .filter(|(name, _)| !refused.contains_key(name))
            .flat_map(|(_, items)| items)
            .collect())
    }
}

pub(super) fn refused_name<'a>(
    source: &str,
    refused: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    use proc_macro2::{TokenStream, TokenTree};

    fn find(tokens: TokenStream, refused: &BTreeMap<String, String>) -> Option<&str> {
        tokens.into_iter().find_map(|token| match token {
            TokenTree::Group(group) => find(group.stream(), refused),
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                refused.get_key_value(&name).map(|(name, _)| name.as_str())
            }
            _ => None,
        })
    }

    match source.parse() {
        Ok(tokens) => find(tokens, refused),
        Err(_) => super::group::words(source)
            .into_iter()
            .find_map(|word| refused.get_key_value(word).map(|(name, _)| name.as_str())),
    }
}

/// Validate a finished function with the declarations it can still name.
fn function_error(
    source: &str,
    owner: &str,
    tree: &Tree,
    types: &BTreeMap<String, String>,
) -> Option<String> {
    if !types.is_empty()
        && let Some(name) = refused_name(source, types)
            .or_else(|| types.get_key_value(owner).map(|(name, _)| name.as_str()))
    {
        return Some(format!("needs refused declaration {}", tree.renamed(name)));
    }
    let source = if tree.types.is_empty() {
        std::borrow::Cow::Borrowed(source)
    } else {
        std::borrow::Cow::Owned(tree.rename(source))
    };
    syn::parse_str::<syn::ItemFn>(&source)
        .err()
        .map(|error| format!("cannot parse the finished function: {error}"))
}

/// What a function takes besides its own inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Head {
    /// An owner, by the name of its input.
    Owner(String),
    /// Several, by the number of the view.
    View(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Receiver {
    /// It belongs to a type without taking one.
    None,
    Head(usize),
    /// One of its own inputs.
    Input(usize),
}

/// The new form of one function.
#[derive(Clone, Debug)]
pub(super) struct Placed {
    pub place: Place,
    pub heads: Vec<Head>,
    pub receiver: Receiver,
    /// Name and type of each head.
    names: Vec<(String, String)>,
    /// Its inputs, and those that one struct stands for: name, type, field and
    /// input of each.
    own: Vec<String>,
    bundles: Vec<Bundle>,
}

impl Placed {
    /// The inputs in order, the receiver first as `self`.
    pub fn inputs(&self, f: &Owned) -> Vec<(String, String)> {
        let mut out = Vec::new();
        match self.receiver {
            Receiver::None => {}
            Receiver::Head(n) => out.push(("self".to_owned(), self.names[n].1.clone())),
            Receiver::Input(n) => out.push(("self".to_owned(), f.inputs[n].1.clone())),
        }
        let heads = self.names.iter().enumerate();
        out.extend(
            heads
                .filter(|(n, _)| self.receiver != Receiver::Head(*n))
                .map(|(_, input)| input.clone()),
        );
        let own = f.inputs.iter().enumerate().skip(f.owners);
        for (_, input) in own.filter(|(n, _)| self.receiver != Receiver::Input(*n)) {
            let bundle =
                (self.bundles.iter()).find(|b| b.fields.iter().any(|(_, p)| *p == input.0));
            let input = bundle.map_or_else(|| input.clone(), |b| (b.input.clone(), b.name.clone()));
            if !out.contains(&input) {
                out.push(input);
            }
        }
        out
    }

    /// A call of it with each owner written as `owner` says, and its own
    /// inputs as `args` has them.
    pub fn call(
        &self,
        view: impl Fn(usize) -> String,
        owner: impl Fn(&str) -> String,
        args: &[String],
    ) -> String {
        let head = |h: &Head| match h {
            Head::Owner(name) => owner(name),
            Head::View(n) => view(*n),
        };
        let receiver = match self.receiver {
            Receiver::None => None,
            Receiver::Head(n) => Some(head(&self.heads[n])),
            Receiver::Input(n) => Some(args[n].clone()),
        };
        let heads = self.heads.iter().enumerate();
        let heads = heads
            .filter(|(n, _)| self.receiver != Receiver::Head(*n))
            .map(|(_, h)| head(h));
        let mut all: Vec<_> = heads.collect();
        let mut seen = BTreeSet::new();
        for (n, a) in args.iter().enumerate() {
            if self.receiver == Receiver::Input(n) || a.is_empty() {
                continue;
            }
            let bundle =
                (self.bundles.iter()).find(|b| b.fields.iter().any(|(_, p)| *p == self.own[n]));
            match bundle {
                None => all.push(a.clone()),
                Some(b) if seen.insert(&b.name) => all.push(self.bundled(b, args)),
                Some(_) => {}
            }
        }
        let Place { owner, name, .. } = &self.place;
        match receiver {
            Some(e) => format!("({e}).{name}({})", all.join(", ")),
            None if owner.is_empty() => format!("{name}({})", all.join(", ")),
            None => format!("{owner}::{name}({})", all.join(", ")),
        }
    }
}

impl Placed {
    /// One struct with the values that the call has for its fields.
    fn bundled(&self, b: &Bundle, args: &[String]) -> String {
        let value = |input: &String| {
            let at = self.own.iter().position(|n| n == input);
            at.map_or("", |n| args[n].as_str()).replace(' ', "")
        };
        // The caller has it as one already.
        let whole = |(field, input): &(String, String)| {
            let value = value(input);
            value.strip_suffix(&format!(".{field}")).map(str::to_owned)
        };
        let first = whole(&b.fields[0]);
        if let Some(name) = &first
            && *name == b.input
            && b.fields.iter().all(|f| whole(f) == first)
        {
            return name.clone();
        }
        let fields = b.fields.iter().map(|(field, input)| {
            let at = self.own.iter().position(|n| n == input).unwrap();
            match args[at] == *field {
                true => field.clone(),
                false => format!("{field}: {}", args[at]),
            }
        });
        let fields: Vec<_> = fields.collect();
        format!("{} {{ {} }}", b.name, fields.join(", "))
    }
}

/// What a function touches, `Type.field`, itself and through what it calls.
#[derive(Clone, Default)]
struct Foot {
    reads: BTreeSet<String>,
    writes: BTreeSet<String>,
}

struct Touch<'a> {
    /// Type of each input that is a reference.
    types: BTreeMap<String, String>,
    symbols: &'a BTreeMap<String, u32>,
    foot: Foot,
}

impl Touch<'_> {
    /// The field of an input that a place lies in.
    fn field(&self, e: &Expr) -> Option<String> {
        match bare(e) {
            Expr::Field(f) => {
                let input = path_name(&f.base).or_else(|| super::own::given(&f.base));
                if let (Some(name), Member::Named(field)) = (input, &f.member)
                    && let Some(ty) = self.types.get(&name)
                {
                    return Some(format!("{ty}.{field}"));
                }
                self.field(&f.base)
            }
            Expr::Index(i) => self.field(&i.expr),
            Expr::Try(t) => self.field(&t.expr),
            Expr::Reference(r) => self.field(&r.expr),
            Expr::MethodCall(m) => self.field(&m.receiver),
            _ => None,
        }
    }

    fn write(&mut self, e: &Expr) {
        self.foot.writes.extend(self.field(e));
    }
}

impl<'a> Visit<'a> for Touch<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Assign(a) => {
                self.write(&a.left);
                // Setting a field does not read it.
                let mut place = &*a.left;
                while let Expr::Field(f) = place {
                    place = &f.base;
                }
                if let Expr::Path(_) = place {
                    return self.visit_expr(&a.right);
                }
            }
            Expr::Binary(b) if text(&b.op).ends_with('=') && text(&b.op).len() > 1 => {
                // `==`, `<=`, `>=` and `!=` compare.
                if !matches!(text(&b.op).as_str(), "==" | "<=" | ">=" | "!=") {
                    self.write(&b.left);
                }
            }
            Expr::Reference(r) if r.mutability.is_some() => self.write(&r.expr),
            Expr::MethodCall(m)
                if m.method == "at_mut"
                    || m.method == "select"
                    || m.method.to_string().ends_with("_mut") =>
            {
                self.write(&m.receiver);
            }
            Expr::Field(_) => self.foot.reads.extend(self.field(e)),
            _ => {}
        }
        if callee(e, self.symbols).is_some()
            && let Expr::Call(c) = e
        {
            // Handing on an owner is not a use of it.
            for a in &c.args {
                if path_name(a).is_none() {
                    self.visit_expr(a);
                }
            }
            return;
        }
        visit::visit_expr(self, e);
    }
}

/// The type that an input borrows, or may borrow.
fn inner(ty: &str) -> &str {
    let ty = ty
        .strip_prefix("Option<")
        .and_then(|ty| ty.strip_suffix('>'))
        .unwrap_or(ty);
    ty.trim_start_matches('&').trim_start_matches("mut ").trim()
}

/// A group with its functions in their places.
pub(super) struct Placement<'a> {
    pub tree: &'a Tree,
    closed: &'a Closed,
    pub placed: BTreeMap<u32, Placed>,
    /// Entries whose configured or shortened name was already in use.
    renamed: BTreeSet<u32>,
    /// Owner inputs of the group that something writes.
    changed: BTreeSet<String>,
    feet: BTreeMap<u32, Foot>,
    /// Without what the calls do.
    direct: BTreeMap<u32, Foot>,
    /// The type that what is written speaks for, and why.
    narrow: BTreeMap<u32, (String, String)>,
    /// Bundle type and the name and type of each field.
    bundles: BTreeMap<String, Vec<(String, String)>>,
    constants: FlagConstants,
}

/// Drop the words of a name that its type or file already says.
pub(super) fn short(name: &str, owner: &str, file: &str) -> String {
    let said: BTreeSet<String> = (snake(owner).split('_').chain(file.split(['_', '/'])))
        .map(str::to_owned)
        .collect();
    let words: Vec<_> = name.split('_').collect();
    let left: Vec<_> = (words.iter().copied())
        .filter(|w| !said.contains(*w) && !said.contains(&format!("{w}s")))
        .collect();
    let out = left.join("_");
    if syn::parse_str::<syn::Ident>(&out).is_ok() {
        out
    } else {
        name.to_owned()
    }
}

/// Claim a name in its scope, using the entry to distinguish a later one.
pub(super) fn distinct(entry: u32, name: &str, mut claim: impl FnMut(&str) -> bool) -> String {
    if claim(name) {
        return name.to_owned();
    }
    let suffix = format!("{}_{entry:08x}", name.trim_start_matches("r#"));
    if claim(&suffix) {
        return suffix;
    }
    (2..)
        .map(|n| format!("{suffix}_{n}"))
        .find(|name| claim(name))
        .unwrap()
}

/// Put every function of the group in its place.
pub(super) fn settle<'a>(
    tree: &'a Tree,
    closed: &'a Closed,
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    homes: &BTreeMap<u32, (String, String)>,
    declared: &BTreeSet<&str>,
) -> Result<Placement<'a>, String> {
    let lifted: BTreeSet<_> = group
        .values()
        .flat_map(|f| {
            f.inputs[f.owners..]
                .iter()
                .flat_map(move |(name, _)| lifted_inputs(f, name))
        })
        .collect();
    for b in &tree.bundles {
        for (field, parameter) in &b.fields {
            if !lifted.contains(parameter.as_str()) {
                return Err(format!(
                    "bundles.tsv row {}\t{}\t{field}\t{parameter}: no lifted input named {parameter}",
                    b.name, b.input
                ));
            }
        }
    }
    let calls: BTreeMap<u32, BTreeSet<u32>> = (group.iter())
        .map(|(&id, f)| (id, callees(&f.block, symbols)))
        .collect();
    let view_of: Vec<BTreeMap<String, String>> = (tree.views.iter())
        .map(|v| {
            let field = |(field, owner): &(String, String)| (snake(owner), field.clone());
            v.fields.iter().map(field).collect()
        })
        .collect();
    let owners = |f: &Owned| -> BTreeSet<String> {
        let all = f.inputs[..f.owners].iter();
        all.map(|(name, _)| name.clone()).collect()
    };

    // What each touches.
    let mut feet: BTreeMap<u32, Foot> = (group.iter())
        .map(|(&id, f)| {
            let types = f.inputs.iter().filter(|(_, ty)| ty.contains('&'));
            let mut touch = Touch {
                types: types.map(|(n, ty)| (n.clone(), inner(ty).into())).collect(),
                symbols,
                foot: Foot::default(),
            };
            touch.visit_block(&f.block);
            (id, touch.foot)
        })
        .collect();
    let direct = feet.clone();
    loop {
        let mut changed = false;
        for (&id, to) in &calls {
            let mut foot = feet[&id].clone();
            let size = foot.reads.len() + foot.writes.len();
            for to in to.iter().filter_map(|to| feet.get(to)) {
                foot.reads.extend(to.reads.iter().cloned());
                foot.writes.extend(to.writes.iter().cloned());
            }
            changed |= foot.reads.len() + foot.writes.len() != size;
            feet.insert(id, foot);
        }
        if !changed {
            break;
        }
    }

    // The narrowest type that holds everything written.
    let mut narrow = BTreeMap::new();
    for (&id, f) in group.iter() {
        let written: Vec<(&str, &str)> = (f.inputs.iter())
            .filter(|(_, ty)| ty.starts_with("&mut"))
            .map(|(name, ty)| (name.as_str(), inner(ty)))
            .collect();
        let found = match &written[..] {
            [] => (String::new(), "writes nothing it is given".to_owned()),
            // A slice or a plain number is no type that can hold a method.
            [(_, ty)] if !named_type(ty) => {
                (String::new(), format!("writes only {ty}, which holds no methods"))
            }
            [(_, ty)] => ((*ty).to_owned(), format!("writes only {ty}")),
            all => {
                let names: BTreeSet<_> = all.iter().map(|(name, _)| *name).collect();
                let holds = |v: &BTreeMap<String, String>| names.iter().all(|n| v.contains_key(*n));
                let list = all
                    .iter()
                    .map(|(_, ty)| *ty)
                    .collect::<Vec<_>>()
                    .join(" and ");
                match view_of.iter().position(holds) {
                    Some(n) => (tree.views[n].name.clone(), format!("writes {list}")),
                    None => (String::new(), format!("writes {list}, which no view holds")),
                }
            }
        };
        narrow.insert(id, found);
    }

    let mut places = BTreeMap::new();
    let mut taken = BTreeMap::<String, BTreeSet<String>>::new();
    let mut renamed = BTreeSet::new();
    for &id in group.keys() {
        let mut place = tree.places.get(&id).cloned().unwrap_or_else(|| {
            let (file, name) = homes[&id].clone();
            let owner = narrow[&id].0.clone();
            let name = short(&name, &owner, &file);
            Place { file, owner, name }
        });
        if syn::parse_str::<syn::Ident>(&place.name).is_err() {
            place.name.clone_from(&homes[&id].1);
        }
        // Free calls are resolved by name across the files. Methods share
        // their owner's scope, even when their impls go to different files.
        let names = taken.entry(tree.renamed(&place.owner).to_owned()).or_default();
        let name = distinct(id, &place.name, |name| {
            names.insert(name.trim_start_matches("r#").to_owned())
        });
        if place.name != name {
            renamed.insert(id);
            place.name = name;
        }
        places.insert(id, place);
    }

    // Views that a function or anything it calls needs.
    let mut takes: BTreeMap<u32, BTreeSet<usize>> = (group.iter())
        .map(|(&id, f)| {
            let own = owners(f);
            let single = |ty: &str| f.inputs[..f.owners].iter().any(|(_, t)| inner(t) == ty);
            let needs = |(n, v): (usize, &BTreeMap<String, String>)| {
                let shared = own.iter().filter(|o| v.contains_key(*o)).count();
                let mine = places[&id].owner == tree.views[n].name;
                // A method of one owner takes the others one by one.
                let one = single(&places[&id].owner)
                    && own
                        .iter()
                        .any(|o| *o == snake(&places[&id].owner) && v.contains_key(o));
                (mine || shared > 1 && !one).then_some(n)
            };
            (id, view_of.iter().enumerate().filter_map(needs).collect())
        })
        .collect();
    loop {
        let mut changed = false;
        for (id, to) in &calls {
            let more: BTreeSet<usize> = to
                .iter()
                .filter_map(|to| takes.get(to))
                .flatten()
                .copied()
                .collect();
            let mine = takes.get_mut(id).unwrap();
            let size = mine.len();
            mine.extend(more);
            changed |= mine.len() != size;
        }
        if !changed {
            break;
        }
    }

    let mut changed = BTreeSet::new();
    for f in group.values() {
        let written = f.inputs[..f.owners].iter();
        let written = written.filter(|(_, ty)| ty.starts_with("&mut"));
        changed.extend(written.map(|(name, _)| name.clone()));
    }
    let mut placed = BTreeMap::new();
    let mut paths = BTreeMap::new();
    let mut layouts = BTreeMap::new();
    let reserved: BTreeSet<_> = tree
        .bundles
        .iter()
        .map(|b| b.name.as_str())
        .chain(tree.views.iter().map(|v| v.name.as_str()))
        .chain(tree.types.values().map(|(name, _)| name.as_str()))
        .chain(places.values().map(|p| p.owner.as_str()))
        .chain(declared.iter().copied())
        .collect();
    let mut bundles: BTreeMap<u32, Vec<_>> = group
        .iter()
        .map(|(&id, f)| {
            let bound = tree.bundles.iter().filter_map(|b| bind_bundle(f, b));
            let bound = bound.map(|(b, fields)| {
                let wide = b
                    .fields
                    .iter()
                    .any(|(_, input)| f.wide_inputs.contains_key(input));
                (b, fields, wide)
            });
            (id, bound.collect())
        })
        .collect();
    // Keep the names that narrow layouts had before any words were joined.
    for wide in [false, true] {
        for bound in bundles.values_mut() {
            for (b, fields, _) in bound.iter_mut().filter(|(_, _, joined)| *joined == wide) {
                if declared.contains(b.name.as_str())
                    || layouts.get(&b.name).is_some_and(|known| known != &*fields)
                {
                    b.name = (2..)
                        .map(|n| format!("{}{n}", b.name))
                        .find(|name| {
                            !reserved.contains(name.as_str())
                                && layouts.get(name).is_none_or(|known| known == &*fields)
                        })
                        .unwrap();
                }
                layouts
                    .entry(b.name.clone())
                    .or_insert_with(|| std::mem::take(fields));
            }
        }
    }
    for (&id, f) in group.iter() {
        let place = places[&id].clone();
        let written = |name: &str| {
            let input = f.inputs.iter().find(|(n, _)| n == name);
            input.is_some_and(|(_, ty)| ty.starts_with("&mut"))
        };
        let mut heads = Vec::new();
        let mut list = Vec::new();
        for &n in &takes[&id] {
            let v = &tree.views[n];
            let by = if view_of[n].keys().any(|name| written(name)) {
                "&mut "
            } else {
                "&"
            };
            heads.push(Head::View(n));
            list.push((v.input.clone(), format!("{by}{}", v.name)));
        }
        for (name, ty) in &f.inputs[..f.owners] {
            if takes[&id].iter().any(|&n| view_of[n].contains_key(name)) {
                continue;
            }
            heads.push(Head::Owner(name.clone()));
            list.push((snake(tree.renamed(inner(ty))), ty.clone()));
        }
        // A local of the same name would hide it.
        for (name, _) in &mut list {
            let own = f.inputs[f.owners..].iter().any(|(n, _)| n == name);
            if own || names(&f.block, name) && !f.inputs.iter().any(|(n, _)| n == name) {
                name.push_str("_owner");
            }
        }
        let same = |(_, ty): &(String, String)| ty.starts_with('&') && inner(ty) == place.owner;
        let receiver = if let Some(n) = list.iter().position(same) {
            Receiver::Head(n)
        } else if let Some(n) = f.inputs[f.owners..].iter().position(same) {
            Receiver::Input(f.owners + n)
        } else {
            Receiver::None
        };
        let mut to = BTreeMap::<String, String>::new();
        let mut own = BTreeMap::new();
        for (n, head) in heads.iter().enumerate() {
            let name = match receiver == Receiver::Head(n) {
                true => "self".to_owned(),
                false => list[n].0.clone(),
            };
            match head {
                Head::Owner(owner) => _ = to.insert(owner.clone(), name),
                Head::View(v) => {
                    for (owner, field) in &view_of[*v] {
                        to.insert(owner.clone(), format!("{name}.{field}"));
                    }
                    own.insert(*v, name);
                }
            }
        }
        let bundles: Vec<_> = bundles
            .remove(&id)
            .unwrap()
            .into_iter()
            .map(|(b, _, _)| b)
            .collect();
        for b in &bundles {
            for (field, input) in &b.fields {
                to.insert(input.clone(), format!("{}.{field}", b.input));
            }
        }
        if let Receiver::Input(n) = receiver {
            to.insert(f.inputs[n].0.clone(), "self".into());
        }
        paths.insert(id, (to, own));
        placed.insert(
            id,
            Placed {
                place,
                heads,
                receiver,
                names: list,
                own: f.inputs.iter().map(|(n, _)| n.clone()).collect(),
                bundles,
            },
        );
    }
    let counts: BTreeMap<u32, usize> = group.iter().map(|(&id, f)| (id, f.owners)).collect();
    let types: BTreeMap<u32, Vec<String>> = (group.iter())
        .map(|(&id, f)| (id, f.inputs.iter().map(|(_, ty)| ty.clone()).collect()))
        .collect();
    let binding_names = group.values().flat_map(|f| {
        super::names::all(&f.block)
            .into_iter()
            .chain(f.inputs.iter().map(|(name, _)| name.clone()))
    });
    let mut constants = FlagConstants {
        taken: binding_names
            .chain(declared.iter().map(|name| (*name).to_owned()))
            .chain(placed.values().map(|p| p.place.name.clone()))
            .collect(),
        ..FlagConstants::default()
    };
    for (id, f) in group.iter_mut() {
        let (to, own) = &paths[id];
        let mut put = Put {
            symbols,
            placed: &placed,
            counts: &counts,
            to,
            own,
            types: &types,
            constants: &mut constants,
        };
        put.visit_block_mut(&mut f.block);
    }
    Ok(Placement {
        tree,
        closed,
        placed,
        renamed,
        changed,
        feet,
        direct,
        narrow,
        bundles: layouts,
        constants,
    })
}

pub(super) fn lifted_inputs<'a>(f: &'a Owned, name: &'a String) -> impl Iterator<Item = &'a str> {
    let words = f
        .wide_inputs
        .get(name)
        .map_or_else(|| std::slice::from_ref(name), |pair| &pair[..]);
    words
        .iter()
        .filter_map(move |word| f.lifted_inputs.get(word).map(String::as_str))
}

/// Resolve the configured inputs to what the function now takes.
fn bind_bundle(f: &Owned, bundle: &Bundle) -> Option<(Bundle, Vec<(String, String)>)> {
    let inputs = &f.inputs[f.owners..];
    let mut bound = Bundle {
        fields: Vec::new(),
        ..bundle.clone()
    };
    let mut fields = Vec::new();
    for (field, parameter) in &bundle.fields {
        let (name, ty) = inputs
            .iter()
            .find(|(name, _)| lifted_inputs(f, name).any(|lifted| lifted == parameter.as_str()))?;
        let mut field = field.clone();
        if let Some(words) = f.wide_inputs.get(name) {
            if bound.fields.iter().any(|(_, input)| input == name) {
                continue;
            }
            let configured = |word: &str| {
                let lifted = f.lifted_inputs.get(word)?;
                bundle
                    .fields
                    .iter()
                    .find(|(_, input)| input == lifted)
                    .map(|(field, _)| field.as_str())
            };
            if let (Some(low), Some(high)) = (configured(&words[0]), configured(&words[1])) {
                let stem = super::wide::stem(low, high)
                    .filter(|stem| syn::parse_str::<syn::Ident>(stem).is_ok())
                    .unwrap_or(name);
                let taken = |field: &str| {
                    bundle.fields.iter().any(|(other, input)| {
                        other == field
                            && !lifted_inputs(f, name).any(|lifted| lifted == input.as_str())
                    }) || bound.fields.iter().any(|(f, _)| f == field)
                };
                field = stem.to_owned();
                let mut n = 2;
                while taken(&field) {
                    field = format!("{stem}_{n}");
                    n += 1;
                }
            }
        }
        bound.fields.push((field.clone(), name.clone()));
        fields.push((field, ty.clone()));
    }
    let replaced = f.wide_inputs.contains_key(&bundle.input)
        && bound.fields.iter().any(|(_, input)| *input == bundle.input);
    let free = !inputs.iter().any(|(name, _)| *name == bundle.input) && !hides(&f.block, &bound);
    (replaced || free).then_some((bound, fields))
}

/// Whether a local of its name would hide a struct that is still needed. One
/// that comes after the last use of the fields does not.
fn hides(block: &syn::Block, b: &Bundle) -> bool {
    let Some(at) = block.stmts.iter().position(|s| names(s, &b.input)) else {
        return false;
    };
    let binds = matches!(&block.stmts[at], syn::Stmt::Local(l)
        if matches!(&l.pat, syn::Pat::Ident(p) if p.ident == b.input));
    let needed = |s: &syn::Stmt| b.fields.iter().any(|(_, input)| names(s, input));
    !binds || block.stmts[at + 1..].iter().any(needed)
}

#[derive(Default)]
struct FlagConstants {
    names: BTreeMap<(String, String), String>,
    taken: BTreeSet<String>,
}

impl FlagConstants {
    fn zero(&mut self, parameter: &str, ty: &str) -> String {
        let taken = &mut self.taken;
        self.names
            .entry((parameter.to_owned(), ty.to_owned()))
            .or_insert_with(|| {
                let stem = format!("NO_{}", parameter.to_uppercase());
                super::names::free(&stem, taken, &BTreeSet::new())
            })
            .clone()
    }
}

struct Put<'a> {
    types: &'a BTreeMap<u32, Vec<String>>,
    constants: &'a mut FlagConstants,
    symbols: &'a BTreeMap<String, u32>,
    placed: &'a BTreeMap<u32, Placed>,
    /// Owners among the inputs of each function.
    counts: &'a BTreeMap<u32, usize>,
    /// Where this function finds each owner, and what it calls each view.
    to: &'a BTreeMap<String, String>,
    own: &'a BTreeMap<usize, String>,
}

impl VisitMut for Put<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let to = callee(e, self.symbols)
            .and_then(|id| Some((self.placed.get(&id)?, self.counts[&id], id)));
        if let Some((placed, owners, id)) = to
            && let Expr::Call(c) = e
        {
            let args = c.args.iter_mut().enumerate().map(|(n, a)| {
                if n < owners {
                    return String::new();
                }
                self.visit_expr_mut(a);
                // No flag at all reads better than a zero.
                if placed.own[n].ends_with("flags") && number(a) == Some(0) {
                    return self.constants.zero(&placed.own[n], &self.types[&id][n]);
                }
                text(a)
            });
            let args: Vec<_> = args.collect();
            let source = placed.call(
                |n| self.own[&n].clone(),
                |name| self.to.get(name).cloned().unwrap_or_else(|| name.into()),
                &args,
            );
            let mut call: Expr = syn::parse_str(&source).expect("a call of a placed function");
            if let Expr::MethodCall(m) = &mut call {
                *m.receiver = plain(&m.receiver);
            }
            *e = call;
            return;
        }
        if let Expr::Path(_) = e
            && let Some(to) = path_name(e).and_then(|n| self.to.get(&n))
        {
            *e = syn::parse_str(to).expect("a path to an owner");
            return;
        }
        visit_mut::visit_expr_mut(self, e);
    }

    /// `S { list }` needs the name of the field once the value has another.
    fn visit_field_value_mut(&mut self, f: &mut syn::FieldValue) {
        visit_mut::visit_field_value_mut(self, f);
        if f.colon_token.is_none() {
            f.colon_token = Some(Default::default());
        }
    }
}

/// A receiver needs no parentheses around a path or a chain of calls.
fn plain(e: &Expr) -> Expr {
    match e {
        Expr::Paren(p)
            if matches!(
                &*p.expr,
                Expr::Path(_) | Expr::Field(_) | Expr::MethodCall(_) | Expr::Call(_) | Expr::Try(_)
            ) =>
        {
            (*p.expr).clone()
        }
        // A call borrows its receiver by itself.
        Expr::Paren(p) if let Expr::Reference(r) = &*p.expr => plain(&r.expr),
        e => e.clone(),
    }
}

impl Placement<'_> {
    /// The views as structs of references.
    pub fn declare(&self) -> Declarations {
        let mut declarations = Declarations::default();
        for v in self.views() {
            let mut out = String::new();
            let lives = if self.holds(v) { "'a, 't" } else { "'a" };
            _ = writeln!(out, "pub struct {}<{lives}> {{", v.name);
            for (field, owner) in &v.fields {
                let by = if self.changed.contains(&snake(owner)) {
                    "&'a mut"
                } else if self.holds(v) && self.closed.is_lender(owner) {
                    "&'t"
                } else {
                    "&'a"
                };
                let owner = self.closed.with_life(owner, LENT);
                _ = writeln!(out, "pub {field}: {by} {owner},");
            }
            out.push_str("}\n\n");
            declarations.push(&v.name, out);
        }
        for (name, fields) in &self.bundles {
            let mut out = String::new();
            _ = writeln!(
                out,
                "#[derive(Clone, Copy, Debug)]\npub struct {name} {{"
            );
            for (field, ty) in fields {
                _ = writeln!(out, "pub {field}: {ty},");
            }
            out.push_str("}\n\n");
            declarations.push(name, out);
        }
        for ((_, ty), name) in &self.constants.names {
            declarations.push(name, format!("pub const {name}: {ty} = 0;\n"));
        }
        declarations
    }

    /// Whether something in a view borrows from a list.
    fn holds(&self, v: &View) -> bool {
        let mut owners = v.fields.iter().map(|(_, owner)| owner);
        owners.any(|owner| self.closed.holders.contains(owner))
    }

    fn views(&self) -> impl Iterator<Item = &View> {
        self.tree.views.iter().enumerate().filter_map(|(n, v)| {
            let used = |p: &Placed| p.heads.contains(&Head::View(n));
            self.placed.values().any(used).then_some(v)
        })
    }

    /// Types that hold a method but nothing else declares.
    pub fn missing(&self, declared: &BTreeSet<&str>) -> Declarations {
        let owners: BTreeSet<_> = (self.placed.values())
            .map(|p| p.place.owner.as_str())
            .collect();
        let lost = owners.into_iter().filter(|o| {
            !o.is_empty() && !declared.contains(o) && !self.tree.views.iter().any(|v| v.name == **o)
        });
        let mut declarations = Declarations::default();
        for owner in lost {
            declarations.push(owner, format!("pub struct {owner};\n\n"));
        }
        declarations
    }

    /// Whether some function of the program changes this owner, so that the
    /// replay borrows it for that.
    pub fn changes(&self, owner: &str) -> bool {
        self.changed.contains(owner)
    }

    /// `w.owner` for the replay, where `w` holds every owner.
    pub fn world_call(&self, id: u32, f: &Owned, args: &[String]) -> String {
        let placed = &self.placed[&id];
        let by = |name: &str| {
            if self.changed.contains(name) {
                "&mut "
            } else {
                "&"
            }
        };
        let world = |name: &str| match self.closed.lends(name) {
            true => format!("lend(&w.{name})"),
            false => format!("{}w.{name}", by(name)),
        };
        let view = |n: usize| {
            let v = &self.tree.views[n];
            let fields = v.fields.iter().map(|(field, owner)| {
                format!("{field}: {}", world(&snake(owner)))
            });
            let fields: Vec<_> = fields.collect();
            format!("&mut {} {{ {} }}", v.name, fields.join(", "))
        };
        let mut all = vec![String::new(); f.owners];
        all.extend(args.iter().cloned());
        placed.call(view, world, &all)
    }

    /// The first line of a function in its place.
    pub fn signature(&self, id: u32, f: &Owned, plain: &str) -> String {
        let placed = &self.placed[&id];
        let root = match &f.answer {
            Answer::Object { root, .. } if root != LENT => Some(root.as_str()),
            _ => None,
        };
        let own = placed.receiver;
        let roots = |head: &Head| matches!(head, Head::Owner(name) if Some(name.as_str()) == root);
        let from_self = match own {
            Receiver::Head(n) => roots(&placed.heads[n]),
            _ => false,
        };
        let arrow = plain.split_once(") ->").map_or("", |(_, arrow)| arrow);
        let arrow = if from_self {
            arrow.replace("&'a ", "&")
        } else {
            arrow.to_owned()
        };
        let arrow = if arrow.is_empty() {
            String::new()
        } else {
            format!(" ->{arrow}")
        };
        let inputs = placed.inputs(f).into_iter().map(|(name, ty)| {
            if name == "self" {
                return if ty.starts_with("&mut") {
                    "&mut self"
                } else {
                    "&self"
                }
                .to_owned();
            }
            let same = |r: &str| ty.starts_with('&') && snake(inner(&ty)) == r;
            let life = !from_self && root.is_some_and(same);
            let ty = if life {
                ty.replacen('&', "&'a ", 1)
            } else {
                ty
            };
            super::own::parameter(&name, &ty)
        });
        let inputs: Vec<_> = inputs.collect();
        let life = if root.is_some() && !from_self {
            "<'a>"
        } else {
            ""
        };
        let head = format!(
            "pub fn {}{life}({}){arrow}",
            placed.place.name,
            inputs.join(", ")
        );
        let owner = &placed.place.owner;
        let view = self.tree.views.iter().find(|v| v.name == *owner);
        let within = view.is_some_and(|v| self.holds(v)) || self.closed.holders.contains(owner);
        self.closed.signature(&head, within)
    }

    /// Whether the type of a function is a view, whose name takes a lifetime.
    fn head(&self, owner: &str, functions: &str) -> String {
        let named = functions.contains("&'t ") || functions.contains("<'t>");
        let (lives, life) = if named { ("<'t>", "'t") } else { ("", "'_") };
        let view = self.tree.views.iter().find(|v| v.name == owner);
        match view {
            Some(v) if self.holds(v) => format!("impl{lives} {owner}<'_, {life}>"),
            Some(_) => format!("impl {owner}<'_>"),
            None if self.closed.holders.contains(owner) => format!("impl{lives} {owner}<{life}>"),
            None => format!("impl {owner}"),
        }
    }

    /// A method in a block of its own, or a plain function.
    pub fn wrap(&self, id: u32, function: &str) -> String {
        let owner = &self.placed[&id].place.owner;
        if owner.is_empty() {
            return function.to_owned();
        }
        format!("{} {{ {function} }}\n", self.head(owner, function))
    }

    /// The files of the group. `functions` has the text of each function,
    /// `owners` the types.
    pub fn files(
        &self,
        functions: &mut BTreeMap<u32, String>,
        owners: &mut Declarations,
        types: &mut BTreeMap<String, String>,
        refused: &mut BTreeMap<u32, String>,
        links: &BTreeMap<u32, BTreeSet<u32>>,
    ) -> Result<Vec<(String, String)>, String> {
        let items = owners.items(self.tree, types)?;
        if !types.is_empty() {
            functions.retain(|id, source| {
                let owner = &self.placed[id].place.owner;
                let Some(why) = function_error(source, owner, self.tree, types) else {
                    return true;
                };
                refused.insert(*id, why);
                false
            });
            super::group::refuse_callers(functions, links, refused);
        }
        let mut files = BTreeMap::<String, String>::new();
        let mut homes = BTreeMap::<String, String>::new();
        let by_type: BTreeMap<&str, &str> = (self.placed.values())
            .map(|p| (p.place.owner.as_str(), p.place.file.as_str()))
            .collect();
        for item in &items {
            let name = match item {
                syn::Item::Struct(s) => s.ident.to_string(),
                syn::Item::Enum(s) => s.ident.to_string(),
                syn::Item::Trait(s) => s.ident.to_string(),
                syn::Item::Const(s) => s.ident.to_string(),
                syn::Item::Type(s) => s.ident.to_string(),
                syn::Item::Fn(s) => s.sig.ident.to_string(),
                syn::Item::Impl(i) => {
                    // An impl goes where its type is.
                    let of = match &*i.self_ty {
                        syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
                        _ => None,
                    };
                    let file = of.and_then(|of| homes.get(&of).cloned());
                    let file = file.unwrap_or_else(|| "owners".into());
                    _ = writeln!(files.entry(file).or_default(), "{}\n", text(item));
                    continue;
                }
                _ => String::new(),
            };
            let table = self.tree.types.get(&name).map(|(_, file)| file.as_str());
            let file = table
                .filter(|f| !f.is_empty())
                .or_else(|| by_type.get(name.as_str()).copied());
            let file = file.unwrap_or("owners").to_owned();
            _ = writeln!(files.entry(file.clone()).or_default(), "{}\n", text(item));
            homes.insert(name, file);
        }
        // The methods of one type stay together, in the order of the program.
        let mut blocks = BTreeMap::<(String, String), String>::new();
        for (id, source) in functions.iter() {
            let Place { file, owner, name } = &self.placed[id].place;
            if owner.is_empty() {
                homes.insert(name.clone(), file.clone());
            }
            let block = blocks.entry((file.clone(), owner.clone())).or_default();
            _ = writeln!(block, "{source}\n");
        }
        for ((file, owner), source) in blocks {
            let out = files.entry(file).or_default();
            match owner.is_empty() {
                true => out.push_str(&source),
                false => _ = writeln!(out, "{} {{ {source} }}\n", self.head(&owner, &source)),
            }
        }
        // Each file names what it takes from the others.
        let mut out = Vec::new();
        for (file, source) in &files {
            let words: BTreeSet<_> = super::group::words(source).into_iter().collect();
            let mut uses = BTreeMap::<&str, BTreeSet<String>>::new();
            for (name, home) in &homes {
                let mine = words.contains(name.as_str())
                    || name == "At" && (source.contains(". at (") || source.contains(". at_mut ("));
                if home != file && mine && !name.is_empty() {
                    uses.entry(home)
                        .or_default()
                        .insert(self.tree.renamed(name).to_owned());
                }
            }
            let uses: String = (uses.into_iter())
                .map(|(home, names)| {
                    let names: Vec<_> = names.into_iter().collect();
                    let path = home.replace('/', "::");
                    format!("use crate::{path}::{{{}}};\n", names.join(", "))
                })
                .collect();
            out.push((
                format!("src/{file}.rs"),
                format!("{uses}\n{}", self.tree.rename(source)),
            ));
        }
        Ok(out)
    }

    /// Columns `entry name reads writes writes_in_calls narrowest placed agrees
    /// why`, and how
    /// many methods had to stay on a type that holds several owners.
    pub fn footprint(&self, homes: &BTreeMap<u32, (String, String)>) -> String {
        let mut out = String::from(
            "entry\tname\treads\twrites\twrites_in_calls\tnarrowest\tplaced\tagrees\twhy\n",
        );
        for (id, p) in &self.placed {
            let list = |all: &BTreeSet<String>| all.iter().cloned().collect::<Vec<_>>().join(",");
            let (foot, (narrow, why)) = (&self.feet[id], &self.narrow[id]);
            let own = &self.direct[id];
            let below = foot.writes.difference(&own.writes).cloned().collect();
            // One that writes nothing has no say.
            let agrees = why.starts_with("writes nothing") || *narrow == p.place.owner;
            _ = writeln!(
                out,
                "{id:08x}\t{}\t{}\t{}\t{}\t{narrow}\t{}\t{}\t{why}",
                homes[id].1,
                list(&foot.reads),
                list(&own.writes),
                list(&below),
                p.place.owner,
                u8::from(agrees),
            );
        }
        self.tree.rename(&out)
    }

    /// Columns `entry old path`.
    pub fn aliases(&self, homes: &BTreeMap<u32, (String, String)>) -> String {
        let mut out = String::from("entry\told\tpath\n");
        for (id, p) in &self.placed {
            let (module, old) = &homes[id];
            let Place { file, owner, name } = &p.place;
            let file = file.replace('/', "::");
            let owner = self.tree.renamed(owner);
            let sep = if owner.is_empty() { "" } else { "::" };
            _ = writeln!(out, "{id:08x}\t{module}::{old}\t{file}::{owner}{sep}{name}");
        }
        out
    }
}

/// Names that say nothing, which some evidence should replace. Columns
/// `entry function name`.
pub(super) fn unnamed(
    group: &BTreeMap<u32, Owned>,
    placement: &Placement<'_>,
) -> String {
    struct Empty(BTreeSet<String>);
    impl<'a> Visit<'a> for Empty {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            self.add(&p.ident.to_string());
        }
    }
    impl Empty {
        fn add(&mut self, name: &str) {
            let word = name.trim_end_matches(|c: char| c.is_ascii_digit());
            let word = word.trim_end_matches('_');
            let empty = [
                "result",
                "flag",
                "argument",
                "arg",
                "value",
                "condition",
                "selected",
            ];
            if empty.contains(&word) {
                self.0.insert(name.to_owned());
            }
        }
    }
    let mut out = String::from("entry\tfunction\tname\n");
    for (id, f) in group {
        let function = &placement.placed[id].place.name;
        let mut empty = Empty(BTreeSet::new());
        f.inputs.iter().for_each(|(name, _)| empty.add(name));
        empty.visit_block(&f.block);
        if placement.renamed.contains(id) {
            empty.0.insert(function.clone());
        }
        for name in empty.0 {
            _ = writeln!(out, "{id:08x}\t{function}\t{name}");
        }
    }
    out
}

/// Whether `ty` is the name of a struct, as `NetworkSession` is and `[u32]`
/// and `u32` are not.
fn named_type(ty: &str) -> bool {
    ty.starts_with(|c: char| c.is_ascii_uppercase())
        && ty.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    #[test]
    fn sse_arithmetic_keeps_its_operators_with_their_type() {
        let tree = Tree::default();
        let closed = Closed::default();
        let mut group = [(1, example("fn weigh() {}", &[]))].into();
        let homes = [(1, ("scales".into(), "weigh".into()))].into();
        let placed = settle(
            &tree,
            &closed,
            &mut group,
            &BTreeMap::new(),
            &homes,
            &BTreeSet::new(),
        )
        .unwrap();
        let mut owners = Declarations::default();
        owners.push("SseFloat", super::super::floats::DECLARED);
        let files: BTreeMap<_, _> = placed
            .files(
                &mut [(
                    1,
                    "pub fn weigh(x: f32) -> f32 { (SseFloat(x) * SseFloat(2.0)).0 }".into(),
                )]
                .into(),
                &mut owners,
                &mut BTreeMap::new(),
                &mut BTreeMap::new(),
                &BTreeMap::new(),
            )
            .unwrap()
            .into_iter()
            .collect();
        let scales = files["src/scales.rs"].replace(char::is_whitespace, "");
        assert!(scales.contains("usecrate::owners::{SseFloat};"), "{scales}");
        let owners = files["src/owners.rs"].replace(char::is_whitespace, "");
        for op in ["Add", "Sub", "Mul", "Div"] {
            assert!(
                owners.contains(&format!("implstd::ops::{op}forSseFloat")),
                "{owners}"
            );
        }
    }

    #[test]
    fn a_bad_declaration_refuses_its_users_and_leaves_other_items_in_the_file() {
        let tree = Tree::from_tsv(
            "entry\tfile\towner\tname\n2\toven\tFlue\topen\n",
            "",
            "type\tname\tfile\nFlue\tOvenFlue\toven\nHearth\tHearth\toven\nTray\tTray\toven\n",
            "",
        )
        .unwrap();
        let homes = ["inspect", "open", "read", "weigh", "bad"]
            .map(|name| ("oven".to_owned(), name.to_owned()));
        let homes: BTreeMap<_, _> = (1..=5).zip(homes).collect();
        let mut group = homes
            .keys()
            .map(|&id| (id, example("fn f() {}", &[])))
            .collect();
        let closed = Closed::default();
        let placed = settle(
            &tree,
            &closed,
            &mut group,
            &BTreeMap::new(),
            &homes,
            &BTreeSet::new(),
        )
        .unwrap();
        let mut owners = Declarations::default();
        owners.push("Flue", "pub struct Flue { gas: [u8; }\n");
        owners.push("Hearth", "pub struct Hearth { flue: Flue }\n");
        owners.push("Tray", "pub struct Tray;\n");
        let mut functions = [
            (1, "pub fn inspect(hearth: &Hearth) {}"),
            (2, "pub fn open(&self) {}"),
            (3, "pub fn read() { inspect(); }"),
            (4, "pub fn weigh(tray: &Tray) {}"),
            (5, "pub fn bad( {}"),
        ]
        .map(|(id, source)| (id, source.to_owned()))
        .into();
        let links = [
            (1, BTreeSet::new()),
            (2, BTreeSet::new()),
            (3, BTreeSet::from([1])),
            (4, BTreeSet::new()),
            (5, BTreeSet::new()),
        ]
        .into();
        let mut types = BTreeMap::new();
        let mut refused = BTreeMap::new();
        let files = placed
            .files(
                &mut functions,
                &mut owners,
                &mut types,
                &mut refused,
                &links,
            )
            .unwrap();

        assert_eq!(files.len(), 1);
        assert_eq!(files[0].0, "src/oven.rs");
        let source = &files[0].1;
        syn::parse_file(source).unwrap();
        assert!(
            source.contains("struct Tray") && source.contains("fn weigh"),
            "{source}"
        );
        assert!(
            !source.contains("Hearth") && !source.contains("Flue"),
            "{source}"
        );
        assert_eq!(functions.keys().copied().collect::<Vec<_>>(), [4]);
        assert!(types["Flue"].contains("OvenFlue"));
        assert!(types["Hearth"].contains("OvenFlue"));
        assert!(refused[&1].contains("Hearth"));
        assert!(refused[&2].contains("OvenFlue"));
        assert!(refused[&3].contains("00000001"));
        assert!(refused[&5].contains("cannot parse"));
    }

    #[test]
    fn a_later_local_does_not_hide_a_struct() {
        let b = Bundle {
            name: "Filter".into(),
            input: "levels".into(),
            fields: vec![("allowed".into(), "allowed_levels".into())],
        };
        let hides = |source: &str| hides(&syn::parse_str(source).unwrap(), &b);
        assert!(!hides(
            "{ let levels = mask & allowed_levels; item.levels = levels; }"
        ));
        assert!(hides("{ let levels = 1; f(levels, allowed_levels); }"));
        assert!(hides(
            "{ if a { let levels = 1; f(levels); } f(allowed_levels); }"
        ));
    }

    #[test]
    fn either_old_word_can_select_the_wide_bundle_field() {
        for word in ["serial_low", "serial_high"] {
            let filter = Bundle {
                name: "Filter".into(),
                input: "serial".into(),
                fields: vec![("item".into(), word.into()), ("tag".into(), "tag".into())],
            };
            let tree = Tree {
                bundles: vec![filter],
                ..Tree::default()
            };
            let mut wide = example(
                "fn select(serial: u64, tag: u32) { use_it(serial, tag); }",
                &[],
            );
            wide.wide_inputs
                .insert("serial".into(), ["serial_low".into(), "serial_high".into()]);
            wide.lifted_inputs.extend([
                ("serial_low".into(), "serial_low".into()),
                ("serial_high".into(), "serial_high".into()),
            ]);
            let narrow = example(
                &format!("fn mask({word}: u32, tag: u32) {{ mask_it({word}, tag); }}"),
                &[],
            );
            let caller = example(
                "fn caller(serial: u64, tag: u32) { select(serial, tag); }",
                &[],
            );
            let mut group = [(1, wide), (2, narrow), (3, caller)].into();
            let homes = [(1, "select"), (2, "mask"), (3, "caller")]
                .map(|(id, name)| (id, ("pocket".into(), name.into())))
                .into();
            let symbols = [
                ("select".into(), 1),
                ("mask".into(), 2),
                ("caller".into(), 3),
            ]
            .into();
            let closed = Closed::default();
            let placed = settle(
                &tree,
                &closed,
                &mut group,
                &symbols,
                &homes,
                &BTreeSet::new(),
            )
            .unwrap();
            let body = |id| text(&group[&id].block).replace(' ', "");
            assert_eq!(body(1), "{use_it(serial.item,serial.tag);}");
            assert_eq!(body(3), "{select(Filter2{item:serial,tag});}");
            assert_eq!(
                placed.signature(2, &group[&2], "pub fn mask()"),
                "pub fn mask(serial: Filter)"
            );
            let declarations = placed.declare();
            assert!(declarations.contains("pub struct Filter {\npub item: u32,"));
            assert!(declarations.contains("pub struct Filter2 {\npub item: u64,"));
        }
    }

    #[test]
    fn a_bundle_field_for_both_words_uses_their_shared_stem() {
        let mut f = example("fn select(serial: u64) { use_it(serial); }", &[]);
        f.wide_inputs
            .insert("serial".into(), ["lo".into(), "hi".into()]);
        f.lifted_inputs
            .extend([("lo".into(), "arg_1".into()), ("hi".into(), "arg_2".into())]);
        let halves: [(String, String); 2] = [
            ("ticket_low".into(), "arg_1".into()),
            ("ticket_high".into(), "arg_2".into()),
        ];
        for fields in [halves.clone(), [halves[1].clone(), halves[0].clone()]] {
            let bundle = Bundle {
                name: "Filter".into(),
                input: "selection".into(),
                fields: fields.into(),
            };
            let (bound, fields) = bind_bundle(&f, &bundle).unwrap();
            assert_eq!(bound.fields, [("ticket".to_owned(), "serial".to_owned())]);
            assert_eq!(fields, [("ticket".to_owned(), "u64".to_owned())]);
        }
    }

    const ADD: &str = "fn add(tag_table: &TagTable, faces: &mut Faces, list: &mut List, kind: u32) { faces.model.select(kind); list.count = tag_table.size; }";
    const SUBMIT: &str = "fn submit(faces: &mut Faces, lists: &mut Lists, tag_table: &TagTable, n: u32) { let list = lists.headers.at_mut(n as usize)?; add(tag_table, faces, list, n)?; Ok(()) }";

    fn tree() -> Tree {
        Tree::from_tsv(
            "entry\tfile\towner\tname\n00000001\tdraw/list\tList\tadd\n00000002\tdraw/list\tLists\tsubmit\n",
            "view\tinput\tfield\towner\nPaints\tpaints\ttags\tTagTable\nPaints\tpaints\tfaces\tFaces\n",
            "type\tname\tfile\nLists\tDrawLists\tdraw/list\n",
            "",
        )
        .unwrap()
    }

    fn placed(tree: &Tree) -> (BTreeMap<u32, Owned>, Placement<'_>) {
        let symbols = [("add".to_owned(), 1), ("store".to_owned(), 2)].into();
        let mut group: BTreeMap<u32, Owned> =
            [(1, example(ADD, &[])), (2, example(SUBMIT, &[]))].into();
        group.get_mut(&1).unwrap().owners = 2;
        group.get_mut(&2).unwrap().owners = 3;
        let homes = [(1, "add"), (2, "store")]
            .map(|(id, name)| (id, ("draw".to_owned(), name.to_owned())))
            .into();
        let closed = Box::leak(Box::default());
        let placement = settle(
            tree,
            &*closed,
            &mut group,
            &symbols,
            &homes,
            &BTreeSet::new(),
        )
        .unwrap();
        (group, placement)
    }

    #[test]
    fn a_function_becomes_a_method_of_what_it_changes() {
        let tree = tree();
        let (group, placement) = placed(&tree);
        let body = |id: u32| text(&group[&id].block).replace(' ', "");
        assert_eq!(
            body(1),
            "{paints.faces.model.select(kind);self.count=paints.tags.size;}"
        );
        let want = "letlist=self.headers.at_mut(nasusize)?;list.add(paints,n)?;Ok(())";
        assert!(body(2).contains(want), "{}", body(2));
        assert_eq!(
            placement.signature(1, &group[&1], "pub fn add()"),
            "pub fn add(&mut self, paints: &mut Paints, kind: u32)"
        );
        assert!(
            placement
                .declare()
                .source()
                .contains("pub tags: &'a TagTable,")
        );
        assert!(
            placement
                .declare()
                .source()
                .contains("pub faces: &'a mut Faces,")
        );
        let call = placement.world_call(2, &group[&2], &["3".into()]);
        let call = tree.rename(&call).replace(' ', "");
        assert_eq!(
            call,
            "(&mutw.lists).submit(&mutPaints{tags:&w.tag_table,faces:&mutw.faces},3)"
        );
    }

    #[test]
    fn values_that_travel_together_are_one() {
        let mut tree = tree();
        tree.bundles = vec![Bundle {
            name: "Layers".into(),
            input: "levels".into(),
            fields: vec![
                ("all".into(), "arg_1".into()),
                ("more".into(), "arg_3".into()),
            ],
        }];
        let symbols = [
            ("put".to_owned(), 1),
            ("f".to_owned(), 2),
            ("g".to_owned(), 3),
        ]
        .into();
        let put = "fn put(a: u32, k: u8, b: u32, draw_flags: u8) { h(a | b, k); }";
        let f = "fn f(a: u32, b: u32) { put(a, 1, b, 0); }";
        let g = "fn g(n: u32) { put(n, 1, 0, 4); }";
        let mut group: BTreeMap<u32, Owned> = [
            (1, example(put, &[])),
            (2, example(f, &[])),
            (3, example(g, &[])),
        ]
        .into();
        for id in [1, 2] {
            group
                .get_mut(&id)
                .unwrap()
                .lifted_inputs
                .extend([("a".into(), "arg_1".into()), ("b".into(), "arg_3".into())]);
        }
        let homes = [1, 2, 3]
            .map(|id| (id, ("m".to_owned(), format!("f{id}"))))
            .into();
        let closed = Closed::default();
        let placement = settle(
            &tree,
            &closed,
            &mut group,
            &symbols,
            &homes,
            &BTreeSet::new(),
        )
        .unwrap();
        let body = |id: u32| text(&group[&id].block).replace(' ', "");
        assert_eq!(body(1), "{h(levels.all|levels.more,k);}");
        assert!(body(2).contains("(levels,1,NO_DRAW_FLAGS)"), "{}", body(2));
        assert!(
            body(3).contains("(Layers{all:n,more:0},1,4)"),
            "{}",
            body(3)
        );
        let declared = placement.declare().source();
        assert!(
            declared.contains("pub struct Layers {\npub all: u32,"),
            "{declared}"
        );
        assert!(
            declared.contains("pub const NO_DRAW_FLAGS: u8 = 0;"),
            "{declared}"
        );
    }

    #[test]
    fn a_bundle_row_must_name_a_lifted_input() {
        let tree = Tree {
            bundles: vec![Bundle {
                name: "Filter".into(),
                input: "selection".into(),
                fields: vec![("limit".into(), "missing".into())],
            }],
            ..Tree::default()
        };
        let mut group: BTreeMap<_, _> = [(1, example("fn select(missing: u32) {}", &[]))].into();
        group
            .get_mut(&1)
            .unwrap()
            .lifted_inputs
            .insert("missing".into(), "arg_1".into());
        let why = settle(
            &tree,
            &Closed::default(),
            &mut group,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeSet::new(),
        )
        .err()
        .unwrap();
        assert!(
            why.contains("bundles.tsv row Filter\tselection\tlimit\tmissing"),
            "{why}"
        );
    }

    #[test]
    fn equal_flag_names_of_distinct_types_get_distinct_constants() {
        let mut group = [
            (1, example("fn first(draw_flags: u8) {}", &[])),
            (2, example("fn second(draw_flags: u16) {}", &[])),
            (
                3,
                example("fn call() { first(0); second(0); first(0); }", &[]),
            ),
        ]
        .into();
        let symbols = [
            ("first".into(), 1),
            ("second".into(), 2),
            ("call".into(), 3),
        ]
        .into();
        let homes = [(1, "first"), (2, "second"), (3, "call")]
            .map(|(id, name)| (id, ("draw".into(), name.into())))
            .into();
        let tree = Tree::default();
        let closed = Closed::default();
        let placed = settle(
            &tree,
            &closed,
            &mut group,
            &symbols,
            &homes,
            &BTreeSet::new(),
        )
        .unwrap();
        let declarations = placed.declare().source();
        assert!(
            declarations.contains("pub const NO_DRAW_FLAGS: u8 = 0;"),
            "{declarations}"
        );
        assert!(
            declarations.contains("pub const NO_DRAW_FLAGS_2: u16 = 0;"),
            "{declarations}"
        );
        assert_eq!(
            text(&group[&3].block).replace(' ', ""),
            "{first(NO_DRAW_FLAGS);second(NO_DRAW_FLAGS_2);first(NO_DRAW_FLAGS);}",
        );
    }

    #[test]
    fn the_footprint_says_where_the_table_disagrees() {
        let tree = tree();
        let (_, placement) = placed(&tree);
        let homes = [(1, "add"), (2, "store")]
            .map(|(id, name)| (id, ("draw".to_owned(), name.to_owned())))
            .into();
        let table = placement.footprint(&homes);
        let add: Vec<_> = table.lines().nth(1).unwrap().split('\t').collect();
        assert_eq!(add[2], "Faces.model,TagTable.size");
        assert_eq!(add[3], "Faces.model,List.count");
        assert_eq!((add[6], add[7]), ("List", "0"), "{table}");
        assert!(add[8].contains("Faces and List"), "{table}");
        let submit: Vec<_> = table.lines().nth(2).unwrap().split('\t').collect();
        assert_eq!(
            (submit[3], submit[4]),
            ("DrawLists.headers", "Faces.model,List.count")
        );
        let aliases = placement.aliases(&homes);
        assert!(aliases.contains("draw::store\tdraw::list::DrawLists::submit"));
    }

    #[test]
    fn a_name_drops_what_its_type_says() {
        assert_eq!(short("store_geometry", "StoreQueue", "store"), "geometry");
        assert_eq!(short("add_triangle", "TriangleList", "draw"), "add");
        assert_eq!(short("add", "Add", "add"), "add");
    }

    #[test]
    fn a_new_name_replaces_whole_words_only() {
        assert_eq!(
            tree().rename("Lists ListsX x.Lists"),
            "DrawLists ListsX x.DrawLists"
        );
    }
}
