//! Owners that go through a group of calls together.
//!
//! A function that needs many of them takes one context instead, a struct of
//! references that the outermost caller fills in once.

use super::own::{Answer, Owned};
use super::surface::{bare, path_name};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Stmt, parse_quote};

/// With this many owners or fewer, a function names each of them.
const FEW: usize = 3;
/// The input that holds the context.
pub(super) const NAME: &str = "context";

/// The references a group shares.
#[derive(Default)]
pub(super) struct Context {
    pub name: String,
    /// Owner input: field name, and type with its reference.
    pub fields: BTreeMap<String, (String, String)>,
}

impl Context {
    pub fn declare(&self) -> String {
        let mut out = format!(
            "/// The owners that the functions here work on together.\npub struct {}<'a> {{\n",
            self.name
        );
        for (field, ty) in self.fields.values() {
            _ = writeln!(out, "pub {field}: {},", ty.replacen('&', "&'a ", 1));
        }
        out + "}\n\n"
    }
}

/// The first word most owners share, as a type name.
fn shared(owners: &BTreeMap<String, String>) -> String {
    let mut count = BTreeMap::<&str, usize>::new();
    for name in owners.keys() {
        *count.entry(name.split('_').next().unwrap()).or_default() += 1;
    }
    let most = count.iter().max_by_key(|(_, n)| **n);
    most.filter(|(_, n)| **n > 1)
        .map(|(word, _)| (*word).to_owned())
        .unwrap_or_default()
}

fn uses(f: &Owned) -> bool {
    // The answer borrows from an owner of its own.
    f.owners > FEW
        && !matches!(f.answer, Answer::Object { .. })
        && f.inputs.iter().all(|(name, _)| name != NAME)
}

/// Give the functions that need many owners one context.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
) -> Option<Context> {
    let mut takes: BTreeSet<u32> = group
        .iter()
        .filter(|(_, f)| uses(f))
        .map(|(&id, _)| id)
        .collect();
    if takes.len() < 2 {
        return None;
    }
    let mut owners = BTreeMap::<String, String>::new();
    for id in &takes {
        let f = &group[id];
        for (name, ty) in &f.inputs[..f.owners] {
            let known = owners.entry(name.clone()).or_insert_with(|| ty.clone());
            if ty.starts_with("&mut") {
                known.clone_from(ty);
            }
        }
    }
    let word = shared(&owners);
    let short = |name: &str| {
        let rest = name.strip_prefix(&format!("{word}_")).unwrap_or(name);
        let free = !owners.contains_key(rest) || rest == name;
        let plain = syn::parse_str::<syn::Ident>(rest).is_ok();
        if free && plain { rest } else { name }.to_owned()
    };
    let context = Context {
        name: format!("{}Context", super::emit::camel_or_empty(&word)),
        fields: owners
            .iter()
            .map(|(name, ty)| (name.clone(), (short(name), ty.clone())))
            .collect(),
    };
    // Every caller of such a function has at least its owners.
    loop {
        let lost = takes.iter().copied().find(|id| {
            let f = &group[id];
            super::emit::callees(&f.block, symbols)
                .iter()
                .any(|to| takes.contains(to) && group[to].owners > f.owners)
        });
        let Some(id) = lost else { break };
        takes.remove(&id);
    }
    let counts: BTreeMap<u32, usize> = takes.iter().map(|id| (*id, group[id].owners)).collect();
    for id in &takes {
        let f = group.get_mut(id).unwrap();
        let names = f.inputs[..f.owners].iter().map(|(n, _)| n.clone());
        let mut fields = Fields {
            context: &context,
            names: names.collect(),
            counts: &counts,
            symbols,
        };
        fields.visit_block_mut(&mut f.block);
        f.context = true;
    }
    Some(context)
}

struct Fields<'a> {
    context: &'a Context,
    names: BTreeSet<String>,
    counts: &'a BTreeMap<u32, usize>,
    symbols: &'a BTreeMap<String, u32>,
}

impl VisitMut for Fields<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some(&owners) = callee(e, self.symbols).and_then(|id| self.counts.get(&id))
            && let Expr::Call(c) = e
        {
            let name = quote::format_ident!("{NAME}");
            let rest = c.args.iter().skip(owners).cloned();
            c.args = std::iter::once(parse_quote!(#name)).chain(rest).collect();
        }
        match path_name(e).filter(|n| self.names.contains(n)) {
            Some(name) => {
                let field = quote::format_ident!("{}", self.context.fields[&name].0);
                let context = quote::format_ident!("{NAME}");
                *e = parse_quote!(#context.#field);
            }
            None => visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// How the elements of a list are looked up by the low half of a word.
#[derive(Default)]
pub(super) struct Lookup {
    /// The half has a sign somewhere.
    signed: bool,
    reads: bool,
    changes: bool,
}

/// Lookups by owner and field.
pub(super) type Lookups = BTreeMap<(String, String), Lookup>;

/// `entries` as `entry`.
pub(super) fn singular(field: &str) -> Option<String> {
    let one = match field.strip_suffix("ies") {
        Some(stem) => format!("{stem}y"),
        None => field.strip_suffix('s')?.to_owned(),
    };
    (one.len() > 2 && !one.ends_with('s')).then_some(one)
}

/// `owner.entries.at(x as i16 as usize)?` as `owner.entry(x)?`, one way for
/// every place that finds an element by the low half of a word. An index with
/// the top bit of that half set is outside, as it is where the original takes
/// it for a negative number.
pub(super) fn lookups(
    group: &mut BTreeMap<u32, Owned>,
    word: impl Fn(&BTreeMap<String, String>, &Expr) -> bool,
) -> Lookups {
    struct Find<'a, F> {
        types: BTreeMap<String, String>,
        owners: BTreeMap<String, String>,
        word: &'a F,
        found: &'a mut Lookups,
    }
    impl<F: Fn(&BTreeMap<String, String>, &Expr) -> bool> VisitMut for Find<'_, F> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            let Expr::MethodCall(m) = e else { return };
            let changes = m.method == "at_mut";
            if m.method != "at" && !changes || m.args.len() != 1 {
                return;
            }
            let Expr::Field(field) = &*m.receiver else {
                return;
            };
            let (Some(root), syn::Member::Named(name)) = (path_name(&field.base), &field.member)
            else {
                return;
            };
            let Some(owner) = self.owners.get(&root) else {
                return;
            };
            let Some(one) = singular(&name.to_string()) else {
                return;
            };
            let Some((index, signed)) = half(&m.args[0]) else {
                return;
            };
            if !(self.word)(&self.types, index) {
                return;
            }
            let method = match changes {
                true => quote::format_ident!("{one}_mut"),
                false => quote::format_ident!("{one}"),
            };
            let key = (owner.clone(), name.to_string());
            let lookup = self.found.entry(key).or_default();
            lookup.signed |= signed;
            lookup.reads |= !changes;
            lookup.changes |= changes;
            let (base, index) = (&field.base, bare(index));
            *e = parse_quote!(#base.#method(#index));
        }
    }
    let mut found = Lookups::new();
    for f in group.values_mut() {
        let owners = f.inputs[..f.owners].iter().map(|(name, ty)| {
            let ty = ty.trim_start_matches('&').trim_start_matches("mut ");
            (name.clone(), ty.to_owned())
        });
        let mut find = Find {
            types: locals(f),
            owners: owners.collect(),
            word: &word,
            found: &mut found,
        };
        find.visit_block_mut(&mut f.block);
    }
    found
}

/// The types of places, inputs and variables.
fn locals(f: &Owned) -> BTreeMap<String, String> {
    use syn::visit::{self, Visit};
    struct Locals(BTreeMap<String, String>);
    impl<'a> Visit<'a> for Locals {
        fn visit_local(&mut self, l: &'a syn::Local) {
            visit::visit_local(self, l);
            if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                let ty = super::surface::type_of(&init.expr, &self.0);
                match ty {
                    Some(ty) => self.0.insert(p.ident.to_string(), ty),
                    None => self.0.remove(&p.ident.to_string()),
                };
            }
        }
    }
    let mut types = f.types.clone();
    types.extend(f.inputs.iter().cloned());
    let mut locals = Locals(types);
    locals.visit_block(&f.block);
    locals.0
}

/// `x as i16 as usize` and `x as u16 as usize`: x, and whether it is signed.
fn half(e: &Expr) -> Option<(&Expr, bool)> {
    let Expr::Cast(outer) = bare(e) else {
        return None;
    };
    let Expr::Cast(inner) = bare(&outer.expr) else {
        return None;
    };
    let ty = |t: &syn::Type| super::flow::text(t);
    match (ty(&outer.ty).as_str(), ty(&inner.ty).as_str()) {
        ("usize", "i16") => Some((&inner.expr, true)),
        ("usize", "u16") => Some((&inner.expr, false)),
        _ => None,
    }
}

/// The methods that [lookups] calls.
pub(super) fn methods(found: &Lookups, element: impl Fn(&str, &str) -> String) -> String {
    let mut out = String::new();
    for ((owner, field), lookup) in found {
        let one = singular(field).unwrap();
        let ty = element(owner, field);
        let index = match lookup.signed {
            true => "usize::try_from(index as i16).map_err(|_| Outside::Index)?",
            false => "usize::from(index as u16)",
        };
        let mut method = |name: String, by: &str, at: &str| {
            _ = writeln!(
                out,
                "impl {owner} {{\n/// Finds an element by the low half of a word.\npub fn {name}(&{by}self, index: u32) -> Result<&{by}{ty}, Outside> {{ self.{field}.{at}({index}) }}\n}}\n"
            );
        };
        if lookup.reads {
            method(one.clone(), "", "at");
        }
        if lookup.changes {
            method(format!("{one}_mut"), "mut ", "at_mut");
        }
    }
    out
}

/// Bind an element that a run of statements looks up again and again.
pub(super) fn once(f: &mut Owned) {
    struct Once {
        taken: BTreeSet<String>,
    }
    impl VisitMut for Once {
        fn visit_block_mut(&mut self, b: &mut syn::Block) {
            visit_mut::visit_block_mut(self, b);
            let mut at = 0;
            while at < b.stmts.len() {
                self.run(b, at);
                at += 1;
            }
        }
    }
    impl Once {
        /// The element that a statement writes a field of.
        fn target(s: &Stmt) -> Option<Expr> {
            let Stmt::Expr(Expr::Assign(a), _) = s else {
                return None;
            };
            element(&a.left).cloned()
        }

        fn run(&mut self, b: &mut syn::Block, at: usize) {
            let Some(to) = Self::target(&b.stmts[at]) else {
                return;
            };
            let key = super::flow::text(&to);
            let Expr::Try(t) = &to else { return };
            let Expr::MethodCall(m) = &*t.expr else {
                return;
            };
            let Some(field) = (match &*m.receiver {
                Expr::Field(f) => match &f.member {
                    syn::Member::Named(n) => singular(&n.to_string()),
                    syn::Member::Unnamed(_) => None,
                },
                _ => None,
            }) else {
                return;
            };
            // Up to the last use, as long as nothing else reads the owner.
            let owner = super::flow::text(&m.receiver);
            let index: Vec<String> = super::names::words(&m.args[0]);
            let mut end = at;
            for n in at..b.stmts.len() {
                let all = super::flow::text(&b.stmts[n]);
                let mine = all.matches(&key).count();
                let whole = all.matches(owner.split(" . ").next().unwrap()).count();
                let shared = owner.split(" . ").next().unwrap() == NAME;
                let others = all.matches(&owner).count() - mine;
                if others > 0 || !shared && whole > mine || all.contains(&format!("{NAME} ,")) {
                    break;
                }
                if matches!(&b.stmts[n], Stmt::Local(l)
                    if index.iter().any(|i| super::names::binds(&l.pat, i)))
                {
                    break;
                }
                if mine > 0 {
                    end = n;
                }
            }
            if end < at + 2 {
                return;
            }
            // The element takes over the name of its index if that ends here.
            let rest = b.stmts[at..].iter().map(super::flow::text);
            let rest = rest.collect::<String>().replace(&key, "");
            let over = path_name(&m.args[0]).as_deref() == Some(&field)
                && !rest.split(' ').any(|w| w == field);
            let mut name = field.clone();
            let mut n = 2;
            while !over && !self.taken.insert(name.clone()) {
                name = format!("{field}_{n}");
                n += 1;
            }
            let x = quote::format_ident!("{name}");
            struct Put<'a>(&'a str, &'a syn::Ident);
            impl VisitMut for Put<'_> {
                fn visit_expr_mut(&mut self, e: &mut Expr) {
                    if super::flow::text(e) == self.0 {
                        let x = self.1;
                        *e = parse_quote!(#x);
                    } else {
                        visit_mut::visit_expr_mut(self, e);
                    }
                }
            }
            for s in &mut b.stmts[at..=end] {
                Put(&key, &x).visit_stmt_mut(s);
            }
            b.stmts.insert(at, parse_quote!(let #x = #to;));
        }
    }
    /// `owner.list.at_mut(i)?` below the field that is written.
    fn element(e: &Expr) -> Option<&Expr> {
        match e {
            Expr::Try(t) => match &*t.expr {
                Expr::MethodCall(m) if m.method == "at_mut" => Some(e),
                _ => None,
            },
            Expr::Field(f) => element(&f.base),
            Expr::Index(i) => element(&i.expr),
            Expr::Paren(p) => element(&p.expr),
            _ => None,
        }
    }
    let taken = super::names::all(&f.block);
    let taken = taken
        .into_iter()
        .chain(f.inputs.iter().map(|(n, _)| n.clone()));
    Once {
        taken: taken.collect(),
    }
    .visit_block_mut(&mut f.block);
}
