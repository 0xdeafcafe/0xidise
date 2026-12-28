//! Words that only find an element of one list, that say which object
//! something means, or that are the address of a function, as a type of their
//! own.
//!
//! A word is such a handle if it reaches a lookup, or is stored in, compared
//! with or passed to something that does. It is a callback if the address of a
//! known function reaches it. Everywhere else its number is read
//! out again, so the change is one of types and never of values.
//!
//! A field that leads to an object of another owner gives its type to what it
//! is stored in, compared with or passed to in the same way. See
//! [links](super::own) for how a function gets at the object.

use super::context::{Lookups, locals, singular};
use super::own::Owned;
use super::surface::{bare, number, path_name};
use super::words::callee;
use crate::binary::methods::Declared as Methods;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Stmt, parse_quote};

/// Hands the declared methods of an object their handles whole.
pub(super) fn arguments(group: &mut BTreeMap<u32, Owned>, methods: &Methods, known: &Handles) {
    struct Whole<'a> {
        declared: &'a Methods,
        types: BTreeSet<&'a String>,
        other: BTreeMap<&'a str, &'a [(String, String)]>,
    }
    impl VisitMut for Whole<'_> {
        fn visit_expr_method_call_mut(&mut self, m: &mut syn::ExprMethodCall) {
            visit_mut::visit_expr_method_call_mut(self, m);
            let all = match super::virtuals::entry(m) {
                Some(key) => self.declared.get(&key).map(|m| m.parameters.as_slice()),
                None => self.other.get(m.method.to_string().as_str()).copied(),
            };
            let Some(all) = all else {
                return;
            };
            for (arg, (_, ty)) in m.args.iter_mut().zip(all) {
                if !self.types.contains(ty) {
                    continue;
                }
                let inner = match bare(arg) {
                    Expr::Field(f) if matches!(&f.member, syn::Member::Unnamed(i) if i.index == 0) => {
                        Some((*f.base).clone())
                    }
                    _ => None,
                };
                *arg = inner.unwrap_or_else(|| {
                    let ty = syn::Ident::new(ty, proc_macro2::Span::call_site());
                    parse_quote!(#ty(#arg))
                });
            }
        }
    }
    let types: BTreeSet<_> = known.lists.values().collect();
    let all = methods.values().filter(|m| !m.parameters.is_empty());
    let all = all.filter(|m| m.parameters.iter().all(|(_, ty)| types.contains(ty)));
    let other = all
        .map(|m| (m.name.as_str(), m.parameters.as_slice()))
        .collect();
    let mut whole = Whole {
        declared: methods,
        types,
        other,
    };
    for f in group.values_mut() {
        whole.visit_block_mut(&mut f.block);
    }
}

#[derive(Default)]
pub(super) struct Handles {
    /// Handle type of each looked up list, by owner and field.
    pub lists: BTreeMap<(String, String), String>,
    /// Handle type of the fields that hold one, whatever type has them.
    pub fields: BTreeMap<String, String>,
    /// Handle types for objects that something else owns, and their types.
    objects: BTreeMap<String, String>,
    /// Those with a place that tests for no element.
    none: BTreeSet<String>,
    /// Functions of the program that something points at: address and name.
    callbacks: BTreeMap<u32, String>,
}

/// A word that is the address of a function.
const CALLBACK: &str = "Callback";

impl Handles {
    pub fn is(&self, ty: &str) -> bool {
        self.types().contains(ty)
    }

    /// Every type here.
    pub fn types(&self) -> BTreeSet<&str> {
        let callback = (!self.callbacks.is_empty()).then_some(CALLBACK);
        self.lists
            .values()
            .map(String::as_str)
            .chain(self.objects.keys().map(String::as_str))
            .chain(callback)
            .collect()
    }

    pub fn declare(&self, found: &Lookups) -> super::tree::Declarations {
        let mut declarations = super::tree::Declarations::default();
        if !self.callbacks.is_empty() {
            let mut out = String::new();
            _ = writeln!(
                out,
                "/// The address of a function of the program.\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct {CALLBACK}(pub u32);\n\nimpl {CALLBACK} {{"
            );
            for (at, name) in &self.callbacks {
                let name = name.to_uppercase();
                _ = writeln!(out, "pub const {name}: Self = Self({at:#x});");
            }
            out.push_str("}\n\n");
            declarations.push(CALLBACK, out);
        }
        for (ty, of) in &self.objects {
            let none = match self.none.contains(ty) {
                true => "/// A word that the program never has for an object.\npub const NONE: Self = Self(u32::MAX);\n",
                false => "",
            };
            let source = format!(
                "/// Says which `{of}` something means. Whoever has them all finds it.\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct {ty}(pub u32);\n\nimpl {ty} {{\n/// No object.\npub const NULL: Self = Self(0);\n{none}}}\n\n"
            );
            declarations.push(ty, source);
        }
        for (key, ty) in &self.lists {
            let none = match self.none.contains(ty) {
                true => "/// No element.\npub const NONE: Self = Self(u32::MAX);\n",
                false => "",
            };
            let ways = found[key].ways().map(|(_, signed, end)| {
                let index = match signed {
                    true => "usize::try_from(self.0 as i16).map_err(|_| Outside::Index)",
                    false => "Ok(usize::from(self.0 as u16))",
                };
                format!("pub fn index{end}(self) -> Result<usize, Outside> {{ {index} }}\n")
            });
            let ways: String = ways.collect();
            let source = format!(
                "/// Finds an element of `{}::{}`. The low half is its place there.\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct {ty}(pub u32);\n\nimpl {ty} {{\n{none}{ways}}}\n\n",
                key.0, key.1
            );
            declarations.push(ty, source);
        }
        declarations
    }
}

/// `TagEntry` as `TagIndex`.
fn name(element: &str) -> String {
    format!("{}Index", element.strip_suffix("Entry").unwrap_or(element))
}

/// The values an expression can end with.
pub(super) fn leaves<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    let last = |b: &'a Block, out: &mut Vec<&'a Expr>| {
        if let Some(Stmt::Expr(e, None)) = b.stmts.last() {
            leaves(e, out);
        }
    };
    match bare(e) {
        Expr::If(i) => {
            last(&i.then_branch, out);
            if let Some((_, other)) = &i.else_branch {
                leaves(other, out);
            }
        }
        Expr::Block(b) => last(&b.block, out),
        e => out.push(e),
    }
}

/// What a function calls a place that can hold a handle.
pub(super) struct Places<'a> {
    id: u32,
    /// Inputs, and variables bound once with `let`.
    pub names: BTreeSet<String>,
    /// Fields that are a plain word wherever they occur.
    words: &'a BTreeSet<String>,
}

impl<'a> Places<'a> {
    /// Places of type `ty`.
    pub fn new(id: u32, f: &Owned, words: &'a BTreeSet<String>, ty: &str) -> Self {
        #[derive(Default)]
        struct Bound(BTreeMap<String, usize>, BTreeSet<String>);
        impl<'a> Visit<'a> for Bound {
            fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
                *self.0.entry(p.ident.to_string()).or_default() += 1;
            }
            fn visit_local(&mut self, l: &'a syn::Local) {
                if let syn::Pat::Ident(p) = &l.pat {
                    self.1.insert(p.ident.to_string());
                }
                visit::visit_local(self, l);
            }
        }
        let mut bound = Bound::default();
        for (name, _) in &f.inputs {
            *bound.0.entry(name.clone()).or_default() += 1;
            bound.1.insert(name.clone());
        }
        bound.visit_block(&f.block);
        let types = locals(f);
        let names = bound
            .1
            .into_iter()
            .filter(|n| bound.0[n] == 1 && types.get(n).is_some_and(|t| t == ty));
        Self {
            id,
            names: names.collect(),
            words,
        }
    }

    pub fn local(&self, name: &str) -> Option<String> {
        self.names
            .contains(name)
            .then(|| format!("{:08x} {name}", self.id))
    }

    pub fn of(&self, e: &Expr) -> Option<String> {
        match bare(e) {
            Expr::Path(_) => self.local(&path_name(e)?),
            Expr::Field(f) => {
                let syn::Member::Named(name) = &f.member else {
                    return None;
                };
                let name = name.to_string();
                self.words.contains(&name).then(|| format!(".{name}"))
            }
            _ => None,
        }
    }
}

/// Places that hold the same kind of value.
#[derive(Default)]
pub(super) struct Classes(BTreeMap<String, String>);

impl Classes {
    pub fn find(&self, key: &str) -> String {
        let mut key = key.to_owned();
        while let Some(up) = self.0.get(&key) {
            key.clone_from(up);
        }
        key
    }

    pub fn join(&mut self, a: &str, b: &str) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.0.insert(a, b);
        }
    }
}

struct Learn<'a> {
    places: Places<'a>,
    inputs: &'a BTreeMap<u32, Vec<Option<String>>>,
    methods: &'a BTreeMap<String, String>,
    symbols: &'a BTreeMap<String, u32>,
    classes: &'a mut Classes,
    functions: &'a BTreeMap<u32, String>,
    /// Handle type that a place has to have.
    seeds: &'a mut Vec<(String, String)>,
}

impl Learn<'_> {
    fn flow(&mut self, to: Option<String>, e: &Expr) {
        let Some(to) = to else { return };
        let mut all = Vec::new();
        leaves(e, &mut all);
        for e in all {
            if let Some(from) = self.places.of(e) {
                self.classes.join(&from, &to);
            } else if number(e).is_some_and(|n| self.functions.contains_key(&(n as u32))) {
                self.seeds.push((to.clone(), CALLBACK.into()));
            }
        }
    }
}

impl<'a> Visit<'a> for Learn<'_> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        visit::visit_local(self, l);
        if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
            self.flow(self.places.local(&p.ident.to_string()), &init.expr);
        }
    }

    fn visit_expr(&mut self, e: &'a Expr) {
        visit::visit_expr(self, e);
        if let Some(id) = callee(e, self.symbols)
            && let Expr::Call(c) = e
            && let Some(inputs) = self.inputs.get(&id)
        {
            for (to, arg) in inputs.iter().zip(&c.args) {
                self.flow(to.clone(), arg);
            }
        }
        match e {
            Expr::Assign(a) => self.flow(self.places.of(&a.left), &a.right),
            Expr::Binary(b) if matches!(b.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_)) => {
                self.flow(self.places.of(&b.left), &b.right);
            }
            Expr::MethodCall(m) if m.args.len() == 1 => {
                if let Some(ty) = self.methods.get(&m.method.to_string()) {
                    let mut all = Vec::new();
                    leaves(&m.args[0], &mut all);
                    let places = all.into_iter().filter_map(|e| self.places.of(e));
                    self.seeds.extend(places.map(|p| (p, ty.clone())));
                }
            }
            _ => {}
        }
    }
}

struct Put<'a> {
    places: Places<'a>,
    inputs: &'a BTreeMap<u32, Vec<Option<String>>>,
    methods: &'a BTreeMap<String, String>,
    symbols: &'a BTreeMap<String, u32>,
    types: &'a BTreeMap<String, String>,
    none: &'a mut BTreeSet<String>,
    functions: &'a BTreeMap<u32, String>,
    callbacks: &'a mut BTreeMap<u32, String>,
    /// Types of handles for objects, which can be null.
    objects: &'a BTreeMap<String, String>,
}

impl Put<'_> {
    fn ty(&self, place: Option<String>) -> Option<String> {
        self.types.get(&place?).cloned()
    }

    /// Visit what a place is reached through, but leave the place a handle.
    fn inner(&mut self, e: &mut Expr) {
        match e {
            Expr::Field(f) => self.visit_expr_mut(&mut f.base),
            Expr::Paren(p) => self.inner(&mut p.expr),
            Expr::Group(g) => self.inner(&mut g.expr),
            _ => {}
        }
    }

    fn last(&mut self, b: &mut Block, ty: &str) {
        let n = b.stmts.len();
        for (i, s) in b.stmts.iter_mut().enumerate() {
            match s {
                Stmt::Expr(e, None) if i + 1 == n => self.want(e, ty),
                s => self.visit_stmt_mut(s),
            }
        }
    }

    /// Make a value of type `ty`.
    fn want(&mut self, e: &mut Expr, ty: &str) {
        if self.ty(self.places.of(e)).as_deref() == Some(ty) {
            return self.inner(e);
        }
        match e {
            Expr::Paren(p) => return self.want(&mut p.expr, ty),
            Expr::Group(g) => return self.want(&mut g.expr, ty),
            Expr::Block(b) => return self.last(&mut b.block, ty),
            Expr::If(i) if i.else_branch.is_some() => {
                self.visit_expr_mut(&mut i.cond);
                self.last(&mut i.then_branch, ty);
                return self.want(&mut i.else_branch.as_mut().unwrap().1, ty);
            }
            // Leaves the function or the loop.
            Expr::Return(_) | Expr::Continue(_) | Expr::Break(_) => {
                return self.visit_expr_mut(e);
            }
            _ => {}
        }
        let x = quote::format_ident!("{ty}");
        let at = number(e).map(|n| n as u32);
        if let Some((at, name)) = at.and_then(|at| self.functions.get_key_value(&at))
            && ty == CALLBACK
        {
            self.callbacks.insert(*at, name.clone());
            let name = quote::format_ident!("{}", name.to_uppercase());
            *e = parse_quote!(#x::#name);
            return;
        }
        if at == Some(0) && self.objects.contains_key(ty) {
            *e = parse_quote!(#x::NULL);
            return;
        }
        let none = ty != CALLBACK
            && (number(e).is_some_and(|n| n as u32 == u32::MAX)
                || super::flow::text(e).replace(' ', "") == "u32::MAX");
        if none {
            self.none.insert(ty.to_owned());
            *e = parse_quote!(#x::NONE);
        } else {
            self.visit_expr_mut(e);
            *e = parse_quote!(#x(#e));
        }
    }

    fn to(&mut self, ty: Option<String>, e: &mut Expr) {
        match ty {
            Some(ty) => self.want(e, &ty),
            None => self.visit_expr_mut(e),
        }
    }
}

impl VisitMut for Put<'_> {
    fn visit_local_mut(&mut self, l: &mut syn::Local) {
        let ty = match &l.pat {
            syn::Pat::Ident(p) => self.ty(self.places.local(&p.ident.to_string())),
            _ => None,
        };
        if let Some(init) = &mut l.init {
            self.to(ty, &mut init.expr);
            if let Some((_, other)) = &mut init.diverge {
                self.visit_expr_mut(other);
            }
        }
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if self.ty(self.places.of(e)).is_some() {
            self.inner(e);
            *e = parse_quote!(#e.0);
            return;
        }
        let known = callee(e, self.symbols).and_then(|id| self.inputs.get(&id));
        match e {
            Expr::Call(c) if known.is_some() => {
                for (to, arg) in known.unwrap().iter().zip(&mut c.args) {
                    self.to(self.ty(to.clone()), arg);
                }
            }
            Expr::Assign(a) => {
                let ty = self.ty(self.places.of(&a.left));
                match ty {
                    Some(_) => self.inner(&mut a.left),
                    None => self.visit_expr_mut(&mut a.left),
                }
                self.to(ty, &mut a.right);
            }
            Expr::Binary(b) if matches!(b.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_)) => {
                let ty = [&b.left, &b.right].map(|e| self.ty(self.places.of(e)));
                let ty = ty.into_iter().flatten().next();
                self.to(ty.clone(), &mut b.left);
                self.to(ty, &mut b.right);
            }
            Expr::MethodCall(m)
                if m.args.len() == 1 && self.methods.contains_key(&m.method.to_string()) =>
            {
                self.visit_expr_mut(&mut m.receiver);
                let ty = self.methods[&m.method.to_string()].clone();
                self.want(&mut m.args[0], &ty);
            }
            e => visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// Give the words that find elements of the lists in `found` a type, and those
/// that flow into the fields in `objects`, which have a type for each.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    found: &Lookups,
    words: &BTreeSet<String>,
    objects: &BTreeMap<String, (String, String)>,
    functions: &BTreeMap<u32, String>,
    element: impl Fn(&str, &str) -> String,
) -> Handles {
    let named = |name: &str| syn::parse_str::<syn::Ident>(&name.to_uppercase()).is_ok();
    let functions = functions.iter().filter(|(_, name)| named(name));
    let functions = &functions.map(|(at, n)| (*at, n.clone())).collect();
    let mut handles = Handles::default();
    let mut methods = BTreeMap::new();
    for (owner, field) in found.keys() {
        let ty = name(&element(owner, field));
        let one = singular(field).unwrap();
        for (_, _, end) in found[&(owner.clone(), field.clone())].ways() {
            methods.insert(format!("{one}{end}_mut"), ty.clone());
            methods.insert(format!("{one}{end}"), ty.clone());
        }
        handles.lists.insert((owner.clone(), field.clone()), ty);
    }
    let inputs: BTreeMap<u32, Vec<_>> = group
        .iter()
        .map(|(&id, f)| {
            let places = Places::new(id, f, words, "u32");
            let names = f.inputs.iter().map(|(n, _)| places.local(n));
            (id, names.collect())
        })
        .collect();
    let (mut classes, mut seeds) = (Classes::default(), Vec::new());
    for (&id, f) in &*group {
        Learn {
            places: Places::new(id, f, words, "u32"),
            inputs: &inputs,
            methods: &methods,
            symbols,
            classes: &mut classes,
            functions,
            seeds: &mut seeds,
        }
        .visit_block(&f.block);
    }
    // A class that reaches two lists stays a word.
    let mut kinds = BTreeMap::<String, BTreeSet<String>>::new();
    for (place, ty) in seeds {
        kinds.entry(classes.find(&place)).or_default().insert(ty);
    }
    // What finds an element of a list says more than what it leads to.
    let mut leads = BTreeMap::<String, BTreeSet<&String>>::new();
    for (field, (ty, _)) in objects.iter().filter(|(field, _)| words.contains(*field)) {
        let place = classes.find(&format!(".{field}"));
        leads.entry(place).or_default().insert(ty);
    }
    let fields = words.iter().map(|w| format!(".{w}"));
    let all = group.iter().flat_map(|(&id, f)| {
        let places = Places::new(id, f, words, "u32");
        let names = places.names.iter().filter_map(|n| places.local(n));
        names.collect::<Vec<_>>()
    });
    let types: BTreeMap<String, String> = fields
        .chain(all)
        .filter_map(|place| {
            let class = classes.find(&place);
            let Some(one) = kinds.get(&class) else {
                let one = leads.get(&class)?;
                return (one.len() == 1).then(|| (place, (*one.first().unwrap()).clone()));
            };
            (one.len() == 1).then(|| (place, one.first().unwrap().clone()))
        })
        .collect();
    let used: BTreeSet<&String> = types.values().collect();
    handles.objects = (objects.values())
        .filter(|(ty, _)| used.contains(ty))
        .cloned()
        .collect();
    for (&id, f) in &mut *group {
        let places = Places::new(id, f, words, "u32");
        Put {
            places,
            inputs: &inputs,
            methods: &methods,
            symbols,
            types: &types,
            none: &mut handles.none,
            functions,
            callbacks: &mut handles.callbacks,
            objects: &handles.objects,
        }
        .visit_block_mut(&mut f.block);
        for ((_, ty), place) in f.inputs.iter_mut().zip(&inputs[&id]) {
            if let Some(new) = place.as_ref().and_then(|p| types.get(p)) {
                ty.clone_from(new);
            }
        }
    }
    let field =
        |(place, ty): (&String, &String)| Some((place.strip_prefix('.')?.into(), ty.clone()));
    handles.fields = types.iter().filter_map(field).collect();
    handles
}
