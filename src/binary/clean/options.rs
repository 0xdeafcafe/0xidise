//! A number that means "none" becomes an `Option`.
//!
//! An index that is tested against the largest number of its type, and used as
//! a place in a list otherwise, says whether there is one. That has to hold
//! all the way: for each input and result it comes from or goes to.

use super::flow::{names, text};
use super::own::{Answer, Owned};
use super::surface::{bare, ident, number, path_name};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, UnOp, parse_quote};

pub(super) const TYPE: &str = "Option<usize>";

type Input = (u32, String);

/// What was a number before, and its type then.
#[derive(Default, Debug, PartialEq, Eq)]
pub(super) struct Options {
    pub inputs: BTreeMap<Input, String>,
    pub results: BTreeMap<u32, String>,
}

/// The type of a number with half as many meanings below zero.
fn signed(ty: &str) -> Option<&'static str> {
    match ty {
        "u8" | "i8" => Some("i8"),
        "u16" | "i16" => Some("i16"),
        "u32" | "i32" => Some("i32"),
        _ => None,
    }
}

impl Options {
    /// The option that a raw word stands for.
    pub fn read(ty: &str, raw: &str) -> String {
        let half = signed(ty).unwrap_or("i32");
        format!("({raw} as {half} != -1).then_some({raw} as {half} as usize)")
    }
}

/// `x as i16 as usize`, for an `x` of 16 bits.
fn place(e: &Expr, name: &str, ty: &str) -> bool {
    let Some(half) = signed(ty) else { return false };
    let e = text(e).replace(' ', "");
    e == format!("{name}as{half}asusize") || half == ty && e == format!("{name}asusize")
}

/// `-1` or the largest number of a type.
fn none(e: &Expr) -> bool {
    match bare(e) {
        Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => number(&u.expr) == Some(1),
        Expr::Path(p) => {
            let all: Vec<_> = p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            matches!(&all[..], [ty, max] if max == "MAX" && ty.starts_with('u'))
        }
        _ => false,
    }
}

/// `if x == MAX { leave }`.
fn guard(s: &Stmt) -> Option<(String, &Block)> {
    let Stmt::Expr(Expr::If(i), _) = s else {
        return None;
    };
    let Expr::Binary(test) = bare(&i.cond) else {
        return None;
    };
    let out = matches!(
        i.then_branch.stmts.last(),
        Some(Stmt::Expr(Expr::Return(_), _))
    );
    if !out || i.else_branch.is_some() || !matches!(test.op, BinOp::Eq(_)) || !none(&test.right) {
        return None;
    }
    Some((path_name(&test.left)?, &i.then_branch))
}

struct Group<'a> {
    symbols: &'a BTreeMap<String, u32>,
    inputs: BTreeMap<u32, Vec<String>>,
    found: Options,
}

/// Uses of one name that an option allows, against all of them.
struct Uses<'a> {
    group: &'a Group<'a>,
    name: &'a str,
    ty: &'a str,
    /// Whether it is known to be there.
    there: bool,
    good: usize,
    all: usize,
    handed: bool,
}

impl<'a> Visit<'a> for Uses<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        if self.there && place(e, self.name, self.ty) {
            self.good += 1;
            self.all += 1;
            return;
        }
        if let Expr::Binary(b) = e
            && matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_))
            && path_name(&b.left).as_deref() == Some(self.name)
            && number(&b.right).is_some_and(|n| n < 0x7f)
        {
            self.good += 1;
        }
        if let Some(id) = callee(e, self.group.symbols)
            && let Expr::Call(c) = e
        {
            for (n, a) in c.args.iter().enumerate() {
                let Some(input) = self.group.inputs.get(&id).and_then(|i| i.get(n)) else {
                    continue;
                };
                let takes = self.group.found.inputs.contains_key(&(id, input.clone()));
                if takes && given(a).as_deref() == Some(self.name) {
                    self.good += 1;
                    self.handed = true;
                }
            }
        }
        if let Expr::Path(_) = e
            && path_name(e).as_deref() == Some(self.name)
        {
            self.all += 1;
        }
        visit::visit_expr(self, e);
    }
}

/// `x` or `x as u16`.
fn given(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Cast(c) => path_name(&c.expr),
        e => path_name(e),
    }
}

impl Group<'_> {
    fn uses(&self, stmts: &[Stmt], name: &str, ty: &str, there: bool) -> (bool, bool) {
        let mut uses = Uses {
            group: self,
            name,
            ty,
            there,
            good: 0,
            all: 0,
            handed: false,
        };
        stmts.iter().for_each(|s| uses.visit_stmt(s));
        (uses.good == uses.all, uses.handed)
    }

    /// Whether an input can be an option as far as its own function goes.
    fn input(&self, f: &Owned, name: &str, ty: &str) -> bool {
        let stmts = &f.block.stmts;
        let at = (stmts.iter()).position(|s| guard(s).is_some_and(|(n, _)| n == name));
        match at {
            Some(at) => {
                !stmts[..at].iter().any(|s| names(s, name))
                    && self.after(&stmts[at + 1..], name, ty)
            }
            // It only hands it on, or asks for one of them.
            None => {
                let (good, handed) = self.uses(stmts, name, ty, false);
                good && handed
            }
        }
    }

    /// The uses behind the guard, up to where something else takes the name.
    fn after(&self, stmts: &[Stmt], name: &str, ty: &str) -> bool {
        let end = stmts.iter().position(|s| binds(s, name));
        let end = end.map_or(stmts.len(), |n| n + 1);
        self.uses(&stmts[..end], name, ty, true).0
    }

    /// What the callers give for an input that is an option.
    fn callers(&self, group: &BTreeMap<u32, Owned>) -> BTreeSet<Input> {
        struct Bad<'a> {
            group: &'a Group<'a>,
            here: u32,
            /// Locals with the result of a function that gives an option.
            locals: BTreeSet<String>,
            bad: BTreeSet<Input>,
        }
        impl<'a> Visit<'a> for Bad<'_> {
            fn visit_local(&mut self, l: &'a syn::Local) {
                visit::visit_local(self, l);
                if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                    && let Some(id) = callee(&init.expr, self.group.symbols)
                    && self.group.found.results.contains_key(&id)
                {
                    self.locals.insert(p.ident.to_string());
                }
            }
            fn visit_expr(&mut self, e: &'a Expr) {
                visit::visit_expr(self, e);
                let Some(id) = callee(e, self.group.symbols) else {
                    return;
                };
                let Expr::Call(c) = e else { return };
                let Some(inputs) = self.group.inputs.get(&id) else {
                    return;
                };
                for (input, a) in inputs.iter().zip(&c.args) {
                    let key = (id, input.clone());
                    if !self.group.found.inputs.contains_key(&key) {
                        continue;
                    }
                    let known = given(a).is_some_and(|n| {
                        self.locals.contains(&n)
                            || self.group.found.inputs.contains_key(&(self.here, n))
                    });
                    if !known && !none(a) && number(a).is_none_or(|n| n > 0x7f) {
                        self.bad.insert(key);
                    }
                }
            }
        }
        let mut out = BTreeSet::new();
        for (&here, f) in group {
            let mut bad = Bad {
                group: self,
                here,
                locals: BTreeSet::new(),
                bad: BTreeSet::new(),
            };
            bad.visit_block(&f.block);
            out.extend(bad.bad);
        }
        out
    }

    /// Whether every caller only hands the result on as an option.
    fn read_as_option(&self, group: &BTreeMap<u32, Owned>, id: u32, ty: &str) -> bool {
        struct Locals<'a> {
            group: &'a Group<'a>,
            id: u32,
            ty: &'a str,
            seen: usize,
            good: usize,
        }
        impl<'a> Visit<'a> for Locals<'_> {
            fn visit_block(&mut self, b: &'a Block) {
                for (n, s) in b.stmts.iter().enumerate() {
                    if let Stmt::Local(l) = s
                        && let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                        && callee(&init.expr, self.group.symbols) == Some(self.id)
                    {
                        let name = p.ident.to_string();
                        let (good, handed) =
                            self.group.uses(&b.stmts[n + 1..], &name, self.ty, false);
                        self.good += usize::from(good && handed);
                    }
                }
                visit::visit_block(self, b);
            }
            fn visit_expr(&mut self, e: &'a Expr) {
                self.seen += usize::from(callee(e, self.group.symbols) == Some(self.id));
                visit::visit_expr(self, e);
            }
        }
        let mut locals = Locals {
            group: self,
            id,
            ty,
            seen: 0,
            good: 0,
        };
        group.values().for_each(|f| locals.visit_block(&f.block));
        locals.seen > 0 && locals.good == locals.seen
    }
}

fn binds(s: &Stmt, name: &str) -> bool {
    matches!(s, Stmt::Local(l) if names(&l.pat, name))
}

/// Every value a function can end with.
fn ends<'b>(b: &'b mut Block, out: &mut Vec<&'b mut Expr>) -> bool {
    struct Returns(usize);
    impl<'a> Visit<'a> for Returns {
        fn visit_expr_return(&mut self, _: &'a syn::ExprReturn) {
            self.0 += 1;
        }
    }
    let mut returns = Returns(0);
    returns.visit_block(b);
    if returns.0 != 0 {
        return false;
    }
    fn tail<'b>(e: &'b mut Expr, out: &mut Vec<&'b mut Expr>) -> bool {
        match e {
            Expr::If(i) => {
                let Some((_, other)) = &mut i.else_branch else {
                    return false;
                };
                block(&mut i.then_branch, out) && tail(other, out)
            }
            Expr::Block(b) => block(&mut b.block, out),
            e => {
                out.push(e);
                true
            }
        }
    }
    fn block<'b>(b: &'b mut Block, out: &mut Vec<&'b mut Expr>) -> bool {
        match b.stmts.last_mut() {
            Some(Stmt::Expr(e, None)) => tail(e, out),
            _ => false,
        }
    }
    block(b, out)
}

/// Find the numbers that are options and write them as such.
pub(super) fn settle(group: &mut BTreeMap<u32, Owned>, symbols: &BTreeMap<String, u32>) -> Options {
    let names_of = |f: &Owned| f.inputs.iter().map(|(n, _)| n.clone()).collect();
    let mut all = Group {
        symbols,
        inputs: group.iter().map(|(&id, f)| (id, names_of(f))).collect(),
        found: Options::default(),
    };
    // Those that a guard proves, then what is handed on to them.
    loop {
        let mut more = Vec::new();
        for (&id, f) in group.iter() {
            for (name, ty) in &f.inputs {
                let key = (id, name.clone());
                if signed(ty).is_some()
                    && !all.found.inputs.contains_key(&key)
                    && all.input(f, name, ty)
                {
                    more.push((key, ty.clone()));
                }
            }
        }
        if more.is_empty() {
            break;
        }
        all.found.inputs.extend(more);
    }
    for (&id, f) in group.iter() {
        let [ty] = &f.results[..] else { continue };
        if f.answer != Answer::Word || f.stops || signed(ty).is_none() {
            continue;
        }
        let mut block = f.block.clone();
        let mut values = Vec::new();
        let plain = ends(&mut block, &mut values)
            && values.iter().any(|e| none(e))
            && values
                .iter()
                .all(|e| none(e) || number(e).is_some_and(|n| n < 0x7f));
        if plain && all.read_as_option(group, id, ty) {
            all.found.results.insert(id, ty.clone());
        }
    }
    // One that cannot be takes along what depends on it.
    loop {
        let bad = all.callers(group);
        let size = all.found.inputs.len();
        all.found.inputs.retain(|key, _| !bad.contains(key));
        let keys: Vec<_> = all.found.inputs.keys().cloned().collect();
        for key in keys {
            let ty = all.found.inputs[&key].clone();
            if !all.input(&group[&key.0], &key.1, &ty) {
                all.found.inputs.remove(&key);
            }
        }
        let results: Vec<_> = all.found.results.clone().into_iter().collect();
        for (id, ty) in results {
            if !all.read_as_option(group, id, &ty) {
                all.found.results.remove(&id);
            }
        }
        if all.found.inputs.len() == size {
            break;
        }
    }

    for (&id, f) in group.iter_mut() {
        let own: Vec<(String, String)> = (f.inputs.iter())
            .filter(|(n, _)| all.found.inputs.contains_key(&(id, n.clone())))
            .cloned()
            .collect();
        for (name, ty) in &own {
            let at = (f.block.stmts.iter()).position(|s| guard(s).is_some_and(|(n, _)| n == *name));
            if let Some(at) = at {
                let (_, out) = guard(&f.block.stmts[at]).unwrap();
                let (x, out) = (ident(name), out.clone());
                f.block.stmts[at] = parse_quote!(let Some(#x) = #x else #out;);
                let end = f.block.stmts[at + 1..].iter().position(|s| binds(s, name));
                let end = end.map_or(f.block.stmts.len(), |n| at + n + 2);
                let mut there = There {
                    group: &all,
                    name,
                    ty,
                };
                for s in &mut f.block.stmts[at + 1..end] {
                    there.visit_stmt_mut(s);
                }
            } else {
                Asked(name).visit_block_mut(&mut f.block);
            }
        }
        Handed(&all).visit_block_mut(&mut f.block);
        for (name, ty) in &mut f.inputs {
            if all.found.inputs.contains_key(&(id, name.clone())) {
                TYPE.clone_into(ty);
            }
        }
        if all.found.results.contains_key(&id) {
            f.results = vec![TYPE.to_owned()];
            let mut values = Vec::new();
            ends(&mut f.block, &mut values);
            for e in values {
                *e = option(e);
            }
        }
    }
    all.found
}

fn option(e: &Expr) -> Expr {
    if none(e) {
        return parse_quote!(None);
    }
    let n = proc_macro2::Literal::u64_unsuffixed(number(e).unwrap_or_default());
    parse_quote!(Some(#n))
}

/// Behind the guard the name is the place itself.
struct There<'a> {
    group: &'a Group<'a>,
    name: &'a str,
    ty: &'a str,
}

impl VisitMut for There<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if place(e, self.name, self.ty) {
            let x = ident(self.name);
            *e = parse_quote!(#x);
            return;
        }
        if let Some(id) = callee(e, self.group.symbols)
            && let Expr::Call(c) = e
        {
            for (n, a) in c.args.iter_mut().enumerate() {
                let input = self.group.inputs.get(&id).and_then(|i| i.get(n));
                let takes =
                    input.is_some_and(|i| self.group.found.inputs.contains_key(&(id, i.clone())));
                if takes && given(a).as_deref() == Some(self.name) {
                    let x = ident(self.name);
                    *a = parse_quote!(Some(#x));
                }
            }
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

/// Without a guard it is asked for one of them.
struct Asked<'a>(&'a str);

impl VisitMut for Asked<'_> {
    fn visit_expr_binary_mut(&mut self, b: &mut syn::ExprBinary) {
        visit_mut::visit_expr_binary_mut(self, b);
        if matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_))
            && path_name(&b.left).as_deref() == Some(self.0)
            && number(&b.right).is_some()
        {
            *b.right = option(&b.right);
        }
    }
}

/// What a call is given for an option.
struct Handed<'a>(&'a Group<'a>);

impl VisitMut for Handed<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let Some(id) = callee(e, self.0.symbols) else {
            return;
        };
        let Expr::Call(c) = e else { return };
        for (n, a) in c.args.iter_mut().enumerate() {
            let input = self.0.inputs.get(&id).and_then(|i| i.get(n));
            if !input.is_some_and(|i| self.0.found.inputs.contains_key(&(id, i.clone()))) {
                continue;
            }
            if none(a) || number(a).is_some() {
                *a = option(a);
            } else if let Some(name) = given(a) {
                let x = ident(&name);
                *a = parse_quote!(#x);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    const PUT: &str = "fn put(lists: &mut Lists, list: u16, n: u32) { if list == u16::MAX { return Ok(()); } g(n)?; let list = lists.at_mut(list as i16 as usize)?; list.count = n; Ok(()) }";
    const WHICH: &str = "fn which(a: u32) { if a == 0 { 0 } else if a == 3 { 2 } else { -1 } }";

    fn settled(caller: &str) -> (Vec<String>, Options) {
        let symbols = [("put", 1), ("which", 2), ("f", 3)].map(|(n, id)| (n.to_owned(), id));
        let mut group: BTreeMap<u32, Owned> = [(1, PUT), (2, WHICH), (3, caller)]
            .map(|(id, source)| (id, example(source, &[])))
            .into();
        let which = group.get_mut(&2).unwrap();
        which.answer = Answer::Word;
        which.results = vec!["i16".into()];
        let found = settle(&mut group, &symbols.into());
        let texts = group.values().map(|f| text(&f.block).replace(' ', ""));
        (texts.collect(), found)
    }

    #[test]
    fn an_index_that_can_be_none_is_an_option_all_the_way() {
        let (out, found) = settled(
            "fn f(lists: &mut Lists, list: u16, a: u32) { put(lists, 2, a)?; let k = which(a); put(lists, k as u16, a)?; if list == 0 { h(); } put(lists, list, 4)?; Ok(()) }",
        );
        assert!(
            out[0].starts_with(
                "{letSome(list)=listelse{returnOk(());};g(n)?;letlist=lists.at_mut(list)?;"
            ),
            "{}",
            out[0]
        );
        assert_eq!(out[1], "{ifa==0{Some(0)}elseifa==3{Some(2)}else{None}}");
        assert!(out[2].contains("put(lists,Some(2),a)?;letk=which(a);put(lists,k,a)?;iflist==Some(0){h();}put(lists,list,4)?;"), "{}", out[2]);
        assert_eq!(found.inputs.len(), 2);
        assert_eq!(found.results.len(), 1);
    }

    #[test]
    fn a_caller_that_computes_with_it_keeps_the_number() {
        let (out, found) = settled(
            "fn f(lists: &mut Lists, a: u32) { let k = which(a); put(lists, (k + 1) as u16, a)?; Ok(()) }",
        );
        assert_eq!(found, Options::default());
        assert!(out[0].contains("list==u16::MAX"), "{}", out[0]);
        assert!(out[1].contains("-1"), "{}", out[1]);
    }
}
