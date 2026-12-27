//! What a call is given is found first, on a line of its own, when finding it
//! can fail or borrows something to change.

use super::context::singular;
use super::flow::{count, names};
use super::own::Owned;
use super::surface::{bare, ident, path_name};
use super::words::callee;
use std::collections::BTreeMap;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Member, Stmt, UnOp, parse_quote};

pub(super) fn settle(group: &mut BTreeMap<u32, Owned>, symbols: &BTreeMap<String, u32>) {
    let roles: BTreeMap<u32, Vec<String>> = (group.iter())
        .map(|(&id, f)| {
            let skip = if f.context { f.owners } else { 0 };
            let context = f.context.then(|| super::context::NAME.to_owned());
            let rest = f.inputs.iter().skip(skip).map(|(name, _)| name.clone());
            (id, context.into_iter().chain(rest).collect())
        })
        .collect();
    for f in group.values_mut() {
        let mut taken = f.block.clone();
        for (name, _) in &f.inputs {
            let name = ident(name);
            taken.stmts.push(parse_quote!(#name;));
        }
        let mut hoist = Hoist {
            symbols,
            roles: &roles,
            taken,
            depth: 0,
        };
        hoist.visit_block_mut(&mut f.block);
    }
}

struct Hoist<'a> {
    symbols: &'a BTreeMap<String, u32>,
    roles: &'a BTreeMap<u32, Vec<String>>,
    /// Every name of the function.
    taken: Block,
    depth: usize,
}

/// The call that a statement makes before anything else it does.
fn first<'e>(e: &'e mut Expr, symbols: &BTreeMap<String, u32>) -> Option<&'e mut Expr> {
    if callee(e, symbols).is_some() {
        return Some(e);
    }
    match e {
        Expr::Try(t) => first(&mut t.expr, symbols),
        Expr::Paren(p) => first(&mut p.expr, symbols),
        Expr::Unary(u) => first(&mut u.expr, symbols),
        Expr::Cast(c) => first(&mut c.expr, symbols),
        Expr::Field(f) => first(&mut f.base, symbols),
        Expr::Reference(r) => first(&mut r.expr, symbols),
        Expr::MethodCall(m) => first(&mut m.receiver, symbols),
        Expr::Binary(b) => first(&mut b.left, symbols),
        Expr::Return(r) => first(r.expr.as_mut()?, symbols),
        // The value comes before the place.
        Expr::Assign(a) => first(&mut a.right, symbols),
        Expr::If(i) => first(&mut i.cond, symbols),
        Expr::Let(l) => first(&mut l.expr, symbols),
        Expr::Match(m) => first(&mut m.expr, symbols),
        Expr::Call(c) if matches!(&*c.func, Expr::Path(_)) => first(c.args.first_mut()?, symbols),
        _ => None,
    }
}

/// Whether an argument can fail or borrows an element to change.
fn finds(e: &Expr) -> bool {
    struct Find(bool);
    impl<'a> Visit<'a> for Find {
        fn visit_expr(&mut self, e: &'a Expr) {
            self.0 |= matches!(e, Expr::Try(_));
            self.0 |= matches!(e, Expr::MethodCall(m) if m.method == "at_mut");
            visit::visit_expr(self, e);
        }
    }
    let mut find = Find(false);
    find.visit_expr(e);
    find.0
}

/// Whether nothing that happens before it can change it.
fn fixed(e: &Expr) -> bool {
    match bare(e) {
        Expr::Lit(_) | Expr::Path(_) => true,
        Expr::Unary(u) => matches!(u.op, UnOp::Neg(_) | UnOp::Not(_)) && fixed(&u.expr),
        Expr::Cast(c) => fixed(&c.expr),
        Expr::Binary(b) => fixed(&b.left) && fixed(&b.right),
        Expr::Reference(r) => fixed(&r.expr),
        Expr::Field(f) => fixed(&f.base),
        _ => false,
    }
}

/// What the last list that an argument looks into holds.
fn found(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Try(t) => found(&t.expr),
        Expr::Reference(r) => found(&r.expr),
        Expr::MethodCall(m) if m.method == "at" || m.method == "at_mut" => {
            match bare(&m.receiver) {
                Expr::Field(f) => match &f.member {
                    Member::Named(name) => singular(&name.to_string()),
                    Member::Unnamed(_) => None,
                },
                _ => None,
            }
        }
        Expr::Field(f) => match &f.member {
            Member::Named(name) => Some(name.to_string()),
            Member::Unnamed(_) => None,
        },
        _ => None,
    }
}

impl Hoist<'_> {
    /// `role`, unless something else has that name and is still read.
    fn name(&self, role: &str, arg: &Expr, before: &[Stmt]) -> String {
        let used = |name: &str| names(&self.taken, name);
        if !used(role) {
            return role.to_owned();
        }
        let all = count(quote::ToTokens::to_token_stream(&self.taken), role);
        let seen: usize = (before.iter())
            .map(|s| count(quote::ToTokens::to_token_stream(s), role))
            .sum();
        // The input itself is on the list once.
        let here = count(quote::ToTokens::to_token_stream(arg), role);
        if self.depth == 1 && here > 0 && all == seen + here + 1 {
            return role.to_owned();
        }
        if let Some(name) = found(arg).filter(|name| !used(name)) {
            return name;
        }
        let mut n = 2;
        while used(&format!("{role}_{n}")) {
            n += 1;
        }
        format!("{role}_{n}")
    }

    fn lift(&mut self, s: &mut Stmt, before: &[Stmt]) -> Vec<Stmt> {
        let e = match s {
            Stmt::Expr(e, _) => Some(e),
            Stmt::Local(l) => l.init.as_mut().map(|i| &mut *i.expr),
            _ => None,
        };
        let Some(call) = e.and_then(|e| first(e, self.symbols)) else {
            return Vec::new();
        };
        let id = callee(call, self.symbols).unwrap();
        let (Some(roles), Expr::Call(c)) = (self.roles.get(&id), call) else {
            return Vec::new();
        };
        let Some(last) = c.args.iter().rposition(finds) else {
            return Vec::new();
        };
        struct Calls<'a>(&'a BTreeMap<String, u32>, bool);
        impl<'a> Visit<'a> for Calls<'_> {
            fn visit_expr(&mut self, e: &'a Expr) {
                self.1 |= callee(e, self.0).is_some();
                visit::visit_expr(self, e);
            }
        }
        let mut calls = Calls(self.symbols, false);
        c.args.iter().for_each(|a| calls.visit_expr(a));
        // A call inside may change what the arguments before it read.
        if calls.1 && c.args.iter().take(last).any(|a| !finds(a) && !fixed(a)) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (n, arg) in c.args.iter_mut().enumerate() {
            if !finds(arg) || path_name(arg).is_some() {
                continue;
            }
            let Some(role) = roles.get(n) else { continue };
            let name = self.name(role, arg, before);
            let name = ident(&name);
            let value = arg.clone();
            *arg = parse_quote!(#name);
            self.taken.stmts.push(parse_quote!(#name;));
            out.push(parse_quote!(let #name = #value;));
        }
        out
    }
}

impl VisitMut for Hoist<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        self.depth += 1;
        let mut out = Vec::new();
        for mut s in std::mem::take(&mut b.stmts) {
            let lifted = self.lift(&mut s, &out);
            out.extend(lifted);
            visit_mut::visit_stmt_mut(self, &mut s);
            out.push(s);
        }
        b.stmts = out;
        self.depth -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::super::flow::text;
    use super::super::own::example;
    use super::*;

    fn settled(source: &str) -> String {
        let add = "fn add(tags: &Tags, list: &mut List, kind: u32) {}";
        let symbols = [("add".to_owned(), 1), ("f".to_owned(), 2)].into();
        let mut group = [(1, example(add, &[])), (2, example(source, &[]))].into();
        settle(&mut group, &symbols);
        text(&group[&2].block).replace(' ', "")
    }

    #[test]
    fn a_lookup_among_the_arguments_comes_first() {
        let out = settled(
            "fn f(lists: &mut Lists, tags: &Tags, list: u16) { g(); add(tags, lists.headers.at_mut(list as usize)?, 4)?; Ok(()) }",
        );
        let want = "letlist=lists.headers.at_mut(listasusize)?;add(tags,list,4)?;";
        assert!(out.contains(want), "{out}");
    }

    #[test]
    fn a_name_that_is_still_read_is_kept() {
        let out = settled(
            "fn f(lists: &mut Lists, tags: &Tags, list: u16) { add(tags, lists.headers.at_mut(list as usize)?, 4)?; g(list) }",
        );
        let want = "letheader=lists.headers.at_mut(listasusize)?;add(tags,header,4)?;";
        assert!(out.contains(want), "{out}");
    }

    #[test]
    fn what_may_not_run_stays_where_it_is() {
        let source = "fn f(a: &Lists, tags: &Tags, k: u32) { let x = k == 0 && add(tags, a.headers.at_mut(1)?, 4)?; x }";
        let out = settled(source);
        assert!(out.contains("add(tags,a.headers.at_mut(1)?,4)"), "{out}");
    }
}
