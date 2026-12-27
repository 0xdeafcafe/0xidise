//! Calls that answer with an object or nothing.
//!
//! A caller often tests the same word as the function it calls, so nothing
//! can never come back. Where both tests are proven to agree, the caller's
//! own test goes and the answer decides: `if let Some(x) = find(..)`.

use super::flow::text;
use super::own::Owned;
use super::surface::{bare, number, path_name};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, UnOp, parse_quote};

/// A function that reads one word and answers according to its value.
struct Finder {
    /// The word, in terms of the function's own inputs.
    place: Expr,
    inputs: Vec<String>,
    /// Values it compares the word with, and which of them have an answer.
    found: BTreeMap<u64, bool>,
    /// Whether any other value has one.
    other: bool,
}

/// `let name = place;`
fn local(s: &Stmt) -> Option<(String, &Expr)> {
    let Stmt::Local(l) = s else { return None };
    let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
        return None;
    };
    (p.mutability.is_none() && p.by_ref.is_none() && init.diverge.is_none())
        .then(|| (p.ident.to_string(), &*init.expr))
}

/// The numbers a variable is compared with. None if a test is anything else.
fn compared(e: &Expr, name: &str, out: &mut BTreeSet<u64>) -> Option<()> {
    match bare(e) {
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => compared(&u.expr, name, out),
        Expr::Binary(b) => match b.op {
            BinOp::And(_) | BinOp::Or(_) => {
                compared(&b.left, name, out)?;
                compared(&b.right, name, out)
            }
            BinOp::Eq(_) | BinOp::Ne(_) if path_name(&b.left).as_deref() == Some(name) => {
                out.insert(number(&b.right)?);
                Some(())
            }
            _ => None,
        },
        _ => None,
    }
}

/// A test that [compared] accepts, for one value. None stands for any value
/// that no test names.
fn holds(e: &Expr, value: Option<u64>) -> bool {
    match bare(e) {
        Expr::Unary(u) => !holds(&u.expr, value),
        Expr::Binary(b) => match b.op {
            BinOp::And(_) => holds(&b.left, value) && holds(&b.right, value),
            BinOp::Or(_) => holds(&b.left, value) || holds(&b.right, value),
            BinOp::Eq(_) => number(&b.right) == value,
            _ => number(&b.right) != value,
        },
        _ => unreachable!("compared() accepted the test"),
    }
}

fn arm(e: &Expr) -> Block {
    match e {
        Expr::Block(b) if b.label.is_none() => b.block.clone(),
        e => Block {
            brace_token: Default::default(),
            stmts: vec![Stmt::Expr(e.clone(), None)],
        },
    }
}

/// Whether a block answers with an object. Nothing has to come without any
/// effect, so that asking for it is the same as not asking.
fn answers(b: &Block, name: &str, value: Option<u64>) -> Option<bool> {
    let Some(Stmt::Expr(end, None)) = b.stmts.last() else {
        return None;
    };
    match bare(end) {
        Expr::If(i) if b.stmts.len() == 1 => {
            compared(&i.cond, name, &mut BTreeSet::new())?;
            match holds(&i.cond, value) {
                true => answers(&i.then_branch, name, value),
                false => answers(&arm(&i.else_branch.as_ref()?.1), name, value),
            }
        }
        Expr::Path(_) if text(end) == "None" => (b.stmts.len() == 1).then_some(false),
        Expr::Call(c) if text(&c.func) == "Some" => {
            struct Leaves(bool);
            impl<'a> Visit<'a> for Leaves {
                fn visit_expr_return(&mut self, _: &'a syn::ExprReturn) {
                    self.0 = true;
                }
            }
            let mut leaves = Leaves(false);
            leaves.visit_block(b);
            (!leaves.0).then_some(true)
        }
        _ => None,
    }
}

fn finder(f: &Owned) -> Option<Finder> {
    let [first, Stmt::Expr(end, None)] = &f.block.stmts[..] else {
        return None;
    };
    let (name, place) = local(first)?;
    struct Tests<'a>(&'a str, Option<BTreeSet<u64>>);
    impl<'a> Visit<'a> for Tests<'_> {
        fn visit_expr_if(&mut self, i: &'a syn::ExprIf) {
            if let Some(all) = &mut self.1
                && compared(&i.cond, self.0, all).is_none()
            {
                self.1 = None;
            }
            syn::visit::visit_expr_if(self, i);
        }
    }
    let mut tests = Tests(&name, Some(BTreeSet::new()));
    tests.visit_expr(end);
    let body = arm(end);
    let mut found = BTreeMap::new();
    for value in tests.1? {
        found.insert(value, answers(&body, &name, Some(value))?);
    }
    fixed(place, &f.inputs).then(|| {
        Some(Finder {
            place: place.clone(),
            inputs: f.inputs.iter().map(|(n, _)| n.clone()).collect(),
            found,
            other: answers(&body, &name, None)?,
        })
    })?
}

/// Whether a place is read through shared references only, so that nothing
/// can change it while the function runs.
fn fixed(place: &Expr, inputs: &[(String, String)]) -> bool {
    match bare(place) {
        Expr::Field(f) => fixed(&f.base, inputs),
        Expr::Index(i) => fixed(&i.expr, inputs),
        e => path_name(e).is_some_and(|root| {
            inputs
                .iter()
                .any(|(n, ty)| *n == root && ty.starts_with('&') && !ty.starts_with("&mut"))
        }),
    }
}

/// `find(..).expect(..)`: the function and its arguments.
fn asked<'a>(e: &'a Expr, symbols: &BTreeMap<String, u32>) -> Option<(u32, &'a syn::ExprCall)> {
    let Expr::MethodCall(m) = e else { return None };
    let Expr::Call(c) = &*m.receiver else {
        return None;
    };
    let id = super::words::callee(&m.receiver, symbols)?;
    (m.method == "expect").then_some((id, c))
}

struct Ask<'a> {
    symbols: &'a BTreeMap<String, u32>,
    finders: &'a BTreeMap<u32, Finder>,
    inputs: &'a [(String, String)],
    /// Variables that change.
    moving: BTreeSet<String>,
    /// Variables in scope that hold a place.
    held: Vec<(String, Expr)>,
}

impl Ask<'_> {
    /// `if tested { let x = find(..).expect(..); a } else { b }`
    fn merged(&self, i: &syn::ExprIf) -> Option<Expr> {
        let no = arm(&i.else_branch.as_ref()?.1);
        for (yes, no, side) in [(&i.then_branch, &no, true), (&no, &i.then_branch, false)] {
            let Some((x, call)) = yes.stmts.first().and_then(local) else {
                continue;
            };
            let Some((id, call)) = asked(call, self.symbols) else {
                continue;
            };
            let finder = self.finders.get(&id)?;
            let place = self.place(finder, call)?;
            let agrees = |name: &str| {
                let mut values = BTreeSet::new();
                compared(&i.cond, name, &mut values)?;
                values.extend(finder.found.keys());
                let same = |value: Option<u64>| {
                    let found = value.and_then(|v| finder.found.get(&v)).copied();
                    (holds(&i.cond, value) == side) == found.unwrap_or(finder.other)
                };
                (same(None) && values.iter().all(|&v| same(Some(v)))).then_some(())
            };
            let mut held = self.held.iter().rev();
            held.find(|(name, e)| text(e) == place && agrees(name).is_some())?;
            let x = quote::format_ident!("{x}");
            let rest = &yes.stmts[1..];
            return Some(parse_quote!(if let Some(#x) = #call { #(#rest)* } else #no));
        }
        None
    }

    /// The word the function tests, as the caller would write it.
    fn place(&self, finder: &Finder, call: &syn::ExprCall) -> Option<String> {
        if call.args.len() != finder.inputs.len() {
            return None;
        }
        struct Put<'a>(BTreeMap<&'a String, &'a Expr>);
        impl VisitMut for Put<'_> {
            fn visit_expr_mut(&mut self, e: &mut Expr) {
                match path_name(e).and_then(|n| self.0.get(&n).copied()) {
                    Some(new) => *e = new.clone(),
                    None => visit_mut::visit_expr_mut(self, e),
                }
            }
        }
        // Only plain variables that keep their value.
        struct Used(BTreeSet<String>);
        impl<'a> Visit<'a> for Used {
            fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
                self.0.insert(text(p));
            }
        }
        let mut used = Used(BTreeSet::new());
        used.visit_expr(&finder.place);
        let put = Put(finder.inputs.iter().zip(&call.args).collect());
        for name in &used.0 {
            let given = path_name(put.0.get(name)?)?;
            if self.moving.contains(&given) {
                return None;
            }
        }
        let mut place = finder.place.clone();
        let mut put = put;
        put.visit_expr_mut(&mut place);
        fixed(&place, self.inputs).then(|| text(&place))
    }
}

impl VisitMut for Ask<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        let depth = self.held.len();
        for s in &mut b.stmts {
            self.visit_stmt_mut(s);
            if let Some((name, place)) = local(s)
                && matches!(bare(place), Expr::Field(_))
            {
                self.held.push((name, place.clone()));
            }
        }
        self.held.truncate(depth);
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Expr::If(i) = e
            && let Some(new) = self.merged(i)
        {
            *e = new;
        }
    }
}

/// Variables that are assigned or lent out to be changed.
fn moving(b: &Block) -> BTreeSet<String> {
    struct Moving(BTreeSet<String>);
    impl<'a> Visit<'a> for Moving {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            if p.mutability.is_some() {
                self.0.insert(p.ident.to_string());
            }
        }
    }
    let mut moving = Moving(BTreeSet::new());
    moving.visit_block(b);
    moving.0
}

/// Drop `let x = place;` where nothing reads x any more.
struct Unread;

impl VisitMut for Unread {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        let mut at = 0;
        while at < b.stmts.len() {
            let unread = local(&b.stmts[at]).is_some_and(|(name, place)| {
                matches!(bare(place), Expr::Field(_))
                    && !b.stmts[at + 1..].iter().any(|s| mentions(s, &name))
            });
            match unread {
                true => _ = b.stmts.remove(at),
                false => at += 1,
            }
        }
    }
}

fn mentions(s: &Stmt, name: &str) -> bool {
    fn any(t: proc_macro2::TokenStream, name: &str) -> bool {
        t.into_iter().any(|t| match t {
            proc_macro2::TokenTree::Ident(i) => i == name,
            proc_macro2::TokenTree::Group(g) => any(g.stream(), name),
            _ => false,
        })
    }
    any(s.to_token_stream(), name)
}

/// Merge the tests of a group. Returns the functions that still count on an
/// answer that may be absent.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
) -> Vec<u32> {
    let finders: BTreeMap<u32, Finder> = group
        .iter()
        .filter_map(|(&id, f)| Some((id, finder(f)?)))
        .collect();
    let mut open = Vec::new();
    for (&id, f) in group {
        if !text(&f.block).contains(". expect (") {
            continue;
        }
        let mut ask = Ask {
            symbols,
            finders: &finders,
            inputs: &f.inputs,
            moving: moving(&f.block),
            held: Vec::new(),
        };
        ask.visit_block_mut(&mut f.block);
        Unread.visit_block_mut(&mut f.block);
        if text(&f.block).contains(". expect (") {
            open.push(id);
        }
    }
    open
}
