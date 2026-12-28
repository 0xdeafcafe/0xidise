//! What a person would not have written.
//!
//! The passes before this one leave the compiler's order of work in the text:
//! a field read into a variable long before its one use, a test that picks
//! between `true` and another test, a `return` as the last statement, a
//! conversion to the type a value already has, and a loop that counts the
//! elements that pass a test. Each is written here the short way.

use super::flow::text;
use super::names::paths;
use super::own::Owned;
use super::surface::{bare, number, path_name};
use super::words::callee;
use std::collections::BTreeMap;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, parse_quote};

pub(super) fn settle(group: &mut BTreeMap<u32, Owned>, symbols: &BTreeMap<String, u32>) {
    // What each function returns, where that is one number.
    let returns: BTreeMap<u32, String> = (group.iter())
        .filter_map(|(&id, f)| match &f.results[..] {
            [one] if !f.stops => Some((id, one.clone())),
            _ => None,
        })
        .collect();
    for f in group.values_mut() {
        let types: BTreeMap<String, String> = super::context::locals(f);
        Casts { symbols, returns: &returns }.visit_block_mut(&mut f.block);
        Inline.visit_block_mut(&mut f.block);
        Counts.visit_block_mut(&mut f.block);
        Picks(&types).visit_block_mut(&mut f.block);
        last(&mut f.block);
    }
}

/// `f(x) as T` where `f` returns `T`.
struct Casts<'a> {
    symbols: &'a BTreeMap<String, u32>,
    returns: &'a BTreeMap<u32, String>,
}

impl VisitMut for Casts<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Expr::Cast(c) = e
            && let Some(id) = callee(bare(&c.expr), self.symbols)
            && self.returns.get(&id) == Some(&text(&c.ty))
        {
            *e = bare(&c.expr).clone();
        }
    }
}

/// A place: a variable and fields of it, nothing picked by a number.
fn place(e: &Expr) -> bool {
    match bare(e) {
        Expr::Path(p) => p.path.get_ident().is_some(),
        Expr::Field(f) => place(&f.base),
        _ => false,
    }
}

/// True if a store to one place can change what the other holds.
fn overlap(a: &str, b: &str) -> bool {
    let inside = |a: &str, b: &str| a == b || a.starts_with(&format!("{b} ."));
    inside(a, b) || inside(b, a)
}

/// What a statement does besides reading.
#[derive(Default)]
struct Does {
    stores: Vec<String>,
    /// A call, or a store to something that is not a plain place.
    unknown: bool,
}

impl<'a> Visit<'a> for Does {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Assign(a) => match bare(&a.left) {
                l if place(l) => self.stores.push(text(l)),
                _ => self.unknown = true,
            },
            Expr::Binary(b) if super::total::assigns(&b.op) => match bare(&b.left) {
                l if place(l) => self.stores.push(text(l)),
                _ => self.unknown = true,
            },
            Expr::Call(_) | Expr::Macro(_) | Expr::Reference(_) => self.unknown = true,
            Expr::MethodCall(m) => {
                let name = m.method.to_string();
                let known = name.starts_with("wrapping_") || m.args.is_empty();
                self.unknown |= !known;
            }
            _ => {}
        }
        visit::visit_expr(self, e);
    }
}

fn does(s: &Stmt) -> Does {
    let mut all = Does::default();
    all.visit_stmt(s);
    all
}

/// A field read into a variable that is used once: the field, at the use.
struct Inline;

impl VisitMut for Inline {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        let mut at = 0;
        while at < b.stmts.len() {
            if one(b, at) {
                b.stmts.remove(at);
            } else {
                at += 1;
            }
        }
    }
}

fn one(b: &mut Block, at: usize) -> bool {
    let Stmt::Local(l) = &b.stmts[at] else {
        return false;
    };
    let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
        return false;
    };
    let value = (*init.expr).clone();
    let inner = match bare(&value) {
        Expr::Cast(c) => bare(&c.expr),
        e => e,
    };
    if p.mutability.is_some() || !place(inner) || matches!(inner, Expr::Path(_)) {
        return false;
    }
    let (name, from) = (p.ident.to_string(), text(inner));
    let count = |s: &Stmt| paths(s).iter().filter(|x| **x == name).count();
    let uses: usize = b.stmts[at + 1..].iter().map(count).sum();
    let Some(to) = (at + 1..b.stmts.len()).find(|&n| count(&b.stmts[n]) > 0) else {
        return false;
    };
    if uses != 1 {
        return false;
    }
    let changes = |d: &Does| d.unknown || d.stores.iter().any(|s| overlap(s, &from));
    if b.stmts[at + 1..to].iter().any(|s| changes(&does(s))) {
        return false;
    }
    // The statement reads it before it stores anything, or stores nothing
    // that it could see.
    let reads_first = match &b.stmts[to] {
        Stmt::Expr(Expr::Assign(a), _) => {
            let mut right = Does::default();
            right.visit_expr(&a.right);
            let left = paths(&Stmt::Expr((*a.left).clone(), None));
            place(&a.left) && !changes(&right) && !left.contains(&name)
        }
        Stmt::Local(l) => l.init.as_ref().is_some_and(|i| {
            let mut all = Does::default();
            all.visit_expr(&i.expr);
            !changes(&all)
        }),
        s => !changes(&does(s)),
    };
    if !reads_first {
        return false;
    }
    struct Put<'a>(&'a str, &'a Expr);
    impl VisitMut for Put<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if path_name(e).as_deref() == Some(self.0) {
                let value = self.1;
                *e = match (value, &*e) {
                    (Expr::Cast(_), _) => parse_quote!((#value)),
                    _ => value.clone(),
                };
            } else {
                visit_mut::visit_expr_mut(self, e);
            }
        }
    }
    Put(&name, &value).visit_stmt_mut(&mut b.stmts[to]);
    true
}

fn truth(b: &Block) -> Option<bool> {
    let [Stmt::Expr(Expr::Lit(l), None)] = &b.stmts[..] else {
        return None;
    };
    match &l.lit {
        syn::Lit::Bool(b) => Some(b.value),
        _ => None,
    }
}

fn only(b: &Block) -> Option<&Expr> {
    match &b.stmts[..] {
        [Stmt::Expr(e, None)] => Some(e),
        _ => None,
    }
}

/// An operand of `&&` or `||`, in brackets where it needs them.
fn side(e: &Expr, and: bool) -> Expr {
    let e = bare(e);
    let loose = match e {
        Expr::Binary(b) => match b.op {
            BinOp::Or(_) => and,
            BinOp::And(_) => false,
            _ => super::total::assigns(&b.op),
        },
        Expr::If(_) | Expr::Assign(_) | Expr::Range(_) | Expr::Closure(_) | Expr::Block(_) => true,
        _ => false,
    };
    if loose { parse_quote!((#e)) } else { e.clone() }
}

/// `if a { true } else { b }` and its three sisters, as one test.
struct Picks<'a>(&'a BTreeMap<String, String>);

impl VisitMut for Picks<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let Expr::If(i) = e else { return };
        if text(&i.cond).contains("let ") {
            return;
        }
        let Some((_, other)) = &i.else_branch else {
            return;
        };
        let other: Option<(Option<bool>, Expr)> = match &**other {
            Expr::Block(b) => only(&b.block).map(|e| (truth(&b.block), e.clone())),
            // An `else if` that is still one.
            Expr::If(_) => None,
            e => Some((None, e.clone())),
        };
        let (Some(then), Some((other_is, other))) = (only(&i.then_branch), other) else {
            return;
        };
        let cond = &*i.cond;
        let not = || super::tidy::opposite(cond, self.0);
        // `if !a { x } else { y }` reads better the other way round.
        if truth(&i.then_branch).is_none()
            && other_is.is_none()
            && let Expr::Unary(u) = bare(cond)
            && matches!(u.op, syn::UnOp::Not(_))
        {
            let (cond, then) = (bare(&u.expr), then);
            *e = parse_quote!(if #cond { #other } else { #then });
            return;
        }
        let new: Expr = match (truth(&i.then_branch), other_is) {
            (Some(true), Some(false)) => bare(cond).clone(),
            (Some(false), Some(true)) => not(),
            (Some(true), None) => {
                let (a, b) = (side(cond, false), side(&other, false));
                parse_quote!(#a || #b)
            }
            (Some(false), None) => {
                let (a, b) = (side(&not(), true), side(&other, true));
                parse_quote!(#a && #b)
            }
            (None, Some(false)) => {
                let (a, b) = (side(cond, true), side(then, true));
                parse_quote!(#a && #b)
            }
            (None, Some(true)) => {
                let (a, b) = (side(&not(), false), side(then, false));
                parse_quote!(#a || #b)
            }
            _ => return,
        };
        *e = new;
    }

    fn visit_expr_if_mut(&mut self, i: &mut syn::ExprIf) {
        visit_mut::visit_expr_if_mut(self, i);
        // An `else if` that became a test is the value of a block.
        if let Some((_, other)) = &mut i.else_branch
            && !matches!(&**other, Expr::Block(_) | Expr::If(_))
        {
            let value = (**other).clone();
            **other = parse_quote!({ #value });
        }
    }
}

/// When `e`, the next value of a count, is one more than `count`. None if it
/// is anything but the count or one more.
fn more(e: &Expr, count: &str) -> Option<Option<Expr>> {
    let e = bare(e);
    if path_name(e).as_deref() == Some(count) {
        return Some(None);
    }
    if let Expr::MethodCall(m) = e
        && m.method == "wrapping_add"
        && path_name(&m.receiver).as_deref() == Some(count)
        && m.args.first().and_then(number) == Some(1)
    {
        return Some(Some(parse_quote!(true)));
    }
    let Expr::If(i) = e else { return None };
    let (then, other) = (only(&i.then_branch)?, &i.else_branch.as_ref()?.1);
    let other = match &**other {
        Expr::Block(b) => only(&b.block)?,
        e => e,
    };
    if text(&i.cond).contains(count) {
        return None;
    }
    let cond = &*i.cond;
    let empty = BTreeMap::new();
    let not = super::tidy::opposite(cond, &empty);
    let yes = |e: &Expr| matches!(e, Expr::Lit(l) if matches!(&l.lit, syn::Lit::Bool(b) if b.value));
    let both = |a: &Expr, b: Expr| -> Expr {
        if yes(&b) {
            return bare(a).clone();
        }
        let (a, b) = (side(a, true), side(&b, true));
        parse_quote!(#a && #b)
    };
    Some(match (more(then, count)?, more(other, count)?) {
        (None, None) => None,
        (Some(a), None) => Some(both(cond, a)),
        (None, Some(b)) => Some(both(&not, b)),
        (Some(a), Some(b)) => {
            let (a, b) = (both(cond, a), both(&not, b));
            let (a, b) = (side(&a, false), side(&b, false));
            Some(parse_quote!(#a || #b))
        }
    })
}

/// A loop that adds one for each element that passes a test: a count of them.
struct Counts;

impl VisitMut for Counts {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        for at in 1..b.stmts.len() {
            let Stmt::Local(l) = &b.stmts[at - 1] else {
                continue;
            };
            let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
                continue;
            };
            let Stmt::Expr(Expr::ForLoop(f), _) = &b.stmts[at] else {
                continue;
            };
            let count = p.ident.to_string();
            let start = text(&init.expr);
            let kind = start.trim_start_matches('0');
            if p.mutability.is_none() || number(&init.expr) != Some(0) || kind.is_empty() {
                continue;
            }
            let Pat::Ident(item) = &*f.pat else { continue };
            let [Stmt::Expr(Expr::Assign(a), _)] = &f.body.stmts[..] else {
                continue;
            };
            if path_name(&a.left).as_deref() != Some(&count) {
                continue;
            }
            let Some(Some(test)) = more(&a.right, &count) else {
                continue;
            };
            let walk = &f.expr;
            if text(&test).contains(&format!("* {}", item.ident)) || text(walk).contains(&count) {
                continue;
            }
            let (name, item) = (&p.ident, &item.ident);
            let kind: syn::Type = match syn::parse_str(kind) {
                Ok(kind) => kind,
                Err(_) => continue,
            };
            let later = b.stmts[at + 1..].iter().any(|s| does(s).stores.contains(&count));
            let value: Expr = parse_quote!(#walk.filter(|#item| #test).count() as #kind);
            b.stmts[at - 1] = match later {
                true => parse_quote!(let mut #name = #value;),
                false => parse_quote!(let #name = #value;),
            };
            b.stmts[at] = Stmt::Expr(parse_quote!({}), None);
        }
        b.stmts.retain(|s| !matches!(s, Stmt::Expr(Expr::Block(e), None) if e.block.stmts.is_empty() && e.label.is_none()));
    }
}

/// `return x;` as the last statement of a function is `x`.
fn last(b: &mut Block) {
    if let Some(Stmt::Expr(Expr::Return(r), _)) = b.stmts.last() {
        let value = r.expr.clone();
        b.stmts.pop();
        if let Some(value) = value {
            b.stmts.push(Stmt::Expr(*value, None));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_of_what_passes() {
        let mut b: Block = syn::parse_str(
            "{ let mut n = 0i32; for r in x.rows.iter() { \
             n = if r.held { if r.taken { n } else { n.wrapping_add(1) } } else { n }; } n }",
        )
        .unwrap();
        Counts.visit_block_mut(&mut b);
        let out = text(&b);
        assert!(out.contains("filter (| r | r . held && ! r . taken) . count () as i32"), "{out}");
    }

    #[test]
    fn a_pick_of_true_is_a_test() {
        let mut b: Block = syn::parse_str("{ if !a { false } else if b { true } else { c } }").unwrap();
        Picks(&BTreeMap::new()).visit_block_mut(&mut b);
        assert_eq!(text(&b), "{ a && (b || c) }");
    }
}
