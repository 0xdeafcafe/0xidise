//! Float arithmetic whose exact bits can be seen.
//!
//! An operation without a result, such as infinity minus infinity, gives a
//! NaN with the sign set on x86 and without it elsewhere, and Rust promises
//! neither. That matters where a result is stored, returned or read as bits,
//! so the arithmetic that leads there is done in [TYPE]. A result that is only
//! compared stays an `f32`, as any NaN compares the same.

use super::own::Owned;
use super::surface::{bare, path_name, type_of};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use syn::{BinOp, Block, Expr, Stmt, parse_quote};

const TYPE: &str = "SseFloat";

pub(super) const DECLARED: &str = r#"
/// An `f32` with the arithmetic of the original's SSE instructions. A NaN that
/// goes in comes out with its own sign and payload, the left one first. One
/// that the operation makes has its sign set.
#[derive(Clone, Copy, Debug)]
pub struct SseFloat(pub f32);

impl SseFloat {
    // The operator impls can be expanded in another module.
    pub(crate) fn result(value: f32, a: f32, b: f32) -> Self {
        let quiet = |nan: f32| f32::from_bits(nan.to_bits() | 0x40_0000);
        Self(match (value.is_nan(), a.is_nan(), b.is_nan()) {
            (false, ..) => value,
            (_, true, _) => quiet(a),
            (_, _, true) => quiet(b),
            _ => f32::from_bits(0xffc0_0000),
        })
    }
}

macro_rules! sse {
    ($($trait:ident $name:ident $op:tt),*) => {$(
        impl std::ops::$trait for SseFloat {
            type Output = Self;
            fn $name(self, other: Self) -> Self {
                Self::result(self.0 $op other.0, self.0, other.0)
            }
        }
        impl std::ops::$trait<f32> for SseFloat {
            type Output = Self;
            fn $name(self, other: f32) -> Self {
                self $op Self(other)
            }
        }
        impl std::ops::$trait<SseFloat> for f32 {
            type Output = SseFloat;
            fn $name(self, other: SseFloat) -> SseFloat {
                SseFloat(self) $op other
            }
        }
    )*};
}
sse!(Add add +, Sub sub -, Mul mul *, Div div /);

"#;

/// The arithmetic of the original that a finished function can still call.
pub(super) const ORIGINAL: [(&str, &str); 2] = [
    ("Float32", include_str!("../../ir/float32.rs")),
    ("Extended", include_str!("../../ir/extended.rs")),
];

/// A function and the name of one of its variables or inputs.
type Name = (u32, String);

struct Walk<'a> {
    id: u32,
    symbols: &'a BTreeMap<String, u32>,
    types: BTreeMap<String, String>,
    /// Fields that hold floats, or arrays of them.
    fields: &'a BTreeSet<String>,
    inputs: &'a BTreeMap<u32, Vec<String>>,
    /// Functions that return one.
    floats: &'a BTreeSet<u32>,
    /// Those whose bits can be seen.
    seen: &'a mut BTreeSet<Name>,
    /// Variables that keep the type, once the rest is known.
    kept: Option<BTreeSet<String>>,
    /// Operations written in it.
    count: usize,
}

impl Walk<'_> {
    fn is_float(&self, e: &Expr) -> bool {
        let last =
            |b: &Block| matches!(b.stmts.last(), Some(Stmt::Expr(e, None)) if self.is_float(e));
        match bare(e) {
            Expr::If(i) => {
                let other = i.else_branch.as_ref();
                last(&i.then_branch) || other.is_some_and(|(_, e)| self.is_float(e))
            }
            Expr::Block(b) => last(&b.block),
            Expr::Try(t) => self.is_float(&t.expr),
            Expr::Call(c) => {
                callee(bare(e), self.symbols).is_some_and(|id| self.floats.contains(&id))
                    || super::flow::text(&c.func).replace(' ', "") == "f32::from_bits"
            }
            Expr::Binary(b) if arithmetic(&b.op) => {
                self.is_float(&b.left) || self.is_float(&b.right)
            }
            Expr::Lit(l) => matches!(l.lit, syn::Lit::Float(_)),
            Expr::Index(i) => self.is_float(&i.expr),
            Expr::Unary(u) => self.is_float(&u.expr),
            Expr::Field(f) => match &f.member {
                syn::Member::Named(n) => self.fields.contains(&n.to_string()),
                syn::Member::Unnamed(_) => false,
            },
            e => type_of(e, &self.types).as_deref() == Some("f32"),
        }
    }

    /// Take in the variables that start as a float.
    fn learn(&mut self, b: &Block) {
        struct Locals<'a, 'b>(&'a mut Walk<'b>);
        impl<'a> syn::visit::Visit<'a> for Locals<'_, '_> {
            fn visit_local(&mut self, l: &'a syn::Local) {
                syn::visit::visit_local(self, l);
                if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                    && !self.0.types.contains_key(&p.ident.to_string())
                    && self.0.is_float(&init.expr)
                {
                    self.0.types.insert(p.ident.to_string(), "f32".into());
                }
            }
        }
        syn::visit::Visit::visit_block(&mut Locals(self), b);
    }

    fn operation(&self, e: &Expr) -> bool {
        matches!(bare(e), Expr::Binary(b) if arithmetic(&b.op)) && self.is_float(e)
    }

    fn is_seen(&self, name: &str) -> bool {
        self.seen.contains(&(self.id, name.to_owned()))
    }

    fn is_kept(&self, e: &Expr) -> bool {
        let kept = self.kept.as_ref();
        path_name(e).is_some_and(|n| kept.is_some_and(|k| k.contains(&n)))
    }

    /// Write one operation and those below it. Whether it has the type.
    fn tree(&mut self, e: &mut Expr) -> bool {
        match e {
            Expr::Paren(p) => self.tree(&mut p.expr),
            Expr::Group(g) => self.tree(&mut g.expr),
            Expr::Binary(b) if arithmetic(&b.op) => {
                self.count += 1;
                let left = self.tree(&mut b.left);
                if !self.tree(&mut b.right) && !left {
                    let (a, ty) = (&b.left, quote::format_ident!("{TYPE}"));
                    b.left = Box::new(parse_quote!(#ty(#a)));
                }
                true
            }
            e if self.is_kept(e) => true,
            e => {
                self.walk(e, true);
                false
            }
        }
    }

    fn block(&mut self, b: &mut Block, seen: bool) {
        let n = b.stmts.len();
        for (i, s) in b.stmts.iter_mut().enumerate() {
            match s {
                Stmt::Local(l) => {
                    let Some(init) = &mut l.init else { continue };
                    let name = match &l.pat {
                        syn::Pat::Ident(p) => Some(p.ident.to_string()),
                        _ => None,
                    };
                    let kept = self.kept.as_ref();
                    if name
                        .as_ref()
                        .is_some_and(|n| kept.is_some_and(|k| k.contains(n)))
                    {
                        self.tree(&mut init.expr);
                        continue;
                    }
                    self.walk(&mut init.expr, name.is_none_or(|n| self.is_seen(&n)));
                    if let Some((_, other)) = &mut init.diverge {
                        self.walk(other, true);
                    }
                }
                Stmt::Expr(e, None) if i + 1 == n => self.walk(e, seen),
                Stmt::Expr(e, _) => self.walk(e, false),
                _ => {}
            }
        }
    }

    /// `seen` tells whether the bits of the value matter where it goes.
    fn walk(&mut self, e: &mut Expr, seen: bool) {
        if seen && self.kept.is_some() && self.operation(e) {
            self.tree(e);
            *e = parse_quote!((#e).0);
            return;
        }
        if self.is_kept(e) {
            *e = parse_quote!(#e.0);
            return;
        }
        if let Some(id) = callee(e, self.symbols)
            && let Some(names) = self.inputs.get(&id)
            && let Expr::Call(c) = e
        {
            for (name, arg) in names.iter().zip(&mut c.args) {
                let seen = self.seen.contains(&(id, name.clone()));
                self.walk(arg, seen);
            }
            return;
        }
        match e {
            Expr::Path(_) => {
                if let Some(name) = path_name(e).filter(|_| seen) {
                    self.seen.insert((self.id, name));
                }
            }
            Expr::Lit(_) => {}
            Expr::Paren(p) => self.walk(&mut p.expr, seen),
            Expr::Group(g) => self.walk(&mut g.expr, seen),
            Expr::Block(b) => self.block(&mut b.block, seen),
            Expr::Loop(l) => self.block(&mut l.body, false),
            Expr::While(w) => {
                self.walk(&mut w.cond, false);
                self.block(&mut w.body, false);
            }
            Expr::If(i) => {
                self.walk(&mut i.cond, false);
                self.block(&mut i.then_branch, seen);
                if let Some((_, other)) = &mut i.else_branch {
                    self.walk(other, seen);
                }
            }
            Expr::Binary(b) => {
                let seen = seen && arithmetic(&b.op);
                self.walk(&mut b.left, seen);
                self.walk(&mut b.right, seen);
            }
            Expr::Assign(a) => {
                let seen = path_name(&a.left).is_none_or(|n| self.is_seen(&n));
                self.walk(&mut a.left, false);
                self.walk(&mut a.right, seen);
            }
            // To a whole number. That has one answer for every NaN.
            Expr::Cast(c) => self.walk(&mut c.expr, false),
            Expr::Field(f) => self.walk(&mut f.base, false),
            // Whatever else uses it may show its bits.
            e => {
                struct Children<'a, 'b>(&'a mut Walk<'b>);
                impl syn::visit_mut::VisitMut for Children<'_, '_> {
                    fn visit_expr_mut(&mut self, e: &mut Expr) {
                        self.0.walk(e, true);
                    }
                    fn visit_block_mut(&mut self, b: &mut Block) {
                        self.0.block(b, true);
                    }
                }
                syn::visit_mut::visit_expr_mut(&mut Children(self), e);
            }
        }
    }
}

fn arithmetic(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) | BinOp::Div(_)
    )
}

/// Returns how many operations each function does in the type.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    fields: &BTreeSet<String>,
) -> BTreeMap<u32, usize> {
    let names = |f: &Owned| f.inputs.iter().map(|(n, _)| n.clone()).collect();
    let inputs: BTreeMap<u32, Vec<String>> = group.iter().map(|(&id, f)| (id, names(f))).collect();
    let floats = group.iter().filter(|(_, f)| f.results == ["f32"]);
    let floats: BTreeSet<u32> = floats.map(|(&id, _)| id).collect();
    let mut seen = BTreeSet::new();
    let walk = |id, f: &mut Owned, seen: &mut BTreeSet<Name>, kept| {
        let mut walk = Walk {
            id,
            symbols,
            types: super::context::locals(f),
            fields,
            inputs: &inputs,
            floats: &floats,
            seen,
            kept,
            count: 0,
        };
        walk.learn(&f.block);
        walk.block(&mut f.block, true);
        walk.count
    };
    loop {
        let before = seen.len();
        for (&id, f) in &mut *group {
            walk(id, f, &mut seen, None);
        }
        if seen.len() == before {
            break;
        }
    }
    let mut counts = BTreeMap::new();
    for (&id, f) in &mut *group {
        // Variables that hold the result of an operation stay in the type.
        struct Kept<'a, 'b>(&'a Walk<'b>, BTreeSet<String>);
        impl<'a> syn::visit::Visit<'a> for Kept<'_, '_> {
            fn visit_local(&mut self, l: &'a syn::Local) {
                syn::visit::visit_local(self, l);
                if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                    && p.mutability.is_none()
                    && self.0.is_seen(&p.ident.to_string())
                    && self.0.operation(&init.expr)
                {
                    self.1.insert(p.ident.to_string());
                }
            }
        }
        let mut look = Walk {
            id,
            symbols,
            types: super::context::locals(f),
            fields,
            inputs: &inputs,
            floats: &floats,
            seen: &mut seen,
            kept: None,
            count: 0,
        };
        look.learn(&f.block);
        let mut kept = Kept(&look, BTreeSet::new());
        syn::visit::Visit::visit_block(&mut kept, &f.block);
        let kept = kept.1;
        let count = walk(id, f, &mut seen, Some(kept));
        if count > 0 {
            counts.insert(id, count);
        }
    }
    counts
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    fn settled(source: &str) -> (String, usize) {
        let mut group = BTreeMap::from([(1, example(source, &[]))]);
        let fields = BTreeSet::from(["depth".to_owned(), "at".to_owned()]);
        let counts = settle(&mut group, &BTreeMap::new(), &fields);
        let out = super::super::flow::text(&group[&1].block).replace(' ', "");
        (out, counts.get(&1).copied().unwrap_or(0))
    }

    #[test]
    fn a_stored_sum_is_done_as_sse_does_it() {
        let (out, count) = settled(
            "fn f(node: &mut Node, x: f32, y: f32) { let d = (x - node.at[0]) * y; node.depth = 0.0 - d; }",
        );
        assert!(out.contains("letd=(SseFloat(x)-node.at[0])*y;"), "{out}");
        assert!(out.contains("node.depth=(0.0-d).0;"), "{out}");
        assert_eq!(count, 3);
    }

    #[test]
    fn a_sum_that_is_only_compared_stays_plain() {
        let (out, count) = settled("fn f(x: f32, y: f32) { let d = x * y; if d < 1.0 { g(); } }");
        assert_eq!((out.contains("SseFloat"), count), (false, 0), "{out}");
    }

    #[test]
    fn what_starts_as_bits_or_a_call_is_a_float_as_well() {
        let mut group = BTreeMap::from([
            (
                1,
                example(
                    "fn f(node: &mut Node) { let d = depth_of(node); node.depth = d + 1.0; }",
                    &[],
                ),
            ),
            (
                2,
                example(
                    "fn depth_of(node: &Node) -> f32 { let w = f32::from_bits(g()); w * w }",
                    &[],
                ),
            ),
        ]);
        group.get_mut(&2).unwrap().results = vec!["f32".into()];
        let symbols = BTreeMap::from([("depth_of".to_owned(), 2)]);
        settle(&mut group, &symbols, &BTreeSet::new());
        let out = |id| super::super::flow::text(&group[&id].block).replace(' ', "");
        assert!(
            out(1).contains("node.depth=(SseFloat(d)+1.0).0;"),
            "{}",
            out(1)
        );
        assert!(out(2).contains("(SseFloat(w)*w).0"), "{}", out(2));
        // A sum of words is none.
        let (out, count) = settled("fn f(node: &mut Node) { let w = g(); node.depth = h(w + w); }");
        assert_eq!((out.contains("SseFloat"), count), (false, 0), "{out}");
    }

    #[test]
    fn a_name_used_both_ways_is_read_out_to_compare() {
        let (out, _) = settled(
            "fn f(node: &mut Node, x: f32) { let d = x * x; if d < 1.0 { node.depth = d; } }",
        );
        assert!(out.contains("ifd.0<1.0{node.depth=d.0;}"), "{out}");
    }
}
