//! Results in the type the program's own signature gives them.
//!
//! A signature with `short` or `long` says how much of the result means
//! something and that it has a sign. That is followed where every value is a
//! constant or a flag and no caller reads more of it than that.

use super::context::locals;
use super::own::{Answer, Owned};
use super::surface::{bare, ident, number, path_name, type_of};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Stmt, parse_quote};

type Types = BTreeMap<String, String>;

fn bits(ty: &str) -> Option<u32> {
    matches!(ty, "i8" | "i16" | "i32" | "u8" | "u16" | "u32")
        .then(|| ty[1..].parse().ok())
        .flatten()
}

/// A returned word in the declared type.
fn value(e: &Expr, ty: &str, types: &Types) -> Option<Expr> {
    if let Some(n) = number(e) {
        let n = u32::try_from(n).ok()?;
        let shift = 32 - bits(ty)?;
        let top = n >> (31 - shift) & 1 != 0;
        // Bits above the declared ones are nothing or copies of the sign.
        let (zero, sign) = (n << shift >> shift, (n << shift).cast_signed() >> shift);
        if n != zero && n != sign.cast_unsigned() {
            return None;
        }
        let sign = match ty.starts_with('i') && top {
            true => i64::from(sign),
            false => i64::from(zero),
        };
        return syn::parse_str(&sign.to_string()).ok();
    }
    let Expr::Call(c) = bare(e) else { return None };
    let flag = c.args.first().filter(|_| c.args.len() == 1)?;
    if path(&c.func)? != "u32::from" || type_of(flag, types).as_deref() != Some("bool") {
        return None;
    }
    let ty = ident(ty);
    Some(parse_quote!(#ty::from(#flag)))
}

fn path(e: &Expr) -> Option<String> {
    let Expr::Path(p) = bare(e) else { return None };
    let parts = p.path.segments.iter().map(|s| s.ident.to_string());
    Some(parts.collect::<Vec<_>>().join("::"))
}

/// Every value a function returns.
struct Ends<'a> {
    ty: &'a str,
    types: &'a Types,
    fit: bool,
}

impl Ends<'_> {
    fn block(&mut self, b: &mut Block) {
        match b.stmts.last_mut() {
            Some(Stmt::Expr(e, None)) => self.end(e),
            Some(Stmt::Expr(Expr::Return(_), _)) => {}
            _ => self.fit = false,
        }
    }

    fn end(&mut self, e: &mut Expr) {
        match e {
            Expr::If(i) => {
                self.block(&mut i.then_branch);
                match &mut i.else_branch {
                    Some((_, other)) => self.end(other),
                    None => self.fit = false,
                }
            }
            Expr::Block(b) => self.block(&mut b.block),
            Expr::Return(_) => {}
            e => match value(e, self.ty, self.types) {
                Some(new) => *e = new,
                None => self.fit = false,
            },
        }
    }
}

impl VisitMut for Ends<'_> {
    fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
        match &mut r.expr {
            Some(e) => self.end(e),
            None => self.fit = false,
        }
    }

    fn visit_expr_closure_mut(&mut self, _: &mut syn::ExprClosure) {}
}

/// `e` of `e as ty`, and that type.
fn cast(e: &Expr) -> Option<(&Expr, String)> {
    let Expr::Cast(c) = bare(e) else { return None };
    let syn::Type::Path(p) = &*c.ty else {
        return None;
    };
    Some((bare(&c.expr), p.path.get_ident()?.to_string()))
}

/// The variables that hold such a result, and whether everything only reads
/// the declared part of it.
struct Reads<'a> {
    id: u32,
    ty: &'a str,
    symbols: &'a BTreeMap<String, u32>,
    held: BTreeSet<String>,
    bound: BTreeMap<String, usize>,
    fit: bool,
}

impl Reads<'_> {
    fn is(&self, e: &Expr) -> bool {
        callee(e, self.symbols) == Some(self.id)
            || path_name(e).is_some_and(|n| self.held.contains(&n))
    }

    fn arguments(&mut self, e: &Expr) {
        if let Expr::Call(c) = e {
            c.args.iter().for_each(|a| self.visit_expr(a));
        }
    }
}

impl<'a> Visit<'a> for Reads<'_> {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        *self.bound.entry(p.ident.to_string()).or_default() += 1;
    }

    fn visit_local(&mut self, l: &'a syn::Local) {
        if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
            && p.mutability.is_none()
            && callee(bare(&init.expr), self.symbols) == Some(self.id)
        {
            self.held.insert(p.ident.to_string());
            self.visit_pat_ident(p);
            return self.arguments(bare(&init.expr));
        }
        visit::visit_local(self, l);
    }

    fn visit_expr(&mut self, e: &'a Expr) {
        if let Some((inner, to)) = cast(e)
            && self.is(inner)
        {
            self.fit &= bits(&to) <= bits(self.ty) && bits(&to).is_some();
            return self.arguments(inner);
        }
        self.fit &= !self.is(e);
        visit::visit_expr(self, e);
    }
}

/// `x as i32` where `x` is one by now.
struct Same<'a>(&'a Reads<'a>);

impl VisitMut for Same<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Some((inner, to)) = cast(e)
            && self.0.is(inner)
            && to == self.0.ty
        {
            *e = inner.clone();
        }
    }
}

/// `results` has the declared type of the results that are integers.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    results: &BTreeMap<u32, String>,
) {
    for (&id, ty) in results {
        let Some(f) = group.get(&id) else { continue };
        if f.answer != Answer::Word || f.stops || f.results != ["u32"] || ty == "u32" {
            continue;
        }
        let types = locals(f);
        let mut ends = Ends {
            ty,
            types: &types,
            fit: bits(ty).is_some(),
        };
        let mut block = f.block.clone();
        ends.visit_block_mut(&mut block);
        ends.block(&mut block);
        let reads: BTreeMap<u32, Reads<'_>> = group
            .iter()
            .map(|(&caller, f)| {
                let mut reads = Reads {
                    id,
                    ty,
                    symbols,
                    held: BTreeSet::new(),
                    bound: BTreeMap::new(),
                    fit: true,
                };
                reads.visit_block(&f.block);
                reads.fit &= reads.held.iter().all(|n| reads.bound[n] == 1);
                (caller, reads)
            })
            .collect();
        if !ends.fit || reads.values().any(|r| !r.fit) {
            continue;
        }
        for (caller, reads) in &reads {
            let f = group.get_mut(caller).unwrap();
            Same(reads).visit_block_mut(&mut f.block);
            let held = reads.held.iter().map(|n| (n.clone(), ty.clone()));
            f.types.extend(held);
        }
        let f = group.get_mut(&id).unwrap();
        f.block = block;
        f.results[0].clone_from(ty);
    }
}

#[cfg(test)]
mod tests {
    use super::super::own::{Answer, example};
    use super::*;

    fn settled(callee: &str, caller: &str, ty: &str) -> (String, String, String) {
        let mut one = example(callee, &[]);
        one.answer = Answer::Word;
        one.results = vec!["u32".into()];
        let mut group = BTreeMap::from([(1, one), (2, example(caller, &[]))]);
        let symbols = BTreeMap::from([("pick".to_owned(), 1)]);
        settle(&mut group, &symbols, &BTreeMap::from([(1, ty.to_owned())]));
        let out = |id| super::super::flow::text(&group[&id].block).replace(' ', "");
        (group[&1].results[0].clone(), out(1), out(2))
    }

    #[test]
    fn constants_and_flags_take_the_declared_type() {
        let (ty, out, caller) = settled(
            "fn f(a: u32, b: bool) { if a == 0 { return 1; } if b { u32::from(!b) } else { 0xffff } }",
            "fn g(a: u32) { let n = pick(a, true); g(n as u16); h(pick(a, false) as i16); }",
            "i16",
        );
        assert_eq!(ty, "i16");
        assert!(out.contains("i16::from(!b)"), "{out}");
        assert!(out.contains("else{-1}"), "{out}");
        assert!(caller.contains("g(nasu16)"), "{caller}");
        assert!(caller.contains("h(pick(a,false))"), "{caller}");
    }

    #[test]
    fn a_result_that_is_read_whole_or_does_not_fit_stays_a_word() {
        let source = "fn f(a: u32) { if a == 0 { 0xffff } else { 1 } }";
        for (callee, caller) in [
            (source, "fn g(a: u32) { let n = pick(a); h(n); }"),
            (source, "fn g(a: u32) { h(pick(a)); }"),
            (source, "fn g(a: u32) { h(pick(a) as i32); }"),
            ("fn f(a: u32) { 0x10000 }", "fn g() {}"),
            ("fn f(a: u32) { a }", "fn g() {}"),
        ] {
            let (ty, out, _) = settled(callee, caller, "i16");
            assert_eq!(ty, "u32", "{out} {caller}");
        }
    }
}
