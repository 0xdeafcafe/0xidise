//! Bit patterns as the standard library or a plain test says them.
//!
//! A pattern is here only if both forms were compared on every `u32`. The
//! ignored test repeats that. Zero is where such functions tend to disagree:
//! `x & (x - 1) == 0` holds for it and `is_power_of_two` does not.

use super::flow::{negated, text};
use super::surface::{bare, number, path_name};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, parse_quote};

/// What each pattern became, for the list of proofs.
pub const MASKED: &str = "wrapping negation of a flag plus 1 as its opposite";
pub const POWER: &str = "x > 1 and x & (x - 1) == 0 as is_power_of_two";
pub const LOG: &str = "shift loop as checked_ilog2, 0 for 0";
pub const SIGN: &str = "sign of a low part as a test of its top bit";

type Types = BTreeMap<String, String>;

/// `x.name(arg)`: the receiver and the argument.
fn method<'a>(e: &'a Expr, name: &str) -> Option<(&'a Expr, &'a Expr)> {
    let Expr::MethodCall(m) = bare(e) else {
        return None;
    };
    (m.method == name && m.args.len() == 1).then(|| (&*m.receiver, &m.args[0]))
}

/// `u8::from(flag)` of a comparison or a combination of them.
fn from_flag(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Call(c) = bare(e) else { return None };
    let name = text(&c.func).replace(' ', "");
    let flag = c.args.first().filter(|_| c.args.len() == 1)?;
    let Expr::Binary(b) = bare(flag) else {
        return None;
    };
    let test = matches!(
        b.op,
        BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
    );
    let unsigned = ["u8::from", "u16::from", "u32::from"].contains(&name.as_str());
    (test && unsigned).then_some((&*c.func, flag))
}

/// `0 - from(flag) + 1` is 1 without the flag and 0 with it.
fn opposite(e: &Expr) -> Option<Expr> {
    let (zero, value) = method(e, "wrapping_sub")?;
    let (func, flag) = from_flag(value)?;
    // With a NaN the opposite of `<` is not `>=`.
    let flag = negated(flag).unwrap_or_else(|| parse_quote!(!(#flag)));
    (number(zero) == Some(0)).then(|| parse_quote!(#func(#flag)))
}

struct Idioms<'a> {
    types: &'a Types,
    used: Vec<&'static str>,
}

impl Idioms<'_> {
    fn word(&self, e: &Expr) -> Option<String> {
        path_name(e).filter(|n| self.types.get(n).is_some_and(|t| t == "u32"))
    }

    /// `((x >> 8) as i8) < 0` asks for bit 15.
    fn sign(&self, e: &Expr) -> Option<Expr> {
        let Expr::Binary(test) = e else { return None };
        let Expr::Cast(cast) = bare(&test.left) else {
            return None;
        };
        let width = match text(&cast.ty).as_str() {
            "i8" => 8,
            "i16" => 16,
            _ => return None,
        };
        let (x, shift) = match bare(&cast.expr) {
            Expr::Binary(b) if matches!(b.op, BinOp::Shr(_)) => (bare(&b.left), number(&b.right)?),
            x => (x, 0),
        };
        self.word(x)?;
        let top = u32::try_from(shift).ok()?.checked_add(width - 1)?;
        let bit = 1u32.checked_shl(top)?;
        let bit: Expr = syn::parse_str(&format!("{bit:#x}")).unwrap();
        match (&test.op, number(&test.right)?) {
            (BinOp::Lt(_), 0) => Some(parse_quote!(#x & #bit != 0)),
            (BinOp::Ge(_), 0) => Some(parse_quote!(#x & #bit == 0)),
            _ => None,
        }
    }

    /// `x > 1 && x & x.wrapping_sub(1) == 0`.
    fn power(&self, e: &Expr) -> Option<Expr> {
        let Expr::Binary(both) = e else { return None };
        let (Expr::Binary(more), Expr::Binary(none)) = (bare(&both.left), bare(&both.right)) else {
            return None;
        };
        let x = self.word(&more.left)?;
        let Expr::Binary(mask) = bare(&none.left) else {
            return None;
        };
        let less = |e: &Expr| {
            method(e, "wrapping_sub").is_some_and(|(of, one)| {
                path_name(of).as_ref() == Some(&x) && number(one) == Some(1)
            })
        };
        let same = |e: &Expr| path_name(e).as_ref() == Some(&x);
        let masked = less(&mask.left) && same(&mask.right) || same(&mask.left) && less(&mask.right);
        let found = matches!(both.op, BinOp::And(_))
            && matches!(more.op, BinOp::Gt(_))
            && number(&more.right) == Some(1)
            && matches!(none.op, BinOp::Eq(_))
            && number(&none.right) == Some(0)
            && matches!(mask.op, BinOp::BitAnd(_))
            && masked;
        let (left, x) = (&both.left, bare(&more.left));
        found.then(|| parse_quote!(#left && #x.is_power_of_two()))
    }
}

impl VisitMut for Idioms<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        let mut at = 0;
        while at + 1 < b.stmts.len() {
            if let Stmt::Local(l) = &b.stmts[at]
                && let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && p.mutability.is_none()
                && let Some(new) = opposite(&init.expr)
                && let [Stmt::Expr(end, None)] = &b.stmts[at + 1..]
                && let Some((x, one)) = method(end, "wrapping_add")
                && path_name(x).is_some_and(|x| p.ident == x)
                && number(one) == Some(1)
            {
                b.stmts.truncate(at);
                b.stmts.push(Stmt::Expr(new, None));
                self.used.push(MASKED);
            }
            at += 1;
        }
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Some((x, one)) = method(e, "wrapping_add")
            && number(one) == Some(1)
            && let Some(new) = opposite(x)
        {
            *e = new;
            self.used.push(MASKED);
        } else if let Some(new) = self.power(e) {
            *e = new;
            self.used.push(POWER);
        } else if let Some(new) = self.sign(e) {
            *e = new;
            self.used.push(SIGN);
        }
    }
}

fn flat(t: TokenStream, out: &mut Vec<String>) {
    for t in t {
        if let TokenTree::Group(g) = t {
            out.push(format!("{:?}", g.delimiter()));
            flat(g.stream(), out);
            out.push("end".into());
        } else {
            out.push(t.to_string());
        }
    }
}

/// Match a whole body with a pattern in which `Name_` stands for one name.
fn whole(b: &Block, pattern: &Block) -> Option<BTreeMap<String, String>> {
    let (mut code, mut wanted) = (Vec::new(), Vec::new());
    flat(b.to_token_stream(), &mut code);
    flat(pattern.to_token_stream(), &mut wanted);
    let mut found = BTreeMap::new();
    let same = code.len() == wanted.len()
        && code.iter().zip(&wanted).all(|(code, wanted)| {
            if !wanted.ends_with('_') || wanted.len() < 2 {
                return code == wanted;
            }
            *found.entry(wanted.clone()).or_insert_with(|| code.clone()) == *code
        });
    let mut names: Vec<_> = found.values().collect();
    names.sort();
    names.dedup();
    (same && names.len() == found.len()).then_some(found)
}

/// The position of the highest set bit, found by shifting.
fn log(b: &Block, types: &Types) -> Option<Block> {
    let pattern = parse_quote!({
        if X_ == 0 || X_ == 1 {
            return 0;
        }
        let mut N_ = 0u32;
        let mut S_ = X_;
        loop {
            let Half_ = S_ >> 1;
            let Next_ = N_.wrapping_add(1);
            if Half_ == 1 {
                return Next_ as Type_;
            }
            (N_, S_) = (Next_, Half_);
        }
    });
    let found = whole(b, &pattern)?;
    let x = &found["X_"];
    if types.get(x).is_none_or(|t| t != "u32") {
        return None;
    }
    let (x, ty) = (
        super::surface::ident(x),
        super::surface::ident(&found["Type_"]),
    );
    Some(parse_quote!({ #x.checked_ilog2().unwrap_or(0) as #ty }))
}

#[derive(Default)]
struct Bound(BTreeMap<String, usize>);

impl<'a> syn::visit::Visit<'a> for Bound {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        *self.0.entry(p.ident.to_string()).or_default() += 1;
    }
}

/// `types` has the inputs and variables, `input` says which are inputs.
/// Returns what was replaced.
pub(super) fn settle(
    b: &mut Block,
    types: &Types,
    input: &dyn Fn(&str) -> bool,
) -> Vec<&'static str> {
    // A name that is bound twice can have two types.
    let mut bound = Bound::default();
    syn::visit::Visit::visit_block(&mut bound, b);
    let mut kept = types.clone();
    kept.retain(|name, _| {
        let within = bound.0.get(name).copied().unwrap_or_default();
        within + usize::from(input(name)) < 2
    });
    let mut idioms = Idioms {
        types: &kept,
        used: Vec::new(),
    };
    if let Some(new) = log(b, &kept) {
        *b = new;
        return vec![LOG];
    }
    idioms.visit_block_mut(b);
    idioms.used
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settled(source: &str) -> (String, Vec<&'static str>) {
        let mut f: syn::ItemFn = syn::parse_str(source).unwrap();
        let types = BTreeMap::from([("x".to_owned(), "u32".to_owned())]);
        let used = settle(&mut f.block, &types, &|_| true);
        (text(&f.block).replace(' ', ""), used)
    }

    const FLOOR: &str = "fn f(x: u32) -> i16 { if x == 0 || x == 1 { return 0; } let mut i = 0u32; let mut s = x; loop { let h = s >> 1; let n = i.wrapping_add(1); if h == 1 { return n as i16; } (i, s) = (n, h); } }";

    #[test]
    fn proven_patterns_are_replaced() {
        let (out, used) = settled(
            "fn f(x: u32) -> u8 { let v = 0u8.wrapping_sub(u8::from(x.wrapping_sub(1) & x != 0)); v.wrapping_add(1) }",
        );
        assert_eq!(out, "{u8::from(x.wrapping_sub(1)&x==0)}");
        assert_eq!(used, [MASKED]);
        let (out, _) = settled(
            "fn f(x: u32, y: u32) -> u8 { 0u8.wrapping_sub(u8::from(x < y)).wrapping_add(1) }",
        );
        assert_eq!(out, "{u8::from(!(x<y))}");
        let (out, used) =
            settled("fn f(x: u32) -> i32 { i32::from(x > 1 && x & x.wrapping_sub(1) == 0) }");
        assert_eq!(out, "{i32::from(x>1&&x.is_power_of_two())}");
        assert_eq!(used, [POWER]);
        let (out, used) = settled(FLOOR);
        assert_eq!(out, "{x.checked_ilog2().unwrap_or(0)asi16}");
        assert_eq!(used, [LOG]);
    }

    #[test]
    fn a_variable_that_is_bound_once_has_its_type() {
        let mut b: Block =
            syn::parse_str("{ let v = g(); if ((v >> 8) as i8) < 0 { h() } }").unwrap();
        let types = BTreeMap::from([("v".to_owned(), "u32".to_owned())]);
        settle(&mut b, &types, &|_| false);
        assert!(text(&b).replace(' ', "").contains("v&0x8000!=0"));
    }

    #[test]
    fn what_differs_at_zero_or_by_a_number_stays() {
        for source in [
            // True for zero.
            "fn f(x: u32) -> bool { x & x.wrapping_sub(1) == 0 }",
            "fn f(x: u32) -> bool { x > 2 && x & x.wrapping_sub(1) == 0 }",
            "fn f(x: u32) -> bool { x > 1 && x & x.wrapping_sub(2) == 0 }",
            "fn f(x: u32) -> bool { x > 1 && x & y.wrapping_sub(1) == 0 }",
            "fn f(x: u32) -> bool { ((x >> 25) as i8) < 0 }",
            "fn f(y: i32) -> bool { ((y >> 8) as i8) < 0 }",
            "fn f(x: u32) -> bool { let x = g(); ((x >> 8) as i8) < 0 }",
            "fn f(x: u32) -> bool { ((x >> 8) as i8) < 1 }",
            "fn f(x: u32) -> u8 { 1u8.wrapping_sub(u8::from(x != 0)).wrapping_add(1) }",
            &FLOOR.replace("0u32", "1u32"),
            &FLOOR.replace("s >> 1", "s >> 2"),
            &FLOOR.replace("return 0", "return 1"),
        ] {
            let (_, used) = settled(source);
            assert!(used.is_empty(), "{source}");
        }
    }

    #[test]
    fn the_sign_of_a_low_part_is_one_bit() {
        for (from, to) in [
            ("((x >> 8) as i8) < 0", "x&0x8000!=0"),
            ("(x as i16) >= 0", "x&0x8000==0"),
        ] {
            let (body, used) = settled(&format!("fn f(x: u32) -> bool {{ {from} }}"));
            assert_eq!(used, [SIGN]);
            assert!(body.contains(to), "{body}");
        }
    }

    fn floor(x: u32) -> u32 {
        if x == 0 || x == 1 {
            return 0;
        }
        let (mut i, mut s) = (0, x);
        loop {
            (i, s) = (i + 1, s >> 1);
            if s == 1 {
                return i;
            }
        }
    }

    fn equal(x: u32) {
        let mask = x & x.wrapping_sub(1);
        let negated = 0u8.wrapping_sub(u8::from(mask != 0)).wrapping_add(1);
        assert_eq!(negated, u8::from(mask == 0), "{x:#x}");
        assert_eq!(x > 1 && mask == 0, x > 1 && x.is_power_of_two(), "{x:#x}");
        assert_eq!(floor(x), x.checked_ilog2().unwrap_or(0), "{x:#x}");
        assert_eq!(((x >> 8) as i8) < 0, x & 0x8000 != 0, "{x:#x}");
        assert_eq!((x as i16) >= 0, x & 0x8000 == 0, "{x:#x}");
    }

    #[test]
    fn both_forms_agree_around_every_power() {
        (0..=0xffff).for_each(equal);
        for bit in 16..32 {
            (0..64).for_each(|n| equal((1u32 << bit).wrapping_sub(32).wrapping_add(n)));
        }
        equal(u32::MAX);
    }

    #[test]
    #[ignore = "all 2^32 values: a minute in a release build"]
    fn both_forms_agree_for_every_word() {
        (0..=u32::MAX).for_each(equal);
    }
}
