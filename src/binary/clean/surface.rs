//! The finished form of one emitted function: typed parameters and result,
//! real names, and none of the word arithmetic that only existed to move
//! values through registers. Works on the syntax tree of the emitted Rust.
use super::{Interface, Parameter, Place, Scalar, WORD};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Lit, Pat, Stmt, UnOp, parse_quote};

pub(super) struct World<'a> {
    pub symbols: &'a BTreeMap<String, u32>,
    pub faces: &'a BTreeMap<u32, Interface>,
    pub homes: &'a BTreeMap<u32, (String, String)>,
}

pub(super) fn bare(e: &Expr) -> &Expr {
    match e {
        Expr::Paren(p) => bare(&p.expr),
        Expr::Group(g) => bare(&g.expr),
        e => e,
    }
}

pub(super) fn ident(name: &str) -> syn::Ident {
    syn::Ident::new(name, proc_macro2::Span::call_site())
}

pub(super) fn path_name(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Path(p) if p.qself.is_none() => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

/// An integer literal or `u32::MAX`, with its value.
pub(super) fn number(e: &Expr) -> Option<u64> {
    match bare(e) {
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => n.base10_parse().ok(),
            _ => None,
        },
        Expr::Path(p) => {
            let text = p.to_token_stream().to_string().replace(' ', "");
            Some(match text.as_str() {
                "u8::MAX" => u8::MAX.into(),
                "u16::MAX" => u16::MAX.into(),
                "u32::MAX" => u32::MAX.into(),
                "u64::MAX" => u64::MAX,
                _ => return None,
            })
        }
        _ => None,
    }
}

fn integer(value: i128, suffix: &str) -> Expr {
    let digits = if value > 0xfff && value & (value + 1) != 0 && value % 10 != 0 {
        format!("{value:#x}")
    } else {
        value.unsigned_abs().to_string()
    };
    let separator = if digits.starts_with("0x") && !suffix.is_empty() {
        "_"
    } else {
        ""
    };
    let sign = if value < 0 { "-" } else { "" };
    syn::parse_str(&format!("{sign}{digits}{separator}{suffix}")).unwrap()
}

/// `owner.rows[..].field` without the indices, or nothing if it is no place.
pub(super) fn place_key(e: &Expr) -> Option<String> {
    Some(match bare(e) {
        Expr::Path(_) => path_name(e)?,
        Expr::Field(f) => {
            let member = f.member.to_token_stream();
            format!("{}.{member}", place_key(&f.base)?)
        }
        Expr::Index(i) => format!("{}[]", place_key(&i.expr)?),
        Expr::MethodCall(m) if m.args.is_empty() => {
            format!("{}.{}()", place_key(&m.receiver)?, m.method)
        }
        _ => return None,
    })
}

/// The type an expression certainly has.
pub(super) fn type_of(e: &Expr, types: &BTreeMap<String, String>) -> Option<String> {
    let last = |b: &Block| match b.stmts.last()? {
        Stmt::Expr(e, None) => type_of(e, types),
        _ => None,
    };
    match bare(e) {
        Expr::If(i) => last(&i.then_branch).or_else(|| type_of(&i.else_branch.as_ref()?.1, types)),
        Expr::Block(b) => last(&b.block),
        Expr::Field(f) => {
            let member = f.member.to_token_stream();
            let ty = |key: String| types.get(&key).cloned();
            place_key(e)
                .and_then(ty)
                .or_else(|| ty(format!(".{member}")))
                .filter(|t| !t.is_empty())
        }
        Expr::Index(_) => types.get(&place_key(e)?).cloned(),
        Expr::Cast(c) => Some(c.ty.to_token_stream().to_string()),
        Expr::Path(_) => match path_name(e) {
            Some(name) => types.get(&name).cloned(),
            None => {
                let text = e.to_token_stream().to_string().replace(' ', "");
                text.strip_suffix("::MAX").map(str::to_owned)
            }
        },
        Expr::Lit(l) => match &l.lit {
            Lit::Bool(_) => Some("bool".into()),
            Lit::Int(n) if !n.suffix().is_empty() => Some(n.suffix().into()),
            _ => None,
        },
        Expr::Unary(u) => type_of(&u.expr, types),
        Expr::Binary(b) => match b.op {
            BinOp::Eq(_)
            | BinOp::Ne(_)
            | BinOp::Lt(_)
            | BinOp::Le(_)
            | BinOp::Gt(_)
            | BinOp::Ge(_)
            | BinOp::And(_)
            | BinOp::Or(_) => Some("bool".into()),
            BinOp::Shl(_) | BinOp::Shr(_) => type_of(&b.left, types),
            _ => type_of(&b.left, types).or_else(|| type_of(&b.right, types)),
        },
        Expr::MethodCall(m) => {
            let name = m.method.to_string();
            if name == "to_bits" || name == "count_ones" || name.ends_with("_zeros") {
                Some("u32".into())
            } else if name == "is_some" || name == "is_none" {
                Some("bool".into())
            } else if [
                "to_f32",
                "relation",
                "trunc_i32",
                "round_i32",
                "sign_exponent",
            ]
            .contains(&name.as_str())
            {
                // What leaves an `Extended` is words.
                Some("u32".into())
            } else if ["to_f64", "trunc_i64", "round_i64", "significand"].contains(&name.as_str()) {
                Some("u64".into())
            } else if name == "unwrap_or"
                && let Expr::MethodCall(inner) = bare(&m.receiver)
                && inner.method.to_string().starts_with("checked_sh")
            {
                type_of(&inner.receiver, types)
            } else if name.starts_with("wrapping_") || name.starts_with("rotate_") {
                type_of(&m.receiver, types)
            } else {
                None
            }
        }
        Expr::Call(c) => {
            let text = c.func.to_token_stream().to_string().replace(' ', "");
            if text.starts_with("Float32::") {
                return Some("u32".into());
            }
            if text == "f64::to_bits" || text == "Unfinished::read_ticks" {
                return Some("u64".into());
            }
            text.strip_suffix("::from").map(str::to_owned)
        }
        _ => None,
    }
}

fn bits(ty: &str) -> Option<u32> {
    Some(match ty {
        "bool" => 1,
        "u8" | "i8" => 8,
        "u16" | "i16" => 16,
        "u32" | "i32" => 32,
        "u64" | "i64" => 64,
        _ => return None,
    })
}

struct Tidy<'a> {
    types: &'a BTreeMap<String, String>,
    /// Largest value of some variables.
    limits: &'a BTreeMap<String, u64>,
    /// Types of the parameters, which never change.
    fixed: &'a BTreeMap<String, String>,
    changed: bool,
}

/// The largest value of an unsigned expression, when a mask bounds it.
fn limit(e: &Expr, limits: &BTreeMap<String, u64>) -> Option<u64> {
    if let Some(n) = number(e) {
        return Some(n);
    }
    match bare(e) {
        Expr::Binary(b) if matches!(b.op, BinOp::BitAnd(_)) => {
            number(&b.right).or_else(|| number(&b.left))
        }
        Expr::Cast(c) => limit(&c.expr, limits).filter(|&n| {
            let ty = c.ty.to_token_stream().to_string();
            bits(&ty).is_some_and(|b| b > 6) && n < 128
        }),
        Expr::Call(c) if c.func.to_token_stream().to_string().ends_with(":: from") => {
            limit(c.args.first()?, limits)
        }
        e => limits.get(&path_name(e)?).copied(),
    }
}

impl Tidy<'_> {
    fn ty(&self, e: &Expr) -> Option<String> {
        type_of(e, self.types)
    }

    fn is_bool(&self, e: &Expr) -> bool {
        self.ty(e).as_deref() == Some("bool")
    }

    /// The operand of `u32::from(..)` and its target type.
    fn widened<'e>(&self, e: &'e Expr) -> Option<(String, &'e Expr)> {
        let Expr::Call(c) = bare(e) else { return None };
        let name = c.func.to_token_stream().to_string().replace(' ', "");
        let ty = name.strip_suffix("::from")?;
        bits(ty)?;
        let mut args = c.args.iter();
        Some((ty.to_owned(), args.next()?))
    }

    fn not(e: &Expr) -> Expr {
        if let Expr::Binary(b) = bare(e) {
            let op: Option<BinOp> = match b.op {
                BinOp::Eq(_) => Some(parse_quote!(!=)),
                BinOp::Ne(_) => Some(parse_quote!(==)),
                // A float comparison with a NaN is false either way.
                _ if !matches!(type_of(&b.left, &BTreeMap::new()), Some(t) if bits(&t).is_some()) => {
                    None
                }
                BinOp::Lt(_) => Some(parse_quote!(>=)),
                BinOp::Ge(_) => Some(parse_quote!(<)),
                BinOp::Gt(_) => Some(parse_quote!(<=)),
                BinOp::Le(_) => Some(parse_quote!(>)),
                _ => None,
            };
            if let Some(op) = op {
                let mut b = b.clone();
                b.op = op;
                return Expr::Binary(b);
            }
        }
        if let Expr::Unary(u) = bare(e)
            && matches!(u.op, UnOp::Not(_))
        {
            return bare(&u.expr).clone();
        }
        let e = bare(e);
        parse_quote!(!(#e))
    }

    fn step(&self, e: &Expr) -> Option<Expr> {
        match e {
            // The printer puts back the ones that matter.
            Expr::Paren(p) => Some((*p.expr).clone()),
            Expr::Cast(c) => {
                let to = c.ty.to_token_stream().to_string();
                let width = bits(&to)?;
                if let Some(n) = number(&c.expr) {
                    let shift = 128 - width;
                    let v = i128::from(n) << shift;
                    let v = if to.starts_with('i') {
                        v >> shift
                    } else {
                        ((v as u128) >> shift) as i128
                    };
                    return Some(integer(v, &to));
                }
                if self.ty(&c.expr).as_deref() == Some(&to) {
                    return Some(bare(&c.expr).clone());
                }
                if let Expr::Cast(inner) = bare(&c.expr) {
                    // Only the low bits survive, and the first cast kept them.
                    let middle = bits(&inner.ty.to_token_stream().to_string())?;
                    let from = &inner.expr;
                    let ty = &c.ty;
                    let known = self.ty(from).and_then(|t| bits(&t));
                    if width <= middle {
                        return Some(parse_quote!((#from) as #ty));
                    }
                    // Widened without a sign, then again.
                    if known.is_some_and(|k| k < middle)
                        && self.ty(from).is_some_and(|t| !t.starts_with('i'))
                    {
                        return Some(parse_quote!((#from) as #ty));
                    }
                }
                if let Some((middle, from)) = self.widened(&c.expr) {
                    let ty = &c.ty;
                    // Whatever has a lossless conversion is unsigned.
                    if width <= 16 {
                        return Some(parse_quote!((#from) as #ty));
                    }
                    bits(&self.ty(from)?)?;
                    if width <= bits(&middle)? && self.ty(from)?.starts_with(['u', 'b']) {
                        return Some(parse_quote!(#ty::from(#from)));
                    }
                }
                None
            }
            Expr::Call(c) => {
                let name = c.func.to_token_stream().to_string().replace(' ', "");
                let from = c.args.first()?;
                if name == "f32::from_bits"
                    && let Expr::MethodCall(m) = bare(from)
                    && m.method == "to_bits"
                {
                    return Some(bare(&m.receiver).clone());
                }
                let (to, from) = self.widened(e)?;
                if let Some((_, inner)) = self.widened(from) {
                    let to = ident(&to);
                    return Some(parse_quote!(#to::from(#inner)));
                }
                if self.ty(from).as_deref() == Some(&to) {
                    return Some(bare(from).clone());
                }
                number(from).map(|n| integer(n.into(), &to))
            }
            Expr::MethodCall(m) => {
                // A shift that cannot overflow is a plain shift.
                if m.method == "unwrap_or"
                    && let Expr::MethodCall(inner) = bare(&m.receiver)
                    && number(m.args.first()?) == Some(0)
                {
                    let by = inner.args.first()?;
                    let width = bits(&self.ty(&inner.receiver)?)?;
                    if limit(by, self.limits)? >= width.into() {
                        return None;
                    }
                    let by = match bare(by) {
                        Expr::Cast(c) => &c.expr,
                        by => by,
                    };
                    let from = &inner.receiver;
                    return match inner.method.to_string().as_str() {
                        "checked_shl" => Some(parse_quote!((#from) << (#by))),
                        "checked_shr" => Some(parse_quote!((#from) >> (#by))),
                        _ => None,
                    };
                }
                if m.method == "min" && limit(&m.receiver, self.limits)? <= number(m.args.first()?)?
                {
                    return Some(match bare(&m.receiver) {
                        Expr::Cast(c) if limit(&c.expr, self.limits).is_some() => (*c.expr).clone(),
                        e => e.clone(),
                    });
                }
                None
            }
            Expr::If(i) => {
                let one = |b: &Block| match &b.stmts[..] {
                    [Stmt::Expr(e, None)] => Some(e.clone()),
                    _ => None,
                };
                let truth = |e: &Expr| match bare(e) {
                    Expr::Lit(l) => match &l.lit {
                        Lit::Bool(b) => Some(b.value),
                        _ => None,
                    },
                    _ => None,
                };
                let (_, other) = i.else_branch.as_ref()?;
                if let (Some(a), Expr::Block(b)) = (one(&i.then_branch), &**other)
                    && let Some(b) = one(&b.block)
                {
                    match (truth(&a), truth(&b)) {
                        (Some(true), Some(false)) => return Some((*i.cond).clone()),
                        (Some(false), Some(true)) => return Some(Self::not(&i.cond)),
                        _ => {}
                    }
                }
                // `else { if .. }`
                if let Expr::Block(b) = &**other
                    && let Some(inner @ Expr::If(_)) = one(&b.block)
                {
                    let mut i = i.clone();
                    i.else_branch.as_mut()?.1 = Box::new(inner);
                    return Some(Expr::If(i));
                }
                None
            }
            Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) && self.is_bool(&u.expr) => {
                match bare(&u.expr) {
                    Expr::Binary(_) => {
                        Some(Self::not(&u.expr)).filter(|e| !matches!(e, Expr::Unary(_)))
                    }
                    Expr::Unary(_) => Some(Self::not(&u.expr)),
                    _ => None,
                }
            }
            Expr::Binary(b) => self.binary(b),
            _ => None,
        }
    }

    fn binary(&self, b: &syn::ExprBinary) -> Option<Expr> {
        // No unsigned number is below zero.
        if number(&b.right) == Some(0)
            && self.ty(&b.left).is_some_and(|t| t.starts_with('u'))
            && let Some(op) = match b.op {
                BinOp::Le(_) => Some(parse_quote!(==)),
                BinOp::Gt(_) => Some(parse_quote!(!=)),
                _ => None,
            }
        {
            let mut b = b.clone();
            b.op = op;
            return Some(Expr::Binary(b));
        }
        // A flag as a number, compared with a number.
        if matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_)) {
            let n = number(&b.right);
            let equal = matches!(b.op, BinOp::Eq(_));
            if let (Some(x), Some(y)) = (number(&b.left), n) {
                let v = (x == y) == equal;
                return Some(parse_quote!(#v));
            }
            let op = &b.op;
            // `x - 2 == 1`
            if let Expr::MethodCall(m) = bare(&b.left)
                && let Some(n) = n
                && let Some(by) = m.args.first().and_then(number)
                && let Some(ty) = self.ty(&m.receiver)
                && let Some(width) = bits(&ty)
                && ty.starts_with('u')
            {
                let sum = match m.method.to_string().as_str() {
                    "wrapping_sub" => Some(n.wrapping_add(by)),
                    "wrapping_add" => Some(n.wrapping_sub(by)),
                    _ => None,
                };
                if let Some(sum) = sum {
                    let v = integer((sum & (u64::MAX >> (64 - width))).into(), &ty);
                    let from = &m.receiver;
                    return Some(parse_quote!((#from) #op #v));
                }
            }
            // Same bits, so compare the originals.
            if let Expr::Cast(l) = bare(&b.left)
                && let Some(from) = self.ty(&l.expr)
                && bits(&from) == bits(&l.ty.to_token_stream().to_string())
            {
                let from_width = bits(&from)?;
                let x = &l.expr;
                if let Some(n) = n {
                    let shift = 128 - from_width;
                    let v = integer((i128::from(n) << shift) >> shift, "");
                    return from.starts_with('i').then(|| parse_quote!((#x) #op #v));
                }
                if let Expr::Cast(r) = bare(&b.right)
                    && self.ty(&r.expr).as_deref() == Some(&from)
                {
                    let y = &r.expr;
                    return Some(parse_quote!((#x) #op (#y)));
                }
            }
            let flag = match bare(&b.left) {
                Expr::Cast(c) if self.is_bool(&c.expr) => Some(&*c.expr),
                e => self
                    .widened(e)
                    .map(|w| w.1)
                    .filter(|inner| self.is_bool(inner)),
            };
            if let (Some(n @ 0..=1), Some(flag)) = (n, flag) {
                let keep = matches!(b.op, BinOp::Eq(_)) == (n == 1);
                return Some(if keep {
                    bare(flag).clone()
                } else {
                    Self::not(flag)
                });
            }
        }
        // The other operand already gives the type.
        let shift = matches!(
            b.op,
            BinOp::Shl(_) | BinOp::Shr(_) | BinOp::ShlAssign(_) | BinOp::ShrAssign(_)
        );
        let left = number(&b.left).is_none();
        if left && let Some(short) = unsuffixed(&b.right) {
            let mut b = b.clone();
            *b.right = short;
            return Some(Expr::Binary(b));
        }
        if !left
            && !shift
            && number(&b.right).is_none()
            && let Some(short) = unsuffixed(&b.left)
        {
            let mut b = b.clone();
            *b.left = short;
            return Some(Expr::Binary(b));
        }
        None
    }
}

/// The same literal without its type.
fn unsuffixed(e: &Expr) -> Option<Expr> {
    let Expr::Lit(l) = bare(e) else { return None };
    let Lit::Int(n) = &l.lit else { return None };
    if n.suffix().is_empty() {
        return None;
    }
    let text = n.to_string();
    let text = text.strip_suffix(n.suffix())?.trim_end_matches('_');
    syn::parse_str(text).ok()
}

impl VisitMut for Tidy<'_> {
    fn visit_arm_mut(&mut self, a: &mut syn::Arm) {
        visit_mut::visit_arm_mut(self, a);
        // The scrutinee gives the type.
        Labels.visit_pat_mut(&mut a.pat);
        if let Expr::Block(b) = &*a.body
            && let [Stmt::Expr(e @ Expr::Return(_), _)] = &b.block.stmts[..]
        {
            a.body = Box::new(e.clone());
            a.comma = Some(Default::default());
        }
    }

    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        // `let x = y; x`
        if let [.., Stmt::Local(l), Stmt::Expr(e, None)] = &b.stmts[..]
            && let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
            && path_name(e).is_some_and(|n| p.ident == n)
        {
            let e = (*init.expr).clone();
            b.stmts.truncate(b.stmts.len() - 2);
            b.stmts.push(Stmt::Expr(e, None));
            self.changed = true;
        }
        // A second name for a parameter.
        let alias = b.stmts.iter().position(|s| {
            matches!(s, Stmt::Local(l) if matches!((&l.pat, &l.init),
                (Pat::Ident(p), Some(init)) if p.mutability.is_none()
                    && path_name(&init.expr).is_some_and(|n| self.fixed.contains_key(&n))))
        });
        if let Some(at) = alias {
            let Stmt::Local(l) = b.stmts.remove(at) else {
                unreachable!()
            };
            let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
                unreachable!()
            };
            let (old, new) = (p.ident.to_string(), path_name(&init.expr).unwrap());
            for s in &mut b.stmts[at..] {
                Rename(&old, &new).visit_stmt_mut(s);
            }
            self.changed = true;
        }
        // Put the way out of a loop first: `if go_on { step; continue; } leave`.
        let Some(at) = b.stmts.iter().position(|s| {
            matches!(s, Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none()
                && matches!(i.then_branch.stmts.last(),
                    Some(Stmt::Expr(Expr::Continue(c), _)) if c.label.is_none()))
        }) else {
            return;
        };
        let leaves = matches!(
            b.stmts.last(),
            Some(Stmt::Expr(Expr::Return(_) | Expr::Break(_), _))
        );
        if !leaves || at + 1 == b.stmts.len() {
            return;
        }
        let rest = b.stmts.split_off(at + 1);
        let Some(Stmt::Expr(Expr::If(mut i), _)) = b.stmts.pop() else {
            unreachable!()
        };
        let mut step = std::mem::replace(&mut i.then_branch.stmts, rest);
        step.pop();
        i.cond = Box::new(Self::not(&i.cond));
        b.stmts.push(Stmt::Expr(Expr::If(i), None));
        b.stmts.append(&mut step);
        self.changed = true;
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        while let Some(new) = self.step(e) {
            *e = new;
            self.changed = true;
        }
        if let Expr::MethodCall(m) = e
            && m.method.to_string().starts_with("wrapping_")
        {
            for a in &mut m.args {
                if let Some(short) = unsuffixed(a) {
                    *a = short;
                }
            }
        }
    }
}

struct Labels;

impl VisitMut for Labels {
    fn visit_expr_lit_mut(&mut self, l: &mut syn::ExprLit) {
        if let Some(Expr::Lit(short)) = unsuffixed(&Expr::Lit(l.clone())) {
            *l = short;
        }
    }
}

struct Rename<'a>(&'a str, &'a str);

impl VisitMut for Rename<'_> {
    fn visit_ident_mut(&mut self, i: &mut syn::Ident) {
        if i == self.0 {
            *i = ident(self.1);
        }
    }
}

fn mentions(b: &[Stmt], name: &str) -> bool {
    struct Find<'a>(&'a str, bool);
    impl<'a> Visit<'a> for Find<'_> {
        fn visit_ident(&mut self, i: &'a syn::Ident) {
            self.1 |= i == self.0;
        }
    }
    let mut find = Find(name, false);
    b.iter().for_each(|s| find.visit_stmt(s));
    find.1
}

/// `x | 4` as `x |= 4`.
fn update(e: &Expr, name: &str) -> Option<Stmt> {
    let x = ident(name);
    if let Expr::Binary(b) = bare(e)
        && path_name(&b.left).as_deref() == Some(name)
        && !mentions(&[Stmt::Expr((*b.right).clone(), None)], name)
    {
        let y = &b.right;
        return Some(match b.op {
            BinOp::BitOr(_) => parse_quote!(#x |= #y;),
            BinOp::BitAnd(_) => parse_quote!(#x &= #y;),
            BinOp::BitXor(_) => parse_quote!(#x ^= #y;),
            _ => parse_quote!(#x = #e;),
        });
    }
    Some(parse_quote!(#x = #e;))
}

/// An `if` whose every arm is the same variable or an expression of it, as
/// statements that change it.
fn updates(i: &syn::ExprIf, name: &str) -> Option<Vec<Stmt>> {
    let arm = |b: &Block| -> Option<Vec<Stmt>> {
        let [Stmt::Expr(e, None)] = &b.stmts[..] else {
            return None;
        };
        match e {
            Expr::If(i) => updates(i, name),
            e if path_name(e).as_deref() == Some(name) => Some(Vec::new()),
            e => Some(vec![update(e, name)?]),
        }
    };
    let yes = arm(&i.then_branch)?;
    let no = match &*i.else_branch.as_ref()?.1 {
        Expr::If(i) => updates(i, name)?,
        Expr::Block(b) => arm(&b.block)?,
        _ => return None,
    };
    let c = &i.cond;
    Some(match (yes.is_empty(), no.is_empty()) {
        (true, true) => Vec::new(),
        (false, true) => vec![parse_quote!(if #c { #(#yes)* })],
        (true, false) => {
            let c = Tidy::not(c);
            vec![parse_quote!(if #c { #(#no)* })]
        }
        (false, false) => vec![match &no[..] {
            [Stmt::Expr(e @ Expr::If(_), None)] => {
                parse_quote!(if #c { #(#yes)* } else #e)
            }
            no => parse_quote!(if #c { #(#yes)* } else { #(#no)* }),
        }],
    })
}

/// Take a cast that every arm ends in out of the `if`.
fn shared_cast(e: &Expr) -> Option<(Expr, syn::Type)> {
    fn strip(e: &mut Expr, found: &mut Option<syn::Type>) -> bool {
        match e {
            Expr::If(i) => {
                block(&mut i.then_branch, found)
                    && i.else_branch.as_mut().is_some_and(|(_, e)| strip(e, found))
            }
            Expr::Block(b) => block(&mut b.block, found),
            Expr::Cast(c) => {
                let text = |ty: &syn::Type| ty.to_token_stream().to_string();
                if found.as_ref().is_some_and(|ty| text(ty) != text(&c.ty)) {
                    return false;
                }
                *found = Some((*c.ty).clone());
                *e = bare(&c.expr).clone();
                true
            }
            _ => false,
        }
    }
    fn block(b: &mut Block, found: &mut Option<syn::Type>) -> bool {
        match &mut b.stmts[..] {
            [Stmt::Expr(e, None)] => strip(e, found),
            _ => false,
        }
    }
    let (mut e, mut found) = (e.clone(), None);
    strip(&mut e, &mut found).then_some((e, found?))
}

/// A chain of `let b = if .. { a } else { a | 4 };` where nothing reads `a`
/// again is one variable that changes.
fn thread_state(b: &mut Block) {
    let mut at = 0;
    while at + 1 < b.stmts.len() {
        let name = match &b.stmts[at] {
            Stmt::Local(l) => match &l.pat {
                Pat::Ident(i) => i.ident.to_string(),
                _ => String::new(),
            },
            _ => String::new(),
        };
        // The next statement that mentions it must be the last one that does.
        let next = (at + 1..b.stmts.len())
            .find(|&n| !name.is_empty() && mentions(&b.stmts[n..=n], &name))
            .filter(|&n| !mentions(&b.stmts[n + 1..], &name));
        let mut state = name.clone();
        let mut mutable = false;
        let mut from = next;
        while let Some(n) = from {
            let (new, e, tail) = match &b.stmts[n] {
                Stmt::Local(l) => match (&l.pat, &l.init) {
                    (Pat::Ident(i), Some(init)) => {
                        (i.ident.to_string(), (*init.expr).clone(), false)
                    }
                    _ => break,
                },
                Stmt::Expr(e, None) if n + 1 == b.stmts.len() && mutable => {
                    (String::new(), e.clone(), true)
                }
                _ => break,
            };
            let (e, cast) = match tail.then(|| shared_cast(&e)).flatten() {
                Some((e, ty)) => (e, Some(ty)),
                None => (e, None),
            };
            let Expr::If(i) = &e else { break };
            if mentions(&[Stmt::Expr((*i.cond).clone(), None)], &state) {
                break;
            }
            let Some(mut changes) = updates(i, &state) else {
                break;
            };
            if tail {
                let x = ident(&state);
                changes.push(Stmt::Expr(
                    match cast {
                        Some(ty) => parse_quote!(#x as #ty),
                        None => parse_quote!(#x),
                    },
                    None,
                ));
            }
            let count = changes.len();
            b.stmts.splice(n..=n, changes);
            mutable = true;
            if tail {
                break;
            }
            for s in &mut b.stmts[n + count..] {
                Rename(&new, &state).visit_stmt_mut(s);
            }
            let after = n + count;
            from = (after..b.stmts.len())
                .find(|&m| mentions(&b.stmts[m..=m], &state))
                .filter(|&m| !mentions(&b.stmts[m + 1..], &state));
        }
        if mutable {
            if let Stmt::Local(l) = &mut b.stmts[at]
                && let Pat::Ident(i) = &mut l.pat
            {
                i.mutability = Some(Default::default());
            }
            state.clear();
        }
        at += 1;
    }
}

/// Types and limits of variables that are bound once.
#[derive(Default)]
struct Variables {
    types: BTreeMap<String, String>,
    limits: BTreeMap<String, u64>,
    seen: BTreeSet<String>,
}

impl<'a> Visit<'a> for Variables {
    fn visit_local(&mut self, l: &'a syn::Local) {
        syn::visit::visit_local(self, l);
        let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
            return;
        };
        let name = p.ident.to_string();
        let ty = type_of(&init.expr, &self.types);
        let limit = limit(&init.expr, &self.limits).filter(|_| p.mutability.is_none());
        if !self.seen.insert(name.clone()) && self.types.get(&name) != ty.as_ref() {
            self.types.remove(&name);
            self.limits.insert(name, u64::MAX);
            return;
        }
        if let Some(ty) = ty {
            self.types.insert(name.clone(), ty);
        }
        // Another scope may use the name again, so keep the largest.
        let old = self.limits.get(&name).copied().unwrap_or(0);
        self.limits
            .insert(name, limit.map_or(u64::MAX, |n| n.max(old)));
    }
}

/// Replace each use of a word that a typed parameter supplies.
struct Uses<'a>(&'a BTreeMap<String, Expr>);

impl VisitMut for Uses<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some(new) = path_name(e).and_then(|n| self.0.get(&n)) {
            *e = new.clone();
        } else {
            visit_mut::visit_expr_mut(self, e);
        }
    }
}

/// Names bound or assigned in the body.
#[derive(Default)]
struct Names {
    bound: BTreeSet<String>,
    assigned: BTreeSet<String>,
    lost: Option<String>,
}

impl<'a> Visit<'a> for Names {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.bound.insert(p.ident.to_string());
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        let mut targets = vec![&*a.left];
        while let Some(e) = targets.pop() {
            match bare(e) {
                Expr::Tuple(t) => targets.extend(&t.elems),
                e => self.assigned.extend(path_name(e)),
            }
        }
        syn::visit::visit_expr_assign(self, a);
    }
    fn visit_path(&mut self, p: &'a syn::Path) {
        let first = p.segments[0].ident.to_string();
        let support = [
            "Extended",
            "Float32",
            "DivideError",
            "FrameError",
            "TargetError",
            "X87Function",
        ];
        if support.contains(&&*first) {
            self.lost = Some(first);
        }
        syn::visit::visit_path(self, p);
    }
}

/// Calls to other finished functions take and return typed values.
struct Calls<'a> {
    world: &'a World<'a>,
    imports: BTreeSet<(String, String)>,
    qualified: BTreeSet<u32>,
    own: &'a str,
    failed: Option<String>,
}

impl Calls<'_> {
    fn target(&self, e: &Expr) -> Option<u32> {
        let Expr::Call(c) = bare(e) else { return None };
        let Expr::Path(p) = &*c.func else {
            return None;
        };
        let name = p.path.segments.last()?.ident.to_string();
        self.world.symbols.get(&name).copied()
    }
}

impl VisitMut for Calls<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        // Split a pair of registers off one wide result.
        let mut out = Vec::new();
        for (n, mut s) in std::mem::take(&mut b.stmts).into_iter().enumerate() {
            // Nothing here has side effects, so an unread result needs no call.
            if let Stmt::Local(l) = &s
                && matches!(l.pat, Pat::Wild(_))
                && let Some(init) = &l.init
                && self.target(&init.expr).is_some()
            {
                continue;
            }
            if let Stmt::Local(l) = &mut s
                && let Some(init) = &mut l.init
                && let Some(id) = self.target(&init.expr)
                && self.world.faces[&id].result.words() == 2
                && let Pat::Tuple(t) = &l.pat
            {
                let wide = ident(&format!("wide_{}", n + 1));
                let parts: Vec<_> = t.elems.iter().cloned().collect();
                self.visit_expr_mut(&mut init.expr);
                let call = &init.expr;
                out.push(parse_quote!(let #wide = #call;));
                for (part, shift) in parts.iter().zip([0u32, 32]) {
                    if matches!(part, Pat::Wild(_)) {
                        continue;
                    }
                    out.push(if shift == 0 {
                        parse_quote!(let #part = #wide as u32;)
                    } else {
                        parse_quote!(let #part = (#wide >> 32) as u32;)
                    });
                }
                continue;
            }
            visit_mut::visit_stmt_mut(self, &mut s);
            out.push(s);
        }
        b.stmts = out;
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let id = self.target(e);
        visit_mut::visit_expr_mut(self, e);
        let Some(id) = id else { return };
        let Expr::Call(c) = e else { return };
        let face = &self.world.faces[&id];
        let mut words = c.args.iter();
        let mut args: Vec<Expr> = Vec::new();
        for p in &face.parameters {
            let mut next = |w: &Option<String>| w.as_ref().and_then(|_| words.next().cloned());
            let given: Vec<_> = p.words.iter().map(&mut next).collect();
            match (given.as_slice(), p.kind) {
                ([Some(v)], kind) => args.push(typed(v.clone(), kind)),
                ([Some(lo), Some(hi)], kind) => {
                    args.push(typed(parse_quote!((#lo, #hi)), kind));
                }
                _ => {
                    let why = format!("passes nothing for `{}` of {id:08x}", p.name);
                    self.failed = Some(why);
                    return;
                }
            }
        }
        let (module, name) = &self.world.homes[&id];
        if name != self.own {
            self.imports.insert((module.clone(), name.clone()));
        }
        let name = ident(name);
        // Two modules may use the same name, so say which one is meant.
        let call: Expr = if self.world.homes[&id].1 == self.own {
            self.qualified.insert(id);
            let module = ident(module);
            parse_quote!(crate::#module::#name(#(#args),*))
        } else {
            parse_quote!(#name(#(#args),*))
        };
        *e = if face.result.words() == 2 {
            call
        } else {
            word(&call, face.result)
        };
    }
}

/// A typed value as the word a register would hold.
fn word(v: &Expr, kind: Scalar) -> Expr {
    match kind {
        WORD | Scalar::Unit => v.clone(),
        Scalar::Float => parse_quote!(#v.to_bits()),
        Scalar::Integer {
            bits: 32,
            signed: true,
        } => parse_quote!((#v as u32)),
        Scalar::Integer { bits, signed: true } => {
            let ty = ident(&format!("u{bits}"));
            parse_quote!(u32::from(#v as #ty))
        }
        _ => parse_quote!(u32::from(#v)),
    }
}

/// A word, or a pair of words, as a value of its declared type.
fn typed(e: Expr, kind: Scalar) -> Expr {
    let ty = ident(&kind.rust().replace("()", "unit"));
    match kind {
        WORD | Scalar::Unit => e,
        Scalar::Bool => parse_quote!((#e) != 0),
        Scalar::Float => parse_quote!(f32::from_bits(#e)),
        Scalar::Integer { bits: 64, signed } => {
            let whole = match bare(&e) {
                Expr::Tuple(t) if t.elems.len() == 2 => join(&t.elems[0], &t.elems[1]),
                // Another function's wide result.
                _ => e,
            };
            if signed {
                parse_quote!((#whole) as i64)
            } else {
                whole
            }
        }
        Scalar::Integer { .. } => parse_quote!((#e) as #ty),
    }
}

fn join(lo: &Expr, hi: &Expr) -> Expr {
    let text = |e: &Expr| bare(e).to_token_stream().to_string();
    if let (Expr::Cast(low), Expr::Cast(high)) = (bare(lo), bare(hi))
        && let Expr::Binary(shift) = bare(&high.expr)
        && matches!(shift.op, BinOp::Shr(_))
        && number(&shift.right) == Some(32)
        && text(&shift.left) == text(&low.expr)
    {
        return bare(&low.expr).clone();
    }
    match (number(lo), number(hi)) {
        (Some(lo), Some(hi)) => integer((lo | hi << 32).into(), "u64"),
        (_, Some(0)) => parse_quote!(u64::from(#lo)),
        (Some(0), _) => parse_quote!(u64::from(#hi) << 32),
        _ => parse_quote!(u64::from(#lo) | (u64::from(#hi) << 32)),
    }
}

/// Give every returned value its declared type.
struct Answers(Scalar);

impl Answers {
    fn value(&self, e: &mut Expr) {
        match e {
            Expr::If(i) => {
                self.block(&mut i.then_branch);
                if let Some((_, other)) = &mut i.else_branch {
                    self.value(other);
                }
            }
            Expr::Match(m) => m.arms.iter_mut().for_each(|a| self.value(&mut a.body)),
            Expr::Block(b) => self.block(&mut b.block),
            Expr::Paren(p) => self.value(&mut p.expr),
            Expr::Loop(l) => {
                let label = l.label.as_ref().map(|l| l.name.ident.to_string());
                Breaks(self, label, 0).visit_block_mut(&mut l.body);
            }
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) | Expr::While(_) => {}
            e => *e = typed(e.clone(), self.0),
        }
    }

    fn block(&self, b: &mut Block) {
        if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
            self.value(e);
        }
    }
}

/// Values that leave one loop.
struct Breaks<'a>(&'a Answers, Option<String>, usize);

impl VisitMut for Breaks<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let nested = matches!(e, Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_));
        self.2 += usize::from(nested);
        visit_mut::visit_expr_mut(self, e);
        self.2 -= usize::from(nested);
        if let Expr::Break(b) = e
            && let Some(v) = &mut b.expr
            && match &b.label {
                Some(l) => Some(l.ident.to_string()) == self.1,
                None => self.2 == 0,
            }
        {
            self.0.value(v);
        }
    }
}

struct Returns<'a>(&'a Answers);

impl VisitMut for Returns<'_> {
    fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
        if let Some(v) = &mut r.expr {
            self.0.value(v);
        }
    }
}

/// A literal in the place of a result needs no suffix.
struct Plain;

impl Plain {
    fn value(e: &mut Expr) {
        match e {
            Expr::If(i) => {
                Self::block(&mut i.then_branch);
                if let Some((_, other)) = &mut i.else_branch {
                    Self::value(other);
                }
            }
            Expr::Match(m) => m.arms.iter_mut().for_each(|a| Self::value(&mut a.body)),
            Expr::Block(b) => Self::block(&mut b.block),
            Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => Self::value(&mut u.expr),
            e => {
                if let Some(short) = unsuffixed(e) {
                    *e = short;
                }
            }
        }
    }
    fn block(b: &mut Block) {
        if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
            Self::value(e);
        }
    }
}

impl VisitMut for Plain {
    fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
        if let Some(v) = &mut r.expr {
            Self::value(v);
        }
    }
}

/// `()` results carry a word that nobody reads.
fn drop_words(b: &mut Block) {
    struct Empty;
    impl VisitMut for Empty {
        fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
            r.expr = None;
        }
    }
    Empty.visit_block_mut(b);
    if matches!(b.stmts.last(), Some(Stmt::Expr(e, None)) if number(e).is_some()) {
        b.stmts.pop();
    }
}

/// Take out conversions that change nothing, given the types of parameters.
pub(super) fn tidy(b: &mut Block, types: &BTreeMap<String, String>) {
    for _ in 0..100 {
        let mut variables = Variables {
            types: types.clone(),
            seen: types.keys().cloned().collect(),
            ..Variables::default()
        };
        variables.visit_block(b);
        let mut tidy = Tidy {
            types: &variables.types,
            limits: &variables.limits,
            fixed: types,
            changed: false,
        };
        tidy.visit_block_mut(b);
        if !tidy.changed {
            break;
        }
    }
}

pub(super) fn polish(b: &mut Block) {
    thread_state(b);
    Plain.visit_block_mut(b);
    Plain::block(b);
}

pub(super) struct Finished {
    function: syn::ItemFn,
    imports: BTreeSet<(String, String)>,
    qualified: BTreeSet<u32>,
    idioms: Vec<&'static str>,
}

impl Finished {
    pub fn source(&self, module: &str) -> String {
        let mut out = String::new();
        for (home, name) in &self.imports {
            out.push_str(&if home == module {
                format!("use super::{name};\n")
            } else {
                format!("use crate::{home}::{name};\n")
            });
        }
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(&self.function.to_token_stream().to_string());
        out.push('\n');
        out
    }

    pub fn write(self, module: &str) -> (String, String, Vec<&'static str>) {
        let sig = &self.function.sig;
        let args: Vec<_> = sig
            .inputs
            .iter()
            .map(|a| a.to_token_stream().to_string().replace(" :", ":"))
            .collect();
        let arrow = sig.output.to_token_stream().to_string();
        let arrow = if arrow.is_empty() {
            arrow
        } else {
            format!(" {arrow}")
        };
        let head = format!("fn {}({}){arrow}", sig.ident, args.join(", "));
        (head, self.source(module), self.idioms)
    }
}

/// Name the finished standalone functions together so that calls can pass a
/// name back to the caller. Imports identify the callee even across modules
/// that give different functions the same name.
pub(super) fn spell(
    group: &mut BTreeMap<u32, Finished>,
    homes: &BTreeMap<u32, (String, String)>,
    fallback: &BTreeMap<u32, Vec<String>>,
) {
    use super::{names, words::Typed};
    let locations: BTreeMap<_, _> = homes.iter().map(|(&id, home)| (home, id)).collect();
    let mut spelling = names::Spelling::from_homes(homes);
    let mut typed = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    for (&id, f) in group.iter_mut() {
        let mut known = BTreeMap::new();
        for home in f.imports.iter().chain(std::iter::once(&homes[&id])) {
            let (module, name) = home;
            let to = locations[home];
            known.insert(name.clone(), to);
            known.insert(format!("crate :: {module} :: {name}"), to);
        }
        for &to in &f.qualified {
            let (module, name) = &homes[&to];
            known.insert(format!("crate :: {module} :: {name}"), to);
        }
        symbols.insert(id, known);
        let inputs = f
            .function
            .sig
            .inputs
            .iter()
            .enumerate()
            .map(|(n, arg)| {
                let syn::FnArg::Typed(arg) = arg else {
                    unreachable!()
                };
                let Pat::Ident(p) = &*arg.pat else {
                    unreachable!()
                };
                let name = p.ident.to_string();
                let default = fallback
                    .get(&id)
                    .and_then(|names| names.get(n))
                    .filter(|n| !n.is_empty());
                if name.starts_with('_') {
                    if let Some(default) = default {
                        spelling.given.insert(
                            (id, name.clone()),
                            format!("_{}", default.trim_start_matches('_')),
                        );
                    }
                } else if let Some(default) = default {
                    spelling
                        .fallback
                        .insert((id, name.clone()), default.clone());
                }
                (name, super::flow::text(&arg.ty))
            })
            .collect();
        typed.insert(
            id,
            Typed {
                block: std::mem::replace(&mut *f.function.block, parse_quote!({})),
                owners: 0,
                inputs,
                types: BTreeMap::new(),
                results: Vec::new(),
                stems: BTreeMap::new(),
            },
        );
    }
    names::choose(
        &mut typed,
        |id| &symbols[&id],
        &BTreeMap::new(),
        &spelling,
        &BTreeMap::new(),
    );
    for (id, mut typed) in typed {
        let f = &mut group.get_mut(&id).unwrap().function;
        for ((name, _), arg) in typed.inputs.iter().zip(&mut f.sig.inputs) {
            let syn::FnArg::Typed(arg) = arg else {
                unreachable!()
            };
            let Pat::Ident(p) = &mut *arg.pat else {
                unreachable!()
            };
            p.ident = ident(name);
        }
        names::finish(
            &mut typed.block,
            typed.inputs.iter().map(|(name, _)| name.clone()),
            &spelling.reserved,
        );
        *f.block = typed.block;
    }
}

pub(super) fn finish(id: u32, source: &str, world: &World<'_>) -> Result<Finished, String> {
    let face = &world.faces[&id];
    let mut f: syn::ItemFn = syn::parse_str(source).map_err(|e| format!("cannot parse: {e}"))?;
    let mut names = Names::default();
    names.visit_block(&f.block);
    names.visit_signature(&f.sig);
    if let Some(ty) = names.lost {
        return Err(format!("needs {ty}"));
    }
    if !f.sig.generics.params.is_empty() {
        return Err("needs a host".into());
    }
    let (_, name) = &world.homes[&id];
    let mut uses = BTreeMap::new();
    let mut types = BTreeMap::new();
    let mut inputs: Vec<syn::FnArg> = Vec::new();
    let mut prologue: Vec<Stmt> = Vec::new();
    let lifted: BTreeSet<_> = f
        .sig
        .inputs
        .iter()
        .filter_map(|a| match a {
            syn::FnArg::Typed(p) => match &*p.pat {
                Pat::Ident(i) => Some(i.ident.to_string()),
                _ => None,
            },
            syn::FnArg::Receiver(_) => None,
        })
        .collect();
    let mut taken: BTreeSet<_> = names.bound.difference(&lifted).cloned().collect();
    // A parameter keeps its name, and a variable in its way gets a new one.
    for p in &face.parameters {
        if taken.contains(&p.name) {
            let mut n = 2;
            while taken.contains(&format!("{}_{n}", p.name)) {
                n += 1;
            }
            let new = format!("{}_{n}", p.name);
            Rename(&p.name, &new).visit_block_mut(&mut f.block);
            taken.remove(&p.name);
            taken.insert(new);
        }
    }
    for p in &face.parameters {
        let read: Vec<_> = p
            .words
            .iter()
            .map(|w| w.as_ref().filter(|w| lifted.contains(*w)))
            .collect();
        let mut name = p.name.clone();
        while taken.contains(&name) {
            name.push_str("_in");
        }
        taken.insert(name.clone());
        let used = read.iter().any(Option::is_some);
        let shown = ident(&if used {
            name.clone()
        } else {
            format!("_{}", name.trim_start_matches('_'))
        });
        let ty: syn::Type = syn::parse_str(&p.kind.rust()).unwrap();
        inputs.push(parse_quote!(#shown: #ty));
        types.insert(name, p.kind.rust());
        let v: Expr = parse_quote!(#shown);
        for (n, w) in read.into_iter().enumerate() {
            let Some(w) = w else { continue };
            let value = match p.kind {
                Scalar::Integer { bits: 64, .. } if n == 0 => parse_quote!((#v as u32)),
                Scalar::Integer { bits: 64, .. } => parse_quote!((#v as u64 >> 32) as u32),
                kind => word(&v, kind),
            };
            if names.assigned.contains(w) {
                let state = ident(w);
                prologue.push(parse_quote!(let mut #state = #value;));
            } else {
                uses.insert(w.clone(), value);
            }
        }
    }
    let mut calls = Calls {
        world,
        imports: BTreeSet::new(),
        qualified: BTreeSet::new(),
        own: name,
        failed: None,
    };
    calls.visit_block_mut(&mut f.block);
    if let Some(why) = calls.failed {
        return Err(why);
    }
    let imports = calls.imports;
    let qualified = calls.qualified;
    if face.result == Scalar::Unit {
        drop_words(&mut f.block);
    } else {
        let answers = Answers(face.result);
        Returns(&answers).visit_block_mut(&mut f.block);
        answers.block(&mut f.block);
    }
    Uses(&uses).visit_block_mut(&mut f.block);
    prologue.append(&mut f.block.stmts);
    f.block.stmts = prologue;
    tidy(&mut f.block, &types);
    polish(&mut f.block);
    let idioms = super::idioms::settle(&mut f.block, &types, &|_| true);
    f.sig.ident = ident(name);
    f.sig.inputs = inputs.into_iter().collect();
    let result: syn::Type = syn::parse_str(&face.result.rust()).unwrap();
    f.sig.output = if face.result == Scalar::Unit {
        syn::ReturnType::Default
    } else {
        parse_quote!(-> #result)
    };
    Ok(Finished {
        function: f,
        imports,
        qualified,
        idioms,
    })
}

/// Narrower types for parameters that every use converts the same way.
pub(super) fn tighter(source: &str, face: &Interface) -> Vec<(usize, Scalar)> {
    struct Count<'a> {
        name: &'a str,
        all: usize,
        kinds: BTreeMap<&'static str, usize>,
    }
    impl<'a> Visit<'a> for Count<'_> {
        fn visit_ident(&mut self, i: &'a syn::Ident) {
            self.all += usize::from(i == self.name);
        }
        fn visit_expr_binary(&mut self, b: &'a syn::ExprBinary) {
            if matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_))
                && number(&b.right) == Some(0)
                && let Expr::Cast(c) = bare(&b.left)
                && c.ty.to_token_stream().to_string() == "u8"
                && path_name(&c.expr).as_deref() == Some(self.name)
            {
                *self.kinds.entry("bool").or_default() += 1;
            }
            syn::visit::visit_expr_binary(self, b);
        }
        fn visit_expr_cast(&mut self, c: &'a syn::ExprCast) {
            if path_name(&c.expr).as_deref() == Some(self.name) {
                let ty = c.ty.to_token_stream().to_string();
                for known in ["i32", "u16", "i16", "u8", "i8"] {
                    if ty == known {
                        *self.kinds.entry(known).or_default() += 1;
                    }
                }
            }
            syn::visit::visit_expr_cast(self, c);
        }
    }
    let Ok(file) = syn::parse_file(source) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (n, p) in face.parameters.iter().enumerate() {
        if p.kind != WORD {
            continue;
        }
        let mut count = Count {
            name: &p.name,
            all: 0,
            kinds: BTreeMap::new(),
        };
        file.items.iter().for_each(|i| match i {
            syn::Item::Fn(f) => count.visit_block(&f.block),
            _ => {}
        });
        let every =
            |name: &'static str| count.all != 0 && count.kinds.get(name) == Some(&count.all);
        let kind = |bits, signed| Scalar::Integer { bits, signed };
        let choices = [
            ("bool", Scalar::Bool),
            ("i32", kind(32, true)),
            ("u16", kind(16, false)),
            ("i16", kind(16, true)),
            ("u8", kind(8, false)),
            ("i8", kind(8, true)),
        ];
        found.extend(
            choices
                .into_iter()
                .find(|(name, _)| every(name))
                .map(|(_, kind)| (n, kind)),
        );
    }
    found
}

/// The raw interface of a function without a symbol.
pub(super) fn adapter(name: &str, face: &Interface) -> String {
    let mut words = Vec::new();
    // Stack words count from one, so name the ones it skips.
    let places = face.parameters.iter().flat_map(|p| &p.places);
    let deepest = places.filter_map(|p| match p {
        Place::Stack(n) => Some(*n),
        Place::Register(_) => None,
    });
    let deepest = deepest.max().unwrap_or(0);
    let named = |p: &Place| match *p {
        Place::Register(r) => super::INPUTS[r].to_owned(),
        Place::Stack(n) => format!("arg_{n}"),
    };
    for place in face.parameters.iter().flat_map(|p| &p.places) {
        if let Place::Register(_) = place {
            words.push(format!("{}: u32", named(place)));
        }
    }
    words.extend((1..=deepest).map(|n| format!("arg_{n}: u32")));
    let value = |p: &Parameter| match &p.places[..] {
        [one] if p.kind == WORD => named(one),
        [one] if p.kind == Scalar::Bool => format!("{} as u8 != 0", named(one)),
        [one] => format!("{} as {}", named(one), p.kind.rust()),
        [lo, hi] => format!(
            "(u64::from({}) | u64::from({}) << 32) as {}",
            named(lo),
            named(hi),
            p.kind.rust()
        ),
        _ => unreachable!("one or two words"),
    };
    let args: Vec<_> = face.parameters.iter().map(value).collect();
    format!(
        "pub fn bound({}) -> {} {{\n    {name}({})\n}}\n",
        words.join(", "),
        face.result.rust(),
        args.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standalone_names_follow_the_import_and_keep_the_signature_order() {
        let homes = [
            (1, ("mixer".into(), "adjust".into())),
            (2, ("speaker".into(), "apply".into())),
            (3, ("monitor".into(), "apply".into())),
        ]
        .into();
        let mut group = [
            (
                1,
                Finished {
                    function: parse_quote!(
                        fn adjust(argument_1: u16, argument_2: bool) {
                            apply(argument_2);
                            observe(argument_1);
                        }
                    ),
                    imports: [("monitor".into(), "apply".into())].into(),
                    qualified: BTreeSet::new(),
                    idioms: Vec::new(),
                },
            ),
            (
                2,
                Finished {
                    function: parse_quote!(
                        fn apply(enabled: bool) {
                            observe(enabled);
                        }
                    ),
                    imports: BTreeSet::new(),
                    qualified: BTreeSet::new(),
                    idioms: Vec::new(),
                },
            ),
            (
                3,
                Finished {
                    function: parse_quote!(
                        fn apply(muted: bool) {
                            observe(muted);
                        }
                    ),
                    imports: BTreeSet::new(),
                    qualified: BTreeSet::new(),
                    idioms: Vec::new(),
                },
            ),
        ]
        .into();
        spell(
            &mut group,
            &homes,
            &[(1, vec!["".into(), "flag".into()])].into(),
        );
        let (head, source, _) = group.remove(&1).unwrap().write("mixer");
        assert_eq!(head, "fn adjust(a: u16, muted: bool)");
        assert!(source.contains("apply (muted)"), "{source}");
        assert!(source.contains("observe (a)"), "{source}");
    }
}
