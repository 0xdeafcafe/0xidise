//! The last touches on a bound function: conditions, literals and variables
//! as a person would write them. Nothing here changes what it computes.
use super::flow::{negated, text};
use super::surface::{bare, number, path_name};
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Lit, Pat, Stmt, UnOp, parse_quote};

pub(super) fn finish(b: &mut Block) {
    for _ in 0..20 {
        let before = text(b);
        Touch.visit_block_mut(b);
        unused(b);
        aliases(b);
        if text(b) == before {
            break;
        }
    }
    // The end of a function that returns nothing.
    while matches!(b.stmts.last(), Some(Stmt::Expr(Expr::Tuple(t), None)) if t.elems.is_empty()) {
        b.stmts.pop();
    }
}

struct Touch;

fn unit(e: &Expr) -> bool {
    matches!(e, Expr::Tuple(t) if t.elems.is_empty())
}

/// An integer literal whose type its place already says.
fn plain(e: &mut Expr) {
    if let Expr::Lit(l) = e
        && let Lit::Int(n) = &l.lit
        && !n.suffix().is_empty()
    {
        let digits = n.token().to_string();
        let digits = digits.trim_end_matches(n.suffix()).trim_end_matches('_');
        *e = syn::parse_str(digits).unwrap();
    }
}

fn last(e: &mut Expr) -> Option<&mut Expr> {
    match e {
        Expr::Block(b) => match b.block.stmts.last_mut()? {
            Stmt::Expr(e, None) => Some(e),
            _ => None,
        },
        e => Some(e),
    }
}

impl VisitMut for Touch {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        b.stmts.retain(|s| {
            !matches!(s, Stmt::Expr(Expr::If(i), _)
                if i.then_branch.stmts.is_empty() && i.else_branch.is_none() && pure(&i.cond))
        });
    }

    fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
        visit_mut::visit_expr_return_mut(self, r);
        if r.expr.as_deref().is_some_and(unit) {
            r.expr = None;
        }
    }

    fn visit_expr_index_mut(&mut self, i: &mut syn::ExprIndex) {
        visit_mut::visit_expr_index_mut(self, i);
        let Expr::Cast(c) = bare(&i.index) else {
            return;
        };
        match bare(&c.expr) {
            Expr::Binary(b)
                if matches!(b.op, BinOp::BitAnd(_)) && number(&b.right) == Some(0xffff) =>
            {
                let x = &b.left;
                *i.index = parse_quote!((#x) as u16 as usize);
            }
            // A negative one is out of range either way.
            Expr::Cast(inner) if text(&inner.ty) == "u32" => {
                if let Expr::Cast(signed) = bare(&inner.expr)
                    && text(&signed.ty).starts_with('i')
                {
                    let x = &inner.expr;
                    *i.index = parse_quote!(#x as usize);
                }
            }
            _ => {}
        }
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        // The printer puts back the ones that matter.
        while let Expr::Paren(p) = e {
            *e = (*p.expr).clone();
        }
        if let Expr::If(i) = &*e
            && let Some(new) = smaller(i)
        {
            *e = new;
        }
        match e {
            Expr::Assign(a) => plain(&mut a.right),
            Expr::Tuple(t) => t.elems.iter_mut().for_each(plain),
            Expr::Call(c) => {
                let name = text(&c.func).replace(' ', "");
                if name == "f32::from_bits" {
                    if let Some(n) = number(&c.args[0])
                        && let value = f32::from_bits(n as u32)
                        && value.is_finite()
                    {
                        *e = syn::parse_str(&format!("{value:?}")).unwrap();
                    }
                } else if !name.ends_with("::from") {
                    c.args.iter_mut().for_each(plain);
                }
            }
            Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => {
                if let Expr::Binary(_) | Expr::Unary(_) = bare(&u.expr)
                    && let Some(new) = negated(&u.expr)
                {
                    *e = new;
                }
            }
            Expr::Binary(b) => {
                if let Some(new) = either(b) {
                    *e = new;
                }
            }
            Expr::If(i) => self.branch(i),
            _ => {}
        }
    }
}

/// `a < b | b == a` is `a <= b`, also for a NaN.
fn either(b: &syn::ExprBinary) -> Option<Expr> {
    if !matches!(b.op, BinOp::BitOr(_) | BinOp::Or(_)) {
        return None;
    }
    let (Expr::Binary(l), Expr::Binary(r)) = (bare(&b.left), bare(&b.right)) else {
        return None;
    };
    let (order, same) = match (&l.op, &r.op) {
        (_, BinOp::Eq(_)) => (l, r),
        (BinOp::Eq(_), _) => (r, l),
        _ => return None,
    };
    let op: BinOp = match order.op {
        BinOp::Lt(_) => parse_quote!(<=),
        BinOp::Gt(_) => parse_quote!(>=),
        _ => return None,
    };
    let (x, y) = (&order.left, &order.right);
    let (p, q) = (text(&same.left), text(&same.right));
    let (a, b) = (text(x), text(y));
    ((a == p && b == q) || (a == q && b == p)).then(|| parse_quote!(#x #op #y))
}

/// `if a < b { a } else { b }` for whole numbers.
fn smaller(i: &syn::ExprIf) -> Option<Expr> {
    let Expr::Binary(c) = bare(&i.cond) else {
        return None;
    };
    let one = |b: &Block| match &b.stmts[..] {
        [Stmt::Expr(e, None)] => Some(bare(e).clone()),
        _ => None,
    };
    let yes = one(&i.then_branch)?;
    let no = match &*i.else_branch.as_ref()?.1 {
        Expr::Block(b) => one(&b.block)?,
        _ => return None,
    };
    // A float would keep the other operand for a NaN.
    let whole = |e: &Expr| path_name(e).is_some() || number(e).is_some();
    if !(whole(&yes) && whole(&no) && (number(&no).is_some() || number(&yes).is_some())) {
        return None;
    }
    let key = |e: &Expr| number(e).map_or_else(|| text(e), |n| n.to_string());
    let same = key(bare(&c.left)) == key(&yes) && key(bare(&c.right)) == key(&no);
    (same && matches!(c.op, BinOp::Lt(_) | BinOp::Le(_))).then(|| {
        let mut no = no;
        plain(&mut no);
        parse_quote!(#yes.min(#no))
    })
}

/// Drop tests for a negative number that a loop counter never is: it starts at
/// zero or above and only goes on to a next value that is below a limit.
pub(super) fn counted(b: &mut Block, signed: &BTreeMap<String, String>) {
    #[derive(Default)]
    struct Find {
        /// Counters, and the value each goes on to.
        start: std::collections::BTreeSet<String>,
        next: BTreeMap<String, String>,
        sets: BTreeMap<String, Vec<String>>,
        /// Values known to be below a limit where they are assigned.
        below: Vec<String>,
        odd: std::collections::BTreeSet<String>,
        joined: BTreeMap<String, Vec<String>>,
    }
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            syn::visit::visit_local(self, l);
            let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
                return;
            };
            let name = p.ident.to_string();
            if p.mutability.is_some() {
                if number(&init.expr).is_some_and(|n| n < 0x8000_0000) {
                    self.start.insert(name);
                }
                return;
            }
            match bare(&init.expr) {
                Expr::MethodCall(m)
                    if m.method == "wrapping_add" && number(&m.args[0]) == Some(1) =>
                {
                    if let Some(x) = path_name(&m.receiver) {
                        self.next.insert(name, x);
                    }
                }
                Expr::If(i) => {
                    let end = |b: &Block| match b.stmts.last() {
                        Some(Stmt::Expr(e, None)) => path_name(e),
                        _ => None,
                    };
                    let no = i.else_branch.as_ref().and_then(|(_, e)| match &**e {
                        Expr::Block(b) => end(&b.block),
                        _ => None,
                    });
                    if let (Some(a), Some(b)) = (end(&i.then_branch), no) {
                        self.joined.insert(name, vec![a, b]);
                    }
                }
                _ => {}
            }
        }
        fn visit_expr_if(&mut self, i: &'a syn::ExprIf) {
            self.visit_expr(&i.cond);
            let depth = self.below.len();
            if let Expr::Binary(b) = bare(&i.cond)
                && matches!(b.op, BinOp::Lt(_))
            {
                self.below.extend(path_name(&b.left));
            }
            self.visit_block(&i.then_branch);
            self.below.truncate(depth);
            if let Some((_, e)) = &i.else_branch {
                self.visit_expr(e);
            }
        }
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            let Some(x) = path_name(&a.left) else {
                if let Expr::Tuple(t) = &*a.left {
                    self.odd.extend(t.elems.iter().filter_map(path_name));
                }
                return;
            };
            match path_name(&a.right) {
                Some(v) if self.below.contains(&v) => self.sets.entry(x).or_default().push(v),
                _ => _ = self.odd.insert(x),
            }
        }
    }
    let mut find = Find::default();
    find.visit_block(b);
    let mut never: std::collections::BTreeSet<String> = find
        .start
        .iter()
        .filter(|x| {
            signed.get(*x).is_some_and(|t| t == "i32")
                && !find.odd.contains(*x)
                && find
                    .sets
                    .get(*x)
                    .is_some_and(|all| all.iter().all(|v| find.next.get(v) == Some(*x)))
        })
        .cloned()
        .collect();
    // Below a limit, one more does not wrap.
    let next = find.next.iter().filter(|(_, x)| never.contains(*x));
    let next: Vec<_> = next.map(|(v, _)| v.clone()).collect();
    never.extend(next);
    for (x, from) in &find.joined {
        if from.iter().all(|f| never.contains(f)) {
            never.insert(x.clone());
        }
    }
    struct Drop<'a>(&'a std::collections::BTreeSet<String>);
    impl VisitMut for Drop<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            b.stmts.retain(|s| {
                !matches!(s, Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none()
                    && matches!(bare(&i.cond), Expr::Binary(c) if matches!(c.op, BinOp::Lt(_))
                        && number(&c.right) == Some(0)
                        && path_name(&c.left).is_some_and(|x| self.0.contains(&x))))
            });
        }
    }
    Drop(&never).visit_block_mut(b);
}

impl Touch {
    fn branch(&self, i: &mut syn::ExprIf) {
        if i.else_branch.is_none() {
            // `if a { if b { .. } }`
            if let [Stmt::Expr(Expr::If(inner), _)] = &i.then_branch.stmts[..]
                && inner.else_branch.is_none()
            {
                let side = |e: &Expr| -> Expr {
                    match bare(e) {
                        Expr::Binary(b) if matches!(b.op, BinOp::Or(_)) => parse_quote!((#e)),
                        _ => e.clone(),
                    }
                };
                let (a, b) = (side(&i.cond), side(&inner.cond));
                let body = inner.then_branch.clone();
                *i = parse_quote!(if #a && #b #body);
            }
            return;
        }
        // `if !a { x } else { y }`
        if let Expr::Unary(u) = bare(&i.cond)
            && matches!(u.op, UnOp::Not(_))
            && let Some((_, no)) = &i.else_branch
            && let Expr::Block(no) = &**no
        {
            let (cond, yes, no) = (&u.expr, &i.then_branch, &no.block);
            *i = parse_quote!(if #cond #no else #yes);
        }
        if let Some((_, no)) = &i.else_branch
            && matches!(&**no, Expr::Block(b) if b.block.stmts.is_empty())
        {
            i.else_branch = None;
            return;
        }
        // One arm already says the type of the other.
        let literal = |e: &Expr| number(e).is_some();
        let Some(Stmt::Expr(yes, None)) = i.then_branch.stmts.last_mut() else {
            return;
        };
        let Some(no) = i.else_branch.as_mut().and_then(|(_, e)| last(e)) else {
            return;
        };
        if literal(yes) && !literal(no) && !matches!(no, Expr::If(_)) {
            plain(yes);
        } else if literal(no) && !literal(yes) && !matches!(yes, Expr::If(_)) {
            plain(no);
        }
    }
}

/// Whether leaving an expression out changes nothing.
fn pure(e: &Expr) -> bool {
    struct Effect(bool);
    impl<'a> Visit<'a> for Effect {
        fn visit_expr(&mut self, e: &'a Expr) {
            match e {
                Expr::Assign(_) | Expr::Return(_) | Expr::Continue(_) | Expr::Break(_) => {
                    self.0 = true;
                }
                Expr::Call(c) => {
                    let name = text(&c.func).replace(' ', "");
                    let value = ["Float32::", "Extended::from_", "f64::to_bits"];
                    self.0 |= !(name.ends_with("::from")
                        || name.ends_with("::from_bits")
                        || value.iter().any(|v| name.starts_with(v)));
                }
                // Those of a program object take arguments.
                Expr::MethodCall(m) => {
                    let name = m.method.to_string();
                    self.0 |= !m.args.is_empty() && !name.starts_with("wrapping_");
                }
                _ => {}
            }
            syn::visit::visit_expr(self, e);
        }
    }
    let mut effect = Effect(false);
    effect.visit_expr(e);
    !effect.0
}

#[derive(Default)]
struct Count(BTreeMap<String, usize>);

impl<'a> Visit<'a> for Count {
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        *self.0.entry(p.to_token_stream().to_string()).or_default() += 1;
    }
}

/// Remove variables nobody reads.
fn unused(b: &mut Block) {
    struct Remove(BTreeMap<String, usize>);
    impl VisitMut for Remove {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            b.stmts.retain(|s| {
                !matches!(s, Stmt::Local(l) if matches!(&l.pat, Pat::Ident(p)
                    if !self.0.contains_key(&p.ident.to_string()))
                    && l.init.as_ref().is_some_and(|i| i.diverge.is_none() && pure(&i.expr)))
            });
        }
    }
    let mut count = Count::default();
    count.visit_block(b);
    Remove(count.0).visit_block_mut(b);
}

/// `let a = b;` where neither changes, and flags used once.
fn aliases(b: &mut Block) {
    #[derive(Default)]
    struct Find {
        to: BTreeMap<String, Expr>,
        changing: std::collections::BTreeSet<String>,
    }
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            syn::visit::visit_local(self, l);
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                let name = p.ident.to_string();
                if p.mutability.is_some() {
                    self.changing.insert(name);
                } else if path_name(&init.expr).is_some() {
                    self.to.insert(name, (*init.expr).clone());
                }
            }
        }
    }
    struct Put(BTreeMap<String, Expr>);
    impl VisitMut for Put {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            match path_name(e).and_then(|n| self.0.get(&n)) {
                Some(new) => *e = new.clone(),
                None => visit_mut::visit_expr_mut(self, e),
            }
        }
    }
    let mut find = Find::default();
    find.visit_block(b);
    let Find { mut to, changing } = find;
    to.retain(|_, e| path_name(e).is_some_and(|n| !changing.contains(&n)));
    Put(to).visit_block_mut(b);
}
