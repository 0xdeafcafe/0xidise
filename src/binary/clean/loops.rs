//! Loops that count.
//!
//! The original walks an array with a counter and leaves when the counter
//! reaches a number. Here that is a `for` over the elements, which cannot leave
//! the array, so it needs no check. A test of two numbers that the compiler
//! left before such a loop is decided here too.

use super::flow::text;
use super::own::Owned;
use super::surface::{bare, ident, number, path_name};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Stmt, parse_quote};

/// More rounds than this is not a walk over an array.
const MOST: i64 = 4096;

/// The type of a field of an owner.
pub(super) type Field<'a> = &'a dyn Fn(&str, &str) -> Option<String>;

pub(super) fn settle(group: &mut BTreeMap<u32, Owned>, field: Field) {
    for f in group.values_mut() {
        let mut taken = Names::default();
        taken.visit_block(&f.block);
        taken.0.extend(f.inputs.iter().map(|(name, _)| name.clone()));
        let inputs = f.inputs.iter().cloned().collect();
        let mut pass = Pass { field, inputs, taken: taken.0 };
        pass.visit_block_mut(&mut f.block);
    }
}

#[derive(Default)]
struct Names(BTreeSet<String>);

impl<'a> Visit<'a> for Names {
    fn visit_ident(&mut self, i: &'a syn::Ident) {
        self.0.insert(i.to_string());
    }
}

struct Pass<'a> {
    field: Field<'a>,
    /// The type of each input.
    inputs: BTreeMap<String, String>,
    taken: BTreeSet<String>,
}

impl VisitMut for Pass<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        decided(b);
        joined(b);
        let mut at = 0;
        while at < b.stmts.len() {
            if let Some((from, new)) = self.counted(&b.stmts, at) {
                let rest = b.stmts.split_off(at + 1);
                b.stmts.truncate(from);
                b.stmts.extend(new);
                at = b.stmts.len();
                b.stmts.extend(rest);
            } else {
                at += 1;
            }
        }
    }
}

/// The side of `if 3 < 5 { .. } else { .. }` that runs, in place of the test.
fn decided(b: &mut Block) {
    let mut at = 0;
    while at < b.stmts.len() {
        let last = at + 1 == b.stmts.len();
        let Stmt::Expr(Expr::If(i), _) = &b.stmts[at] else {
            at += 1;
            continue;
        };
        let Some(Val::B(yes)) = eval(&i.cond, &BTreeMap::new()) else {
            at += 1;
            continue;
        };
        let side: Vec<Stmt> = match (yes, &i.else_branch) {
            (true, _) => i.then_branch.stmts.clone(),
            (false, None) => vec![],
            (false, Some((_, other))) => match &**other {
                Expr::Block(e) => e.block.stmts.clone(),
                other => vec![Stmt::Expr(other.clone(), None)],
            },
        };
        // A value in the middle of a block would be a statement of its own.
        if !last && matches!(side.last(), Some(Stmt::Expr(e, None)) if !matches!(e, Expr::If(_))) {
            at += 1;
            continue;
        }
        let count = side.len();
        b.stmts.splice(at..=at, side);
        at += count;
    }
}

/// Two stores of the halves of one number of 64 bits, as one store of it.
fn joined(b: &mut Block) {
    let store = |s: &Stmt| match s {
        Stmt::Expr(Expr::Assign(a), Some(_)) => {
            let (value, high) = super::names::half(a)?;
            Some((text(&a.left), a.left.clone(), value.clone(), high))
        }
        _ => None,
    };
    let mut at = 0;
    while at < b.stmts.len() {
        let Some((place, left, low, false)) = store(&b.stmts[at]) else {
            at += 1;
            continue;
        };
        // What lies between must not see the place half written.
        let other = (at + 1..b.stmts.len()).find(|&n| {
            !matches!(&b.stmts[n], Stmt::Expr(Expr::Assign(_), Some(_))) || text(&b.stmts[n]).contains(&place)
        });
        if let Some(n) = other
            && let Some((second, _, high, true)) = store(&b.stmts[n])
            && second == place
        {
            b.stmts[n] = parse_quote!(#left = u64::from(#low) | u64::from(#high) << 32;);
            b.stmts.remove(at);
        } else {
            at += 1;
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Val {
    N(i64),
    B(bool),
}

/// The value of a test of numbers and counters.
fn eval(e: &Expr, env: &BTreeMap<String, i64>) -> Option<Val> {
    let n = |e: &Expr| match eval(e, env)? {
        Val::N(n) => Some(n),
        Val::B(_) => None,
    };
    Some(match bare(e) {
        Expr::Lit(_) => Val::N(i64::try_from(number(e)?).ok()?),
        Expr::Path(_) => Val::N(*env.get(&path_name(e)?)?),
        Expr::Cast(c) => {
            let n = n(&c.expr)?;
            // Small and not negative, so every kind of word holds it.
            (0..=i64::from(i16::MAX)).contains(&n).then_some(Val::N(n))?
        }
        Expr::MethodCall(m) if m.method == "wrapping_add" && m.args.len() == 1 => {
            let sum = n(&m.receiver)?.checked_add(n(&m.args[0])?)?;
            (0..=i64::from(i32::MAX)).contains(&sum).then_some(Val::N(sum))?
        }
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => match eval(&u.expr, env)? {
            Val::B(b) => Val::B(!b),
            Val::N(_) => return None,
        },
        Expr::Binary(b) => {
            let (l, r) = (n(&b.left)?, n(&b.right)?);
            Val::B(match b.op {
                BinOp::Lt(_) => l < r,
                BinOp::Le(_) => l <= r,
                BinOp::Gt(_) => l > r,
                BinOp::Ge(_) => l >= r,
                BinOp::Eq(_) => l == r,
                BinOp::Ne(_) => l != r,
                _ => return None,
            })
        }
        _ => return None,
    })
}

/// `let mut name = value;`
fn start(s: &Stmt) -> Option<(String, &Expr)> {
    let Stmt::Local(l) = s else { return None };
    let syn::Pat::Ident(p) = &l.pat else {
        return None;
    };
    p.mutability?;
    Some((p.ident.to_string(), &l.init.as_ref()?.expr))
}

/// `(a, b) = (x, y)` or `a = x`, as pairs.
fn step(s: &Stmt) -> Option<Vec<(String, Expr)>> {
    let Stmt::Expr(Expr::Assign(a), _) = s else {
        return None;
    };
    match (bare(&a.left), bare(&a.right)) {
        (Expr::Tuple(l), Expr::Tuple(r)) if l.elems.len() == r.elems.len() => (l.elems.iter())
            .zip(&r.elems)
            .map(|(l, r)| Some((path_name(l)?, r.clone())))
            .collect(),
        (l, r) => Some(vec![(path_name(l)?, r.clone())]),
    }
}

fn returns(stmts: &[Stmt]) -> bool {
    matches!(stmts.last(), Some(Stmt::Expr(Expr::Return(_), _)))
}

/// What a body does that a `for` in its place could not.
#[derive(Default)]
struct Leaves {
    jumps: bool,
    stored: BTreeSet<String>,
}

impl<'a> Visit<'a> for Leaves {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Break(_) | Expr::Continue(_) => self.jumps = true,
            Expr::Assign(a) => {
                let mut names = Names::default();
                names.visit_expr(&a.left);
                if path_name(&a.left).is_some() || matches!(bare(&a.left), Expr::Tuple(_)) {
                    self.stored.extend(names.0);
                }
            }
            Expr::Binary(b) if super::total::assigns(&b.op) => {
                self.stored.extend(path_name(&b.left));
            }
            _ => {}
        }
        visit::visit_expr(self, e);
    }
}

/// How often each name is read.
#[derive(Default)]
struct Uses(BTreeMap<String, usize>);

impl<'a> Visit<'a> for Uses {
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        if let Some(i) = p.path.get_ident() {
            *self.0.entry(i.to_string()).or_default() += 1;
        }
    }
}

fn uses<'a>(stmts: impl IntoIterator<Item = &'a Stmt>) -> BTreeMap<String, usize> {
    let mut all = Uses::default();
    stmts.into_iter().for_each(|s| all.visit_stmt(s));
    all.0
}

/// `base[counter as usize]`: the counter.
fn indexed(i: &syn::ExprIndex) -> Option<String> {
    let Expr::Cast(c) = bare(&i.index) else {
        return None;
    };
    (text(&c.ty) == "usize").then(|| path_name(&c.expr))?
}

/// The elements a counter picks, and whether one is written.
struct Picks<'a> {
    counter: &'a str,
    bases: BTreeSet<String>,
    count: usize,
    written: bool,
    held: bool,
}

impl<'a> Visit<'a> for Picks<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        let picks = |e: &Expr| {
            let mut inner = Picks { counter: self.counter, bases: BTreeSet::new(), count: 0, written: false, held: false };
            inner.visit_expr(e);
            inner.count > 0
        };
        match e {
            Expr::Index(i) if indexed(i).as_deref() == Some(self.counter) => {
                self.bases.insert(text(&i.expr));
                self.count += 1;
            }
            Expr::Assign(a) if picks(&a.left) => self.written = true,
            Expr::Binary(b) if super::total::assigns(&b.op) && picks(&b.left) => self.written = true,
            Expr::MethodCall(m) if picks(&m.receiver) => self.held = true,
            Expr::Reference(r) if picks(&r.expr) => self.held = true,
            _ => {}
        }
        visit::visit_expr(self, e);
    }
}

/// Puts the element in place of each pick of it.
struct Element<'a> {
    counter: &'a str,
    name: &'a syn::Ident,
}

impl VisitMut for Element<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let name = self.name;
        if let Expr::Field(f) = e
            && let Expr::Index(i) = bare(&f.base)
            && indexed(i).as_deref() == Some(self.counter)
        {
            *f.base = parse_quote!(#name);
            return;
        }
        if let Expr::Index(i) = e
            && indexed(i).as_deref() == Some(self.counter)
        {
            *e = parse_quote!(*#name);
            return;
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

/// Decides a test of a counter against -1.
struct Never<'a>(&'a str);

impl VisitMut for Never<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let Expr::Binary(b) = e else { return };
        let none = |e: &Expr| {
            let e = text(e).replace(' ', "");
            e == "-1" || e == "u32::MAX"
        };
        let ours = path_name(&b.left).as_deref() == Some(self.0) && none(&b.right);
        match b.op {
            BinOp::Ne(_) if ours => *e = parse_quote!(true),
            BinOp::Eq(_) if ours => *e = parse_quote!(false),
            _ => {}
        }
    }
}

struct Rename<'a>(&'a BTreeMap<String, String>);

impl VisitMut for Rename<'_> {
    fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
        if let Some(to) = p.path.get_ident().and_then(|i| self.0.get(&i.to_string())) {
            *p = syn::ExprPath { attrs: vec![], qself: None, path: ident(to).into() };
        }
    }
}

/// `value.wrapping_add(1)`: the value.
fn next(e: &Expr) -> Option<String> {
    let Expr::MethodCall(m) = bare(e) else {
        return None;
    };
    (m.method == "wrapping_add" && m.args.len() == 1 && number(&m.args[0]) == Some(1))
        .then(|| path_name(&m.receiver))?
}

/// The name of one of `things`.
fn one(field: &str) -> String {
    match field.strip_suffix("ies") {
        Some(stem) => format!("{stem}y"),
        None => match field.strip_suffix('s') {
            Some(stem) if !stem.is_empty() && !stem.ends_with('s') => stem.to_owned(),
            _ => "item".to_owned(),
        },
    }
}

impl Pass<'_> {
    /// The type of a field of a field of an input.
    fn type_of(&self, e: &Expr) -> Option<String> {
        match bare(e) {
            Expr::Path(_) => {
                let ty = self.inputs.get(&path_name(e)?)?;
                let ty = ty.trim_start_matches('&').trim_start_matches("mut ");
                Some(ty.to_owned())
            }
            Expr::Field(f) => {
                let syn::Member::Named(name) = &f.member else {
                    return None;
                };
                (self.field)(&self.type_of(&f.base)?, &name.to_string())
            }
            _ => None,
        }
    }

    /// How many elements the array at a place has.
    fn length(&self, place: &Expr) -> Option<u64> {
        let ty = self.type_of(place)?;
        let (_, n) = ty.strip_suffix(']')?.rsplit_once("; ")?;
        n.parse().ok()
    }

    /// The loop at `at` with the variables before it, as a `for`: where the
    /// new statements start, and the statements.
    fn counted(&mut self, stmts: &[Stmt], at: usize) -> Option<(usize, Vec<Stmt>)> {
        let Stmt::Expr(Expr::Loop(l), _) = &stmts[at] else {
            return None;
        };
        if l.label.is_some() {
            return None;
        }
        let from = (0..at).rev().take_while(|&n| start(&stmts[n]).is_some()).last().unwrap_or(at);
        let vars: Vec<(String, &Expr)> = stmts[from..at].iter().filter_map(start).collect();
        let inner = &l.body.stmts;
        // Where a round ends: it goes on with new values, or it returns.
        let (body, on, moved, tail): (&[Stmt], Expr, Vec<(String, Expr)>, &[Stmt]) = (|| {
            let (last, before) = inner.split_last()?;
            if let Some(moved) = step(last) {
                let (test, body) = before.split_last()?;
                let Stmt::Expr(Expr::If(i), _) = test else {
                    return None;
                };
                let cond = &i.cond;
                (i.else_branch.is_none()).then_some(())?;
                return Some((body, parse_quote!(!(#cond)), moved, &i.then_branch.stmts[..]));
            }
            let n = inner.iter().rposition(|s| {
                matches!(s, Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none()
                    && matches!(i.then_branch.stmts.last(), Some(Stmt::Expr(Expr::Continue(c), _)) if c.label.is_none()))
            })?;
            let Stmt::Expr(Expr::If(i), _) = &inner[n] else {
                return None;
            };
            let [moved, _] = &i.then_branch.stmts[..] else {
                return None;
            };
            Some((&inner[..n], (*i.cond).clone(), step(moved)?, &inner[n + 1..]))
        })()?;
        if !returns(tail) {
            return None;
        }
        let mut leaves = Leaves::default();
        body.iter().chain(tail).for_each(|s| leaves.visit_stmt(s));
        if leaves.jumps || moved.iter().any(|(name, _)| leaves.stored.contains(name)) {
            return None;
        }
        if moved.iter().any(|(name, _)| !vars.iter().any(|(v, _)| v == name)) {
            return None;
        }
        // Values of the round that the next round starts with.
        let nexts: BTreeMap<String, String> = (body.iter())
            .filter_map(|s| {
                let Stmt::Local(l) = s else { return None };
                let syn::Pat::Ident(p) = &l.pat else {
                    return None;
                };
                p.mutability.is_none().then_some(())?;
                Some((p.ident.to_string(), next(&l.init.as_ref()?.expr)?))
            })
            .collect();
        let counters: Vec<&str> = (moved.iter())
            .filter(|(name, to)| {
                let zero = vars.iter().any(|(v, init)| v == name && number(init) == Some(0));
                let up = next(to).as_ref() == Some(name)
                    || path_name(to).and_then(|n| nexts.get(&n)) == Some(name);
                zero && up
            })
            .map(|(name, _)| name.as_str())
            .collect();
        if counters.is_empty() {
            return None;
        }
        let rounds = (0..MOST).find(|&k| {
            let mut env: BTreeMap<String, i64> = counters.iter().map(|c| ((*c).to_owned(), k)).collect();
            env.extend(nexts.iter().filter(|(_, of)| counters.contains(&of.as_str())).map(|(n, _)| (n.clone(), k + 1)));
            eval(&on, &env) != Some(Val::B(true))
        })?;
        let env: BTreeMap<String, i64> = (counters.iter().map(|c| ((*c).to_owned(), rounds)))
            .chain(nexts.iter().map(|(n, _)| (n.clone(), rounds + 1)))
            .collect();
        if eval(&on, &env) != Some(Val::B(false)) {
            return None;
        }
        let rounds = rounds + 1;
        // What comes after the loop sees the variables, not the round's values.
        let mut after = BTreeMap::new();
        let mut kept = vec![];
        for (name, to) in &moved {
            if counters.contains(&name.as_str()) {
                continue;
            }
            if let Some(value) = path_name(to) {
                after.insert(value, name.clone());
            }
            kept.push((name, to));
        }
        let read = uses(tail);
        let local: BTreeSet<String> = (body.iter())
            .filter_map(|s| match s {
                Stmt::Local(l) => match &l.pat {
                    syn::Pat::Ident(p) => Some(p.ident.to_string()),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let lost = read.keys().any(|name| {
            counters.contains(&name.as_str())
                || moved.iter().any(|(v, _)| v == name)
                || (local.contains(name) && !after.contains_key(name))
        });
        if lost {
            return None;
        }
        let mut body: Vec<Stmt> = body.to_vec();
        // The array each counter walks.
        let mut source: Option<(String, bool, (&str, Expr, String, u64))> = None;
        let mut gone = BTreeSet::new();
        for &c in &counters {
            let mut picks = Picks { counter: c, bases: BTreeSet::new(), count: 0, written: false, held: false };
            body.iter().for_each(|s| picks.visit_stmt(s));
            kept.iter().for_each(|(_, to)| picks.visit_expr(to));
            let [base] = &picks.bases.iter().collect::<Vec<_>>()[..] else {
                continue;
            };
            let Ok(place) = syn::parse_str::<Expr>(base) else {
                continue;
            };
            let Expr::Field(f) = bare(&place) else {
                continue;
            };
            let syn::Member::Named(field) = &f.member else {
                continue;
            };
            let mut names = Names::default();
            names.visit_expr(&place);
            let moves = names.0.iter().any(|n| local.contains(n) || moved.iter().any(|(v, _)| v == n));
            let Some(length) = self.length(&place) else {
                continue;
            };
            let fits = u64::try_from(rounds).is_ok_and(|r| r <= length);
            if picks.held || moves || !fits || source.as_ref().is_some_and(|(b, ..)| b != *base) {
                continue;
            }
            let all = uses(&body).get(c).copied().unwrap_or(0)
                + kept.iter().map(|(_, to)| uses(&[Stmt::Expr((*to).clone(), None)]).get(c).copied().unwrap_or(0)).sum::<usize>();
            if all == picks.count {
                gone.insert(c);
            }
            let written = picks.written || source.as_ref().is_some_and(|(_, w, _)| *w);
            source = Some(((*base).clone(), written, (c, place.clone(), field.to_string(), length)));
        }
        let rest: Vec<&str> = counters.iter().copied().filter(|c| !gone.contains(c)).collect();
        let suffix = |c: &str| {
            let init = vars.iter().find(|(v, _)| v == c).map(|(_, init)| text(init))?;
            Some(init.trim_start_matches(|ch: char| ch.is_ascii_digit()).to_owned())
        };
        // Counters that stay are one: they hold the same number.
        let first = rest.first().copied();
        if let Some(first) = first {
            if rest.iter().any(|c| suffix(c) != suffix(first)) {
                return None;
            }
            let same: BTreeMap<String, String> = rest[1..].iter().map(|c| ((*c).to_owned(), first.to_owned())).collect();
            body.iter_mut().for_each(|s| Rename(&same).visit_stmt_mut(s));
        }
        let mut head = None;
        if let Some((_, written, (_, place, field, length))) = &source {
            let mut name = one(field);
            while self.taken.contains(&name) {
                name.push_str("_item");
            }
            self.taken.insert(name.clone());
            let name = ident(&name);
            for &c in &counters {
                body.iter_mut().for_each(|s| Element { counter: c, name: &name }.visit_stmt_mut(s));
            }
            let walk: Expr = match written {
                true => parse_quote!(#place.iter_mut()),
                false => parse_quote!(#place.iter()),
            };
            let walk: Expr = match u64::try_from(rounds) == Ok(*length) {
                true => walk,
                false => {
                    let n = proc_macro2::Literal::i64_unsuffixed(rounds);
                    parse_quote!(#walk.take(#n))
                }
            };
            head = Some((name, walk));
        }
        // A round's own next value is not needed once nothing reads it.
        let mut moved_on: Vec<Stmt> = vec![];
        for (name, to) in &kept {
            let name = ident(name);
            let mut to = (*to).clone();
            if let Some((item, _)) = &head {
                counters.iter().for_each(|c| Element { counter: c, name: item }.visit_expr_mut(&mut to));
            }
            moved_on.push(parse_quote!(#name = #to;));
        }
        body.extend(moved_on);
        let read = uses(&body);
        body.retain(|s| match s {
            Stmt::Local(l) => match &l.pat {
                syn::Pat::Ident(p) => {
                    let name = p.ident.to_string();
                    !(nexts.contains_key(&name) && !read.contains_key(&name))
                }
                _ => true,
            },
            _ => true,
        });
        let end = proc_macro2::Literal::i64_unsuffixed(rounds);
        let zero = |c: &str| -> Option<Expr> {
            let init = vars.iter().find(|(v, _)| v == c)?.1;
            Some(init.clone())
        };
        // A counter that stays is never the number that means none.
        if let Some(c) = first {
            body.iter_mut().for_each(|s| Never(c).visit_stmt_mut(s));
        }
        let block = Block { brace_token: Default::default(), stmts: body };
        let walk: Stmt = match (first, head) {
            (None, Some((item, walk))) => parse_quote!(for #item in #walk #block),
            (Some(c), Some((item, walk))) => {
                let (zero, c) = (zero(c)?, ident(c));
                parse_quote!(for (#c, #item) in (#zero..).zip(#walk) #block)
            }
            (Some(c), None) => {
                let (zero, c) = (zero(c)?, ident(c));
                parse_quote!(for #c in #zero..#end #block)
            }
            (None, None) => return None,
        };
        let mut new: Vec<Stmt> = (stmts[from..at].iter())
            .filter(|s| !start(s).is_some_and(|(name, _)| counters.contains(&name.as_str())))
            .cloned()
            .collect();
        new.push(walk);
        let mut tail = tail.to_vec();
        tail.iter_mut().for_each(|s| Rename(&after).visit_stmt_mut(s));
        new.extend(tail);
        Some((from, new))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(source: &str) -> String {
        let mut b: Block = syn::parse_str(source).unwrap();
        let field = |owner: &str, field: &str| (owner == "X" && field == "rows").then(|| "[Row; 16]".to_owned());
        let mut taken = Names::default();
        taken.visit_block(&b);
        Pass { field: &field, inputs: BTreeMap::from([("x".to_owned(), "&X".to_owned())]), taken: taken.0 }.visit_block_mut(&mut b);
        text(&b)
    }

    #[test]
    fn a_search_walks_the_array() {
        let out = run(
            "{ let mut at = 0u32; let mut n = 0i32; loop { \
             if x.rows[at as usize].used != 0u8 { return n; } \
             let up = n.wrapping_add(1); \
             if up < 16 { (at, n) = (at.wrapping_add(1u32), up); continue; } \
             return -1; } }",
        );
        assert!(out.contains("for (n , row) in (0i32 ..) . zip (x . rows . iter ())"), "{out}");
        assert!(!out.contains("loop"), "{out}");
    }

    #[test]
    fn a_test_of_two_numbers_is_decided() {
        let out = run("{ if 429u32 <= 421u32 { return 1; } else { return 2; } }");
        assert_eq!(out, "{ return 2 ; }");
    }

    #[test]
    fn two_half_stores_become_one_store() {
        let out = run(
            "{ x.item = x.item & 0xffff_ffff_0000_0000 | u64::from(low); \
             x.item = x.item & 0xffff_ffff | u64::from(high) << 32; }",
        );
        assert_eq!(out, "{ x . item = u64 :: from (low) | u64 :: from (high) << 32 ; }");
    }

    #[test]
    fn a_read_between_half_stores_keeps_them_separate() {
        let source = "{ x.item = x.item & 0xffff_ffff_0000_0000 | u64::from(low); \
                      x.other = x.item; \
                      x.item = x.item & 0xffff_ffff | u64::from(high) << 32; }";
        let before: Block = syn::parse_str(source).unwrap();
        assert_eq!(run(source), text(&before));
    }
}
