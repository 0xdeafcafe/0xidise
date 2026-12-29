//! Control flow of one emitted function, on its syntax tree. The lifter
//! copies whatever several paths share. These passes find the copies and
//! write each once.
use super::surface::{bare, ident, number, path_name};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, parse_quote};

/// Give every variable a name of its own, so that one can move between scopes.
pub(super) fn unique(f: &mut syn::ItemFn) -> BTreeSet<String> {
    struct Scope {
        names: Vec<BTreeMap<String, String>>,
        taken: BTreeSet<String>,
    }
    impl Scope {
        fn bind(&mut self, p: &mut Pat) {
            match p {
                Pat::Ident(i) => {
                    let old = i.ident.to_string();
                    let mut new = old.clone();
                    let mut n = 1;
                    while !self.taken.insert(new.clone()) {
                        n += 1;
                        new = format!("{old}_v{n}");
                    }
                    i.ident = ident(&new);
                    self.names.last_mut().unwrap().insert(old, new);
                }
                Pat::Tuple(t) => t.elems.iter_mut().for_each(|p| self.bind(p)),
                Pat::Type(t) => self.bind(&mut t.pat),
                _ => {}
            }
        }
    }
    impl VisitMut for Scope {
        fn visit_block_mut(&mut self, b: &mut Block) {
            self.names.push(BTreeMap::new());
            visit_mut::visit_block_mut(self, b);
            self.names.pop();
        }
        fn visit_local_mut(&mut self, l: &mut syn::Local) {
            if let Some(init) = &mut l.init {
                self.visit_expr_mut(&mut init.expr);
            }
            self.bind(&mut l.pat);
        }
        fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
            let Some(name) = p.path.get_ident().map(ToString::to_string) else {
                return;
            };
            if let Some(new) = self.names.iter().rev().find_map(|s| s.get(&name)) {
                p.path = ident(new).into();
            }
        }
    }
    let mut scope = Scope {
        names: vec![BTreeMap::new()],
        taken: BTreeSet::new(),
    };
    for a in &mut f.sig.inputs {
        if let syn::FnArg::Typed(t) = a {
            scope.bind(&mut t.pat);
        }
    }
    scope.visit_block_mut(&mut f.block);
    scope.taken
}

pub(super) fn text(t: &impl ToTokens) -> String {
    t.to_token_stream().to_string()
}

/// `x == 5` or `x != 5` for a variable that never changes.
fn equality(e: &Expr) -> Option<(String, u64, bool)> {
    let Expr::Binary(b) = bare(e) else {
        return None;
    };
    let equal = match b.op {
        BinOp::Eq(_) => true,
        BinOp::Ne(_) => false,
        _ => return None,
    };
    Some((path_name(&b.left)?, number(&b.right)?, equal))
}

/// Remove tests that an enclosing test already decided.
pub(super) fn decided(b: &mut Block) {
    struct Mutable(BTreeSet<String>);
    impl<'a> Visit<'a> for Mutable {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            if p.mutability.is_some() {
                self.0.insert(p.ident.to_string());
            }
        }
    }
    struct Known {
        changing: BTreeSet<String>,
        /// A variable, a value, and whether they are equal.
        facts: Vec<(String, u64, bool)>,
    }
    impl Known {
        fn truth(&self, e: &Expr) -> Option<bool> {
            let (name, n, equal) = equality(e)?;
            self.facts.iter().find_map(|(x, m, same)| {
                if *x != name {
                    None
                } else if *same {
                    Some((*m == n) == equal)
                } else {
                    (*m == n).then_some(!equal)
                }
            })
        }
        fn learn(&mut self, e: &Expr, holds: bool) {
            if let Some((x, n, equal)) = equality(e)
                && !self.changing.contains(&x)
            {
                self.facts.push((x, n, equal == holds));
            }
        }
        fn arm(&mut self, cond: &Expr, holds: bool, visit: impl FnOnce(&mut Self)) {
            let depth = self.facts.len();
            self.learn(cond, holds);
            visit(self);
            self.facts.truncate(depth);
        }
    }
    impl VisitMut for Known {
        fn visit_block_mut(&mut self, b: &mut Block) {
            let depth = self.facts.len();
            let mut at = 0;
            while at < b.stmts.len() {
                if let Stmt::Expr(Expr::If(i), semi) = &b.stmts[at]
                    && let Some(truth) = self.truth(&i.cond)
                {
                    let semi = *semi;
                    let arm = match (truth, &i.else_branch) {
                        (true, _) => i.then_branch.stmts.clone(),
                        (false, Some((_, e))) => match &**e {
                            Expr::Block(b) => b.block.stmts.clone(),
                            e => vec![Stmt::Expr(e.clone(), semi)],
                        },
                        (false, None) => Vec::new(),
                    };
                    b.stmts.splice(at..=at, arm);
                    continue;
                }
                self.visit_stmt_mut(&mut b.stmts[at]);
                // What follows `if x == 5 { return }` knows that it is not.
                if let Stmt::Expr(Expr::If(i), _) = &b.stmts[at]
                    && i.else_branch.is_none()
                    && leaves(&i.then_branch)
                {
                    self.learn(&i.cond.clone(), false);
                }
                at += 1;
            }
            self.facts.truncate(depth);
        }
        fn visit_expr_if_mut(&mut self, i: &mut syn::ExprIf) {
            self.visit_expr_mut(&mut i.cond);
            let cond = (*i.cond).clone();
            self.arm(&cond, true, |k| k.visit_block_mut(&mut i.then_branch));
            if let Some((_, e)) = &mut i.else_branch {
                self.arm(&cond, false, |k| k.visit_expr_mut(e));
            }
        }
    }
    let mut mutable = Mutable(BTreeSet::new());
    mutable.visit_block(b);
    Known {
        changing: mutable.0,
        facts: Vec::new(),
    }
    .visit_block_mut(b);
}

/// Whether control never reaches the end of a block.
pub(super) fn leaves(b: &Block) -> bool {
    match b.stmts.last() {
        Some(Stmt::Expr(e, _)) => match e {
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
            Expr::If(i) => {
                leaves(&i.then_branch)
                    && i.else_branch.as_ref().is_some_and(|(_, e)| match &**e {
                        Expr::Block(b) => leaves(&b.block),
                        e => leaves(&parse_quote!({ #e })),
                    })
            }
            _ => false,
        },
        _ => false,
    }
}

/// Loop variables that never change, or that only repeat another one.
pub(super) fn counters(b: &mut Block) {
    struct Find {
        init: BTreeMap<String, Expr>,
        lets: BTreeMap<String, Expr>,
        /// Every value assigned, with the assignment it belongs to.
        sets: BTreeMap<String, Vec<(usize, Expr)>>,
        count: usize,
    }
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                let to = if p.mutability.is_some() {
                    &mut self.init
                } else {
                    &mut self.lets
                };
                to.insert(p.ident.to_string(), (*init.expr).clone());
            }
            syn::visit::visit_local(self, l);
        }
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            self.count += 1;
            let pairs: Vec<_> = match (&*a.left, &*a.right) {
                (Expr::Tuple(l), Expr::Tuple(r)) => l.elems.iter().zip(&r.elems).collect(),
                (l, r) => vec![(l, r)],
            };
            for (l, r) in pairs {
                if let Some(name) = path_name(l) {
                    let set = self.sets.entry(name).or_default();
                    set.push((self.count, bare(r).clone()));
                }
            }
            syn::visit::visit_expr_assign(self, a);
        }
    }
    let mut find = Find {
        init: BTreeMap::new(),
        lets: BTreeMap::new(),
        sets: BTreeMap::new(),
        count: 0,
    };
    find.visit_block(b);
    let seen = |e: &Expr| match path_name(e).and_then(|n| find.lets.get(&n)) {
        Some(e) => bare(e).clone(),
        None => e.clone(),
    };
    let mut gone = BTreeMap::new();
    let mut steps = Vec::new();
    for (name, init) in &find.init {
        let Some(sets) = find.sets.get(name) else {
            continue;
        };
        let start = text(bare(init));
        if sets
            .iter()
            .all(|(_, e)| path_name(e).as_ref() == Some(name) || text(e) == start)
        {
            gone.insert(name.clone(), bare(init).clone());
            continue;
        }
        // `n = n + 10` each time round.
        let step = |e: &Expr| {
            let Expr::MethodCall(m) = seen(e) else {
                return None;
            };
            let same = path_name(&m.receiver).as_ref() == Some(name);
            (m.method == "wrapping_add" && same).then(|| number(m.args.first()?))?
        };
        let all: Option<Vec<_>> = sets.iter().map(|(_, e)| step(e)).collect();
        if let (Some(start), Some(all)) = (number(init), all)
            && all.windows(2).all(|w| w[0] == w[1])
        {
            let places: Vec<_> = sets.iter().map(|(n, _)| *n).collect();
            steps.push((name.clone(), start, all[0], places));
        }
    }
    steps.sort_by_key(|s| s.2);
    for (n, (name, start, step, places)) in steps.iter().enumerate() {
        for (other, from, by, at) in &steps[..n] {
            if at == places && *by != 0 && step % by == 0 && from * (step / by) == *start {
                let (x, times) = (ident(other), step / by);
                let times: Expr = syn::parse_str(&format!("{times}u32")).unwrap();
                gone.insert(name.clone(), parse_quote!(#x.wrapping_mul(#times)));
                break;
            }
        }
    }
    if !gone.is_empty() {
        Replace(&gone).visit_block_mut(b);
    }
}

/// Put an expression in the place of a variable that goes away.
struct Replace<'a>(&'a BTreeMap<String, Expr>);

impl VisitMut for Replace<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        b.stmts.retain(|s| {
            !matches!(s, Stmt::Local(l) if matches!(&l.pat, Pat::Ident(p)
                if self.0.contains_key(&p.ident.to_string())))
        });
        for s in &mut b.stmts {
            let Stmt::Expr(Expr::Assign(a), _) = s else {
                continue;
            };
            let gone = |e: &Expr| path_name(e).is_some_and(|n| self.0.contains_key(&n));
            if let (Expr::Tuple(l), Expr::Tuple(r)) = (&*a.left, &*a.right) {
                let kept: Vec<_> = l
                    .elems
                    .iter()
                    .zip(&r.elems)
                    .filter(|(l, _)| !gone(l))
                    .collect();
                let (l, r): (Vec<_>, Vec<_>) = kept.into_iter().unzip();
                *s = match (&l[..], &r[..]) {
                    ([l], [r]) => parse_quote!(#l = #r;),
                    _ => parse_quote!((#(#l),*) = (#(#r),*);),
                };
            } else if gone(&a.left) {
                *s = parse_quote!({};);
            }
        }
        b.stmts.retain(
            |s| !matches!(s, Stmt::Expr(Expr::Block(b), Some(_)) if b.block.stmts.is_empty()),
        );
        visit_mut::visit_block_mut(self, b);
    }
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some(new) = path_name(e).and_then(|n| self.0.get(&n)) {
            *e = new.clone();
            // It may name another one.
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

/// Which variable of one copy stands for which of the other.
#[derive(Clone, Default)]
struct Pairs {
    to: BTreeMap<String, String>,
    from: BTreeMap<String, String>,
}

impl Pairs {
    fn same(&mut self, a: TokenStream, b: TokenStream, locals: &BTreeSet<String>) -> bool {
        let (mut a, mut b) = (a.into_iter(), b.into_iter());
        loop {
            let ok = match (a.next(), b.next()) {
                (None, None) => return true,
                (Some(TokenTree::Group(x)), Some(TokenTree::Group(y))) => {
                    x.delimiter() == y.delimiter() && self.same(x.stream(), y.stream(), locals)
                }
                (Some(TokenTree::Ident(x)), Some(TokenTree::Ident(y))) => {
                    let (x, y) = (x.to_string(), y.to_string());
                    if locals.contains(&x) && locals.contains(&y) {
                        let to = self.to.entry(x.clone()).or_insert_with(|| y.clone());
                        let from = self.from.entry(y.clone()).or_insert_with(|| x.clone());
                        *to == y && *from == x
                    } else {
                        x == y
                    }
                }
                (Some(TokenTree::Punct(x)), Some(TokenTree::Punct(y))) => {
                    x.as_char() == y.as_char()
                }
                (Some(TokenTree::Literal(x)), Some(TokenTree::Literal(y))) => {
                    x.to_string() == y.to_string()
                }
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
}

fn bound(s: &[Stmt]) -> BTreeSet<String> {
    struct Bound(BTreeSet<String>);
    impl<'a> Visit<'a> for Bound {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            self.0.insert(p.ident.to_string());
        }
    }
    let mut found = Bound(BTreeSet::new());
    s.iter().for_each(|s| found.visit_stmt(s));
    found.0
}

fn size(s: &[Stmt]) -> usize {
    pub(super) fn count(t: TokenStream) -> usize {
        t.into_iter()
            .map(|t| match t {
                TokenTree::Group(g) => 1 + count(g.stream()),
                _ => 1,
            })
            .sum()
    }
    s.iter().map(|s| count(s.to_token_stream())).sum()
}

/// Smallest shared tail worth a variable for each value that differs.
const TAIL: usize = 40;

struct Merge {
    locals: BTreeSet<String>,
    /// Variables that hold a word straight from memory.
    loaded: BTreeSet<String>,
    changed: bool,
}

impl Merge {
    /// A name no other variable has.
    fn fresh(&mut self, like: &str) -> String {
        let stem = match like.rsplit_once("_v") {
            Some((stem, n)) if n.bytes().all(|b| b.is_ascii_digit()) => stem,
            _ => like,
        };
        let mut n = 2;
        loop {
            let name = format!("{stem}_v{n}");
            if self.locals.insert(name.clone()) {
                return name;
            }
            n += 1;
        }
    }

    fn settle(&mut self, b: &mut Block) {
        for _ in 0..200 {
            self.changed = false;
            self.visit_block_mut(b);
            if !self.changed {
                break;
            }
        }
    }

    /// `if a { x } else if b { x } else { y }` tests both at once.
    fn join(&mut self, i: &mut syn::ExprIf) {
        while let Some((yes, no)) = Self::arms(i)
            && let [Stmt::Expr(Expr::If(second), None)] = &no.stmts[..]
            && let Some((x, y)) = Self::arms(second)
        {
            let (c, d) = (&i.cond, &second.cond);
            if self.equal(&yes, &x) {
                *i = parse_quote!(if #c || #d #yes else #y);
            } else if self.equal(&yes, &y) {
                *i = parse_quote!(if !(#c) && #d #x else #yes);
            } else {
                break;
            }
            self.changed = true;
        }
    }

    fn arms(i: &syn::ExprIf) -> Option<(Block, Block)> {
        let no = match &*i.else_branch.as_ref()?.1 {
            Expr::Block(b) => b.block.clone(),
            e => Block {
                brace_token: Default::default(),
                stmts: vec![Stmt::Expr(e.clone(), None)],
            },
        };
        Some((i.then_branch.clone(), no))
    }

    fn equal(&self, a: &Block, b: &Block) -> bool {
        let mut pairs = Pairs::default();
        let mine = |b: &Block| bound(&b.stmts);
        pairs.same(a.to_token_stream(), b.to_token_stream(), &self.locals) && {
            let (x, y) = (mine(a), mine(b));
            pairs
                .to
                .iter()
                .all(|(p, q)| p == q || x.contains(p) && y.contains(q))
        }
    }

    /// `if c { a; tail } else { b; tail }`, ending a block, with the tail once.
    fn split(&mut self, i: &syn::ExprIf) -> Option<Vec<Stmt>> {
        let (yes, no) = Self::arms(i)?;
        let mut pairs = Pairs::default();
        let mut shared = 0;
        let mut best: Option<(i64, usize, Vec<(String, String)>)> = None;
        let most = yes.stmts.len().min(no.stmts.len());
        while shared < most {
            let (a, b) = (
                &yes.stmts[yes.stmts.len() - shared - 1],
                &no.stmts[no.stmts.len() - shared - 1],
            );
            let mut next = pairs.clone();
            if !next.same(a.to_token_stream(), b.to_token_stream(), &self.locals) {
                break;
            }
            pairs = next;
            shared += 1;
            let (a, b) = (
                &yes.stmts[yes.stmts.len() - shared..],
                &no.stmts[no.stmts.len() - shared..],
            );
            let (x, y) = (bound(a), bound(b));
            // Values from before the tail that the two sides take from
            // different variables.
            let free: Vec<_> = pairs
                .to
                .iter()
                .filter(|(p, q)| p != q && !x.contains(*p))
                .map(|(p, q)| (p.clone(), q.clone()))
                .collect();
            if free.iter().any(|(_, q)| y.contains(q)) {
                break;
            }
            // A loaded word means something. Half of an address does not.
            let cost = |(p, _): &(String, String)| match self.loaded.contains(p) {
                true => TAIL,
                false => 3 * TAIL,
            };
            let gain = size(a) as i64 - free.iter().map(cost).sum::<usize>() as i64;
            if free.len() <= 3 && gain > 0 && best.as_ref().is_none_or(|(g, ..)| gain >= *g) {
                best = Some((gain, shared, free));
            }
        }
        let (_, shared, free) = best?;
        let (yes_at, no_at) = (yes.stmts.len() - shared, no.stmts.len() - shared);
        let (a, b) = (&yes.stmts[..yes_at], &no.stmts[..no_at]);
        let cond = &i.cond;
        let mut out: Vec<Stmt> = Vec::new();
        let mine: Vec<_> = free.iter().map(|(p, _)| ident(p)).collect();
        let others: Vec<_> = free.iter().map(|(_, q)| ident(q)).collect();
        let mut renamed = BTreeMap::new();
        let mut names = Vec::new();
        for (p, _) in &free {
            let new = self.fresh(p);
            if self.loaded.contains(p) {
                self.loaded.insert(new.clone());
            }
            let x = ident(&new);
            renamed.insert(p.clone(), parse_quote!(#x));
            names.push(x);
        }
        match &names[..] {
            [] if a.is_empty() && b.is_empty() => {}
            [] if b.is_empty() => out.push(parse_quote!(if #cond { #(#a)* })),
            [] if a.is_empty() => out.push(parse_quote!(if !(#cond) { #(#b)* })),
            [] => out.push(parse_quote!(if #cond { #(#a)* } else { #(#b)* })),
            [x] => {
                let (p, q) = (&mine[0], &others[0]);
                out.push(parse_quote!(let #x = if #cond { #(#a)* #p } else { #(#b)* #q };));
            }
            _ => out.push(
                parse_quote!(let (#(#names),*) = if #cond { #(#a)* (#(#mine),*) } else { #(#b)* (#(#others),*) };),
            ),
        }
        let mut tail = Block {
            brace_token: Default::default(),
            stmts: yes.stmts[yes_at..].to_vec(),
        };
        Rename(&renamed).visit_block_mut(&mut tail);
        out.extend(tail.stmts);
        Some(out)
    }
}

struct Rename<'a>(&'a BTreeMap<String, Expr>);

impl VisitMut for Rename<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        match path_name(e).and_then(|n| self.0.get(&n)) {
            Some(new) => *e = new.clone(),
            None => visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// Whether some path through a loop's body starts it again or leaves only it.
fn repeats(b: &Block) -> bool {
    struct Jump(bool);
    impl<'a> Visit<'a> for Jump {
        fn visit_expr_continue(&mut self, _: &'a syn::ExprContinue) {
            self.0 = true;
        }
        fn visit_expr_break(&mut self, _: &'a syn::ExprBreak) {
            self.0 = true;
        }
    }
    let mut jump = Jump(false);
    jump.visit_block(b);
    jump.0
}

impl VisitMut for Merge {
    fn visit_local_mut(&mut self, l: &mut syn::Local) {
        visit_mut::visit_local_mut(self, l);
        if let Some(init) = &mut l.init
            && let Expr::If(i) = &mut *init.expr
        {
            self.join(i);
        }
    }

    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        // `let x = if c { a; tail } else { b; tail };`
        let mut at = 0;
        while at < b.stmts.len() {
            if at + 1 < b.stmts.len()
                && let Stmt::Expr(Expr::If(i), _) = &b.stmts[at]
                && let Some(tail) = self.split(&i.clone())
            {
                b.stmts.splice(at..=at, tail);
                self.changed = true;
                continue;
            }
            if let Stmt::Local(l) = &b.stmts[at]
                && let Some(Expr::If(i)) = l.init.as_ref().map(|i| &*i.expr)
                && let Some(mut tail) = self.split(&i.clone())
                && let Some(Stmt::Expr(e, None)) = tail.pop()
            {
                let mut l = l.clone();
                l.init.as_mut().unwrap().expr = Box::new(e);
                tail.push(Stmt::Local(l));
                b.stmts.splice(at..=at, tail);
                self.changed = true;
            } else {
                at += 1;
            }
        }
        // `let x = e; x`
        while let [.., Stmt::Local(l), Stmt::Expr(e, None)] = &b.stmts[..]
            && let Some(init) = &l.init
            && matches!(&l.pat, Pat::Ident(_) | Pat::Tuple(_))
            && text(&l.pat) == text(e)
        {
            let value = (*init.expr).clone();
            b.stmts.truncate(b.stmts.len() - 2);
            b.stmts.push(Stmt::Expr(value, None));
            self.changed = true;
        }
        // A loop that never goes round.
        if let Some(Stmt::Expr(Expr::Loop(l), _)) = b.stmts.last()
            && l.label.is_none()
            && !repeats(&l.body)
        {
            let body = l.body.stmts.clone();
            b.stmts.pop();
            b.stmts.extend(body);
            self.changed = true;
        }
        // `if c { ..; return } rest` as `if c { .. } else { rest }`.
        if let Some(at) = b.stmts.iter().position(|s| {
            matches!(s, Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none() && leaves(&i.then_branch))
        }) && at + 1 < b.stmts.len()
        {
            let mut whole = b.clone();
            let rest = whole.stmts.split_off(at + 1);
            let Some(Stmt::Expr(Expr::If(mut i), _)) = whole.stmts.pop() else {
                return;
            };
            i.else_branch = Some((Default::default(), Box::new(parse_quote!({ #(#rest)* }))));
            let ends = |b: &Block| matches!(b.stmts.last(), Some(Stmt::Expr(..)));
            // Both arms have to end the same way for a shared tail.
            if ends(&i.then_branch)
                && let Some(tail) = self.split(&i)
            {
                whole.stmts.extend(tail);
                *b = whole;
                self.changed = true;
                return;
            }
        }
        let Some(Stmt::Expr(Expr::If(i), None)) = b.stmts.last() else {
            return;
        };
        let mut i = i.clone();
        self.join(&mut i);
        b.stmts.pop();
        match self.split(&i) {
            Some(tail) => {
                self.changed = true;
                b.stmts.extend(tail);
            }
            None => b.stmts.push(Stmt::Expr(Expr::If(i), None)),
        }
    }
}

/// All of the above on one function, until nothing changes.
pub(super) fn simplify(f: &mut syn::ItemFn) {
    let locals = unique(f);
    decided(&mut f.block);
    tails(&mut f.block);
    counters(&mut f.block);
    struct Loaded(BTreeSet<String>);
    impl<'a> Visit<'a> for Loaded {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && matches!(
                    bare(&init.expr),
                    Expr::Try(_) | Expr::Cast(_) | Expr::Lit(_)
                )
            {
                self.0.insert(p.ident.to_string());
            }
            syn::visit::visit_local(self, l);
        }
    }
    let mut loaded = Loaded(BTreeSet::new());
    loaded.visit_block(&f.block);
    let mut merge = Merge {
        locals,
        loaded: loaded.0,
        changed: false,
    };
    merge.settle(&mut f.block);
    Sink(&merge.loaded).visit_block_mut(&mut f.block);
    Tests.visit_block_mut(&mut f.block);
}

/// The merges again, once addresses are places and more copies look alike.
pub(super) fn merge(inputs: &[String], b: &mut Block) {
    struct Loaded(BTreeSet<String>);
    impl<'a> Visit<'a> for Loaded {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && matches!(
                    bare(&init.expr),
                    Expr::Field(_) | Expr::Reference(_) | Expr::MethodCall(_) | Expr::Cast(_)
                )
            {
                self.0.insert(p.ident.to_string());
            }
            syn::visit::visit_local(self, l);
        }
    }
    let mut loaded = Loaded(BTreeSet::new());
    loaded.visit_block(b);
    let mut locals = bound(&b.stmts);
    locals.extend(inputs.iter().cloned());
    let mut merge = Merge {
        locals,
        loaded: loaded.0,
        changed: false,
    };
    merge.settle(b);
    Tests.visit_block_mut(b);
}

/// Conditions without a `!` in front of a comparison.
struct Tests;

impl VisitMut for Tests {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Unary(u) = e
            && matches!(u.op, syn::UnOp::Not(_))
            && let Some(new) = negated(&u.expr)
        {
            *e = new;
        }
        visit_mut::visit_expr_mut(self, e);
    }
}

pub(super) fn negated(e: &Expr) -> Option<Expr> {
    match bare(e) {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => Some((*u.expr).clone()),
        Expr::Binary(b) => {
            let (l, r) = (&b.left, &b.right);
            let signed = |e: &Expr| matches!(bare(e), Expr::Cast(c) if text(&c.ty) == "i32");
            let whole = signed(l) || signed(r);
            Some(match b.op {
                BinOp::Eq(_) => parse_quote!(#l != #r),
                BinOp::Ne(_) => parse_quote!(#l == #r),
                // Not for floats, where neither may hold.
                BinOp::Lt(_) if whole => parse_quote!((#l) >= (#r)),
                BinOp::Ge(_) if whole => parse_quote!((#l) < (#r)),
                BinOp::Gt(_) if whole => parse_quote!((#l) <= (#r)),
                BinOp::Le(_) if whole => parse_quote!((#l) > (#r)),
                BinOp::Or(_) | BinOp::And(_) => {
                    let side = |e: &Expr| negated(e).unwrap_or_else(|| parse_quote!(!(#e)));
                    let (l, r) = (side(l), side(r));
                    match b.op {
                        BinOp::Or(_) => parse_quote!(#l && #r),
                        _ => parse_quote!((#l || #r)),
                    }
                }
                _ => return None,
            })
        }
        _ => None,
    }
}

/// Each arm finishes an address itself if the parts only meet once, right
/// after the branch.
struct Sink<'a>(&'a BTreeSet<String>);

impl VisitMut for Sink<'_> {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        let mut at = 0;
        while at + 1 < b.stmts.len() {
            if let Some(new) = self.sink(&b.stmts[at], &b.stmts[at + 1], &b.stmts[at + 2..]) {
                b.stmts.splice(at..=at + 1, [new]);
            } else {
                at += 1;
            }
        }
    }
}

impl Sink<'_> {
    fn sink(&self, first: &Stmt, next: &Stmt, rest: &[Stmt]) -> Option<Stmt> {
        let Stmt::Local(l) = first else { return None };
        let names: Vec<String> = match &l.pat {
            Pat::Tuple(t) => t.elems.iter().map(text).collect(),
            Pat::Ident(p) => vec![p.ident.to_string()],
            _ => return None,
        };
        let Expr::If(i) = &*l.init.as_ref()?.expr else {
            return None;
        };
        if names.iter().all(|n| self.0.contains(n)) {
            return None;
        }
        let uses = |t: TokenStream| names.iter().map(|n| count(t.clone(), n)).max();
        if uses(next.to_token_stream()) != Some(1)
            || rest.iter().any(|s| uses(text_of(s)) != Some(0))
        {
            return None;
        }
        let value = match next {
            Stmt::Local(n) => &*n.init.as_ref()?.expr,
            Stmt::Expr(e, None) => e,
            _ => return None,
        };
        if !matches!(value, Expr::Try(_)) {
            return None;
        }
        struct Leaf<'a>(&'a [String], &'a Expr);
        impl Leaf<'_> {
            fn arm(&self, b: &mut Block) -> Option<()> {
                if let Some(Stmt::Expr(Expr::If(i), None)) = b.stmts.last_mut() {
                    return self.both(i);
                }
                let Some(Stmt::Expr(last, None)) = b.stmts.last_mut() else {
                    return None;
                };
                let parts: Vec<Expr> = match &*last {
                    Expr::Tuple(t) if self.0.len() > 1 => t.elems.iter().cloned().collect(),
                    e => vec![e.clone()],
                };
                // A word read there is whole. Its owner is settled where it is used.
                if parts.iter().any(|p| matches!(bare(p), Expr::Try(_))) {
                    return None;
                }
                let map = self.0.iter().cloned().zip(parts).collect();
                let mut value = self.1.clone();
                Rename(&map).visit_expr_mut(&mut value);
                *last = value;
                Some(())
            }
            fn both(&self, i: &mut syn::ExprIf) -> Option<()> {
                self.arm(&mut i.then_branch)?;
                match &mut *i.else_branch.as_mut()?.1 {
                    Expr::Block(b) => self.arm(&mut b.block),
                    Expr::If(i) => self.both(i),
                    _ => None,
                }
            }
        }
        let mut i = i.clone();
        Leaf(&names, value).both(&mut i)?;
        Some(match next {
            Stmt::Local(n) => {
                let pat = &n.pat;
                parse_quote!(let #pat = #i;)
            }
            _ => Stmt::Expr(Expr::If(i), None),
        })
    }
}

fn text_of(s: &Stmt) -> TokenStream {
    s.to_token_stream()
}

/// Whether this name stands anywhere in it, also inside brackets.
pub(super) fn names(t: &impl ToTokens, name: &str) -> bool {
    count(t.to_token_stream(), name) != 0
}

pub(super) fn count(t: TokenStream, name: &str) -> usize {
    t.into_iter()
        .map(|t| match t {
            TokenTree::Group(g) => count(g.stream(), name),
            TokenTree::Ident(i) => usize::from(i == name),
            _ => 0,
        })
        .sum()
}

/// Every path of a function ends in a value, not in `return`, so that equal
/// ends look equal.
fn tails(b: &mut Block) {
    if let Some(at) = b.stmts.iter().position(|s| {
        matches!(s, Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none() && returns(&i.then_branch))
    }) && at + 1 < b.stmts.len()
    {
        let rest = b.stmts.split_off(at + 1);
        if let Some(Stmt::Expr(Expr::If(i), semi)) = b.stmts.last_mut() {
            i.else_branch = Some((Default::default(), Box::new(parse_quote!({ #(#rest)* }))));
            *semi = None;
        }
    }
    match b.stmts.last_mut() {
        Some(s @ Stmt::Expr(Expr::Return(_), _)) => {
            let Stmt::Expr(Expr::Return(r), _) = &*s else {
                return;
            };
            if let Some(e) = r.expr.clone() {
                *s = Stmt::Expr(*e, None);
            }
        }
        Some(Stmt::Expr(Expr::If(i), _)) => {
            tails(&mut i.then_branch);
            if let Some((_, e)) = &mut i.else_branch {
                if let Expr::If(_) = &**e {
                    let inner = e.clone();
                    **e = parse_quote!({ #inner });
                }
                if let Expr::Block(b) = &mut **e {
                    tails(&mut b.block);
                }
            }
        }
        _ => {}
    }
}

/// Whether every path through a block returns.
fn returns(b: &Block) -> bool {
    match b.stmts.last() {
        Some(Stmt::Expr(Expr::Return(_), _)) => true,
        Some(Stmt::Expr(Expr::If(i), _)) => {
            returns(&i.then_branch)
                && i.else_branch.as_ref().is_some_and(|(_, e)| match &**e {
                    Expr::Block(b) => returns(&b.block),
                    e => returns(&parse_quote!({ #e })),
                })
        }
        _ => false,
    }
}
