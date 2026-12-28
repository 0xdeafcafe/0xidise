//! Names for the variables and inputs of a bound group. A word is called
//! after the field it comes from or goes to, or after what a callee calls it.
//! Then a value used once, right where nothing changes it, needs no name.
use super::flow::text;
use super::surface::{bare, ident, number, path_name};
use super::words::{Typed, callee};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, Pat, Stmt};

/// The last field of a place, looking through conversions and references.
fn field(e: &Expr) -> Option<String> {
    match bare(e) {
        // One without a name has none to give.
        Expr::Field(f) => {
            Some(text(&f.member)).filter(|name| super::unnamed::index(name).is_none())
        }
        Expr::Index(i) => {
            let name = field(&i.expr)?;
            // One of several is not called after all of them.
            Some(name.strip_suffix('s').unwrap_or(&name).to_owned())
        }
        Expr::Reference(r) => field(&r.expr),
        Expr::Cast(c) => field(&c.expr),
        Expr::MethodCall(m) if m.args.is_empty() && m.method != "to_bits" => {
            Some(m.method.to_string())
        }
        Expr::MethodCall(m) if m.method == "expect" => field(&m.receiver),
        Expr::If(i) => {
            let end = |b: &Block| match b.stmts.last() {
                Some(Stmt::Expr(e, None)) => field(e),
                _ => None,
            };
            end(&i.then_branch).or_else(|| field(&i.else_branch.as_ref()?.1))
        }
        Expr::Block(b) => match b.block.stmts.last() {
            Some(Stmt::Expr(e, None)) => field(e),
            _ => None,
        },
        _ => None,
    }
}

/// The number before or after another one.
fn neighbour(e: &Expr) -> Option<String> {
    let Expr::MethodCall(m) = bare(e) else {
        return None;
    };
    if m.args.len() != 1 || number(&m.args[0]) != Some(1) {
        return None;
    }
    match m.method.to_string().as_str() {
        "wrapping_sub" => Some("last".into()),
        "wrapping_add" => Some("next".into()),
        _ => None,
    }
}

/// Names the lifter makes up.
pub(super) fn made_up(name: &str) -> bool {
    let stem = name.split('_').next().unwrap_or(name);
    [
        "word",
        "value",
        "halfword",
        "byte",
        "selected",
        "result",
        "condition",
        "arg",
        "eax",
        "ecx",
        "edx",
        "ebx",
        "esi",
        "edi",
        "ebp",
        "state",
        "local",
        "unused",
        "index",
    ]
    .contains(&stem)
        && name[stem.len()..].split('_').all(|p| {
            p.trim_start_matches('v')
                .bytes()
                .all(|b| b.is_ascii_digit())
        })
}

struct Find<'a> {
    symbols: &'a BTreeMap<String, u32>,
    /// What a function returns: type name for an index or object.
    answers: &'a BTreeMap<u32, String>,
    from: BTreeMap<String, String>,
    to: BTreeMap<String, String>,
    /// What a variable is compared with or counted with.
    like: BTreeMap<String, String>,
    /// What the object is called whose field a variable goes to.
    within: BTreeMap<String, String>,
    passed: Vec<(String, (u32, usize))>,
    /// Variables that take a part of a function's result.
    taken: Vec<(String, (u32, usize))>,
    /// Expressions that callers give for an input.
    given: BTreeMap<(u32, usize), BTreeSet<String>>,
}

impl Find<'_> {
    /// The field a value is, also through a variable that holds it.
    fn seen(&self, e: &Expr) -> Option<String> {
        let mut e = bare(e);
        while let Expr::Cast(c) = e {
            e = bare(&c.expr);
        }
        field(e).or_else(|| self.from.get(&path_name(e)?).cloned())
    }
}

impl<'a> Visit<'a> for Find<'_> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        syn::visit::visit_local(self, l);
        let Some(init) = &l.init else { return };
        let mut e = bare(&init.expr);
        if let Expr::MethodCall(m) = e
            && m.method == "expect"
        {
            e = bare(&m.receiver);
        }
        let call = callee(e, self.symbols);
        match &l.pat {
            Pat::Ident(p) => {
                let name = p.ident.to_string();
                if let Some(id) = call {
                    self.taken.push((name.clone(), (id, 0)));
                }
                let new = call
                    .and_then(|id| self.answers.get(&id).cloned())
                    .or_else(|| field(&init.expr))
                    .or_else(|| neighbour(&init.expr));
                if let Some(new) = new {
                    self.from.entry(name).or_insert(new);
                }
            }
            Pat::Tuple(t) => {
                for (n, p) in t.elems.iter().enumerate() {
                    if let (Some(id), Pat::Ident(p)) = (call, p) {
                        self.taken.push((p.ident.to_string(), (id, n)));
                    }
                }
            }
            _ => {}
        }
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        syn::visit::visit_expr_assign(self, a);
        if let Some((value, high)) = half(a)
            && let (Some(x), Some(f)) = (path_name(value), field(&a.left))
        {
            let part = if high { "high" } else { "low" };
            self.to.entry(x).or_insert(format!("{f}_{part}"));
            return;
        }
        let mut value = bare(&a.right);
        while let Expr::Cast(c) = value {
            value = bare(&c.expr);
        }
        if let (Some(x), Some(f)) = (path_name(value), field(&a.left)) {
            if let Expr::Field(at) = bare(&a.left)
                && let Some(object) = field(&at.base)
            {
                self.within.entry(x.clone()).or_insert(object);
            }
            self.to.entry(x).or_insert(f);
        }
    }
    fn visit_expr_binary(&mut self, b: &'a syn::ExprBinary) {
        syn::visit::visit_expr_binary(self, b);
        if !matches!(b.op, syn::BinOp::Eq(_) | syn::BinOp::Ne(_)) {
            return;
        }
        // What is compared with a field is one of those.
        for (x, f) in [(&b.left, &b.right), (&b.right, &b.left)] {
            if let (Some(x), Some(f)) = (path_name(x), self.seen(f)) {
                self.like.entry(x).or_insert(f);
            }
        }
    }
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        syn::visit::visit_expr_method_call(self, m);
        // What is added to a count of things is some more of them.
        if m.method == "wrapping_add"
            && let Some(x) = m.args.first().and_then(|a| path_name(a))
            && let Some(f) = self.seen(&m.receiver)
            && let Some(things) = f.strip_suffix("_count")
        {
            self.like.entry(x).or_insert(format!("{things}s"));
        }
    }
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        syn::visit::visit_expr_call(self, c);
        let Some(id) = callee(&Expr::Call(c.clone()), self.symbols) else {
            return;
        };
        for (n, a) in c.args.iter().enumerate() {
            let mut e = bare(a);
            loop {
                e = match e {
                    Expr::Cast(c) => bare(&c.expr),
                    Expr::Call(c) if text(&c.func).ends_with(":: from") => bare(&c.args[0]),
                    _ => break,
                };
            }
            if let Some(x) = path_name(e) {
                self.passed.push((x, (id, n)));
            } else if let Some(f) = field(e) {
                self.given.entry((id, n)).or_default().insert(f);
            }
        }
    }
}

const TAKEN: [&str; 12] = [
    "type", "loop", "match", "ref", "mod", "move", "use", "where", "self", "in", "fn", "box",
];

/// Rename what the lifter named. `answers` says what each result is called.
pub(super) fn choose(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    answers: &BTreeMap<u32, String>,
    given: &BTreeMap<(u32, String), String>,
) {
    let inputs: BTreeMap<_, _> = group
        .iter()
        .map(|(&id, f)| (id, f.inputs.clone()))
        .collect();
    let mut found = BTreeMap::new();
    for (&id, f) in group.iter() {
        let mut find = Find {
            symbols,
            answers,
            from: BTreeMap::new(),
            to: BTreeMap::new(),
            like: BTreeMap::new(),
            within: BTreeMap::new(),
            passed: Vec::new(),
            taken: Vec::new(),
            given: BTreeMap::new(),
        };
        find.visit_block(&f.block);
        found.insert(id, find);
    }
    // An input is called after the field it goes to, then after what every
    // caller passes, then after the input of a callee it goes on to.
    let mut names: BTreeMap<(u32, usize), String> = BTreeMap::new();
    for (&id, all) in &inputs {
        for (n, (name, _)) in all.iter().enumerate() {
            if let Some(new) = given.get(&(id, name.clone())) {
                names.insert((id, n), new.clone());
            } else if !made_up(name) {
                names.insert((id, n), name.clone());
            } else if let Some(new) = found[&id].to.get(name) {
                names.insert((id, n), new.clone());
            } else if let Some(new) = found[&id].like.get(name) {
                names.insert((id, n), new.clone());
            }
        }
    }
    loop {
        let before = names.len();
        let mut heard: BTreeMap<(u32, usize), BTreeSet<String>> = BTreeMap::new();
        for (&id, find) in &found {
            for (slot, new) in &find.given {
                heard.entry(*slot).or_default().extend(new.iter().cloned());
            }
            for (x, slot) in &find.passed {
                let at = inputs[&id].iter().position(|(y, _)| y == x);
                let own = match at {
                    Some(at) => names.get(&(id, at)),
                    None => find.from.get(x),
                };
                heard.entry(*slot).or_default().extend(own.cloned());
            }
        }
        for (slot, new) in heard {
            if let (1, Some(new)) = (new.len(), new.first()) {
                names.entry(slot).or_insert_with(|| new.clone());
            }
        }
        for (&id, find) in &found {
            for (x, slot) in &find.passed {
                if let (Some(at), Some(new)) = (
                    inputs[&id].iter().position(|(y, _)| y == x),
                    names.get(slot).cloned(),
                ) {
                    names.entry((id, at)).or_insert(new);
                }
            }
        }
        if names.len() == before {
            break;
        }
    }
    // A result is called what its callers do with it.
    let mut heard: BTreeMap<(u32, usize), BTreeSet<String>> = BTreeMap::new();
    for find in found.values() {
        for (x, slot) in &find.taken {
            let passed = find.passed.iter().find(|(y, _)| y == x);
            let new = find.to.get(x).or_else(|| names.get(&passed?.1));
            heard.entry(*slot).or_default().extend(new.cloned());
        }
    }
    heard.retain(|_, all| all.len() == 1);
    for (&id, f) in group.iter_mut() {
        let find = found.get_mut(&id).unwrap();
        for (x, slot) in &find.taken {
            if let Some(new) = heard.get(slot).and_then(BTreeSet::first) {
                find.from.entry(x.clone()).or_insert_with(|| new.clone());
            }
        }
        let parts = f.results.len();
        for n in 0..parts {
            let Some(new) = heard.get(&(id, n)).and_then(BTreeSet::first) else {
                continue;
            };
            super::words::returned(&mut f.block, &mut |e| {
                if let Some(x) = super::words::part(e, n, parts).and_then(|e| path_name(e)) {
                    find.from.entry(x).or_insert_with(|| new.clone());
                }
            });
        }
        let find = &*find;
        let mut stems = BTreeMap::new();
        let mut taken: BTreeSet<String> = TAKEN.iter().map(|s| (*s).to_owned()).collect();
        taken.extend(symbols.keys().cloned());
        let mut map = BTreeMap::new();
        let mut free = |new: &str| {
            let new = match new.bytes().next() {
                Some(b) if b.is_ascii_digit() => format!("value_{new}"),
                _ => new.to_owned(),
            };
            let mut name = new.clone();
            let mut n = 2;
            while !taken.insert(name.clone()) {
                name = format!("{new}_{n}");
                n += 1;
            }
            stems.insert(name.clone(), new);
            name
        };
        let count = f.inputs.len();
        for (n, (name, _)) in f.inputs.iter_mut().enumerate() {
            let new = names.get(&(id, n)).map_or(&*name, |s| s);
            // Of two that go to fields of one name, tell what has the field.
            let twice = (0..count).any(|m| m != n && names.get(&(id, m)) == Some(new));
            let new = match find.within.get(name) {
                Some(object) if twice => free(&format!("{object}_{new}")),
                _ => free(new),
            };
            map.insert(std::mem::replace(name, new.clone()), new);
        }
        let mut bound = Bound(Vec::new());
        bound.visit_block(&f.block);
        for x in bound.0 {
            if map.contains_key(&x) {
                continue;
            }
            let passed = find.passed.iter().find(|(y, _)| *y == x);
            let new = find.from.get(&x).or_else(|| find.to.get(&x)).cloned();
            let new = new.or_else(|| names.get(&passed?.1).cloned());
            let short = match made_up(&x) {
                true => x.split('_').next().unwrap_or(&x).to_owned(),
                false => x.clone(),
            };
            let new = free(&new.unwrap_or(short));
            map.insert(x, new);
        }
        Rename(&map).visit_block_mut(&mut f.block);
        f.stems = stems;
        f.types = std::mem::take(&mut f.types)
            .into_iter()
            .map(|(k, t)| (rename(&k, &map), t))
            .collect();
    }
}

/// Number names again after some have gone.
pub(super) fn renumber(f: &mut Typed) {
    let mut taken: BTreeSet<String> = f.inputs.iter().map(|(n, _)| n.clone()).collect();
    let mut bound = Bound(Vec::new());
    bound.visit_block(&f.block);
    let mut map = BTreeMap::new();
    for x in bound.0 {
        if map.contains_key(&x) {
            continue;
        }
        let stem = f.stems.get(&x).unwrap_or(&x).clone();
        let mut name = stem.clone();
        let mut n = 2;
        while TAKEN.contains(&name.as_str()) || !taken.insert(name.clone()) {
            name = format!("{stem}_{n}");
            n += 1;
        }
        map.insert(x, name);
    }
    Rename(&map).visit_block_mut(&mut f.block);
    f.types = std::mem::take(&mut f.types)
        .into_iter()
        .map(|(k, t)| (rename(&k, &map), t))
        .collect();
}

/// The first part of a place is a variable, the rest are fields.
fn rename(key: &str, map: &BTreeMap<String, String>) -> String {
    let end = key.find(['.', '[']).unwrap_or(key.len());
    match map.get(&key[..end]) {
        Some(new) => format!("{new}{}", &key[end..]),
        None => key.to_owned(),
    }
}

struct Bound(Vec<String>);

impl<'a> Visit<'a> for Bound {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.0.push(p.ident.to_string());
    }
}

struct Rename<'a>(&'a BTreeMap<String, String>);

impl VisitMut for Rename<'_> {
    fn visit_pat_ident_mut(&mut self, p: &mut syn::PatIdent) {
        if let Some(new) = self.0.get(&p.ident.to_string()) {
            p.ident = ident(new);
        }
    }
    fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
        if let Some(new) = p.path.get_ident().and_then(|i| self.0.get(&i.to_string())) {
            p.path = ident(new).into();
        }
    }
}

/// What a statement may change: variables it assigns and roots it writes or
/// passes on as mutable.
struct Effects<'a> {
    changed: BTreeSet<String>,
    /// Inputs that are mutable references. Passing one on may change it.
    mutable: &'a BTreeSet<String>,
    leaves: bool,
}

fn root(e: &Expr) -> Option<String> {
    match bare(e) {
        Expr::Path(_) => path_name(e),
        Expr::Field(f) => root(&f.base),
        Expr::Index(i) => root(&i.expr),
        Expr::MethodCall(m) => root(&m.receiver),
        Expr::Reference(r) => root(&r.expr),
        Expr::Unary(u) => root(&u.expr),
        _ => None,
    }
}

impl<'a> Visit<'a> for Effects<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Assign(a) => match &*a.left {
                Expr::Tuple(t) => self.changed.extend(t.elems.iter().filter_map(root)),
                l => self.changed.extend(root(l)),
            },
            Expr::Reference(r) if r.mutability.is_some() => self.changed.extend(root(&r.expr)),
            Expr::MethodCall(m)
                if !m.args.is_empty() && !m.method.to_string().starts_with("wrapping_") =>
            {
                self.changed.extend(root(&m.receiver));
            }
            Expr::Call(c) => {
                let args = c.args.iter().filter_map(path_name);
                self.changed
                    .extend(args.filter(|x| self.mutable.contains(x)));
            }
            Expr::Return(_) | Expr::Continue(_) | Expr::Break(_) => self.leaves = true,
            _ => {}
        }
        syn::visit::visit_expr(self, e);
    }
}

struct Paths(Vec<String>);

impl<'a> Visit<'a> for Paths {
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        self.0.extend(p.path.get_ident().map(ToString::to_string));
    }
}

pub(super) fn paths(s: &Stmt) -> Vec<String> {
    let mut paths = Paths(Vec::new());
    paths.visit_stmt(s);
    paths.0
}

/// Every variable and other one-word path in an expression.
pub(super) fn words(e: &Expr) -> Vec<String> {
    let mut paths = Paths(Vec::new());
    paths.visit_expr(e);
    paths.0
}

/// Every variable a block binds or reads.
pub(super) fn all(b: &Block) -> BTreeSet<String> {
    struct All(BTreeSet<String>);
    impl<'a> Visit<'a> for All {
        fn visit_ident(&mut self, i: &'a syn::Ident) {
            self.0.insert(i.to_string());
        }
    }
    let mut all = All(BTreeSet::new());
    all.visit_block(b);
    all.0
}

/// Whether a pattern binds a name.
pub(super) fn binds(p: &Pat, name: &str) -> bool {
    super::flow::names(p, name)
}

fn tokens(e: &Expr) -> usize {
    text(e).split(' ').count()
}

/// Whether it only reads fields and does arithmetic.
fn read_only(e: &Expr) -> bool {
    match bare(e) {
        Expr::Path(_) | Expr::Lit(_) => true,
        Expr::Field(f) => read_only(&f.base),
        Expr::Index(i) => read_only(&i.expr) && read_only(&i.index),
        Expr::Cast(c) => read_only(&c.expr),
        Expr::Unary(u) => read_only(&u.expr),
        Expr::Binary(b) => read_only(&b.left) && read_only(&b.right),
        Expr::MethodCall(m) => {
            read_only(&m.receiver)
                && (m.args.is_empty()
                    || m.method.to_string().starts_with("wrapping_")
                        && m.args.iter().all(read_only))
        }
        _ => false,
    }
}

/// Put a value in the place of its only use, if nothing in between can change
/// it. `mutable` are the inputs that are mutable references.
pub(super) fn inline(b: &mut Block, mutable: &BTreeSet<String>) {
    struct Inline<'a>(&'a BTreeSet<String>);
    impl VisitMut for Inline<'_> {
        fn visit_block_mut(&mut self, b: &mut Block) {
            visit_mut::visit_block_mut(self, b);
            let mut at = 0;
            while at < b.stmts.len() {
                if self.one(b, at) {
                    b.stmts.remove(at);
                    at = at.saturating_sub(1);
                } else {
                    at += 1;
                }
            }
        }
    }
    impl Inline<'_> {
        fn one(&self, b: &mut Block, at: usize) -> bool {
            let Stmt::Local(l) = &b.stmts[at] else {
                return false;
            };
            let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) else {
                return false;
            };
            if p.mutability.is_some() || init.diverge.is_some() || !read_only(&init.expr) {
                return false;
            }
            let name = p.ident.to_string();
            let value = (*init.expr).clone();
            let count = |s: &Stmt| paths(s).iter().filter(|x| **x == name).count();
            let uses: usize = b.stmts[at + 1..].iter().map(count).sum();
            let plain = matches!(bare(&value), Expr::Field(_) | Expr::Index(_));
            if uses != 1 || tokens(&value) > if plain { 24 } else { 9 } {
                return false;
            }
            let Some(to) = (at + 1..b.stmts.len()).find(|&n| count(&b.stmts[n]) == 1) else {
                return false;
            };
            let reads = paths(&Stmt::Expr(value.clone(), None));
            let effects = |s: &Stmt| {
                let mut e = Effects {
                    changed: BTreeSet::new(),
                    mutable: self.0,
                    leaves: false,
                };
                e.visit_stmt(s);
                e
            };
            for s in &b.stmts[at + 1..to] {
                if reads.iter().any(|x| effects(s).changed.contains(x)) {
                    return false;
                }
            }
            // Where in the statement it is read.
            let spot: &mut Expr = match &mut b.stmts[to] {
                Stmt::Local(l) => match &mut l.init {
                    Some(i) => &mut i.expr,
                    None => return false,
                },
                Stmt::Expr(e, _) => e,
                _ => return false,
            };
            let spot = match spot {
                Expr::Assign(a) => {
                    // The place is written after the value is read.
                    let left = paths(&Stmt::Expr((*a.left).clone(), None));
                    if left.contains(&name) {
                        return false;
                    }
                    &mut *a.right
                }
                e => e,
            };
            let spot = match spot {
                Expr::If(i) => {
                    let cond = paths(&Stmt::Expr((*i.cond).clone(), None));
                    if !cond.contains(&name) {
                        return false;
                    }
                    &mut *i.cond
                }
                Expr::Loop(_) | Expr::Block(_) => return false,
                e => e,
            };
            let changed = effects(&Stmt::Expr(spot.clone(), None)).changed;
            if reads.iter().any(|x| changed.contains(x)) {
                return false;
            }
            struct Put<'a>(&'a str, &'a Expr);
            impl VisitMut for Put<'_> {
                fn visit_expr_mut(&mut self, e: &mut Expr) {
                    if path_name(e).as_deref() == Some(self.0) {
                        let value = self.1;
                        *e = syn::parse_quote!((#value));
                    } else {
                        visit_mut::visit_expr_mut(self, e);
                    }
                }
            }
            Put(&name, &value).visit_expr_mut(spot);
            true
        }
    }
    Inline(mutable).visit_block_mut(b);
}

/// `a.b = a.b | c` as `a.b |= c`, and the same for a sum of one.
pub(super) fn updates(b: &mut Block) {
    struct Update;
    impl VisitMut for Update {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            let Expr::Assign(a) = e else { return };
            let Expr::Binary(v) = bare(&a.right) else {
                return;
            };
            if number(&v.right).is_some() && path_name(&a.left).is_some() {
                return;
            }
            let (l, r) = (&a.left, &v.right);
            if text(bare(&v.left)) != text(bare(l)) {
                return;
            }
            let new: Option<Expr> = match v.op {
                syn::BinOp::BitOr(_) => Some(syn::parse_quote!(#l |= #r)),
                syn::BinOp::BitAnd(_) => Some(syn::parse_quote!(#l &= #r)),
                syn::BinOp::BitXor(_) => Some(syn::parse_quote!(#l ^= #r)),
                _ => None,
            };
            if let Some(new) = new {
                *e = new;
            }
        }
    }
    Update.visit_block_mut(b);
}

/// `place = place & mask | u64::from(value)` or the same with the value moved
/// up 32 bits: the value, and whether it is the high half of the place.
pub(super) fn half(a: &syn::ExprAssign) -> Option<(&Expr, bool)> {
    let Expr::Binary(or) = bare(&a.right) else {
        return None;
    };
    let Expr::Binary(and) = bare(&or.left) else {
        return None;
    };
    let kept = matches!(or.op, syn::BinOp::BitOr(_)) && matches!(and.op, syn::BinOp::BitAnd(_));
    if !kept || text(&and.left) != text(&a.left) {
        return None;
    }
    let wide = |e: &Expr| match bare(e) {
        Expr::Call(c) if text(&c.func) == "u64 :: from" && c.args.len() == 1 => true,
        _ => false,
    };
    fn inner(e: &Expr) -> Option<&Expr> {
        let Expr::Call(c) = bare(e) else { return None };
        c.args.first()
    }
    match (number(&and.right)?, bare(&or.right)) {
        (0xFFFF_FFFF_0000_0000, e) if wide(e) => Some((inner(e)?, false)),
        (0xFFFF_FFFF, Expr::Binary(up))
            if matches!(up.op, syn::BinOp::Shl(_))
                && number(&up.right) == Some(32)
                && wide(&up.left) =>
        {
            Some((inner(&up.left)?, true))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_half_store_needs_the_mask_for_its_shift() {
        let cases = [
            (
                "{ x.item = x.item & 0xffff_ffff_0000_0000 | u64::from(low); }",
                Some(("low", false)),
            ),
            (
                "{ x.item = x.item & 0xffff_ffff | u64::from(high) << 32; }",
                Some(("high", true)),
            ),
            ("{ x.item = x.item & 0xffff_ffff | u64::from(low); }", None),
        ];
        for (source, want) in cases {
            let b: Block = syn::parse_str(source).unwrap();
            let [Stmt::Expr(Expr::Assign(a), Some(_))] = &b.stmts[..] else {
                panic!("expected one assignment in {source}");
            };
            let found = half(a).map(|(value, high)| (text(value), high));
            let want = want.map(|(value, high)| (value.to_owned(), high));
            assert_eq!(found, want, "{source}");
        }
    }
}
