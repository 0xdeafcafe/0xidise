//! Types for the words of a bound group. A register carries every value as 32
//! bits and each use converts it. Where all uses of a variable or parameter
//! agree, it has that type, and the conversions move to where it is set.
use super::flow::text;
use super::surface::{bare, ident, number, path_name, type_of};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, parse_quote};

/// The function a call in the group leads to.
pub(super) fn callee(e: &Expr, symbols: &BTreeMap<String, u32>) -> Option<u32> {
    let Expr::Call(c) = e else { return None };
    let Expr::Path(p) = &*c.func else {
        return None;
    };
    symbols
        .get(&p.path.segments.last()?.ident.to_string())
        .copied()
}

/// The same low byte, without whatever the rest of the register held.
fn low(e: &Expr) -> Expr {
    match bare(e) {
        Expr::Binary(b) => {
            let clear = |e: &Expr| {
                number(e).is_some_and(|n| n & 0xff == 0)
                    || matches!(bare(e), Expr::Binary(b) if matches!(b.op, BinOp::BitAnd(_))
                        && number(&b.right).is_some_and(|n| n & 0xff == 0))
            };
            match b.op {
                BinOp::BitOr(_) if clear(&b.left) => low(&b.right),
                BinOp::BitOr(_) if clear(&b.right) => low(&b.left),
                BinOp::BitAnd(_) if clear(e) => parse_quote!(0u32),
                _ => e.clone(),
            }
        }
        Expr::If(i) => {
            let mut i = i.clone();
            low_block(&mut i.then_branch);
            if let Some((_, e)) = &mut i.else_branch {
                **e = low(e);
            }
            Expr::If(i)
        }
        Expr::Block(b) => {
            let mut b = b.clone();
            low_block(&mut b.block);
            Expr::Block(b)
        }
        _ => e.clone(),
    }
}

fn low_block(b: &mut Block) {
    if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
        *e = low(e);
    }
}

/// Drop high halves that nothing reads, through the calls of the group. What
/// is in them is left over from an earlier use of the register, often an
/// address.
pub(super) fn trim(functions: &mut BTreeMap<u32, syn::ItemFn>, symbols: &BTreeMap<String, u32>) {
    struct Whole<'a> {
        symbols: &'a BTreeMap<String, u32>,
        low: &'a BTreeSet<(u32, usize)>,
        found: BTreeSet<String>,
    }
    impl<'a> Visit<'a> for Whole<'_> {
        fn visit_expr(&mut self, e: &'a Expr) {
            match e {
                Expr::Cast(c) if text(&c.ty) == "u8" && path_name(&c.expr).is_some() => return,
                Expr::Call(c) => {
                    if let Some(id) = callee(e, self.symbols) {
                        for (n, a) in c.args.iter().enumerate() {
                            if !(self.low.contains(&(id, n)) && path_name(a).is_some()) {
                                self.visit_expr(a);
                            }
                        }
                        return;
                    }
                }
                _ => self.found.extend(path_name(e)),
            }
            syn::visit::visit_expr(self, e);
        }
        fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
            // Setting it reads nothing.
            if path_name(&a.left).is_none() {
                self.visit_expr(&a.left);
            }
            self.visit_expr(&a.right);
        }
    }
    struct Cut<'a> {
        symbols: &'a BTreeMap<String, u32>,
        low: &'a BTreeSet<(u32, usize)>,
        whole: &'a BTreeSet<String>,
    }
    impl VisitMut for Cut<'_> {
        fn visit_local_mut(&mut self, l: &mut syn::Local) {
            visit_mut::visit_local_mut(self, l);
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &mut l.init)
                && p.mutability.is_none()
                && !self.whole.contains(&p.ident.to_string())
            {
                *init.expr = low(&init.expr);
            }
        }
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            if let Some(id) = callee(e, self.symbols)
                && let Expr::Call(c) = e
            {
                for (n, a) in c.args.iter_mut().enumerate() {
                    if self.low.contains(&(id, n)) {
                        *a = low(a);
                    }
                }
            }
        }
    }
    let mut narrow = BTreeSet::new();
    loop {
        let before = narrow.len();
        for (&id, f) in functions.iter_mut() {
            let mut whole = Whole {
                symbols,
                low: &narrow,
                found: BTreeSet::new(),
            };
            whole.visit_block(&f.block);
            let whole = whole.found;
            Cut {
                symbols,
                low: &narrow,
                whole: &whole,
            }
            .visit_block_mut(&mut f.block);
            for (n, a) in f.sig.inputs.iter().enumerate() {
                if let syn::FnArg::Typed(t) = a
                    && let Pat::Ident(p) = &*t.pat
                    && text(&t.ty) == "u32"
                    && !whole.contains(&p.ident.to_string())
                {
                    narrow.insert((id, n));
                }
            }
        }
        if narrow.len() == before {
            return;
        }
    }
}

/// A word as a value of a type.
pub(super) fn convert(e: &Expr, ty: &str) -> Expr {
    let kept = if ["bool", "u8", "i8"].contains(&ty) {
        low(e)
    } else {
        e.clone()
    };
    let e = bare(&kept);
    match e {
        Expr::If(i) => {
            let mut i = i.clone();
            convert_block(&mut i.then_branch, ty);
            if let Some((_, e)) = &mut i.else_branch {
                **e = convert(e, ty);
            }
            return Expr::If(i);
        }
        Expr::Block(b) => {
            let mut b = b.clone();
            convert_block(&mut b.block, ty);
            return Expr::Block(b);
        }
        Expr::MethodCall(m)
            if ty.starts_with(['i', 'u'])
                && ["wrapping_add", "wrapping_sub", "wrapping_mul"]
                    .contains(&m.method.to_string().as_str()) =>
        {
            let (name, a, b) = (&m.method, convert(&m.receiver, ty), convert(&m.args[0], ty));
            return parse_quote!((#a).#name(#b));
        }
        _ => {}
    }
    match ty {
        "u32" => e.clone(),
        "f32" => match number(e) {
            Some(n) if f32::from_bits(n as u32).is_finite() => {
                syn::parse_str(&format!("{:?}", f32::from_bits(n as u32))).unwrap()
            }
            _ => parse_quote!(f32::from_bits(#e)),
        },
        "bool" => parse_quote!((#e) as u8 != 0u8),
        _ => {
            let ty = ident(ty);
            parse_quote!((#e) as #ty)
        }
    }
}

fn convert_block(b: &mut Block, ty: &str) {
    if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
        *e = convert(e, ty);
    }
}

/// What each use of the variables of a function makes of them.
#[derive(Default)]
struct Demand {
    uses: BTreeMap<String, BTreeSet<&'static str>>,
}

const TYPES: [&str; 6] = ["f32", "i32", "u16", "i16", "u8", "i8"];

/// `x as i16` or `f32::from_bits(x)`: the variable and the type.
fn conversion(e: &Expr) -> Option<(String, &'static str)> {
    let known = |ty: String| TYPES.into_iter().find(|t| *t == ty);
    match e {
        Expr::Cast(c) => Some((path_name(&c.expr)?, known(text(&c.ty))?)),
        Expr::Call(c) if text(&c.func).replace(' ', "") == "f32::from_bits" => {
            Some((path_name(c.args.first()?)?, "f32"))
        }
        _ => None,
    }
}

/// `x == 0` or `x != 0` for a byte.
fn flag(e: &Expr) -> Option<(String, bool)> {
    let Expr::Binary(b) = e else { return None };
    let zero = number(&b.right) == Some(0);
    match b.op {
        BinOp::Eq(_) if zero => Some((path_name(&b.left)?, false)),
        BinOp::Ne(_) if zero => Some((path_name(&b.left)?, true)),
        _ => None,
    }
}

impl<'a> Visit<'a> for Demand {
    fn visit_expr(&mut self, e: &'a Expr) {
        if let Some((x, ty)) = conversion(e) {
            self.uses.entry(x).or_default().insert(ty);
            return;
        }
        if let Some((x, _)) = flag(e) {
            self.uses.entry(x).or_default().insert("flag");
            return;
        }
        if let Expr::Cast(c) = e
            && text(&c.ty) == "usize"
            && let Some(x) = path_name(&c.expr)
        {
            self.uses.entry(x).or_default().insert("index");
            return;
        }
        if let Some(x) = path_name(e) {
            self.uses.entry(x).or_default().insert("word");
        }
        syn::visit::visit_expr(self, e);
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        match bare(&a.left) {
            Expr::Path(_) => {}
            Expr::Tuple(t) => {
                for e in t.elems.iter().filter(|e| path_name(e).is_none()) {
                    self.visit_expr(e);
                }
            }
            e => self.visit_expr(e),
        }
        self.visit_expr(&a.right);
    }
}

impl Demand {
    /// The one type a variable of type `now` should have instead.
    fn choice(&self, x: &str, now: &str) -> Option<&'static str> {
        let uses = self.uses.get(x)?;
        let only = |set: &[&str]| uses.iter().all(|u| set.contains(u));
        match now {
            "u32" => TYPES.into_iter().find(|t| {
                uses.contains(t)
                    && match *t {
                        // An index out of range either way.
                        "i32" => only(&["i32", "index"]),
                        t => only(&[t]),
                    }
            }),
            "u8" if only(&["flag"]) => Some("bool"),
            _ => None,
        }
    }
}

/// Give one variable its new type everywhere it is used and set.
struct Retype<'a> {
    name: &'a str,
    ty: &'a str,
}

impl VisitMut for Retype<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        // A number the variable is compared with has its type.
        if self.ty == "i32"
            && let Expr::Binary(b) = e
            && matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_))
            && path_name(&b.left).as_deref() == Some(self.name)
            && let Some(n) = number(&b.right).filter(|n| *n >= 0x8000_0000)
        {
            let n = proc_macro2::Literal::i32_unsuffixed(n as u32 as i32);
            *b.right = parse_quote!(#n);
            return;
        }
        if let Some((x, ty)) = conversion(e)
            && x == self.name
            && ty == self.ty
        {
            let x = ident(&x);
            *e = parse_quote!(#x);
            return;
        }
        if self.ty == "bool"
            && let Some((x, set)) = flag(e)
            && x == self.name
        {
            let x = ident(&x);
            *e = if set {
                parse_quote!(#x)
            } else {
                parse_quote!(!#x)
            };
            return;
        }
        visit_mut::visit_expr_mut(self, e);
    }
    fn visit_local_mut(&mut self, l: &mut syn::Local) {
        visit_mut::visit_local_mut(self, l);
        let Some(init) = &mut l.init else { return };
        match &l.pat {
            Pat::Ident(p) if p.ident == self.name => *init.expr = convert(&init.expr, self.ty),
            _ => {}
        }
    }
    fn visit_expr_assign_mut(&mut self, a: &mut syn::ExprAssign) {
        visit_mut::visit_expr_assign_mut(self, a);
        if path_name(&a.left).as_deref() == Some(self.name) {
            *a.right = convert(&a.right, self.ty);
        } else if let (Expr::Tuple(l), Expr::Tuple(r)) = (&*a.left, &mut *a.right) {
            for (l, r) in l.elems.iter().zip(&mut r.elems) {
                if path_name(l).as_deref() == Some(self.name) {
                    *r = convert(r, self.ty);
                }
            }
        }
    }
}

/// Convert one argument of every call to a function.
struct Argument<'a> {
    symbols: &'a BTreeMap<String, u32>,
    id: u32,
    at: usize,
    ty: &'a str,
}

impl VisitMut for Argument<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if callee(e, self.symbols) == Some(self.id)
            && let Expr::Call(c) = e
        {
            c.args[self.at] = convert(&c.args[self.at], self.ty);
        }
    }
}

/// Variables that are whole words, with their current type.
#[derive(Default)]
struct Locals {
    types: BTreeMap<String, String>,
    found: BTreeMap<String, String>,
}

impl<'a> Visit<'a> for Locals {
    fn visit_local(&mut self, l: &'a syn::Local) {
        syn::visit::visit_local(self, l);
        if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
            let name = p.ident.to_string();
            if let Some(ty) = type_of(&init.expr, &self.types) {
                self.types.insert(name.clone(), ty.clone());
                self.found.insert(name, ty);
            }
        }
    }
}

pub(super) struct Typed {
    pub block: Block,
    /// Leading inputs that carry the function's globals.
    pub owners: usize,
    /// Every input in order, with its type.
    pub inputs: Vec<(String, String)>,
    /// Types of places.
    pub types: BTreeMap<String, String>,
    /// Type of each part of the result.
    pub results: Vec<String>,
    /// What each numbered name is without its number.
    pub stems: BTreeMap<String, String>,
}

/// Apply the provider's scalar types to the parameters and every matching
/// call site in one traversal. A pointer proof takes precedence over a word.
pub(super) fn declared(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    scalars: &BTreeMap<(u32, String), String>,
) {
    if scalars.is_empty() { return; }
    struct Calls<'a> {
        symbols: &'a BTreeMap<String, u32>,
        changes: BTreeMap<u32, Vec<(usize, &'a str)>>,
    }
    impl VisitMut for Calls<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            if let Some(id) = callee(e, self.symbols)
                && let Some(changes) = self.changes.get(&id)
                && let Expr::Call(c) = e
            {
                for &(i, ty) in changes {
                    if let Some(arg) = c.args.iter_mut().nth(i) {
                        *arg = convert(arg, ty);
                    }
                }
            }
        }
    }
    let mut calls = Calls { symbols, changes: BTreeMap::new() };
    for ((id, name), ty) in scalars {
        if ty == "u32" { continue; }
        if let Some(f) = group.get_mut(id)
            && let Some(at) = f.inputs.iter().position(|(n, t)| n == name && t == "u32")
        {
            f.inputs[at].1 = ty.clone();
            calls.changes.entry(*id).or_default().push((at, ty));
        }
    }
    for f in group.values_mut() {
        calls.visit_block_mut(&mut f.block);
    }
}

/// Settle the types of a whole group.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    tidy: impl Fn(&mut Block, &BTreeMap<String, String>),
) {
    let ids: Vec<u32> = group.keys().copied().collect();
    let known = |f: &Typed| {
        let mut types = f.types.clone();
        types.extend(f.inputs.iter().cloned());
        types
    };
    for f in group.values_mut() {
        let types = known(f);
        tidy(&mut f.block, &types);
    }
    for _ in 0..64 {
        let mut changed = false;
        for id in &ids {
            let f = group.get_mut(id).unwrap();
            let mut locals = Locals {
                types: known(f),
                ..Locals::default()
            };
            locals.visit_block(&f.block);
            let mut demand = Demand::default();
            demand.visit_block(&f.block);
            let mut here = false;
            for (name, now) in &locals.found {
                if let Some(ty) = demand.choice(name, now) {
                    Retype { name, ty }.visit_block_mut(&mut f.block);
                    here = true;
                }
            }
            let mut moved = Vec::new();
            for (at, (name, now)) in f.inputs.iter_mut().enumerate() {
                if let Some(ty) = demand.choice(name, now) {
                    // Setting a parameter would need a conversion too.
                    Retype { name, ty }.visit_block_mut(&mut f.block);
                    *now = ty.into();
                    moved.push((at, ty));
                    here = true;
                }
            }
            if here {
                let types = known(f);
                tidy(&mut f.block, &types);
            }
            for (at, ty) in moved {
                for f in group.values_mut() {
                    let mut argument = Argument {
                        symbols,
                        id: *id,
                        at,
                        ty,
                    };
                    argument.visit_block_mut(&mut f.block);
                    let types = known(f);
                    tidy(&mut f.block, &types);
                }
            }
            changed |= here;
        }
        if !changed {
            break;
        }
    }
}

/// Run something on every value a function returns.
pub(super) fn returned(b: &mut Block, f: &mut impl FnMut(&mut Expr)) {
    struct Early<'a, F>(&'a mut F);
    impl<F: FnMut(&mut Expr)> VisitMut for Early<'_, F> {
        fn visit_expr_return_mut(&mut self, r: &mut syn::ExprReturn) {
            if let Some(e) = &mut r.expr {
                (self.0)(e);
            }
        }
    }
    fn tail(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
        match e {
            Expr::If(i) => {
                if let Some(Stmt::Expr(e, None)) = i.then_branch.stmts.last_mut() {
                    tail(e, f);
                }
                if let Some((_, e)) = &mut i.else_branch {
                    tail(e, f);
                }
            }
            Expr::Block(b) => {
                if let Some(Stmt::Expr(e, None)) = b.block.stmts.last_mut() {
                    tail(e, f);
                }
            }
            Expr::Loop(_) | Expr::Return(_) => {}
            e => f(e),
        }
    }
    Early(f).visit_block_mut(b);
    if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
        tail(e, f);
    }
}

/// One part of a returned value.
pub(super) fn part(e: &mut Expr, n: usize, parts: usize) -> Option<&mut Expr> {
    if parts == 1 {
        return Some(e);
    }
    match e {
        Expr::Tuple(t) => t.elems.iter_mut().nth(n),
        _ => None,
    }
}

/// A value that has to keep its type across variables and functions.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Variable(u32, String),
    Result(u32, usize),
}

/// Which words are numbers with a sign. A counter compared with a signed count
/// is one, and so is everything it is copied to.
struct Signs<'a> {
    symbols: &'a BTreeMap<String, u32>,
    /// Inputs and number of results of each function.
    group: &'a BTreeMap<u32, (Vec<(String, String)>, usize)>,
    id: u32,
    types: &'a BTreeMap<String, String>,
    flows: Vec<(Node, Node)>,
    signed: BTreeSet<Node>,
    not: BTreeSet<Node>,
}

impl Signs<'_> {
    fn node(&self, x: String) -> Node {
        Node::Variable(self.id, x)
    }
    /// A value that ends up in `to`, or in something that needs a plain word.
    fn flow(&mut self, e: &Expr, to: Option<&Node>) {
        // It had a sign before it became a word.
        if let (Expr::Cast(c), Some(to)) = (bare(e), to)
            && text(&c.ty) == "u32"
            && type_of(&c.expr, self.types).as_deref() == Some("i32")
        {
            self.signed.insert(to.clone());
        }
        // The one result of a call has the type of what holds it.
        let call = match bare(e) {
            Expr::Try(t) => bare(&t.expr),
            e => e,
        };
        if let Some(id) = callee(call, self.symbols)
            && self.group.get(&id).is_some_and(|(_, results)| *results == 1)
        {
            let from = Node::Result(id, 0);
            match to {
                Some(to) => self.flows.push((from, to.clone())),
                None => _ = self.not.insert(from),
            }
        }
        match bare(e) {
            Expr::If(i) => {
                self.visit_expr(&i.cond);
                self.end(&i.then_branch, to);
                if let Some((_, e)) = &i.else_branch {
                    self.flow(e, to);
                }
            }
            Expr::Block(b) => self.end(&b.block, to),
            Expr::MethodCall(m)
                if ["wrapping_add", "wrapping_sub", "wrapping_mul"]
                    .contains(&m.method.to_string().as_str()) =>
            {
                self.flow(&m.receiver, to);
                self.flow(&m.args[0], to);
            }
            e if number(e).is_some() => {}
            e => match (path_name(e), to) {
                (Some(x), Some(to)) => self.flows.push((self.node(x), to.clone())),
                (Some(x), None) => _ = self.not.insert(self.node(x)),
                _ => self.visit_expr(e),
            },
        }
    }
    fn parts(&mut self, e: &Expr) {
        match bare(e) {
            Expr::MethodCall(m)
                if ["wrapping_add", "wrapping_sub", "wrapping_mul"]
                    .contains(&m.method.to_string().as_str()) =>
            {
                self.parts(&m.receiver);
                self.parts(&m.args[0]);
            }
            e if path_name(e).is_some() || number(e).is_some() => {}
            e => self.visit_expr(e),
        }
    }
    /// The variables a sum is made of.
    fn summed(&mut self, e: &Expr) {
        if let Expr::MethodCall(m) = bare(e)
            && ["wrapping_add", "wrapping_sub", "wrapping_mul"]
                .contains(&m.method.to_string().as_str())
        {
            for part in [&*m.receiver, &m.args[0]] {
                match path_name(part) {
                    Some(x) => _ = self.signed.insert(self.node(x)),
                    None => self.summed(part),
                }
            }
        }
    }
    fn end(&mut self, b: &Block, to: Option<&Node>) {
        let Some((Stmt::Expr(e, None), before)) = b.stmts.split_last() else {
            return self.visit_block(b);
        };
        before.iter().for_each(|s| self.visit_stmt(s));
        self.flow(e, to);
    }
    fn result(&mut self, e: &Expr) {
        let parts = self.group[&self.id].1;
        match bare(e) {
            Expr::If(i) => {
                self.visit_expr(&i.cond);
                self.result_block(&i.then_branch);
                if let Some((_, e)) = &i.else_branch {
                    self.result(e);
                }
            }
            Expr::Block(b) => self.result_block(&b.block),
            Expr::Loop(l) => self.visit_block(&l.body),
            Expr::Return(_) => self.visit_expr(e),
            Expr::Tuple(t) if parts > 1 => {
                for (n, e) in t.elems.iter().enumerate() {
                    let to = Node::Result(self.id, n);
                    self.flow(e, Some(&to));
                }
            }
            e if parts == 1 => {
                let to = Node::Result(self.id, 0);
                self.flow(e, Some(&to));
            }
            e => self.visit_expr(e),
        }
    }
    fn result_block(&mut self, b: &Block) {
        let Some((Stmt::Expr(e, None), before)) = b.stmts.split_last() else {
            return self.visit_block(b);
        };
        before.iter().for_each(|s| self.visit_stmt(s));
        self.result(e);
    }
}

impl<'a> Visit<'a> for Signs<'_> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        let Some(init) = &l.init else { return };
        match &l.pat {
            Pat::Ident(p) => {
                let to = self.node(p.ident.to_string());
                self.flow(&init.expr, Some(&to));
            }
            Pat::Tuple(t) => {
                self.visit_expr(&init.expr);
                for (n, p) in t.elems.iter().enumerate() {
                    if let (Some(id), Pat::Ident(p)) = (callee(&init.expr, self.symbols), p) {
                        let x = self.node(p.ident.to_string());
                        self.flows.push((Node::Result(id, n), x));
                    }
                }
            }
            _ => self.visit_expr(&init.expr),
        }
        if let Some((_, e)) = &init.diverge {
            self.visit_expr(e);
        }
    }
    fn visit_expr_assign(&mut self, a: &'a syn::ExprAssign) {
        let pairs: Vec<_> = match (&*a.left, &*a.right) {
            (Expr::Tuple(l), Expr::Tuple(r)) => l.elems.iter().zip(&r.elems).collect(),
            (l, r) => vec![(l, r)],
        };
        for (l, r) in pairs {
            let to = path_name(l).map(|x| self.node(x));
            if to.is_none() {
                self.visit_expr(l);
            }
            self.flow(r, to.as_ref());
        }
    }
    fn visit_expr_return(&mut self, r: &'a syn::ExprReturn) {
        if let Some(e) = &r.expr {
            self.result(e);
        }
    }
    fn visit_expr(&mut self, e: &'a Expr) {
        match e {
            Expr::Cast(c) if path_name(&c.expr).is_some() => {
                let x = self.node(path_name(&c.expr).unwrap());
                match text(&c.ty).as_str() {
                    "i32" => _ = self.signed.insert(x),
                    // The same low bits.
                    "u8" | "i8" | "u16" | "i16" | "usize" => {}
                    _ => _ = self.not.insert(x),
                }
            }
            // The low bits of a sum need only those of its parts. A sum that
            // is read with a sign has parts with one: the bits are the same,
            // and a part without one could not be added to the others.
            Expr::Cast(c) => {
                if text(&c.ty) == "i32" {
                    self.summed(&c.expr);
                }
                self.parts(&c.expr);
            }
            Expr::Binary(b) => {
                let same = matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_));
                // A number is written in whichever type the other side has.
                if same && number(&b.right).is_some() {
                    if path_name(&b.left).is_none() {
                        self.visit_expr(&b.left);
                    }
                    return;
                }
                // Two words that are compared are of one type.
                if same && let (Some(l), Some(r)) = (path_name(&b.left), path_name(&b.right)) {
                    self.flows.push((self.node(l), self.node(r)));
                    return;
                }
                syn::visit::visit_expr_binary(self, b);
            }
            Expr::Call(c) => {
                let to = callee(e, self.symbols).and_then(|id| Some((id, self.group.get(&id)?)));
                for (n, a) in c.args.iter().enumerate() {
                    let node = to.and_then(|(id, (inputs, ..))| {
                        let (name, ty) = inputs.get(n)?;
                        (ty == "u32").then(|| Node::Variable(id, name.clone()))
                    });
                    self.flow(a, node.as_ref());
                }
            }
            e => match path_name(e) {
                Some(x) => _ = self.not.insert(self.node(x)),
                None => syn::visit::visit_expr(self, e),
            },
        }
    }
}

/// Give a sign to every word that is compared with one, across the group.

pub(super) fn signs(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    tidy: impl Fn(&mut Block, &BTreeMap<String, String>),
) {
    let shapes: BTreeMap<_, _> = group
        .iter()
        .map(|(&id, f)| (id, (f.inputs.clone(), f.results.len())))
        .collect();
    let (mut flows, mut signed, mut not) = (Vec::new(), BTreeSet::new(), BTreeSet::new());
    let mut words = BTreeMap::new();
    for (&id, f) in group.iter() {
        let mut types = f.types.clone();
        types.extend(f.inputs.iter().cloned());
        let mut signs = Signs {
            types: &types,
            symbols,
            group: &shapes,
            id,
            flows: Vec::new(),
            signed: BTreeSet::new(),
            not: BTreeSet::new(),
        };
        signs.result_block(&f.block);

        flows.extend(signs.flows);
        signed.extend(signs.signed);
        not.extend(signs.not);
        let mut locals = Locals {
            types,
            ..Locals::default()
        };
        locals.visit_block(&f.block);
        for (x, ty) in locals
            .found
            .iter()
            .chain(f.inputs.iter().map(|(x, t)| (x, t)))
        {
            words.insert(Node::Variable(id, x.clone()), ty.clone());
        }
        for (n, ty) in f.results.iter().enumerate() {
            words.insert(Node::Result(id, n), ty.clone());
        }
    }
    // Parts of a call's result have no declaration of their own.
    for (from, to) in &flows {
        if let (Node::Result(..), false) = (from, words.contains_key(to))
            && let Some(ty) = words.get(from).cloned()
        {
            words.insert(to.clone(), ty);
        }
    }
    let plain = |n: &Node| words.get(n).is_some_and(|t| t == "u32");
    let spread = |set: &mut BTreeSet<Node>| loop {
        let before = set.len();
        for (a, b) in &flows {
            if plain(a) && plain(b) {
                if set.contains(a) {
                    set.insert(b.clone());
                }
                if set.contains(b) {
                    set.insert(a.clone());
                }
            }
        }
        if set.len() == before {
            break;
        }
    };
    for (a, b) in &flows {
        match (plain(a), plain(b)) {
            (true, false) => _ = not.insert(a.clone()),
            (false, true) => _ = not.insert(b.clone()),
            _ => {}
        }
    }
    spread(&mut signed);
    spread(&mut not);
    let chosen: Vec<_> = signed
        .difference(&not)
        .filter(|n| plain(n))
        .cloned()
        .collect();
    for node in &chosen {
        match node {
            Node::Variable(id, name) => {
                let f = group.get_mut(id).unwrap();
                Retype { name, ty: "i32" }.visit_block_mut(&mut f.block);
                let at = f.inputs.iter().position(|(x, _)| x == name);
                let Some(at) = at else {
                    f.types.insert(name.clone(), "i32".into());
                    continue;
                };
                f.inputs[at].1 = "i32".into();
                for f in group.values_mut() {
                    Argument {
                        symbols,
                        id: *id,
                        at,
                        ty: "i32",
                    }
                    .visit_block_mut(&mut f.block);
                }
            }
            Node::Result(id, n) => {
                let f = group.get_mut(id).unwrap();
                let parts = f.results.len();
                f.results[*n] = "i32".into();
                returned(&mut f.block, &mut |e| {
                    if let Some(e) = part(e, *n, parts) {
                        *e = convert(e, "i32");
                    }
                });
            }
        }
    }
    for f in group.values_mut() {
        let mut types = f.types.clone();
        types.extend(f.inputs.iter().cloned());
        tidy(&mut f.block, &types);
    }
}

/// Let these functions return an `f32` where they return its bits.
pub(super) fn floats(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    which: &BTreeSet<u32>,
) {
    struct Bits<'a> {
        symbols: &'a BTreeMap<String, u32>,
        which: BTreeSet<u32>,
    }
    impl Bits<'_> {
        fn is(&self, e: &Expr) -> bool {
            let call = match e {
                Expr::Try(t) => &*t.expr,
                e => e,
            };
            callee(call, self.symbols).is_some_and(|id| self.which.contains(&id))
        }
        /// What is inside such a call, but not the call itself.
        fn inside(&mut self, e: &mut Expr) {
            match e {
                Expr::Try(t) => visit_mut::visit_expr_mut(self, &mut t.expr),
                e => visit_mut::visit_expr_mut(self, e),
            }
        }
    }
    impl VisitMut for Bits<'_> {
        fn visit_stmt_mut(&mut self, s: &mut Stmt) {
            match s {
                // Nothing reads this one.
                Stmt::Expr(e, Some(_)) if self.is(e) => self.inside(e),
                s => visit_mut::visit_stmt_mut(self, s),
            }
        }
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if self.is(e) {
                self.inside(e);
                *e = parse_quote!(#e.to_bits());
            } else {
                visit_mut::visit_expr_mut(self, e);
            }
        }
    }
    let one = |id: &u32| group.get(id).is_some_and(|f| f.results == ["u32"]);
    let which: BTreeSet<u32> = which.iter().copied().filter(one).collect();
    let mut bits = Bits { symbols, which };
    for f in group.values_mut() {
        bits.visit_block_mut(&mut f.block);
    }
    for id in &bits.which {
        let f = group.get_mut(id).unwrap();
        f.results[0] = "f32".into();
        returned(&mut f.block, &mut |e: &mut Expr| *e = convert(e, "f32"));
    }
}

/// A function whose every caller converts its result returns that type.
pub(super) fn results(
    group: &mut BTreeMap<u32, Typed>,
    symbols: &BTreeMap<String, u32>,
    tidy: impl Fn(&mut Block, &BTreeMap<String, String>),
) {
    struct Calls<'a> {
        symbols: &'a BTreeMap<String, u32>,
        all: BTreeMap<u32, usize>,
        casts: BTreeMap<u32, Vec<String>>,
    }
    impl<'a> Visit<'a> for Calls<'_> {
        fn visit_expr(&mut self, e: &'a Expr) {
            if let Some(id) = callee(e, self.symbols) {
                *self.all.entry(id).or_default() += 1;
            }
            if let Expr::Cast(c) = e
                && let Some(id) = callee(bare(&c.expr), self.symbols)
            {
                self.casts.entry(id).or_default().push(text(&c.ty));
            }
            syn::visit::visit_expr(self, e);
        }
    }
    struct Uncast<'a>(&'a BTreeMap<String, u32>, u32);
    impl VisitMut for Uncast<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            if let Expr::Cast(c) = e
                && callee(bare(&c.expr), self.0) == Some(self.1)
            {
                *e = bare(&c.expr).clone();
            }
        }
    }
    let mut calls = Calls {
        symbols,
        all: BTreeMap::new(),
        casts: BTreeMap::new(),
    };
    group.values().for_each(|f| calls.visit_block(&f.block));
    for (id, casts) in &calls.casts {
        let [first, rest @ ..] = &casts[..] else {
            continue;
        };
        let word = |f: &Typed| f.results.len() == 1 && f.results[0] == "u32";
        if rest.iter().any(|t| t != first)
            || calls.all[id] != casts.len()
            || !group.get(id).is_some_and(word)
            || !TYPES.contains(&first.as_str())
        {
            continue;
        }
        group
            .values_mut()
            .for_each(|f| Uncast(symbols, *id).visit_block_mut(&mut f.block));
        let f = group.get_mut(id).unwrap();
        f.results[0] = first.clone();
        returned(&mut f.block, &mut |e| *e = convert(e, first));
        let mut types = f.types.clone();
        types.extend(f.inputs.iter().cloned());
        tidy(&mut f.block, &types);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_known_to_return_a_float_does() {
        let typed = |source: &str| Typed {
            owners: 0,
            block: *syn::parse_str::<syn::ItemFn>(source).unwrap().block,
            inputs: Vec::new(),
            types: BTreeMap::new(),
            results: vec!["u32".into()],
            stems: BTreeMap::new(),
        };
        let run = |which: &[u32]| {
            let mut group = BTreeMap::from([
                (1, typed("fn depth() -> u32 { w }")),
                (2, typed("fn f() -> u32 { depth(); let a = depth(); a }")),
            ]);
            let symbols = BTreeMap::from([("depth".to_owned(), 1), ("f".to_owned(), 2)]);
            floats(&mut group, &symbols, &which.iter().copied().collect());
            let out = |id: u32| text(&group[&id].block).replace(char::is_whitespace, "");
            (out(1), out(2), group[&1].results[0].clone())
        };
        let (own, caller, result) = run(&[1]);
        assert_eq!((&*own, &*result), ("{f32::from_bits(w)}", "f32"));
        assert_eq!(caller, "{depth();leta=depth().to_bits();a}");
        // Any other result stays a word.
        let (own, caller, result) = run(&[]);
        assert_eq!((&*own, &*result), ("{w}", "u32"));
        assert_eq!(caller, "{depth();leta=depth();a}");
    }
}
