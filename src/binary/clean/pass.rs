//! Rules that hold for one function on its own, on every function of an
//! export that is already written. Each rewrites the places where its proof
//! holds and leaves the rest of the text as it was.

use super::flow::{self, names, text};
use super::surface::{bare, number, path_name, type_of};
use super::{idioms, tidy};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, ItemFn, Pat, Stmt, parse_quote};

type Types = BTreeMap<String, String>;

/// The bytes that a read of this many finds, if nothing can change them.
pub type Word<'a> = dyn Fn(u32, u32) -> Option<u32> + Sync + 'a;

pub const RULES: [&str; 6] = [
    "constant",
    "leave with the value",
    "guard first",
    "decided test",
    "idiom",
    "value without a name",
];

/// Places that each rule changed, and the functions they are in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Changed {
    pub functions: usize,
    pub sites: usize,
}

/// What should go down.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Left {
    pub functions: usize,
    pub reads: usize,
    pub writes: usize,
    pub casts: usize,
    pub results: usize,
    pub deep: usize,
    /// Arguments that can fail inside the call that takes them.
    pub arguments: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub changed: [Changed; RULES.len()],
    pub before: Left,
    pub after: Left,
}

impl Report {
    pub fn add(&mut self, other: &Self) {
        for (mine, theirs) in self.changed.iter_mut().zip(&other.changed) {
            mine.functions += theirs.functions;
            mine.sites += theirs.sites;
        }
        self.before.add(&other.before);
        self.after.add(&other.after);
    }

    pub fn rules(&self) -> String {
        let mut out = String::from("rule\tfunctions\tsites\n");
        for (rule, n) in RULES.iter().zip(&self.changed) {
            _ = writeln!(out, "{rule}\t{}\t{}", n.functions, n.sites);
        }
        out
    }

    pub fn left(&self) -> String {
        let mut out = String::from("count\tbefore\tafter\n");
        for ((name, before), (_, after)) in self.before.rows().iter().zip(self.after.rows()) {
            _ = writeln!(out, "{name}\t{before}\t{after}");
        }
        out
    }
}

impl Left {
    fn rows(&self) -> [(&'static str, usize); 7] {
        [
            ("functions", self.functions),
            ("raw reads", self.reads),
            ("raw writes", self.writes),
            ("casts", self.casts),
            ("result_N bindings", self.results),
            ("functions over 8 deep", self.deep),
            ("fallible arguments", self.arguments),
        ]
    }

    fn add(&mut self, other: &Self) {
        self.functions += other.functions;
        self.reads += other.reads;
        self.writes += other.writes;
        self.casts += other.casts;
        self.results += other.results;
        self.deep += other.deep;
        self.arguments += other.arguments;
    }

    fn of(b: &Block) -> Self {
        let mut count = Count::default();
        count.visit_block(b);
        Self {
            functions: 1,
            deep: usize::from(count.deepest > 8),
            ..count.left
        }
    }
}

#[derive(Default)]
struct Count {
    left: Left,
    depth: usize,
    deepest: usize,
    tests: usize,
    leaves: usize,
    bound: usize,
}

impl<'a> Visit<'a> for Count {
    fn visit_block(&mut self, b: &'a Block) {
        self.depth += 1;
        self.deepest = self.deepest.max(self.depth);
        visit::visit_block(self, b);
        self.depth -= 1;
    }
    fn visit_expr_cast(&mut self, c: &'a syn::ExprCast) {
        self.left.casts += 1;
        visit::visit_expr_cast(self, c);
    }
    fn visit_expr_if(&mut self, i: &'a syn::ExprIf) {
        self.tests += 1;
        visit::visit_expr_if(self, i);
    }
    fn visit_expr_return(&mut self, r: &'a syn::ExprReturn) {
        self.leaves += 1;
        visit::visit_expr_return(self, r);
    }
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.bound += 1;
        let name = p.ident.to_string();
        let number = name.strip_prefix("result").map(|n| n.trim_matches('_'));
        self.left.results +=
            usize::from(number.is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit())));
    }
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        self.left.arguments += c.args.iter().filter(|a| fails(a)).count();
        visit::visit_expr_call(self, c);
    }
    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        self.left.arguments += m.args.iter().filter(|a| fails(a)).count();
        if path_name(&m.receiver).as_deref() == Some("memory") {
            self.left.reads += usize::from(m.method == "read");
            self.left.writes += usize::from(m.method == "write");
        }
        visit::visit_expr_method_call(self, m);
    }
}

fn count(b: &Block) -> Count {
    let mut count = Count::default();
    count.visit_block(b);
    count
}

fn fails(e: &Expr) -> bool {
    struct Fails(bool);
    impl<'a> Visit<'a> for Fails {
        fn visit_expr_try(&mut self, _: &'a syn::ExprTry) {
            self.0 = true;
        }
        fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    }
    let mut fails = Fails(false);
    fails.visit_expr(e);
    fails.0
}

/// The types of inputs and variables. The same name can stand for values of
/// two types in two places. Then it has none here.
fn types(f: &ItemFn) -> Types {
    #[derive(Default)]
    struct Locals(Types, BTreeMap<String, usize>);
    impl<'a> Visit<'a> for Locals {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            *self.1.entry(p.ident.to_string()).or_default() += 1;
        }
        fn visit_fn_arg(&mut self, a: &'a syn::FnArg) {
            visit::visit_fn_arg(self, a);
            if let syn::FnArg::Typed(t) = a
                && let Pat::Ident(p) = &*t.pat
            {
                self.0.insert(p.ident.to_string(), text(&t.ty));
            }
        }
        fn visit_local(&mut self, l: &'a syn::Local) {
            visit::visit_local(self, l);
            if let (Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && let Some(ty) = type_of(&init.expr, &self.0)
            {
                self.0.insert(p.ident.to_string(), ty);
            }
        }
    }
    let mut locals = Locals::default();
    locals.visit_item_fn(f);
    let Locals(mut types, bound) = locals;
    types.retain(|name, _| bound.get(name) == Some(&1));
    types
}

/// Reads at an address in the code whose bytes nothing can change.
struct Constants<'a> {
    word: &'a Word<'a>,
    found: usize,
}

impl VisitMut for Constants<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let Expr::Try(t) = &*e else { return };
        let Expr::MethodCall(m) = bare(&t.expr) else {
            return;
        };
        if m.method != "read" || path_name(&m.receiver).as_deref() != Some("memory") {
            return;
        }
        let args: Vec<_> = m.args.iter().map(number).collect();
        let [Some(at), Some(size)] = args[..] else {
            return;
        };
        let (Ok(at), Ok(size)) = (u32::try_from(at), u32::try_from(size)) else {
            return;
        };
        if let Some(value) = (self.word)(at, size) {
            self.found += 1;
            let value: syn::LitInt = syn::parse_str(&format!("{value:#x}_u32")).unwrap();
            *e = parse_quote!(#value);
        }
    }
}

/// Whether it only computes: it cannot fail, call, or depend on when it runs.
fn computes(e: &Expr) -> bool {
    match bare(e) {
        Expr::Lit(_) | Expr::Path(_) => true,
        Expr::Unary(u) => !matches!(u.op, syn::UnOp::Deref(_)) && computes(&u.expr),
        Expr::Cast(c) => computes(&c.expr),
        // Plain sums can stop a debug build, but do so wherever they stand.
        Expr::Binary(b) => {
            !matches!(b.op, BinOp::Div(_) | BinOp::Rem(_)) && computes(&b.left) && computes(&b.right)
        }
        Expr::MethodCall(m) => {
            let name = m.method.to_string();
            let known = name.starts_with("wrapping_")
                || name.starts_with("rotate_")
                || name == "to_bits";
            known && computes(&m.receiver) && m.args.iter().all(computes)
        }
        Expr::Call(c) => {
            let name = text(&c.func).replace(' ', "");
            let from = name.strip_suffix("::from").is_some_and(|ty| ty.starts_with(['u', 'i']));
            from && c.args.iter().all(computes)
        }
        _ => false,
    }
}

/// `let (a, b) = if c { .., (x, y) } else { .., (z, w) }; Ok((a, b))` leaves
/// each side with its own values.
struct Leave {
    names: Vec<String>,
    out: Expr,
}

fn bound(b: &impl quote::ToTokens, block: &Block) -> bool {
    struct Bound(BTreeSet<String>);
    impl<'a> Visit<'a> for Bound {
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            self.0.insert(p.ident.to_string());
        }
    }
    let mut bound = Bound(BTreeSet::new());
    bound.visit_block(block);
    bound.0.iter().any(|name| names(b, name))
}

impl Leave {
    fn of(b: &Block) -> Option<Self> {
        let [.., Stmt::Local(l), Stmt::Expr(out, None)] = &b.stmts[..] else {
            return None;
        };
        let init = l.init.as_ref().filter(|i| i.diverge.is_none())?;
        if !matches!(&*init.expr, Expr::If(i) if i.else_branch.is_some()) {
            return None;
        }
        let name = |p: &Pat| match p {
            Pat::Ident(p) if p.mutability.is_none() && p.subpat.is_none() => {
                Some(p.ident.to_string())
            }
            Pat::Wild(_) => Some(String::new()),
            _ => None,
        };
        let names: Vec<_> = match &l.pat {
            Pat::Tuple(t) => t.elems.iter().map(name).collect::<Option<_>>()?,
            p => vec![name(p)?],
        };
        // `Ok(..)` of plain values.
        let Expr::Call(c) = out else { return None };
        if path_name(&c.func).as_deref() != Some("Ok") || c.args.len() != 1 {
            return None;
        }
        let plain = match bare(&c.args[0]) {
            Expr::Tuple(t) => t.elems.iter().all(computes),
            e => computes(e),
        };
        plain.then(|| Self {
            names,
            out: out.clone(),
        })
    }

    /// Whether every way through a side ends in values that can move.
    fn fits(&self, b: &Block) -> bool {
        // A name of the side would hide one that the end needs.
        if bound(&self.out, b) {
            return false;
        }
        match b.stmts.last() {
            Some(Stmt::Expr(e, None)) => self.value_fits(e),
            Some(Stmt::Expr(Expr::Return(_) | Expr::Break(_) | Expr::Continue(_), _)) => true,
            _ => false,
        }
    }

    fn value_fits(&self, e: &Expr) -> bool {
        match e {
            Expr::If(i) => {
                let Some((_, other)) = &i.else_branch else {
                    return false;
                };
                self.fits(&i.then_branch) && self.value_fits(other)
            }
            Expr::Block(b) if b.label.is_none() && b.attrs.is_empty() => self.fits(&b.block),
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
            e => self.values(e).is_some_and(|values| {
                values.iter().zip(&self.names).all(|(value, name)| {
                    // What is not returned still has to be free to drop.
                    computes(value)
                        && (matches!(bare(value), Expr::Path(_) | Expr::Lit(_))
                            || flow::count(quote::ToTokens::to_token_stream(&self.out), name) <= 1)
                })
            }),
        }
    }

    fn values(&self, e: &Expr) -> Option<Vec<Expr>> {
        let values: Vec<Expr> = match bare(e) {
            Expr::Tuple(t) if self.names.len() != 1 => t.elems.iter().cloned().collect(),
            Expr::Tuple(_) => return None,
            e if self.names.len() == 1 => vec![e.clone()],
            _ => return None,
        };
        (values.len() == self.names.len()).then_some(values)
    }

    fn block(&self, b: &mut Block) {
        if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
            self.end(e);
        }
    }

    fn end(&self, e: &mut Expr) {
        match e {
            Expr::If(i) => {
                self.block(&mut i.then_branch);
                self.end(&mut i.else_branch.as_mut().unwrap().1);
            }
            Expr::Block(b) => self.block(&mut b.block),
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => {}
            _ => {
                struct Put<'a>(BTreeMap<&'a str, Expr>);
                impl VisitMut for Put<'_> {
                    fn visit_expr_mut(&mut self, e: &mut Expr) {
                        let new = path_name(e).and_then(|name| self.0.get(name.as_str()));
                        match new {
                            Some(new) => *e = new.clone(),
                            None => visit_mut::visit_expr_mut(self, e),
                        }
                    }
                }
                let values = self.values(e).unwrap();
                let values = values.into_iter().map(|value| match &value {
                    Expr::Binary(_) | Expr::Cast(_) | Expr::Unary(_) => parse_quote!((#value)),
                    _ => value,
                });
                let mut out = self.out.clone();
                Put(self.names.iter().map(String::as_str).zip(values).collect())
                    .visit_expr_mut(&mut out);
                Plain.visit_expr_mut(&mut out);
                *e = out;
            }
        }
    }
}

/// Brackets around a whole argument or part of a tuple.
struct Plain;

impl VisitMut for Plain {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        let plain = |e: &mut Expr| {
            if let Expr::Paren(p) = e {
                *e = (*p.expr).clone();
            }
        };
        match e {
            Expr::Call(c) => c.args.iter_mut().for_each(plain),
            Expr::Tuple(t) => t.elems.iter_mut().for_each(plain),
            _ => {}
        }
    }
}

/// Gives how many bindings went.
fn leave(b: &mut Block) -> usize {
    let Some(leave) = Leave::of(b) else {
        // It can stand at the end of a side that was changed before.
        let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() else {
            return 0;
        };
        return leave_in(e);
    };
    let [.., Stmt::Local(l), _] = &b.stmts[..] else {
        return 0;
    };
    let mut value = (*l.init.as_ref().unwrap().expr).clone();
    if !leave.value_fits(&value) {
        return 0;
    }
    leave.end(&mut value);
    b.stmts.truncate(b.stmts.len() - 2);
    b.stmts.push(Stmt::Expr(value, None));
    1 + leave_in(match b.stmts.last_mut() {
        Some(Stmt::Expr(e, None)) => e,
        _ => return 1,
    })
}

fn leave_in(e: &mut Expr) -> usize {
    match e {
        Expr::If(i) => {
            let other = i.else_branch.as_mut().map_or(0, |(_, e)| leave_in(e));
            leave(&mut i.then_branch) + other
        }
        Expr::Block(b) if b.label.is_none() => leave(&mut b.block),
        _ => 0,
    }
}

/// One function through every rule. Gives nothing if no rule applies.
fn function(f: &mut ItemFn, word: &Word) -> (Report, bool) {
    let mut report = Report {
        before: Left::of(&f.block),
        ..Default::default()
    };
    let mut sites = [0; RULES.len()];

    let mut constants = Constants { word, found: 0 };
    constants.visit_block_mut(&mut f.block);
    sites[0] = constants.found;

    sites[1] = leave(&mut f.block);

    let before = count(&f.block).leaves;
    let known = types(f);
    tidy::guards(&mut f.block, &known);
    sites[2] = count(&f.block).leaves.saturating_sub(before);

    // Facts about a name need it to mean one thing.
    let mut other = f.clone();
    flow::unique(&mut other);
    let before = count(&other.block).tests;
    flow::decided(&mut other.block);
    let after = count(&other.block).tests;
    if after < before {
        sites[3] = before - after;
        *f = other;
    }

    let known = types(f);
    let before = text(&f.block);
    let used = idioms::settle(&mut f.block, &known, &|_| false);
    if text(&f.block) != before {
        sites[4] = used.len().max(1);
    }

    let before = count(&f.block).bound;
    tidy::Joined.visit_block_mut(&mut f.block);
    sites[5] = before.saturating_sub(count(&f.block).bound);

    for (changed, n) in report.changed.iter_mut().zip(sites) {
        changed.sites = n;
        changed.functions = usize::from(n > 0);
    }
    report.after = Left::of(&f.block);
    (report, sites.iter().any(|&n| n > 0))
}

/// Every function at the left edge of a file. `format` gets the text of those
/// that changed, one after the other, and gives them back in that order.
pub fn file(
    source: &str,
    word: &Word,
    format: &dyn Fn(&str) -> Result<String, String>,
) -> Result<(Option<String>, Report), String> {
    let (mut report, mut new) = (Report::default(), String::new());
    let mut spans = Vec::new();
    for (from, to) in functions(source) {
        let part = &source[from..to];
        let mut f: ItemFn =
            syn::parse_str(part).map_err(|e| format!("cannot parse a function: {e}"))?;
        let (one, changed) = function(&mut f, word);
        report.add(&one);
        if changed {
            spans.push((from, to));
            new.push_str(&text(&f));
            new.push('\n');
        }
    }
    if spans.is_empty() {
        return Ok((None, report));
    }
    let new = format(&new)?;
    let parts = functions(&new);
    if parts.len() != spans.len() {
        return Err("the formatted text has another number of functions".into());
    }
    let (mut out, mut at) = (String::new(), 0);
    for ((from, to), (start, end)) in spans.into_iter().zip(parts) {
        out.push_str(&source[at..from]);
        out.push_str(&new[start..end]);
        at = to;
    }
    out.push_str(&source[at..]);
    Ok((Some(out), report))
}

/// Where each function starts and ends, without what stands above it.
fn functions(source: &str) -> Vec<(usize, usize)> {
    let (mut out, mut at, mut open) = (Vec::new(), 0, None);
    for line in source.split_inclusive('\n') {
        let head = ["pub fn ", "pub(crate) fn ", "fn "];
        if open.is_none() && head.iter().any(|h| line.starts_with(h)) {
            open = Some(at);
        }
        at += line.len();
        let ends = line.trim_end() == "}" || open == Some(at - line.len()) && line.trim_end().ends_with('}');
        if ends && let Some(from) = open.take() {
            out.push((from, at));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passed(source: &str) -> (String, Report) {
        let word = |at: u32, _: u32| (at == 0x1000).then_some(7);
        let (new, report) = file(source, &word, &|s| Ok(s.replace(" }\n", "\n}\n"))).unwrap();
        let new = new.unwrap_or_else(|| source.to_owned());
        (new.split_whitespace().collect(), report)
    }

    fn sites(report: &Report) -> [usize; RULES.len()] {
        report.changed.map(|n| n.sites)
    }

    #[test]
    fn each_side_leaves_with_its_own_values() {
        let (new, report) = passed(
            "// kept\npub fn f(x: u32, y: u32) -> Result<(u32, u32), E> {\n let (result, result_2) = if x == 0 { (y & 0xff, x) } else { a(x)?; b(y)?; c(y)?; (y, 1u32) }; Ok((result, result_2)) \n}\n",
        );
        assert!(new.starts_with("//kept"));
        assert!(new.ends_with("{ifx==0{returnOk((y&0xff,x));}a(x)?;b(y)?;c(y)?;Ok((y,1u32))}"), "{new}");
        assert_eq!((report.before.results, report.after.results), (2, 0));
    }

    #[test]
    fn a_side_that_hides_a_name_of_the_end_stays() {
        for source in [
            "fn f(x: u32, y: u32) -> R {\n let r = if x == 0 { let y = a(x)?; y } else { x }; Ok((r, y)) \n}\n",
            "fn f(x: u32, y: u32) -> R {\n let r = if x == 0 { a(x)? } else { x }; Ok((r, y)) \n}\n",
            "fn f(x: u32, y: u32) -> R {\n let r = if x == 0 { y + 1 } else { x }; Ok((r, r)) \n}\n",
        ] {
            let (_, report) = passed(source);
            assert_eq!(sites(&report)[1], 0, "{source}");
        }
    }

    #[test]
    fn only_a_read_that_cannot_change_is_a_constant() {
        let (new, report) = passed(
            "fn f(x: u32) -> R {\n g(memory.read(0x1000_u32, 4)?, memory.read(0x2000_u32, 4)?, memory.read(x, 4)?) \n}\n",
        );
        assert!(new.contains("g(0x7_u32,memory.read(0x2000_u32,4)?,memory.read(x,4)?)"), "{new}");
        assert_eq!(sites(&report), [1, 0, 0, 0, 0, 0]);
        assert_eq!((report.before.reads, report.after.reads), (3, 2));
    }

    #[test]
    fn a_name_with_two_types_has_none() {
        let f: ItemFn = syn::parse_str(
            "fn f(x: u32) { if x == 0 { let a = x as u8; } else { let a = f32::from_bits(x); } let b = x as i16; }",
        )
        .unwrap();
        let types = types(&f);
        assert_eq!(types.get("a"), None);
        assert_eq!(types.get("b").map(String::as_str), Some("i16"));
    }
}
