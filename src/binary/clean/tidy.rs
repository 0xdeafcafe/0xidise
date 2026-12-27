//! The last touches: short ways out come first, and a number that a test has
//! bounded is counted without wrapping.

use super::context::locals;
use super::flow::{names, text};
use super::own::Owned;
use super::surface::{bare, number, path_name, type_of};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Pat, Stmt, UnOp, parse_quote};

type Types = BTreeMap<String, String>;

pub(super) fn settle(f: &mut Owned) {
    Clear.visit_block_mut(&mut f.block);
    let mut read = Read::default();
    read.visit_block(&f.block);
    read.visit_block_mut(&mut f.block);
    let types = locals(f);
    guards(&mut f.block, &types);
    let mut names = BTreeMap::new();
    Bound(&mut names).visit_block(&f.block);
    for (name, _) in &f.inputs {
        names.entry(name.clone()).or_insert((0, false)).0 += 1;
    }
    // A name that means one value throughout.
    let fixed = names
        .into_iter()
        .filter(|(_, (n, changes))| *n == 1 && !changes);
    let mut count = Count {
        fixed: fixed.map(|(name, _)| name).collect(),
        types,
        facts: Vec::new(),
    };
    count.visit_block_mut(&mut f.block);
}

/// `if x.f != 0 { x.f = 0; }` as `x.f = 0;`, and `if x.f { x.f = false; }`.
struct Clear;

impl VisitMut for Clear {
    fn visit_stmt_mut(&mut self, s: &mut Stmt) {
        visit_mut::visit_stmt_mut(self, s);
        let Stmt::Expr(Expr::If(i), _) = &*s else {
            return;
        };
        let ([Stmt::Expr(set @ Expr::Assign(a), Some(_))], None) =
            (&i.then_branch.stmts[..], &i.else_branch)
        else {
            return;
        };
        let plain = |mut e: &Expr| {
            while let Expr::Field(f) = bare(e) {
                e = &f.base;
            }
            path_name(e).is_some()
        };
        let place = text(&a.left);
        let same = match bare(&i.cond) {
            Expr::Binary(test) if matches!(test.op, BinOp::Ne(_)) => {
                text(bare(&test.left)) == place && text(&test.right) == text(&a.right)
            }
            e => text(e) == place && text(&a.right) == "false",
        };
        if same && plain(&a.left) && matches!(&*a.right, Expr::Lit(_)) {
            *s = parse_quote!(#set;);
        }
    }
}

/// The names something reads. A value nobody reads is not bound, but what can
/// leave the function on the way to it stays.
#[derive(Default)]
struct Read(BTreeSet<String>);

impl<'a> Visit<'a> for Read {
    fn visit_expr_path(&mut self, p: &'a syn::ExprPath) {
        self.0.extend(p.path.get_ident().map(ToString::to_string));
    }
}

impl VisitMut for Read {
    fn visit_stmt_mut(&mut self, s: &mut Stmt) {
        visit_mut::visit_stmt_mut(self, s);
        let Stmt::Local(l) = &*s else { return };
        let (Pat::Ident(name), Some(init)) = (&l.pat, &l.init) else {
            return;
        };
        if init.diverge.is_some() || self.0.contains(&name.ident.to_string()) {
            return;
        }
        let mut value = bare(&init.expr);
        while let Expr::Field(f) = value {
            value = bare(&f.base);
        }
        if let Expr::Try(value) = value {
            *s = parse_quote!(#value;);
        }
    }
}

/// How often each name is bound, and whether it can change.
struct Bound<'a>(&'a mut BTreeMap<String, (usize, bool)>);

impl<'a> Visit<'a> for Bound<'_> {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        let known = self.0.entry(p.ident.to_string()).or_default();
        known.0 += 1;
        known.1 |= p.mutability.is_some();
    }
}

fn whole(e: &Expr, types: &Types) -> bool {
    let ty = type_of(e, types);
    matches!(
        ty.as_deref(),
        Some("u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "usize")
    )
}

/// The opposite test. Floats keep theirs, as neither may hold for a NaN.
fn opposite(e: &Expr, types: &Types) -> Expr {
    let e = bare(e);
    match e {
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => return bare(&u.expr).clone(),
        Expr::Binary(b) => {
            let whole = whole(&b.left, types) || whole(&b.right, types);
            let op: Option<BinOp> = match b.op {
                BinOp::Eq(_) => Some(parse_quote!(!=)),
                BinOp::Ne(_) => Some(parse_quote!(==)),
                BinOp::Lt(_) if whole => Some(parse_quote!(>=)),
                BinOp::Ge(_) if whole => Some(parse_quote!(<)),
                BinOp::Gt(_) if whole => Some(parse_quote!(<=)),
                BinOp::Le(_) if whole => Some(parse_quote!(>)),
                _ => None,
            };
            if let Some(op) = op {
                let mut b = b.clone();
                b.op = op;
                return Expr::Binary(b);
            }
        }
        _ => {}
    }
    parse_quote!(!(#e))
}

fn lines(b: &Block) -> usize {
    struct Lines(usize);
    impl<'a> Visit<'a> for Lines {
        fn visit_stmt(&mut self, s: &'a Stmt) {
            self.0 += 1;
            visit::visit_stmt(self, s);
        }
    }
    let mut lines = Lines(0);
    lines.visit_block(b);
    lines.0
}

/// Whether a block ends in a plain value.
fn ends(b: &Block) -> bool {
    match b.stmts.last() {
        Some(Stmt::Expr(e, None)) => {
            !matches!(bare(e), Expr::If(_) | Expr::Match(_) | Expr::Loop(_))
        }
        _ => false,
    }
}

fn block(e: Expr) -> Block {
    match e {
        Expr::Block(b) if b.label.is_none() => b.block,
        e => parse_quote!({ #e }),
    }
}

/// `if c { short } else { long }` at the end of a function leaves on the short
/// side first, and the long one needs no block of its own.
fn guards(b: &mut Block, types: &Types) {
    let Some(Stmt::Expr(Expr::If(i), None)) = b.stmts.last() else {
        return;
    };
    let Some((_, other)) = &i.else_branch else {
        return;
    };
    let (yes, no) = (i.then_branch.clone(), block((**other).clone()));
    // Two short sides read better beside each other.
    let short =
        |a: &Block, b: &Block| ends(a) && lines(a) <= 4 && b.stmts.len() > 1 && lines(b) > lines(a);
    let (cond, mut out, rest) = if short(&yes, &no) {
        ((*i.cond).clone(), yes, no)
    } else if short(&no, &yes) && !matches!(&*i.cond, Expr::Let(_)) {
        (opposite(&i.cond, types), no, yes)
    } else {
        let Some(Stmt::Expr(Expr::If(i), None)) = b.stmts.last_mut() else {
            return;
        };
        guards(&mut i.then_branch, types);
        if let Some((_, other)) = &mut i.else_branch
            && let Expr::Block(other) = &mut **other
        {
            guards(&mut other.block, types);
        }
        return;
    };
    if matches!(&cond, Expr::Binary(b) if matches!(b.op, BinOp::And(_)))
        && text(&cond).contains("let ")
    {
        return;
    }
    if let Some(Stmt::Expr(e, semi)) = out.stmts.last_mut() {
        if !matches!(e, Expr::Return(_)) {
            *e = parse_quote!(return #e);
        }
        *semi = Some(Default::default());
    }
    b.stmts.pop();
    b.stmts.push(parse_quote!(if #cond #out));
    b.stmts.extend(rest.stmts);
    // The rest can end in another one.
    guards(b, types);
}

/// Whether a block never gets past its end.
fn leaves(b: &Block) -> bool {
    matches!(
        b.stmts.last(),
        Some(Stmt::Expr(
            Expr::Return(_) | Expr::Continue(_) | Expr::Break(_),
            _
        ))
    )
}

/// What a test says about a place: something is above it, or below it.
#[derive(Clone, PartialEq)]
struct Fact {
    place: String,
    above: bool,
}

struct Count {
    fixed: BTreeSet<String>,
    types: Types,
    facts: Vec<Fact>,
}

impl Count {
    /// Facts of a test that holds.
    fn learn(&mut self, e: &Expr) {
        let Expr::Binary(b) = bare(e) else { return };
        if matches!(b.op, BinOp::And(_)) {
            self.learn(&b.left);
            self.learn(&b.right);
            return;
        }
        if !whole(&b.left, &self.types) && !whole(&b.right, &self.types) {
            return;
        }
        let mut fact = |e: &Expr, above| {
            // One value, or a field until something touches its owner.
            if matches!(bare(e), Expr::Path(_) | Expr::Field(_)) && number(e).is_none() {
                self.facts.push(Fact {
                    place: text(bare(e)),
                    above,
                });
            }
        };
        match b.op {
            BinOp::Lt(_) => {
                fact(&b.left, true);
                fact(&b.right, false);
            }
            BinOp::Gt(_) => {
                fact(&b.left, false);
                fact(&b.right, true);
            }
            _ => {}
        }
    }

    fn known(&self, e: &Expr, above: bool) -> bool {
        let place = text(bare(e));
        self.facts
            .iter()
            .any(|f| f.above == above && f.place == place)
    }

    /// Forget the fields whose owner a statement mentions, and names that can
    /// change.
    fn forget(&mut self, s: &Stmt) {
        let fixed = &self.fixed;
        self.facts.retain(|f| {
            let end = f.place.find(|c: char| !c.is_alphanumeric() && c != '_');
            let root = &f.place[..end.unwrap_or(f.place.len())];
            f.place == root && fixed.contains(root) || !names(s, root)
        });
    }

    fn body(&mut self, b: &mut Block, test: Option<&Expr>) {
        let before = self.facts.clone();
        if let Some(test) = test {
            self.learn(test);
        }
        self.visit_block_mut(b);
        self.facts = before;
    }
}

impl VisitMut for Count {
    fn visit_block_mut(&mut self, b: &mut Block) {
        let before = self.facts.clone();
        for s in &mut b.stmts {
            // `let c = list.count;` passes on what is known of the field.
            if let Stmt::Local(l) = &*s
                && let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init)
                && matches!(bare(&init.expr), Expr::Field(_) | Expr::Path(_))
                && self.fixed.contains(&p.ident.to_string())
            {
                for above in [true, false] {
                    if self.known(&init.expr, above) {
                        let place = p.ident.to_string();
                        self.facts.push(Fact { place, above });
                    }
                }
                continue;
            }
            self.visit_stmt_mut(s);
            self.forget(s);
            if let Stmt::Expr(Expr::If(i), _) = &*s
                && i.else_branch.is_none()
                && leaves(&i.then_branch)
            {
                let test = opposite(&i.cond, &self.types);
                self.learn(&test);
            }
        }
        self.facts = before;
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        match e {
            Expr::If(i) => {
                self.visit_expr_mut(&mut i.cond);
                let cond = (*i.cond).clone();
                self.body(&mut i.then_branch, Some(&cond));
                if let Some((_, other)) = &mut i.else_branch {
                    let before = self.facts.clone();
                    self.learn(&opposite(&cond, &self.types));
                    self.visit_expr_mut(other);
                    self.facts = before;
                }
                return;
            }
            // Its end leads back to its start.
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) | Expr::Closure(_) => {
                let before = self.facts.clone();
                let fixed = &self.fixed;
                self.facts.retain(|f| fixed.contains(&f.place));
                visit_mut::visit_expr_mut(self, e);
                self.facts = before;
                return;
            }
            _ => visit_mut::visit_expr_mut(self, e),
        }
        let Expr::MethodCall(m) = e else { return };
        if m.args.len() != 1 || number(&m.args[0]) != Some(1) {
            return;
        }
        let x = &m.receiver;
        if !path_name(x).is_some_and(|n| self.fixed.contains(&n))
            && !matches!(bare(x), Expr::Field(_))
        {
            return;
        }
        // Something is above it, so one more still fits, and the same below.
        if m.method == "wrapping_add" && self.known(x, true) {
            *e = parse_quote!(#x + 1);
        } else if m.method == "wrapping_sub" && self.known(x, false) {
            *e = parse_quote!(#x - 1);
        }
    }
}

/// Name the codes of tag groups. Returns the constants.
pub(super) fn groups(group: &mut BTreeMap<u32, Owned>, codes: &BTreeMap<u32, String>) -> String {
    struct Named<'a> {
        codes: &'a BTreeMap<u32, String>,
        used: BTreeSet<u32>,
    }
    impl VisitMut for Named<'_> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            let code = match &*e {
                Expr::Lit(_) => number(e).and_then(|n| u32::try_from(n).ok()),
                _ => None,
            };
            let Some(name) = code.and_then(|code| self.codes.get(&code)) else {
                return visit_mut::visit_expr_mut(self, e);
            };
            self.used.extend(code);
            let name = quote::format_ident!("{name}");
            *e = parse_quote!(#name);
        }
    }
    let used = BTreeSet::new();
    let mut named = Named { codes, used };
    for f in group.values_mut() {
        named.visit_block_mut(&mut f.block);
    }
    let mut out = String::new();
    for code in named.used {
        let text = String::from_utf8_lossy(&code.to_be_bytes()).into_owned();
        let name = &codes[&code];
        out += &format!("pub const {name}: u32 = u32::from_be_bytes(*b{text:?});\n");
    }
    out + "\n"
}

#[cfg(test)]
mod tests {
    use super::super::own::example;

    fn settled(source: &str) -> String {
        let mut f = example(source, &[(".count", "i32"), (".limit", "i32")]);
        super::settle(&mut f);
        super::text(&f.block).replace(' ', "")
    }

    #[test]
    fn the_short_side_leaves_first_and_the_count_is_bounded() {
        let out = settled(
            "fn f(list: &mut List) { let n = list.count; if n < 8 { list.count = n.wrapping_add(1); list.last = n; Some(n) } else { None } }",
        );
        assert!(out.contains("ifn>=8{returnNone;}"), "{out}");
        assert!(out.contains("list.count=n+1;"), "{out}");
    }

    #[test]
    fn a_count_without_a_bound_or_with_a_changed_owner_still_wraps() {
        let out = settled("fn f(n: i32) { list.count = n.wrapping_add(1); }");
        assert!(out.contains("wrapping_add"), "{out}");
        let out = settled(
            "fn f(list: &mut List) { if list.count < list.limit { fill(list); list.count = list.count.wrapping_add(1); } }",
        );
        assert!(out.contains("wrapping_add"), "{out}");
        // One below it is something else.
        let out = settled("fn f(n: i32) { if n < 8 { g(n.wrapping_sub(1)); } }");
        assert!(out.contains("wrapping_sub"), "{out}");
    }

    #[test]
    fn an_unread_value_keeps_the_way_out() {
        let out = settled(
            "fn f(a: u32) { let group = tags.entry(a)?.group; let b = tags.entry(a)?.group; g(b) }",
        );
        assert!(out.contains("{tags.entry(a)?;letb="), "{out}");
    }

    #[test]
    fn float_tests_are_not_turned_around() {
        let mut f = example(
            "fn f(x: f32) { if x < 1.0 { a(); b(); c(); Some(x) } else { None } }",
            &[],
        );
        super::settle(&mut f);
        let out = super::text(&f.block).replace(' ', "");
        assert!(out.contains("if!(x<1.0)"), "{out}");
    }
}
