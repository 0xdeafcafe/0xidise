//! Accesses that may leave the object they start in.
//!
//! The original reads whatever lies at an address, also past the end of an
//! array or in a tag of another kind. The types here have nothing there. Such
//! an access returns an error, and so does every function that makes one, so
//! that no input can end in a panic.

use super::flow::text;
use super::own::{Answer, Owned};
use super::surface::{bare, number, path_name};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Block, Expr, Stmt, parse_quote};

/// Goes into the owners of a group where some function needs it.
pub(super) const OUTSIDE: &str = r#"
/// Why a function stopped: the original goes on to use memory that is not
/// part of the objects here. What was written before that stays written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outside {
    /// An index below zero or past the end of an array.
    Index,
    /// A tag of another kind than the one the code expects.
    Tag,
    /// A handle that leads to no object.
    Null,
}

/// Checked access to the elements of an array.
pub trait At<T> {
    fn at(&self, index: usize) -> Result<&T, Outside>;
    fn at_mut(&mut self, index: usize) -> Result<&mut T, Outside>;
}

impl<T> At<T> for [T] {
    fn at(&self, index: usize) -> Result<&T, Outside> {
        self.get(index).ok_or(Outside::Index)
    }
    fn at_mut(&mut self, index: usize) -> Result<&mut T, Outside> {
        self.get_mut(index).ok_or(Outside::Index)
    }
}

"#;

struct Check<'a> {
    /// Length of each field that is an array of a fixed length.
    lengths: &'a BTreeMap<String, u64>,
    /// Methods that take a tag for one of its kinds.
    kinds: &'a BTreeSet<String>,
    /// Length of each variable that is an array.
    arrays: BTreeMap<String, u64>,
}

/// Variables that are an array from the start, and their lengths.
fn arrays(b: &Block) -> BTreeMap<String, u64> {
    struct Find(BTreeMap<String, Option<u64>>);
    impl<'a> Visit<'a> for Find {
        fn visit_local(&mut self, l: &'a syn::Local) {
            if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                let length = match &*init.expr {
                    Expr::Repeat(r) => number(&r.len),
                    _ => None,
                };
                // Nothing is certain about a name that is there twice.
                let known = self.0.entry(p.ident.to_string());
                known.and_modify(|n| *n = None).or_insert(length);
            }
            syn::visit::visit_local(self, l);
        }
    }
    let mut find = Find(BTreeMap::new());
    find.visit_block(b);
    let known = find.0.into_iter();
    known.filter_map(|(x, n)| Some((x, n?))).collect()
}

impl Check<'_> {
    fn inside(&self, i: &syn::ExprIndex) -> bool {
        let length = match bare(&i.expr) {
            Expr::Field(f) => {
                let syn::Member::Named(name) = &f.member else {
                    return false;
                };
                self.lengths.get(&name.to_string())
            }
            Expr::Path(_) => path_name(&i.expr).and_then(|name| self.arrays.get(&name)),
            _ => return false,
        };
        // The rest of an array from an element on.
        if let (Expr::Path(_), Expr::Range(r)) = (bare(&i.expr), bare(&i.index)) {
            let start = r.start.as_ref().and_then(|start| number(start));
            return r.end.is_none() && matches!((start, length), (Some(n), Some(&all)) if n <= all);
        }
        matches!((number(&i.index), length), (Some(n), Some(&all)) if n < all)
    }

    /// Rewrite a place. True if it is now a reference to the place instead.
    fn place(&mut self, e: &mut Expr, change: bool) -> bool {
        match e {
            Expr::Paren(p) => return self.place(&mut p.expr, change),
            Expr::Field(f) => _ = self.place(&mut f.base, change),
            Expr::Index(i) => {
                self.place(&mut i.expr, change);
                self.visit_expr_mut(&mut i.index);
                if matches!(bare(&i.index), Expr::Range(_)) && !self.inside(i) {
                    let (base, part) = (&i.expr, bare(&i.index));
                    *e = match change {
                        true => parse_quote!(#base.get_mut(#part).ok_or(Outside::Index)?),
                        false => parse_quote!(#base.get(#part).ok_or(Outside::Index)?),
                    };
                    return true;
                }
                if !self.inside(i) {
                    let (base, index) = (&i.expr, &i.index);
                    *e = match change {
                        true => parse_quote!(#base.at_mut(#index)?),
                        false => parse_quote!(#base.at(#index)?),
                    };
                    return true;
                }
            }
            Expr::MethodCall(m) => {
                let runs = ["copy_from_slice", "fill", "copy_within", "as_mut"];
                let runs = runs.iter().any(|name| m.method == name);
                self.place(&mut m.receiver, change || runs);
                if m.method == "copy_within"
                    && let Some(Expr::Range(r)) = m.args.first()
                    && let Some(end) = &r.end
                {
                    // It only moves elements down, so this is all it uses.
                    let row = &m.receiver;
                    *m.receiver = parse_quote!(#row.get_mut(..#end).ok_or(Outside::Index)?);
                }
                m.args.iter_mut().for_each(|a| self.visit_expr_mut(a));
                if m.args.is_empty() && self.kinds.contains(&m.method.to_string()) {
                    let call = m.clone();
                    *e = parse_quote!(#call?);
                }
            }
            e => self.visit_expr_mut(e),
        }
        false
    }

    fn value(&mut self, e: &mut Expr, change: bool) {
        if self.place(e, change) {
            let inner = e.clone();
            *e = parse_quote!(*#inner);
        }
    }
}

pub(super) fn assigns(op: &BinOp) -> bool {
    use BinOp::*;
    matches!(
        op,
        AddAssign(_)
            | SubAssign(_)
            | MulAssign(_)
            | DivAssign(_)
            | RemAssign(_)
            | BitXorAssign(_)
            | BitAndAssign(_)
            | BitOrAssign(_)
            | ShlAssign(_)
            | ShrAssign(_)
    )
}

impl VisitMut for Check<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        match e {
            Expr::Assign(a) => {
                self.visit_expr_mut(&mut a.right);
                self.value(&mut a.left, true);
            }
            Expr::Binary(b) if assigns(&b.op) => {
                self.visit_expr_mut(&mut b.right);
                self.value(&mut b.left, true);
            }
            Expr::Reference(r) => {
                if self.place(&mut r.expr, r.mutability.is_some()) {
                    *e = (*r.expr).clone();
                }
            }
            Expr::Index(_) | Expr::Field(_) | Expr::MethodCall(_) => self.value(e, false),
            e => visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// Whether a function can stop: it has a `?`, or calls one that can.
fn stops(b: &Block, able: &BTreeSet<u32>, symbols: &BTreeMap<String, u32>) -> bool {
    struct Find<'a>(bool, &'a BTreeSet<u32>, &'a BTreeMap<String, u32>);
    impl<'a> Visit<'a> for Find<'_> {
        fn visit_expr(&mut self, e: &'a Expr) {
            self.0 |= matches!(e, Expr::Try(_))
                || callee(e, self.2).is_some_and(|id| self.1.contains(&id));
            syn::visit::visit_expr(self, e);
        }
    }
    let mut find = Find(false, able, symbols);
    find.visit_block(b);
    find.0
}

/// Pass the error of a call on, and hand every result over as `Ok`.
struct Pass<'a> {
    able: &'a BTreeSet<u32>,
    symbols: &'a BTreeMap<String, u32>,
    /// Whether the function itself can stop.
    wrap: bool,
}

impl Pass<'_> {
    fn ok(&self, e: &Expr) -> Expr {
        match e {
            Expr::Try(t) if callee(&t.expr, self.symbols).is_some() => (*t.expr).clone(),
            e => parse_quote!(Ok(#e)),
        }
    }

    /// The value a block ends with.
    fn end(&self, b: &mut Block) {
        if let Some(Stmt::Expr(e, None)) = b.stmts.last_mut() {
            self.last(e);
        }
    }

    fn last(&self, e: &mut Expr) {
        match e {
            Expr::If(i) => {
                self.end(&mut i.then_branch);
                if let Some((_, no)) = &mut i.else_branch {
                    self.last(no);
                }
            }
            Expr::Block(b) => self.end(&mut b.block),
            Expr::Return(_) | Expr::Loop(_) | Expr::Continue(_) => {}
            e => *e = self.ok(e),
        }
    }
}

impl VisitMut for Pass<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if callee(e, self.symbols).is_some_and(|id| self.able.contains(&id)) {
            let call = e.clone();
            *e = parse_quote!(#call?);
        } else if let Expr::Return(r) = e
            && self.wrap
        {
            r.expr = Some(Box::new(match &r.expr {
                Some(e) => self.ok(e),
                None => parse_quote!(Ok(())),
            }));
        }
    }
}

/// Make every function of a group total.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    lengths: &BTreeMap<String, u64>,
    kinds: &BTreeSet<String>,
) {
    for f in group.values_mut() {
        let mut check = Check {
            lengths,
            kinds,
            arrays: arrays(&f.block),
        };
        check.visit_block_mut(&mut f.block);
    }
    let mut able = BTreeSet::new();
    loop {
        let more = group.iter().filter(|(id, _)| !able.contains(*id));
        let more: Vec<u32> = more
            .filter(|(_, f)| stops(&f.block, &able, symbols))
            .map(|(&id, _)| id)
            .collect();
        if more.is_empty() {
            break;
        }
        able.extend(more);
    }
    for (id, f) in group {
        f.stops = able.contains(id);
        let mut pass = Pass {
            able: &able,
            symbols,
            wrap: f.stops,
        };
        pass.visit_block_mut(&mut f.block);
        if !f.stops {
            continue;
        }
        if f.answer == Answer::Unit && f.results.is_empty() {
            let b = &mut f.block;
            b.stmts
                .pop_if(|s| matches!(text(s).as_str(), "return Ok (()) ;" | "return Ok (())"));
            if let Some(Stmt::Expr(e, semi @ None)) = b.stmts.last_mut()
                && !matches!(e, Expr::If(_) | Expr::Loop(_) | Expr::Block(_))
            {
                *semi = Some(Default::default());
            }
            b.stmts.push(Stmt::Expr(parse_quote!(Ok(())), None));
        } else {
            pass.end(&mut f.block);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn checked(source: &str) -> String {
        let mut b: Block = syn::parse_str(source).unwrap();
        let (lengths, kinds) = (BTreeMap::new(), BTreeSet::new());
        let mut check = Check {
            lengths: &lengths,
            kinds: &kinds,
            arrays: arrays(&b),
        };
        check.visit_block_mut(&mut b);
        text(&b).replace(' ', "")
    }

    #[test]
    fn an_array_of_the_function_itself_has_a_known_length() {
        let out = checked("{ let mut x = [0u32; 2]; f(&mut x); g(&mut x[1..]); x[1] = x[n]; }");
        assert_eq!(
            out,
            "{letmutx=[0u32;2];f(&mutx);g(&mutx[1..]);x[1]=*x.at(n)?;}"
        );
        let out = checked("{ let mut x = [0u32; 2]; g(&mut x[3..]); x[2] = 0; }");
        let slice = "g(x.get_mut(3..).ok_or(Outside::Index)?);";
        assert!(out.contains(slice), "{out}");
        assert!(out.contains("*x.at_mut(2)?=0;"), "{out}");
    }

    #[test]
    fn a_run_past_the_end_is_an_error() {
        let out = checked("{ s.to[at..][..n].copy_from_slice(&s.from[..n]); }");
        assert_eq!(
            out,
            "{s.to.get_mut(at..).ok_or(Outside::Index)?.get_mut(..n).ok_or(Outside::Index)?\
             .copy_from_slice(s.from.get(..n).ok_or(Outside::Index)?);}"
        );
        let out = checked("{ s.row.copy_within(n..n + n, 0); }");
        assert_eq!(
            out,
            "{s.row.get_mut(..n+n).ok_or(Outside::Index)?.copy_within(n..n+n,0);}"
        );
    }
}
