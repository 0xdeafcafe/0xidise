//! Bytes that are only ever tested become `bool`.
//!
//! Every place such a byte is copied to has to be one too: a byte that is
//! added to, masked or compared with anything but 0 stays a byte.

use super::handles::{Classes, Places, leaves};
use super::own::Owned;
use super::surface::{bare, number};
use super::words::callee;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{BinOp, Expr, parse_quote};

type Inputs = BTreeMap<u32, Vec<Option<String>>>;

/// `p != 0` or `p == 0`: the place, and whether it tests for a set flag.
fn test(e: &Expr) -> Option<(&Expr, bool)> {
    let Expr::Binary(b) = bare(e) else {
        return None;
    };
    let set = match b.op {
        BinOp::Ne(_) => true,
        BinOp::Eq(_) => false,
        _ => return None,
    };
    (number(&b.right) == Some(0)).then_some((&b.left, set))
}

struct Learn<'a> {
    places: Places<'a>,
    inputs: &'a Inputs,
    symbols: &'a BTreeMap<String, u32>,
    classes: &'a mut Classes,
    tested: &'a mut BTreeSet<String>,
    /// Places with a use that needs the byte.
    bytes: &'a mut BTreeSet<String>,
}

impl Learn<'_> {
    fn flow(&mut self, to: Option<String>, e: &Expr) {
        let Some(to) = to else {
            return self.visit_expr(e);
        };
        let mut all = Vec::new();
        leaves(e, &mut all);
        for e in &all {
            if let Some(from) = self.places.of(e) {
                self.classes.join(&from, &to);
                self.inner(e);
            } else if !matches!(number(e), Some(0 | 1)) {
                self.bytes.insert(to.clone());
                self.visit_expr(e);
            }
        }
        if let [one] = all[..]
            && std::ptr::eq(one, bare(e))
        {
            return;
        }
        // Whatever stands before the values.
        self.bytes.insert(to);
        self.visit_expr(e);
    }

    /// Visit what a place is reached through.
    fn inner(&mut self, e: &Expr) {
        if let Expr::Field(f) = bare(e) {
            self.visit_expr(&f.base);
        }
    }
}

impl<'a> Visit<'a> for Learn<'_> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        let to = match &l.pat {
            syn::Pat::Ident(p) => self.places.local(&p.ident.to_string()),
            _ => None,
        };
        if let Some(init) = &l.init {
            self.flow(to, &init.expr);
            if let Some((_, other)) = &init.diverge {
                self.visit_expr(other);
            }
        }
    }

    fn visit_expr(&mut self, e: &'a Expr) {
        if let Some((e, _)) = test(e)
            && let Some(place) = self.places.of(e)
        {
            self.tested.insert(place);
            return self.inner(e);
        }
        if let Some(place) = self.places.of(e) {
            self.bytes.insert(place);
            return self.inner(e);
        }
        if let Some(inputs) = callee(e, self.symbols).and_then(|id| self.inputs.get(&id))
            && let Expr::Call(c) = e
        {
            for (to, arg) in inputs.iter().zip(&c.args) {
                self.flow(to.clone(), arg);
            }
            return;
        }
        if let Expr::Assign(a) = e
            && let Some(to) = self.places.of(&a.left)
        {
            self.inner(&a.left);
            return self.flow(Some(to), &a.right);
        }
        visit::visit_expr(self, e);
    }
}

struct Put<'a> {
    places: Places<'a>,
    inputs: &'a Inputs,
    symbols: &'a BTreeMap<String, u32>,
    flags: &'a BTreeSet<String>,
}

impl Put<'_> {
    fn is(&self, place: Option<&String>) -> bool {
        place.is_some_and(|p| self.flags.contains(p))
    }

    /// A literal that goes to a flag.
    fn value(&mut self, to: Option<&String>, e: &mut Expr) {
        if self.is(to)
            && let Some(n) = number(e)
        {
            let set = n != 0;
            *e = parse_quote!(#set);
        } else {
            self.visit_expr_mut(e);
        }
    }
}

impl VisitMut for Put<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Some((place, set)) = test(e)
            && self.is(self.places.of(place).as_ref())
        {
            let mut place = place.clone();
            self.visit_expr_mut(&mut place);
            *e = match set {
                true => place,
                false => parse_quote!(!#place),
            };
            return;
        }
        let known = callee(e, self.symbols).and_then(|id| self.inputs.get(&id));
        match e {
            Expr::Call(c) if known.is_some() => {
                for (to, arg) in known.unwrap().iter().zip(&mut c.args) {
                    self.value(to.as_ref(), arg);
                }
            }
            Expr::Assign(a) => {
                let to = self.places.of(&a.left);
                self.visit_expr_mut(&mut a.left);
                self.value(to.as_ref(), &mut a.right);
            }
            e => visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// Returns the fields that are flags. `bytes` has the fields that are a byte
/// in every type that has them.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    symbols: &BTreeMap<String, u32>,
    bytes: &BTreeSet<String>,
) -> BTreeSet<String> {
    let inputs: Inputs = group
        .iter()
        .map(|(&id, f)| {
            let places = Places::new(id, f, bytes, "u8");
            (id, f.inputs.iter().map(|(n, _)| places.local(n)).collect())
        })
        .collect();
    let mut classes = Classes::default();
    let (mut tested, mut kept) = (BTreeSet::new(), BTreeSet::new());
    for (&id, f) in &*group {
        Learn {
            places: Places::new(id, f, bytes, "u8"),
            inputs: &inputs,
            symbols,
            classes: &mut classes,
            tested: &mut tested,
            bytes: &mut kept,
        }
        .visit_block(&f.block);
    }
    let kept: BTreeSet<_> = kept.iter().map(|p| classes.find(p)).collect();
    let tested: BTreeSet<_> = tested.iter().map(|p| classes.find(p)).collect();
    let locals = group.iter().flat_map(|(&id, f)| {
        let places = Places::new(id, f, bytes, "u8");
        let names = places.names.iter().filter_map(|n| places.local(n));
        names.collect::<Vec<_>>()
    });
    let mut flags: BTreeSet<String> = bytes
        .iter()
        .map(|w| format!(".{w}"))
        .chain(locals)
        .collect();
    flags.retain(|p| {
        let class = classes.find(p);
        tested.contains(&class) && !kept.contains(&class)
    });
    for (&id, f) in &mut *group {
        let places = Places::new(id, f, bytes, "u8");
        Put {
            places,
            inputs: &inputs,
            symbols,
            flags: &flags,
        }
        .visit_block_mut(&mut f.block);
        for ((_, ty), place) in f.inputs.iter_mut().zip(&inputs[&id]) {
            if place.as_ref().is_some_and(|p| flags.contains(p)) {
                "bool".clone_into(ty);
            }
        }
    }
    let field = |p: &String| p.strip_prefix('.').map(str::to_owned);
    flags.iter().filter_map(field).collect()
}

#[cfg(test)]
mod tests {
    use super::super::own::example;
    use super::*;

    fn settled(source: &str) -> (String, BTreeSet<String>) {
        let types = [(".set", "u8"), (".seen", "u8")];
        let mut group = BTreeMap::from([(1, example(source, &types))]);
        let bytes = BTreeSet::from(["set".to_owned(), "seen".to_owned()]);
        let flags = settle(&mut group, &BTreeMap::new(), &bytes);
        let out = super::super::flow::text(&group[&1].block).replace(' ', "");
        (out, flags)
    }

    #[test]
    fn a_tested_byte_and_its_copy_become_flags() {
        let (out, flags) = settled(
            "fn f(a: &mut A, b: &B) { let set = b.set; a.seen = set; if set == 0 { a.seen = 1; } }",
        );
        assert_eq!(flags.len(), 2, "{out}");
        assert!(out.contains("if!set{a.seen=true;}"), "{out}");
    }

    #[test]
    fn a_byte_that_is_counted_stays_a_byte() {
        let (out, flags) = settled(
            "fn f(a: &mut A, b: &B) { a.seen = b.set; if b.set != 0 { a.seen = a.seen.wrapping_add(1); } }",
        );
        assert!(flags.is_empty(), "{out}");
        assert!(out.contains("b.set!=0"), "{out}");
    }
}
