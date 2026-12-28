//! Words that several kinds of tag have at the same place.
//!
//! The original sometimes reads a payload before it looks at its kind. What it
//! gets then is whatever that kind keeps there, so the reader here has a case
//! for each kind with a word of that size at that offset.

use super::own::Owned;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, parse_quote};

/// One reader: the kinds it accepts, each with the field to read as `ty`.
#[derive(Clone)]
pub(super) struct Reader {
    pub union: String,
    pub ty: String,
    /// Case of the enum, name of the field and its type.
    pub cases: Vec<(String, String, String)>,
}

/// Read `payload.kind()?.field` through its reader. Returns the ones used.
pub(super) fn settle(
    group: &mut BTreeMap<u32, Owned>,
    kinds: &BTreeSet<String>,
    find: impl Fn(&str, &str) -> Option<Reader>,
) -> BTreeMap<String, Reader> {
    struct Read<'a, F> {
        kinds: &'a BTreeSet<String>,
        find: F,
        used: BTreeMap<String, Reader>,
    }
    impl<F: Fn(&str, &str) -> Option<Reader>> VisitMut for Read<'_, F> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            visit_mut::visit_expr_mut(self, e);
            let Expr::Field(f) = e else { return };
            let (syn::Member::Named(field), Expr::Try(t)) = (&f.member, &*f.base) else {
                return;
            };
            let Expr::MethodCall(m) = &*t.expr else {
                return;
            };
            let (kind, name) = (m.method.to_string(), field.to_string());
            if !self.kinds.contains(&kind) || self.kinds.contains(&name) {
                return;
            }
            let Some(reader) = (self.find)(&kind, &name) else {
                return;
            };
            // A field without a name is another one in every kind, so all of
            // them share the reader that is called after the first.
            let first = &reader.cases[0].1;
            let name = match super::unnamed::index(&name) {
                Some(_) => format!("word_{first}"),
                None => name,
            };
            // Two kinds may use one name for different places.
            let known = self.used.get(&name);
            if known.is_some_and(|k| {
                k.cases != reader.cases || k.union != reader.union || k.ty != reader.ty
            }) {
                return;
            }
            let base = &m.receiver;
            let field = super::surface::ident(&name);
            *e = parse_quote!(#base.#field()?);
            self.used.insert(name, reader);
        }
    }
    let mut read = Read {
        kinds,
        find,
        used: BTreeMap::new(),
    };
    for f in group.values_mut() {
        read.visit_block_mut(&mut f.block);
    }
    read.used
}

/// The methods of a reader's enum. With `note`, each says which kind it read.
pub(super) fn methods(readers: &BTreeMap<String, Reader>, note: bool) -> super::tree::Declarations {
    let mut declarations = super::tree::Declarations::default();
    for (name, r) in readers {
        let mut out = String::new();
        _ = writeln!(
            out,
            "impl {} {{\n/// What the payload has in this place, for every kind with a word there.\npub fn {name}(&self) -> Result<{}, Outside> {{ match self {{",
            r.union, r.ty
        );
        for (case, field, ty) in &r.cases {
            let cast = match *ty == r.ty {
                true => String::new(),
                false => format!(" as {}", r.ty),
            };
            let read = format!("Ok(it.{field}{cast})");
            _ = match note {
                true => writeln!(
                    out,
                    "Self::{case}(it) => {{ crate::note({case:?}); {read} }}"
                ),
                false => writeln!(out, "Self::{case}(it) => {read},"),
            };
        }
        out.push_str("#[allow(unreachable_patterns)]\n_ => Err(Outside::Tag),\n} }\n}\n\n");
        declarations.push(&r.union, out);
    }
    declarations
}
