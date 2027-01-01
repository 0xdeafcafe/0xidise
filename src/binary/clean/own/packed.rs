//! A single machine access can span adjacent small integers, or replace
//! part of one larger integer. Keep the table's types and wire byte order.
use super::{Expr, Place, Stmt, Sum, Walk, parse_quote, typed, word};

impl Walk<'_> {
    /// Tile the entire access with whole integer fields. Never interpret
    /// padding, callbacks, handles or positions as pieces of an integer.
    fn pieces(&mut self, start: &Sum, width: u32) -> Option<Vec<(u32, Place)>> {
        if !matches!(width, 2 | 4) {
            return None;
        }
        let mut pieces = Vec::new();
        let mut at = 0;
        while at < width {
            let mut here = start.clone();
            here.constant = here.constant.wrapping_add(at);
            let (size, place) = [2, 1].into_iter().find_map(|size| {
                if size >= width || at + size > width {
                    return None;
                }
                let p = self.place(here.clone(), Some(size)).ok()?;
                (p.part.is_none()
                    && matches!(p.rust.as_str(), "u8" | "i8" | "u16" | "i16")
                    && p.pointee.is_none()
                    && p.link.is_none()
                    && p.function.is_none()
                    && self.position(&p).is_none())
                .then_some((size, p))
            })?;
            pieces.push((at * 8, place));
            at += size;
        }
        Some(pieces)
    }

    pub(super) fn packed_read(&mut self, start: &Sum, width: u32) -> Option<Expr> {
        let pieces = self.pieces(start, width)?;
        let mut result = None;
        for (shift, place) in pieces {
            self.touch(&place.root, false);
            let value = place.word();
            result = Some(match result {
                None => value,
                Some(low) => parse_quote!((#low | (#value << #shift))),
            });
        }
        result
    }

    pub(super) fn packed_write(
        &mut self,
        start: &Sum,
        width: u32,
        value: &Expr,
    ) -> Option<Vec<Stmt>> {
        let pieces = self.pieces(start, width)?;
        // Read the entire source before changing any destination byte.
        let value = self.expr_at(value.clone(), "store");
        let mut stores = Vec::<Stmt>::new();
        for (shift, place) in pieces {
            self.touch(&place.root, true);
            let path = &place.path;
            let bits = if shift == 0 {
                parse_quote!(packed_word)
            } else {
                parse_quote!(packed_word >> #shift)
            };
            let part = typed(bits, &place.rust);
            stores.push(parse_quote!(#path = #part;));
        }
        Some(vec![
            parse_quote!({ let packed_word: u32 = #value; #(#stores)* }),
        ])
    }

    pub(super) fn replace_bits(&mut self, place: &Place, value: &Expr) -> Option<Stmt> {
        let (shift, width @ (1 | 2)) = place.part? else {
            return None;
        };
        if !matches!(place.rust.as_str(), "u16" | "i16" | "u32" | "i32")
            || place.held.as_ref().is_some_and(|(owner, field)| {
                self.tables.owners.types.get(owner).is_some_and(|ty| {
                    ty.fields
                        .iter()
                        .any(|f| f.name == *field && f.pointee.is_some())
                })
            })
        {
            return None;
        }
        self.touch(&place.root, true);
        let path = &place.path;
        let old = word(path, &place.rust);
        let value = self.expr_at(value.clone(), "store");
        let mask = ((1u32 << (8 * width)) - 1) << shift;
        let bits = parse_quote!((#old & !#mask) | (((#value) << #shift) & #mask));
        let new = typed(bits, &place.rust);
        Some(parse_quote!(#path = #new;))
    }
}
