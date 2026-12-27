//! Variables of a frame that hold a whole record. Compilers let variables
//! share a place when they are not needed at the same time, so one only counts
//! as the record if everything the function does there fits it.
use super::flow::{Spot, Visits};
use crate::owners::{Reject, Table};

/// A record in a frame, by distance from the entry stack pointer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Local {
    pub at: i32,
    pub size: u32,
    pub ty: String,
}

impl Local {
    /// Offset in the record of an access that touches it.
    fn offset(&self, at: i32, width: u32) -> Option<i64> {
        let offset = i64::from(at) - i64::from(self.at);
        let touches = offset < i64::from(self.size) && offset + i64::from(width) > 0;
        touches.then_some(offset)
    }

    /// Record offset of an access that lies inside.
    pub fn part(&self, at: i32, width: u32) -> Option<u32> {
        let offset = u32::try_from(self.offset(at, width)?).ok()?;
        (offset + width <= self.size).then_some(offset)
    }

    fn fits(&self, table: &Table, at: i32, width: u32) -> bool {
        if self.offset(at, width).is_none() {
            return true;
        }
        let Some(offset) = self.part(at, width) else {
            return false;
        };
        match table.resolve_bytes(&self.ty, offset, width) {
            Ok(_) | Err(Reject::Device | Reject::Opaque | Reject::Packed) => true,
            // Nobody described this part yet.
            Err(Reject::Undeclared) => table.vacant(&self.ty, offset, width).is_some(),
            Err(_) => false,
        }
    }
}

/// The locals that hold up. One inside another is a part of it, and two that
/// share only some bytes are two variables, which cannot both be right.
pub(super) fn kept(table: &Table, visits: &Visits, locals: &[Local]) -> Vec<Local> {
    let apart = |a: &Local, b: &Local| {
        let end = |l: &Local| i64::from(l.at) + i64::from(l.size);
        end(a) <= i64::from(b.at) || end(b) <= i64::from(a.at)
    };
    let holds = |outer: &Local, inner: &Local| {
        let offset = outer.part(inner.at, inner.size);
        offset.is_some_and(|offset| {
            let place = table.child(&outer.ty, offset);
            place == Some((inner.ty.as_str(), 0))
        })
    };
    let alone = |local: &&Local| {
        let mut others = locals.iter().filter(|other| other != local);
        others.all(|other| apart(local, other) || holds(local, other))
    };
    let fits = |local: &&Local| {
        visits.accesses.iter().all(|&(spot, width, _)| match spot {
            Spot::Local(at) => local.fits(table, at, width),
            _ => true,
        })
    };
    let kept = locals.iter().filter(alone).filter(fits);
    kept.cloned().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_local_is_a_record_only_if_every_access_there_fits() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource\n\
                      Cart\t\t16\tshop\tshared\ttest\nItem\t\t8\tshop\tshared\ttest\n";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n\
                      Cart\ttotal\t0\t4\tu32\t\ttest\nCart\titem\t8\t8\tItem\t\ttest\n\
                      Item\tprice\t4\t4\tu32\t\ttest\n";
        let table = Table::from_tsv(owners, fields).unwrap();
        let local = |at, size, ty: &str| Local {
            at,
            size,
            ty: ty.into(),
        };
        let cart = local(-32, 16, "Cart");
        let found = |accesses: &[(i32, u32)], locals: &[Local]| {
            let accesses = accesses.iter();
            let accesses = accesses.map(|&(at, width)| (Spot::Local(at), width, false));
            let visits = Visits {
                accesses: accesses.collect(),
                calls: Vec::new(),
            };
            kept(&table, &visits, locals)
        };
        let one = std::slice::from_ref(&cart);
        assert_eq!(found(&[(-32, 4), (-20, 4), (-16, 4), (-36, 4)], one), one);
        assert_eq!(cart.part(-20, 4), Some(12));
        // These bytes hold something else at another time.
        assert!(found(&[(-32, 4), (-18, 4)], one).is_empty());
        assert!(found(&[(-34, 4)], one).is_empty());
        // The item is the one in the cart, but not in the middle of nothing.
        let inner = [cart.clone(), local(-24, 8, "Item")];
        assert_eq!(found(&[], &inner), one);
        assert!(found(&[], &[cart.clone(), local(-28, 8, "Item")]).is_empty());
    }
}
