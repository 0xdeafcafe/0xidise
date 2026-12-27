//! Choose how a function takes its parameters, when the code allows several
//! ways. Whole-program optimisation can put any of them in a register and
//! leave out one that is never read. The types that reach the places tell
//! which ways are wrong.
use super::flow::Node;
use crate::signatures::{Arrangement, Place, Shape};

/// What the symbol says a place holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Content {
    Record(String),
    /// An address of something without a known type.
    Pointer,
    /// No address at all.
    Number,
}

/// One way to take the parameters.
pub(super) type Way = Vec<(Node, Content)>;

pub(super) fn ways(
    id: u32,
    arrangements: &[Arrangement],
    record: impl Fn(&Shape) -> Option<String>,
) -> Vec<Way> {
    let mut out: Vec<Way> = Vec::new();
    for arrangement in arrangements {
        let held = |shape: &Shape| match (record(shape), shape) {
            (Some(ty), _) => Content::Record(ty),
            (None, Shape::Handle(_)) => Content::Pointer,
            (None, _) => Content::Number,
        };
        let mut way: Way = (arrangement.iter())
            .map(|(place, shape)| {
                let node = match *place {
                    Place::Register(i) => Node::Register(id, i),
                    Place::Stack(n) => Node::Stack(id, n),
                };
                (node, held(shape))
            })
            .collect();
        way.sort_by_key(|(node, _)| *node);
        // Two parameters of one type can change places without a difference.
        if !out.contains(&way) {
            out.push(way);
        }
    }
    out
}

/// Records that every way without a contradiction puts in the same place.
pub(super) fn settled(
    ways: &[Way],
    mut contradicts: impl FnMut(Node, &Content) -> bool,
) -> Vec<(Node, String)> {
    let mut left = ways.iter().filter(|way| {
        let mut parts = way.iter();
        !parts.any(|(node, held)| contradicts(*node, held))
    });
    let Some(first) = left.next() else {
        return Vec::new();
    };
    let mut sure = first.clone();
    for way in left {
        sure.retain(|part| way.contains(part));
    }
    (sure.into_iter())
        .filter_map(|(node, held)| match held {
            Content::Record(ty) => Some((node, ty)),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_place_that_all_remaining_ways_agree_on_is_settled() {
        let handle = |name: &str| Shape::Handle(name.into());
        let ways = ways(
            1,
            &[
                vec![
                    (Place::Register(0), handle("Shop")),
                    (Place::Register(1), handle("Cart")),
                ],
                vec![
                    (Place::Register(0), handle("Cart")),
                    (Place::Register(1), handle("Cart")),
                ],
                vec![
                    (Place::Register(0), handle("Cart")),
                    (Place::Register(1), handle("Shop")),
                ],
            ],
            |shape| shape.nominal().map(str::to_owned),
        );
        let [a, b] = [Node::Register(1, 0), Node::Register(1, 1)];
        assert!(settled(&ways, |_, _| false).is_empty());
        let shop = Content::Record("Shop".into());
        // Nothing but a cart can be in the second, and the first stays open.
        let found = settled(&ways, |node, held| node == b && *held == shop);
        assert_eq!(found, [(b, "Cart".to_owned())]);
        let found = settled(&ways, |_, held| *held == shop);
        assert_eq!(found, [(a, "Cart".to_owned()), (b, "Cart".to_owned())]);
        assert!(settled(&ways, |_, _| true).is_empty());
    }
}
