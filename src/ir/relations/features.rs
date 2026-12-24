//! Pair scorer for layout-compatible views. Inputs describe local graph
//! neighbourhoods. No strings, addresses or particular field offsets enter
//! the network. A high score is never evidence of borrow exclusivity.
use std::sync::OnceLock;

pub const MIN_SCORE: f32 = 0.95;
pub type Model = crate::mlp::Mlp<9, 2, 12>;

#[derive(Debug, Clone, Copy, Default)]
pub struct Evidence {
    pub fields: usize,
    pub peers: usize,
    pub topics: usize,
    pub shared_globals: usize,
    pub shared_callees: usize,
    pub same_slot: bool,
    pub shared_strings: usize,
    pub same_access: bool,
    pub ubiquitous: bool,
}

impl Evidence {
    pub fn input(&self) -> [f32; 9] {
        let scale = |n: usize, cap| n.min(cap) as f32 / cap as f32;
        [
            scale(self.fields, 6),
            scale(self.peers, 16),
            scale(self.topics, 6),
            scale(self.shared_globals, 3),
            scale(self.shared_callees, 3),
            f32::from(self.same_slot),
            scale(self.shared_strings, 3),
            f32::from(self.same_access),
            f32::from(self.ubiquitous),
        ]
    }
}

pub fn predict(net: &Model, input: &[f32; 9]) -> f32 {
    let [different, same] = net.forward(input).1;
    1.0 / (1.0 + (different - same).exp())
}

pub fn score(e: &Evidence) -> f32 {
    static MODEL: OnceLock<Model> = OnceLock::new();
    let model = MODEL.get_or_init(|| {
        let bytes: &[u8; 584] = include_bytes!("../../../models/relations.bin");
        let mut net = Model::default();
        for (p, b) in net.parameters().zip(bytes.as_chunks::<4>().0) {
            *p = f32::from_le_bytes(*b);
        }
        net
    });
    predict(model, &e.input())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn corroborate_global_with_slot_and_access_order() {
        let base = Evidence {
            peers: 3,
            topics: 3,
            fields: 4,
            same_slot: true,
            same_access: true,
            shared_globals: 1,
            ubiquitous: true,
            ..Evidence::default()
        };
        assert!(score(&base) >= MIN_SCORE);
        for negative in [
            Evidence {
                same_slot: false,
                ..base
            },
            Evidence {
                same_access: false,
                ..base
            },
            Evidence { fields: 1, ..base },
            Evidence {
                shared_globals: 0,
                ubiquitous: false,
                ..base
            },
        ] {
            assert!(score(&negative) < MIN_SCORE, "{negative:?}");
        }
    }

    #[test]
    fn repeated_counts_saturate() {
        let e = Evidence {
            fields: usize::MAX,
            shared_globals: usize::MAX,
            shared_callees: usize::MAX,
            shared_strings: usize::MAX,
            peers: usize::MAX,
            topics: usize::MAX,
            ..Evidence::default()
        };
        assert!(e.input().iter().all(|v| (0.0..=1.0).contains(v)));
        assert!(score(&e).is_finite());
    }
}
