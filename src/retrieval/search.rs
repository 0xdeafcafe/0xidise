use super::{
    data::{self, Body},
    encoder::{Encoder, dot},
};
#[derive(Clone, Copy)]
pub(crate) struct Top {
    pub(crate) ids: [usize; 5],
    pub(crate) scores: [f32; 5],
}
impl Default for Top {
    fn default() -> Self {
        Self {
            ids: [usize::MAX; 5],
            scores: [f32::NEG_INFINITY; 5],
        }
    }
}
impl Top {
    pub(crate) fn offer(&mut self, id: usize, score: f32) {
        if score <= self.scores[4] {
            return;
        }
        let pos = self.scores.partition_point(|&s| s >= score);
        self.scores[pos..].rotate_right(1);
        self.ids[pos..].rotate_right(1);
        self.scores[pos] = score;
        self.ids[pos] = id;
    }
    pub(crate) fn gap(self) -> f32 {
        if self.scores[1].is_finite() {
            self.scores[0] - self.scores[1]
        } else {
            0.
        }
    }
}
pub(crate) struct Search {
    pub(crate) forward: Vec<Top>,
    pub(crate) reverse: Vec<Top>,
}
impl Search {
    pub(crate) fn new(model: &Encoder, left: &[Body], right: &[Body]) -> Self {
        let embed = |rows: &[Body]| {
            rows.iter()
                .enumerate()
                .filter(|(_, b)| data::eligible(b))
                .map(|(i, b)| (i, model.vector(b, true)))
                .collect::<Vec<_>>()
        };
        let mut forward = vec![Top::default(); left.len()];
        let mut reverse = vec![Top::default(); right.len()];
        let targets = embed(right);
        for (i, x) in embed(left) {
            for (j, y) in &targets {
                let s = dot(&x, y);
                forward[i].offer(*j, s);
                reverse[*j].offer(i, s);
            }
        }
        Self { forward, reverse }
    }
    pub(crate) fn margin(&self, i: usize) -> f32 {
        let top = self.forward[i];
        if let Some(back) = self.reverse.get(top.ids[0])
            && back.ids[0] == i
        {
            top.gap().min(back.gap())
        } else {
            0.
        }
    }
}
