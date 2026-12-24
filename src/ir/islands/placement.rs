//! Shared by the exporter and the offline placement trainer.
use super::features::{self, MIN_SCORE, Pairs};
use std::collections::BTreeMap;

pub type Model = crate::mlp::Mlp<12, 2, 12>;
pub const LIMIT: usize = 32;
pub const THRESHOLD: f32 = 0.90;
pub type Key = (usize, usize);

pub struct Edge {
    pub pair: (u32, u32),
    pub score: f32,
    pub counts: [usize; 5],
    pub input: [f32; 12],
}

#[derive(Default)]
struct Support {
    observed: usize,
    eligible: usize,
    confident: usize,
    sum: f32,
    left: u32,
    right: u32,
    best: Option<Edge>,
}

#[derive(Default)]
pub struct Group<'a> {
    pub members: Vec<usize>,
    pub size: usize,
    pub topic: Option<&'a str>,
}

// Owners hold the component and the function's ordinal within it. A bit
// mask counts distinct endpoints without allocating sets per edge.
pub fn candidates(
    pairs: Pairs,
    owner: &BTreeMap<u32, (usize, usize)>,
    groups: &[Group<'_>],
    model: &features::Model,
) -> BTreeMap<Key, Edge> {
    let mut support = BTreeMap::<Key, Support>::new();
    for (pair @ (a, b), e) in pairs.links {
        let ((mut i, mut l), (mut j, mut r)) = (owner[&a], owner[&b]);
        if i == j || groups[i].size + groups[j].size > LIMIT {
            continue;
        }
        if i > j {
            std::mem::swap(&mut i, &mut j);
            std::mem::swap(&mut l, &mut r);
        }
        let s = support.entry((i, j)).or_default();
        s.observed += 1;
        s.left |= 1 << l;
        s.right |= 1 << r;
        if !e.eligible() {
            continue;
        }
        let input = e.input();
        let score = features::score(model, &input);
        if !score.is_finite() {
            continue;
        }
        s.eligible += 1;
        s.sum += score;
        s.confident += usize::from(score >= MIN_SCORE);
        if s.best.as_ref().is_none_or(|old| score > old.score) {
            s.best = Some(Edge {
                pair,
                counts: e.counts(),
                score,
                input,
            });
        }
    }
    support
        .into_iter()
        .filter_map(|(key @ (i, j), s)| {
            let mut edge = s.best?;
            let (a, b) = (groups[i].size as f32, groups[j].size as f32);
            let n = a * b;
            let (x, y) = (
                s.left.count_ones() as f32 / a,
                s.right.count_ones() as f32 / b,
            );
            let raw = edge.input;
            edge.input = [
                edge.score,
                s.sum / n,
                s.observed as f32 / n,
                s.eligible as f32 / n,
                s.confident as f32 / n,
                x.min(y),
                x.max(y),
                1. / a.min(b),
                1. / a.max(b),
                raw[8],
                raw[9],
                raw[10],
            ];
            Some((key, edge))
        })
        .collect()
}

pub fn predict(model: &Model, input: &[f32; 12]) -> f32 {
    let (_, [no, yes]) = model.forward(input);
    1. / (1. + (no - yes).exp())
}

pub fn cluster(groups: &mut [Group<'_>], edges: &BTreeMap<Key, f32>) -> Vec<usize> {
    let mut order: Vec<_> = edges.iter().collect();
    order.sort_by(|a, b| b.1.total_cmp(a.1));
    let mut leaders: Vec<_> = (0..groups.len()).collect();
    for (&(a, b), _) in order {
        let (i, j) = (leaders[a].min(leaders[b]), leaders[a].max(leaders[b]));
        if i == j {
            continue;
        }
        let (left, right) = groups.split_at_mut(j);
        let (x, y) = (&mut left[i], &mut right[0]);
        if x.size + y.size > LIMIT || matches!((x.topic,y.topic),(Some(a),Some(b)) if a!=b) {
            continue;
        }
        // Require independent evidence for every component pair. A-B and
        // B-C must not silently join A with C.
        if !x.members.iter().all(|&l| {
            y.members
                .iter()
                .all(|&r| edges.contains_key(&(l.min(r), l.max(r))))
        }) {
            continue;
        }
        for &k in &y.members {
            leaders[k] = i;
        }
        x.members.append(&mut y.members);
        x.size += y.size;
        x.topic = x.topic.or(y.topic);
    }
    leaders
}
