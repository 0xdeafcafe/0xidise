//! Learned grouping only co-locates whole dependency components. Shared
//! imports and their callers stay separate, so no new Cargo edge is needed.
use super::{
    Island,
    features::{self, MIN_SCORE, Model},
};
use crate::ir::StringIndex;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::OnceLock;

fn model() -> &'static Model {
    static MODEL: OnceLock<Model> = OnceLock::new();
    MODEL.get_or_init(|| {
        let mut model = Model::default();
        let bytes: &[u8; 728] = include_bytes!("../../../models/islands.bin");
        assert_eq!(model.parameters().count() * 4, bytes.len());
        for (weight, bits) in model.parameters().zip(bytes.as_chunks::<4>().0) {
            *weight = f32::from_le_bytes(*bits);
        }
        model
    })
}

struct Edge {
    pair: (u32, u32),
    score: f32,
    counts: [usize; 5],
}

#[derive(Default)]
struct Group<'a> {
    members: Vec<usize>,
    size: usize,
    topic: Option<&'a str>,
}

const LIMIT: usize = 32;

pub(in crate::ir) fn combine<'a>(
    islands: Vec<Island<'a>>,
    index: &StringIndex,
    shared: &BTreeSet<u32>,
    report: &mut String,
) -> Vec<(Island<'a>, bool)> {
    writeln!(
        report,
        "island\tleft\tright\tscore\tcallers\tcallees\ttables\tstrings\tglobals"
    )
    .unwrap();
    let mut groups = Vec::new();
    let mut owner = BTreeMap::new();
    for (i, island) in islands.iter().enumerate() {
        let size = island.functions.len();
        let topics: BTreeSet<_> = island
            .functions
            .values()
            .filter_map(|f| f.symbol.split_once("::").map(|v| v.0))
            .collect();
        let topic = topics.first().copied();
        // Keep ambiguous or already substantial groups intact. Generic label
        // namespaces are not evidence of shared ownership.
        if size < LIMIT
            && topics.len() <= 1
            && topic != Some("labels")
            && !island.functions.keys().any(|&id| index.excluded(id))
        {
            for &id in island.functions.keys() {
                if !shared.contains(&id) {
                    owner.insert(id, i);
                }
            }
        }
        groups.push(Group {
            members: vec![i],
            size,
            topic,
        });
    }
    // Strongest actual pair per component edge. Never manufacture evidence
    // by summing unrelated facts across a large component.
    let mut edges = BTreeMap::new();
    let pairs = index.pairs(|id| owner.contains_key(&id));
    if pairs.overflow {
        eprintln!("island pair budget exceeded, using dependency groups");
        return islands.into_iter().map(|i| (i, false)).collect();
    }
    for (pair @ (a, b), e) in pairs.links {
        let (x, y) = (owner[&a], owner[&b]);
        if x == y || !e.eligible() {
            continue;
        }
        let score = features::score(model(), &e.input());
        if !score.is_finite() || score < MIN_SCORE {
            continue;
        }
        let edge = Edge {
            pair,
            score,
            counts: e.counts(),
        };
        let key = (x.min(y), x.max(y));
        if edges.get(&key).is_none_or(|old: &Edge| old.score < score) {
            edges.insert(key, edge);
        }
    }
    let mut order: Vec<_> = edges.iter().collect();
    order.sort_by(|a, b| b.1.score.total_cmp(&a.1.score));
    let mut leaders: Vec<_> = (0..islands.len()).collect();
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
    let mut original: Vec<_> = islands.into_iter().map(Some).collect();
    let mut result = Vec::new();
    for i in 0..original.len() {
        let Some(mut island) = original[i].take() else {
            continue;
        };
        let group = &groups[leaders[i]];
        if group.members.len() < 2 {
            result.push((island, false));
            continue;
        }
        let root = *island.functions.first_key_value().unwrap().0;
        for (pos, &n) in group.members.iter().enumerate() {
            if n == i {
                continue;
            }
            let mut other = original[n].take().unwrap();
            island.functions.append(&mut other.functions);
            island.structs.append(&mut other.structs);
            island.imports.append(&mut other.imports);
            island.boundaries.append(&mut other.boundaries);
            for &k in &group.members[..pos] {
                let edge = &edges[&(n.min(k), n.max(k))];
                let (a, b) = edge.pair;
                let [calls, targets, tables, strings, globals] = edge.counts;
                writeln!(report,"{root:08x}\t{a:08x}\t{b:08x}\t{:.5}\t{calls}\t{targets}\t{tables}\t{strings}\t{globals}",edge.score).unwrap();
            }
        }
        result.push((island, true));
    }
    result
}
