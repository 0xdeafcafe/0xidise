//! Learned grouping only co-locates whole dependency components. Shared
//! imports and their callers stay separate, so no new Cargo edge is needed.
use super::{
    Island,
    features::Model,
    placement::{self, Group, LIMIT, THRESHOLD},
};
use crate::ir::{RustFunction, StringIndex};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::OnceLock;

fn load(bytes: &[u8; 728]) -> Model {
    let mut model = Model::default();
    assert_eq!(model.parameters().count() * 4, bytes.len());
    for (weight, bits) in model.parameters().zip(bytes.as_chunks::<4>().0) {
        *weight = f32::from_le_bytes(*bits);
    }
    model
}
pub(in crate::ir) fn models() -> &'static (Model, placement::Model) {
    static MODELS: OnceLock<(Model, placement::Model)> = OnceLock::new();
    MODELS.get_or_init(|| {
        (
            load(include_bytes!("../../../models/islands.bin")),
            load(include_bytes!("../../../models/placement.bin")),
        )
    })
}

pub(in crate::ir) fn combine<'a>(
    islands: Vec<Island<'a>>,
    index: &StringIndex,
    shared: &BTreeSet<u32>,
    placed: impl Fn(&RustFunction) -> bool,
    report: &mut String,
) -> Vec<(Island<'a>, bool)> {
    writeln!(
        report,
        "island\tleft\tright\tscore\tplacement\tcallers\tcallees\ttables\tstrings\tglobals"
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
            // A known module needs no learned group, and its name is not a cue.
            && !island.functions.values().any(|f| placed(f))
            && !island.functions.keys().any(|&id| index.excluded(id))
        {
            for (ordinal, &id) in island.functions.keys().enumerate() {
                if !shared.contains(&id) {
                    owner.insert(id, (i, ordinal));
                }
            }
        }
        groups.push(Group {
            members: vec![i],
            size,
            topic,
        });
    }
    let pairs = index.pairs(|id| owner.contains_key(&id));
    if pairs.overflow {
        eprintln!("island pair budget exceeded, using dependency groups");
        return islands.into_iter().map(|i| (i, false)).collect();
    }
    let (pair_model, placement_model) = models();
    let edges = placement::candidates(pairs, &owner, &groups, pair_model);
    let scores = edges
        .iter()
        .filter_map(|(&k, e)| {
            let score = placement::predict(placement_model, &e.input);
            (score >= THRESHOLD).then_some((k, score))
        })
        .collect();
    let leaders = placement::cluster(&mut groups, &scores);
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
                let key = (n.min(k), n.max(k));
                let edge = &edges[&key];
                let (a, b) = edge.pair;
                let [calls, targets, tables, strings, globals] = edge.counts;
                writeln!(report,"{root:08x}\t{a:08x}\t{b:08x}\t{:.5}\t{:.5}\t{calls}\t{targets}\t{tables}\t{strings}\t{globals}",edge.score,scores[&key]).unwrap();
            }
        }
        result.push((island, true));
    }
    result
}
