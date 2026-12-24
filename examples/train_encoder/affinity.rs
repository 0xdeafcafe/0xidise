//! Candidate edges for functions separated by the call/data graph.
//! The inverted index is local to one stripped image. No labels enter here.
use super::{
    data::{Body, eligible},
    graph::{Edge, Graph},
};
use std::collections::BTreeMap as Map;

fn keys(b: &Body) -> impl Iterator<Item = u32> + '_ {
    let shapes = b
        .local
        .iter()
        .filter(|(k, _)| *k >= 2048)
        .map(|&(k, _)| u32::from(k));
    let values = b.cues.iter().enumerate().flat_map(|(i, cues)| {
        cues.iter()
            .map(move |&v| ((i as u32 + 1) << 16) | u32::from(v))
    });
    shapes.chain(values)
}

// Add only mutual neighbours, with at most six extra edges per body.
// A tied cut cannot be settled by choosing whichever address comes first.
fn strongest(mut scores: Vec<(usize, f32)>) -> Map<usize, f32> {
    scores.sort_unstable_by(|a, b| b.1.total_cmp(&a.1));
    let cut = scores.get(6).map_or(0., |p| p.1);
    scores.into_iter().take_while(|p| p.1 > cut).collect()
}

pub fn extend(graph: &Graph, bodies: &[Body]) -> (Graph, Vec<f32>) {
    let mut index: Map<u32, Vec<usize>> = Map::new();
    for (i, b) in bodies.iter().enumerate().filter(|(_, b)| eligible(b)) {
        for k in keys(b) {
            index.entry(k).or_default().push(i)
        }
    }
    let limit = (bodies.len() / 8).clamp(4, 64);
    index.retain(|_, ids| (2..=limit).contains(&ids.len()));
    let mut mass = vec![0f32; bodies.len()];
    for ids in index.values() {
        for &i in ids {
            mass[i] += 1. / ids.len() as f32
        }
    }
    let components = graph.groups(&vec![1.; graph.edges.len()], 0.);
    let mut neighbours = Vec::with_capacity(bodies.len());
    for (i, b) in bodies.iter().enumerate() {
        let mut overlap = Map::<usize, (u32, f32)>::new();
        if mass[i] > 0. {
            for ids in keys(b).filter_map(|k| index.get(&k)) {
                for &j in ids {
                    if components[i] != components[j] {
                        let (count, weight) = overlap.entry(j).or_default();
                        *count += 1;
                        *weight += 1. / ids.len() as f32;
                    }
                }
            }
        }
        let candidates = overlap
            .into_iter()
            .filter(|(_, (n, _))| *n >= 2)
            .map(|(j, (_, v))| (j, v / (mass[i] * mass[j]).sqrt()))
            .collect();
        neighbours.push(strongest(candidates));
    }
    let mut edges: Vec<_> = graph
        .edges
        .iter()
        .map(|e| Edge {
            a: e.a,
            b: e.b,
            x: e.x,
        })
        .collect();
    let mut scores = vec![1.; edges.len()];
    for (a, row) in neighbours.iter().enumerate() {
        for (&b, &s) in row.range(a + 1..) {
            if neighbours[b].contains_key(&a) {
                edges.push(Edge { a, b, x: [0.; 16] });
                scores.push(s.min(1.));
            }
        }
    }
    (
        Graph {
            ids: graph.ids.clone(),
            edges,
            users: Map::new(),
        },
        scores,
    )
}

pub fn counts(units: &[Option<usize>], groups: &[usize]) -> (u64, u64, u64) {
    let (h, g, t, _) = crate::score::pair_counts(
        units.iter().enumerate().filter_map(|(i, &u)| Some((i, u?))),
        groups,
    );
    (h, g, t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet as Set;
    #[test]
    fn no_address_tiebreak_at_capacity() {
        assert!(strongest((0..7).map(|i| (i, 0.5)).collect()).is_empty());
    }
    #[test]
    fn counts_ignore_unknown_labels() {
        assert_eq!(
            counts(&[Some(0), Some(1), None, Some(0)], &[1, 1, 1, 1]),
            (1, 3, 1)
        );
    }
    #[test]
    fn distinct_cue_families_do_not_collide() {
        let b = Body {
            signature: Default::default(),
            cues: [Set::from([2048]), Set::from([2048])],
            local: vec![(2048, 1.)],
            peers: vec![],
            histogram: vec![],
            stats: [1.; crate::features::WIDTH],
        };
        assert_eq!(keys(&b).collect::<Set<_>>().len(), 3);
    }
}
