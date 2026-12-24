//! The same graph and scorer consume stripped code and export reports.
//! Addresses are join keys only. No distance, input order or spelling features.
use super::mlp::Mlp;
use std::collections::{BTreeMap as Map, BTreeSet as Set};

pub type Model = Mlp<16, 2, 24>;
#[derive(Default)]
pub struct Node {
    pub calls: Set<u32>,
    pub data: Map<u32, bool>,
}
pub type Nodes = Map<u32, Node>;

pub struct Edge {
    pub a: usize,
    pub b: usize,
    pub x: [f32; 16],
}
pub struct Graph {
    pub ids: Vec<u32>,
    pub edges: Vec<Edge>,
    pub users: Map<u32, Vec<(usize, bool)>>,
}
const LIMIT: usize = 16;

#[derive(Default)]
struct Evidence {
    callers: usize,
    callees: usize,
    data: usize,
    writes: usize,
    exchange: usize,
    rarity: f32,
}

impl Graph {
    pub fn from(nodes: &Nodes) -> Result<Self, String> {
        let ids: Vec<_> = nodes.keys().copied().collect();
        let index: Map<_, _> = ids.iter().enumerate().map(|(i, &addr)| (addr, i)).collect();
        let mut incoming = vec![Vec::new(); ids.len()];
        let mut outgoing = incoming.clone();
        let mut users = Map::<_, Vec<_>>::new();
        let mut links = Map::<_, Evidence>::new();
        for (i, n) in nodes.values().enumerate() {
            for c in &n.calls {
                if let Some(&j) = index.get(c)
                    && i != j
                {
                    incoming[j].push(i);
                    outgoing[i].push(j);
                }
            }
            for (&addr, &write) in &n.data {
                users.entry(addr).or_default().push((i, write));
            }
        }
        let mut pair = |a: usize,
                        b: usize,
                        kind: usize,
                        degree: usize,
                        wa: bool,
                        wb: bool|
         -> Result<(), String> {
            if links.len() >= 500_000 {
                return Err("group edge budget exceeded".into());
            }
            let e = links.entry((a.min(b), a.max(b))).or_default();
            match kind {
                1 => e.callers += 1,
                2 => e.callees += 1,
                3 => {
                    e.data += 1;
                    e.writes += usize::from(wa || wb);
                    e.exchange += usize::from(wa != wb);
                }
                _ => return Ok(()),
            }
            e.rarity += 1. / degree as f32;
            Ok(())
        };
        for (i, targets) in outgoing.iter().enumerate() {
            for &j in targets {
                if incoming[j].len() <= LIMIT {
                    pair(i, j, 0, 1, false, false)?;
                }
            }
        }
        for (kind, lists) in [(1, &outgoing), (2, &incoming)] {
            for list in lists.iter().filter(|l| l.len() <= LIMIT) {
                for (i, &a) in list.iter().enumerate() {
                    for &b in &list[..i] {
                        pair(a, b, kind, list.len(), false, false)?;
                    }
                }
            }
        }
        for list in users.values().filter(|l| l.len() <= LIMIT) {
            for (i, &(a, wa)) in list.iter().enumerate() {
                for &(b, wb) in &list[..i] {
                    pair(a, b, 3, list.len(), wa, wb)?;
                }
            }
        }
        let norm = |n: usize| (n as f32).ln_1p() / 4.;
        let overlap = |n: usize, a: usize, b: usize| n as f32 / (a + b - n).max(1) as f32;
        let edges = links
            .into_iter()
            .map(|((a, b), e)| {
                let (ai, bi) = (incoming[a].len(), incoming[b].len());
                let (ao, bo) = (outgoing[a].len(), outgoing[b].len());
                let (ad, bd) = (nodes[&ids[a]].data.len(), nodes[&ids[b]].data.len());
                let mut fan = 0.;
                let mut direct = 0.;
                for (i, j) in [(a, b), (b, a)] {
                    if outgoing[i].binary_search(&j).is_ok() {
                        direct += 1.;
                        fan += 1. / incoming[j].len() as f32;
                    }
                }
                Edge {
                    a,
                    b,
                    x: [
                        direct,
                        fan,
                        norm(e.callers),
                        norm(e.callees),
                        norm(e.data),
                        norm(e.writes),
                        norm(e.exchange),
                        e.rarity.ln_1p(),
                        overlap(e.callers, ai, bi),
                        overlap(e.callees, ao, bo),
                        overlap(e.data, ad, bd),
                        norm(ai.min(bi)),
                        norm(ai.max(bi)),
                        norm(ao.min(bo)),
                        norm(ao.max(bo)),
                        norm(ad + bd),
                    ],
                }
            })
            .collect();
        Ok(Self { ids, edges, users })
    }
    pub fn scores(&self, model: &Model) -> Vec<f32> {
        self.edges
            .iter()
            .map(|e| {
                let [no, yes] = model.forward(&e.x).1;
                1. / (1. + (no - yes).exp())
            })
            .collect()
    }
    pub fn groups(&self, scores: &[f32], threshold: f32) -> Vec<usize> {
        assert_eq!(self.edges.len(), scores.len());
        let mut adj = vec![vec![]; self.ids.len()];
        for (edge, &score) in self.edges.iter().zip(scores) {
            if score >= threshold {
                adj[edge.a].push(edge.b);
                adj[edge.b].push(edge.a);
            }
        }
        let mut group = vec![usize::MAX; adj.len()];
        for i in 0..adj.len() {
            if group[i] != usize::MAX {
                continue;
            }
            group[i] = i;
            let mut todo = vec![i];
            while let Some(j) = todo.pop() {
                for &k in &adj[j] {
                    if group[k] == usize::MAX {
                        group[k] = i;
                        todo.push(k);
                    }
                }
            }
        }
        group
    }
}

// One observed writer group is a hypothesis, never an aliasing guarantee.
pub fn owner(users: &[(usize, bool)], group: &[usize]) -> Option<usize> {
    let mut writers = users.iter().filter(|(_, w)| *w).map(|&(i, _)| group[i]);
    let first = writers.next()?;
    writers.all(|g| g == first).then_some(first)
}

// Merge mutually preferred neighbours when their total edge weight
// exceeds the degree-based expectation. Recompute after each round.
impl Graph {
    pub fn communities(&self, scores: &[f32], resolution: f32, power: usize) -> Vec<usize> {
        assert_eq!(self.edges.len(), scores.len());
        let n = self.ids.len();
        let mut group: Vec<_> = (0..n).collect();
        let mut degree = vec![0f64; n];
        let weights: Vec<_> = self
            .edges
            .iter()
            .zip(scores)
            .map(|(e, &s)| {
                let w = f64::from(s).powi(power as i32);
                degree[e.a] += w;
                degree[e.b] += w;
                w
            })
            .collect();
        let total: f64 = degree.iter().sum();
        if total == 0. {
            return group;
        }
        for _ in 0..64 {
            let mut between = Map::new();
            for (e, &w) in self.edges.iter().zip(&weights) {
                let (a, b) = (group[e.a], group[e.b]);
                if a != b {
                    *between.entry((a.min(b), a.max(b))).or_insert(0.) += w;
                }
            }
            let mut best: Vec<_> = (0..n).map(|i| (i, 0.)).collect();
            for ((a, b), weight) in between {
                let gain = weight - f64::from(resolution) * degree[a] * degree[b] / total;
                if gain > best[a].1 {
                    best[a] = (b, gain)
                }
                if gain > best[b].1 {
                    best[b] = (a, gain)
                }
            }
            let mut changed = false;
            for (a, &(b, _)) in best.iter().enumerate() {
                if a < b && best[b].0 == a {
                    degree[a] += degree[b];
                    group[b] = a;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
            for i in 0..n {
                group[i] = group[group[i]];
            }
        }
        group
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_weak_bridge_does_not_join_dense_neighbourhoods() {
        let mut nodes = Nodes::new();
        for i in 0..7 {
            nodes.entry(i).or_default();
        }
        for (i, j) in [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)] {
            nodes.get_mut(&i).unwrap().calls.insert(j);
        }
        let g = Graph::from(&nodes).unwrap();
        let weights = g
            .edges
            .iter()
            .map(|e| if e.a < 3 && e.b >= 3 { 0.01 } else { 1. })
            .collect::<Vec<_>>();
        assert_eq!(g.communities(&weights, 1., 1), [0, 0, 0, 3, 3, 3, 6]);
        assert_eq!(g.groups(&weights, 0.), [0, 0, 0, 0, 0, 0, 6]);
    }
    #[test]
    fn owner_requires_a_writer_and_agreement() {
        let g = [0, 0, 2];
        assert_eq!(owner(&[(0, false)], &g), None);
        assert_eq!(owner(&[(0, true), (1, true), (2, false)], &g), Some(0));
        assert_eq!(owner(&[(0, true), (2, true)], &g), None);
    }
    #[test]
    fn common_utilities_do_not_make_a_clique() {
        let mut nodes = Nodes::new();
        nodes.entry(0).or_default();
        for i in 1..=17 {
            let n = nodes.entry(i).or_default();
            n.calls.insert(0);
            n.data.insert(100, false);
        }
        assert!(Graph::from(&nodes).unwrap().edges.is_empty());
    }
}
