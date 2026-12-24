//! Learn whether a component merge will put related functions in one file.
#[path = "islands/corpus.rs"]
mod corpus;
#[path = "../src/ir/islands/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
#[allow(dead_code)]
mod mlp;
#[path = "../src/ir/islands/placement.rs"]
#[allow(dead_code)] // Only the exporter prints per-pair evidence.
mod placement;
use corpus::stream;
use placement::{Edge, Group, Key, Model, THRESHOLD};
use std::collections::BTreeMap;
use std::io::{self, Write};

struct Graph {
    members: Vec<Vec<u32>>,
    size: u32,
    edges: BTreeMap<Key, Edge>,
    // The fallback writer groups by role and reserves pages before moves.
    pages: Vec<usize>,
}
fn groups(members: &[Vec<u32>]) -> Vec<Group<'static>> {
    members
        .iter()
        .enumerate()
        .map(|(i, m)| Group {
            members: vec![i],
            size: m.len(),
            topic: None,
        })
        .collect()
}

fn dataset(seed: u32, count: usize, hard: bool, base: &features::Model) -> Vec<Graph> {
    let mut random = stream(seed);
    let mut result = Vec::new();
    for _ in 0..count {
        let (modules, size, pairs) = corpus::graph(&mut random, hard);
        let mut members: Vec<Vec<u32>> = Vec::new();
        // Generate indivisible call components. Some contain a helper from
        // a different module, so the best pair can be misleading.
        let mut free: Vec<_> = (0..modules * size).collect();
        let mut pages = vec![0; free.len()];
        let mut owner = BTreeMap::new();
        let mut roles = [0usize; 4];
        while !free.is_empty() {
            let first = free.swap_remove(random() as usize % free.len());
            let mut ids = vec![first];
            if random() % 100 < 35 {
                let extra = 1 + random() % 6;
                for _ in 0..extra {
                    if free.is_empty() {
                        break;
                    }
                    let k = if random() % 100 < if hard { 24 } else { 10 } {
                        random() as usize % free.len()
                    } else if let Some(k) = free.iter().position(|&i| i / size == first / size) {
                        k
                    } else {
                        break;
                    };
                    ids.push(free.swap_remove(k));
                }
            }
            let role = if ids.len() > 1 {
                3
            } else {
                random() as usize % 3
            };
            for (pos, &id) in ids.iter().enumerate() {
                owner.insert(id, (members.len(), pos));
                pages[id as usize] = role + 4 * (roles[role] / 32);
                roles[role] += 1;
            }
            members.push(ids);
        }
        let edges = placement::candidates(pairs, &owner, &groups(&members), base);
        result.push(Graph {
            members,
            size,
            edges,
            pages,
        });
    }
    result
}

#[derive(Default)]
struct Metrics {
    good: usize,
    bad: usize,
    lost: usize,
    removed: usize,
    possible: usize,
}
impl Metrics {
    fn precision(&self) -> f64 {
        self.good as f64 / (self.good + self.bad).max(1) as f64
    }
    // F0.5 on newly co-located functions. Charge lost good neighbours as
    // extra misses. Count all pairs, including those without direct evidence.
    fn quality(&self) -> f64 {
        5. * self.good as f64
            / (4 * (self.good + self.bad) + self.possible + self.lost).max(1) as f64
    }
    fn print(&self, label: &str) {
        eprintln!(
            "{label}\t{}\t{}\t{}\t{}\t{}\t{:.6}\t{:.6}",
            self.good,
            self.bad,
            self.lost,
            self.removed,
            self.possible,
            self.precision(),
            self.quality()
        );
    }
}

fn evaluate(graphs: &[Graph], model: Option<&Model>) -> Metrics {
    let mut m = Metrics::default();
    for graph in graphs {
        let mut g = groups(&graph.members);
        let scores = graph
            .edges
            .iter()
            .filter_map(|(&k, e)| {
                let (s, min) = match model {
                    Some(net) => (placement::predict(net, &e.input), THRESHOLD),
                    None => (e.score, features::MIN_SCORE),
                };
                (s >= min).then_some((k, s))
            })
            .collect();
        let roots = placement::cluster(&mut g, &scores);
        let mut files = graph.pages.clone();
        let n = files.len();
        for (i, ids) in graph.members.iter().enumerate() {
            if g[roots[i]].members.len() > 1 {
                for &id in ids {
                    files[id as usize] = n + roots[i];
                }
            }
        }
        for (i, &file) in files.iter().enumerate() {
            for (j, &other) in files[..i].iter().enumerate() {
                let old = graph.pages[i] == graph.pages[j];
                let same = i as u32 / graph.size == j as u32 / graph.size;
                m.possible += usize::from(!old && same);
                match (old, file == other, same) {
                    (false, true, true) => m.good += 1,
                    (false, true, false) => m.bad += 1,
                    (true, false, true) => m.lost += 1,
                    (true, false, false) => m.removed += 1,
                    _ => {}
                }
            }
        }
    }
    m
}

fn main() -> io::Result<()> {
    let mut base = features::Model::default();
    let bytes: &[u8; 728] = include_bytes!("../models/islands.bin");
    for (w, v) in base.parameters().zip(bytes.as_chunks::<4>().0) {
        *w = f32::from_le_bytes(*v);
    }
    let mut validation = dataset(0x643a0001, 24, false, &base);
    validation.extend(dataset(0x643a0002, 24, true, &base));
    let mut best = None;
    eprintln!(
        "iteration\tadded_same\tadded_other\tlost_same\tlost_other\tpossible\tprecision\tquality"
    );
    evaluate(&validation, None).print("baseline");
    for iteration in 1..=1000 {
        let seed = 0x5a000000 + 3 * iteration;
        let mut random = stream(seed);
        let mut net = Model::new(&mut random);
        let mut training = dataset(seed + 1, 4, false, &base);
        training.extend(dataset(seed + 2, 4, true, &base));
        let mut samples = Vec::new();
        for graph in &training {
            for (&(a, b), e) in &graph.edges {
                let (x, y) = (&graph.members[a], &graph.members[b]);
                let same = x
                    .iter()
                    .map(|&i| {
                        y.iter()
                            .filter(|&&j| i / graph.size == j / graph.size)
                            .count()
                    })
                    .sum::<usize>();
                samples.push((e.input, same, x.len() * y.len()));
            }
        }
        // Sample a cross-component label. A mixed merge is trained in
        // proportion to the fraction of true neighbours it would create.
        for _ in 0..8192 {
            let (x, positive, total) = &samples[random() as usize % samples.len()];
            net.update(x, usize::from(random() as usize % total < *positive));
        }
        let m = evaluate(&validation, Some(&net));
        m.print(&iteration.to_string());
        if m.precision() >= 0.90
            && m.good > m.lost
            && best.as_ref().is_none_or(|(q, _, _)| m.quality() > *q)
        {
            best = Some((m.quality(), iteration, net))
        }
    }
    let (_, winner, mut model) = best.expect("no eligible placement model");
    eprintln!("selected\t{winner}");
    for (label, seed, hard) in [
        ("ordinary", 0x753a0001, false),
        ("stress", 0x753a0002, true),
    ] {
        let graphs = dataset(seed, 64, hard, &base);
        evaluate(&graphs, None).print(&format!("{label}-baseline"));
        evaluate(&graphs, Some(&model)).print(label);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for w in model.parameters() {
        out.write_all(&w.to_le_bytes())?;
    }
    out.flush()
}
