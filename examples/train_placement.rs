//! Continue the saved placement network. Stdout holds the best validation checkpoint.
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
use std::path::PathBuf;

struct Graph {
    members: Vec<Vec<u32>>,
    size: u32,
    edges: BTreeMap<Key, Edge>,
    // The fallback writer groups by role and reserves pages before moves.
    pages: Vec<usize>,
    bytes: Vec<usize>,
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
    for index in 0..count {
        let (modules, size, pairs) = corpus::graph(&mut random, hard);
        let mut members: Vec<Vec<u32>> = Vec::new();
        // Generate indivisible call components. Some contain a helper from
        // a different module, so the best pair can be misleading.
        let mut free: Vec<_> = (0..modules * size).collect();
        let mut pages = vec![0; free.len()];
        let mut owner = BTreeMap::new();
        let mut roles = vec![0; free.len()];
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
                roles[id as usize] = role;
            }
            members.push(ids);
        }
        // Alternate interleaved addresses with module runs. IDs only control
        // ordering and labels. The network never sees an address or module ID.
        let mut order: Vec<_> = (0..pages.len()).collect();
        if index % 2 == 0 {
            for i in (1..order.len()).rev() {
                order.swap(i, random() as usize % (i + 1));
            }
        }
        let bytes: Vec<_> = (0..pages.len())
            .map(|_| 256 + random() as usize % 4096)
            .collect();
        let mut buckets = [Page::default(); 4];
        for id in order {
            let role = roles[id];
            pages[id] = role + 4 * buckets[role].push(bytes[id]);
        }
        let edges = placement::candidates(pairs, &owner, &groups(&members), base);
        result.push(Graph {
            members,
            size,
            edges,
            pages,
            bytes,
        });
    }
    result
}

#[derive(Clone, Copy, Default)]
struct Page {
    number: usize,
    count: usize,
    bytes: usize,
}
impl Page {
    fn push(&mut self, bytes: usize) -> usize {
        if self.count >= 32 || self.bytes >= 48 * 1024 {
            self.number += 1;
            self.count = 0;
            self.bytes = 0;
        }
        self.count += 1;
        self.bytes += bytes;
        self.number
    }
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

fn evaluate(graphs: &[Graph], model: &Model) -> Metrics {
    let mut m = Metrics::default();
    for graph in graphs {
        let mut g = groups(&graph.members);
        let scores = graph
            .edges
            .iter()
            .filter_map(|(&k, e)| {
                let s = placement::predict(model, &e.input);
                (s >= THRESHOLD).then_some((k, s))
            })
            .collect();
        placement::cluster(&mut g, &scores);
        let mut files = graph.pages.clone();
        let n = files.len();
        for (root, group) in g.iter().enumerate() {
            if group.members.len() < 2 {
                continue;
            }
            let mut ids = group
                .members
                .iter()
                .flat_map(|&i| graph.members[i].iter().copied())
                .collect::<Vec<_>>();
            ids.sort_unstable();
            let mut page = Page::default();
            for id in ids {
                let i = id as usize;
                files[i] = 4 * n + root * placement::LIMIT + page.push(graph.bytes[i]);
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

fn decode(bytes: &[u8; 728]) -> Model {
    let mut model = Model::default();
    for (w, v) in model.parameters().zip(bytes.as_chunks::<4>().0) {
        *w = f32::from_le_bytes(*v);
    }
    model
}
fn snapshot(model: &mut Model) -> [u8; 728] {
    let mut bytes = [0; 728];
    for (dst, w) in bytes
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(model.parameters())
    {
        *dst = w.to_le_bytes();
    }
    bytes
}

const START: &[u8; 728] = include_bytes!("../models/placement.bin");
const INTERVAL: usize = 1000;

fn checkpoint(bytes: Vec<u8>) -> io::Result<[u8; 728]> {
    let weights: [u8; 728] = bytes
        .try_into()
        .map_err(|_| io::Error::other("expected 728 bytes of placement weights"))?;
    if !weights
        .as_chunks::<4>()
        .0
        .iter()
        .all(|w| f32::from_le_bytes(*w).is_finite())
    {
        return Err(io::Error::other("non-finite checkpoint"));
    }
    Ok(weights)
}

fn main() -> io::Result<()> {
    let base = decode(include_bytes!("../models/islands.bin"));
    let dir = match std::env::args_os().skip(1).collect::<Vec<_>>().as_slice() {
        [] => None,
        [flag, path] if flag == "--checkpoints" => {
            let dir = PathBuf::from(path);
            std::fs::create_dir(&dir)?;
            Some(dir)
        }
        [flag, path] if flag == "--evaluate" => {
            let weights = checkpoint(std::fs::read(path)?)?;
            report(&base, &weights);
            return Ok(());
        }
        _ => {
            return Err(io::Error::other(
                "expected --checkpoints NEW_DIRECTORY or --evaluate FILE",
            ));
        }
    };
    let mut net = decode(START);
    let mut random = stream(0x51000000);
    let mut validation = dataset(0x52000001, 64, false, &base);
    validation.extend(dataset(0x52000002, 64, true, &base));
    eprintln!(
        "updates\tadded_same\tadded_other\tlost_same\tlost_other\tpossible\tprecision\tquality"
    );
    let initial = evaluate(&validation, &net);
    initial.print("0");
    let mut best = (initial.quality(), 0, *START);
    for batch in 1..=1000 {
        let seed = 0x51000000 + 2 * batch;
        let mut training = dataset(seed, 8, false, &base);
        training.extend(dataset(seed + 1, 8, true, &base));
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
        for _ in 0..INTERVAL {
            let (x, positive, total) = &samples[random() as usize % samples.len()];
            net.update_with_rate(x, usize::from(random() as usize % total < *positive), 0.0015);
        }
        let step = batch as usize * INTERVAL;
        let current = evaluate(&validation, &net);
        current.print(&step.to_string());
        if let Some(dir) = &dir {
            std::fs::write(dir.join(format!("{step:07}.bin")), snapshot(&mut net))?;
        }
        if current.precision() >= 0.90 && current.good > current.lost && current.quality() > best.0
        {
            best = (current.quality(), step, snapshot(&mut net));
        }
        if step >= 100_000 && step - best.1 >= 50_000 {
            break;
        }
    }
    let (_, step, weights) = best;
    eprintln!("selected\t{step}");
    report(&base, &weights);
    io::stdout().lock().write_all(&weights)
}

// Validation is finished. These labels cannot affect checkpoint selection.
fn report(base: &Model, weights: &[u8; 728]) {
    for (name, seed, hard) in [
        ("ordinary", 0x53000001, false),
        ("stress", 0x53000002, true),
    ] {
        let graphs = dataset(seed, 128, hard, base);
        evaluate(&graphs, &decode(START)).print(&format!("{name}-start"));
        evaluate(&graphs, &decode(weights)).print(name);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_checkpoint_roundtrip() {
        assert_eq!(&snapshot(&mut decode(START)), START);
        assert!(checkpoint(vec![0; 727]).is_err());
        let mut bad = *START;
        bad[..4].copy_from_slice(&f32::NAN.to_le_bytes());
        assert!(checkpoint(bad.to_vec()).is_err());
    }
    #[test]
    fn files_split_before_the_next_member() {
        let mut page = Page::default();
        for _ in 0..32 {
            assert_eq!(page.push(1), 0);
        }
        assert_eq!(page.push(48 * 1024), 1);
        assert_eq!(page.push(1), 2);
    }
}
