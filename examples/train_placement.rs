//! Continue the saved placement network. Validate one frozen challenger before writing weights to stdout.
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
// The graph stream keys used by the earlier pairwise trainer were 0x51..0x53.
// Never reuse them as a blind test for this experiment.
const RANDOM: u32 = 0x9100_0000;
const PANEL: u32 = 0x91ff_0000;
const VALIDATION: u32 = 0x9200_0000;
const ORDINARY: u32 = 0x9300_0000;
const STRESS: u32 = 0x9300_0001;
const ROUNDS: u32 = 96;
const DIRECTIONS: usize = 16;
type Weights = [u8; 728];

fn mixed(seed: u32, each: usize, base: &Model) -> Vec<Graph> {
    let mut graphs = dataset(seed, each, false, base);
    graphs.extend(dataset(seed + 1, each, true, base));
    graphs
}

// The deployed cutoff and clustering make the true loss discontinuous.
// A conservative precision target steers training while the hard gate below
// remains independent. Never buy precision by discarding most good moves.
fn objective(m: &Metrics, start: &Metrics) -> f64 {
    if m.good <= m.lost || 4 * m.good < 3 * start.good {
        return f64::NEG_INFINITY;
    }
    m.quality() - 2.0 * (0.91 - m.precision()).max(0.)
}

fn qualifies(candidate: &Metrics, start: &Metrics) -> bool {
    candidate.precision() >= 0.90
        && candidate.good > candidate.lost
        && candidate.quality() > start.quality()
}

// Probe opposite steps around the same weights. Vary the logit difference
// directly, then try feature changes in one hidden unit or the whole network.
fn probes(
    weights: &Weights,
    direction: usize,
    scale: f32,
    random: &mut impl FnMut() -> u32,
) -> [Weights; 2] {
    let mut a = decode(weights);
    let mut b = decode(weights);
    let unit = random() as usize % 12;
    let mut noise = || 2. * (random() as f32 / u32::MAX as f32) - 1.;
    let head: [f32; 13] = std::array::from_fn(|_| noise());
    for (i, (x, y)) in a.parameters().zip(b.parameters()).enumerate() {
        // Parameter order: 12x12 inputs, 12 biases, two 12-wide outputs, two offsets.
        let delta = if direction == 0 {
            match i {
                180 => -0.10,
                181 => 0.10,
                _ => 0.,
            }
        } else if i >= 156 {
            let j = i - 156;
            let coefficient = if j >= 24 { head[12] } else { head[j % 12] };
            let sign = if j < 12 || j == 24 { -1. } else { 1. };
            sign * coefficient * 0.055
        } else if direction <= 2 {
            0.
        } else if direction <= 5 {
            if i / 12 == unit || i == 144 + unit {
                noise() * 0.18
            } else {
                0.
            }
        } else {
            noise() * 0.04
        };
        *x += scale * delta;
        *y -= scale * delta;
    }
    [snapshot(&mut a), snapshot(&mut b)]
}

fn proposals(
    incumbent: &Weights,
    graphs: &[Graph],
    scale: f32,
    random: &mut impl FnMut() -> u32,
) -> impl Iterator<Item = Weights> {
    let reference = evaluate(graphs, &decode(incumbent));
    let score = objective(&reference, &reference);
    let mut viable = Vec::new();
    for direction in 0..DIRECTIONS {
        for weights in probes(incumbent, direction, scale, random) {
            let next = objective(&evaluate(graphs, &decode(&weights)), &reference);
            if next > score {
                viable.push((next, weights));
            }
        }
    }
    viable.sort_by(|a, b| b.0.total_cmp(&a.0));
    viable.into_iter().take(4).map(|(_, weights)| weights)
}

fn train(base: &Model, dir: Option<&std::path::Path>) -> io::Result<(u32, Weights)> {
    // This is a second TRAINING sample. It is reused to compare proposals.
    let panel = mixed(PANEL, 128, base);
    let start = evaluate(&panel, &decode(START));
    let mut score = objective(&start, &start);
    let mut weights = *START;
    let mut best = 0;
    let mut random = stream(RANDOM);
    start.print("0");
    for round in 1..=ROUNDS {
        let fresh = mixed(RANDOM + 2 * round, 8, base);
        // Fixed schedule, independent of validation and test scores.
        let scale = [1., 0.5, 0.25][((round - 1) / (ROUNDS / 3)) as usize];
        let incumbent = weights;
        let mut improved = None;
        for candidate in proposals(&incumbent, &fresh, scale, &mut random) {
            let metrics = evaluate(&panel, &decode(&candidate));
            let next = objective(&metrics, &start);
            if next > score
                && metrics.quality() >= start.quality()
                && metrics.precision() >= start.precision()
            {
                weights = candidate;
                score = next;
                best = round;
                improved = Some(metrics);
            }
        }
        if let Some(metrics) = improved {
            metrics.print(&round.to_string());
        }
        if let Some(dir) = dir {
            std::fs::write(dir.join(format!("{round:07}.bin")), weights)?;
        }
    }
    Ok((best, weights))
}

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
    eprintln!(
        "round\tadded_same\tadded_other\tlost_same\tlost_other\tpossible\tprecision\tquality"
    );
    let (round, candidate) = train(&base, dir.as_deref())?;
    // One comparison after search. No validation feedback or checkpoint sweep.
    let validation = mixed(VALIDATION, 64, &base);
    let initial = evaluate(&validation, &decode(START));
    let challenger = evaluate(&validation, &decode(&candidate));
    initial.print("validation-start");
    challenger.print("validation-candidate");
    let (step, weights) = if qualifies(&challenger, &initial) {
        (round, candidate)
    } else {
        (0, *START)
    };
    eprintln!("selected\t{step}");
    report(&base, &weights);
    io::stdout().lock().write_all(&weights)
}

// Validation is finished. These labels cannot affect checkpoint selection.
fn report(base: &Model, weights: &[u8; 728]) {
    for (name, seed, hard) in [("ordinary", ORDINARY, false), ("stress", STRESS, true)] {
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
    #[test]
    fn protected_streams_never_supply_probes() {
        let mut keys = std::collections::BTreeSet::from([RANDOM]);
        for round in 1..=ROUNDS {
            for key in [RANDOM + 2 * round, RANDOM + 2 * round + 1] {
                assert!(keys.insert(key));
            }
        }
        for key in [
            PANEL,
            PANEL + 1,
            VALIDATION,
            VALIDATION + 1,
            ORDINARY,
            STRESS,
        ] {
            assert!(keys.insert(key));
        }
    }

    #[test]
    fn probes_are_paired_and_reproducible() {
        let mut rng = stream(RANDOM);
        let mut replay = stream(RANDOM);
        for direction in 0..DIRECTIONS {
            let [a, b] = probes(START, direction, 0.5, &mut rng);
            assert_eq!([a, b], probes(START, direction, 0.5, &mut replay));
            assert_ne!(a, b);
            for ((x, y), z) in decode(&a)
                .parameters()
                .zip(decode(&b).parameters())
                .zip(decode(START).parameters())
            {
                assert!(((*x + *y) * 0.5 - *z).abs() <= f32::EPSILON * z.abs().max(1.));
            }
        }
    }

    #[test]
    fn precision_alone_cannot_win() {
        let metrics = |good, bad, lost| Metrics {
            good,
            bad,
            lost,
            possible: 100,
            ..Metrics::default()
        };
        let start = metrics(60, 12, 10);
        let collapse = metrics(10, 0, 1);
        assert!(objective(&collapse, &start).is_infinite());
        assert!(!qualifies(&collapse, &start));
        assert!(!qualifies(&start, &start));
        assert!(!qualifies(&metrics(88, 11, 0), &start));
        assert!(!qualifies(&metrics(95, 0, 95), &start));
        assert!(qualifies(&metrics(81, 9, 10), &start));
    }
}
