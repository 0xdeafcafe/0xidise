//! Can a function's operation be read from its machine code? Labels are the
//! leading verb in open-source C function names. Whole projects are held out.
use super::{
    data::{self, Body},
    mlp,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

const VERBS: [(&str, &[&str]); 13] = [
    ("", &[]),
    ("get", &["get", "getter", "peek", "query"]),
    ("set", &["set", "put"]),
    ("init", &["init", "initialize", "setup"]),
    (
        "create",
        &["new", "create", "alloc", "malloc", "calloc", "dup", "clone"],
    ),
    (
        "destroy",
        &["free", "destroy", "delete", "dealloc", "cleanup", "release"],
    ),
    ("reset", &["reset", "clear", "zero"]),
    ("read", &["read", "load", "fetch", "parse"]),
    ("write", &["write", "store", "emit", "print"]),
    (
        "predicate",
        &["is", "has", "can", "valid", "check", "verify"],
    ),
    ("compare", &["cmp", "compare", "equal", "equals"]),
    ("copy", &["copy", "memcpy", "move"]),
    (
        "hash",
        &[
            "hash", "crc", "crc32", "adler32", "xxh32", "xxh64", "digest",
        ],
    ),
];
const DIM: usize = 8192 * 2 + 48;

fn verb(name: &str) -> usize {
    let mut spaced = String::new();
    let mut lower = false;
    for c in name.chars() {
        if c.is_ascii_uppercase() && lower {
            spaced.push('_');
        }
        lower = c.is_ascii_lowercase();
        spaced.push(c.to_ascii_lowercase());
    }
    let found: BTreeSet<_> = spaced
        .split('_')
        .filter_map(|t| VERBS.iter().position(|(_, words)| words.contains(&t)))
        .collect();
    // Two different verbs give no single answer. Leave those out entirely.
    match found.len() {
        0 => 0,
        1 => *found.first().unwrap(),
        _ => usize::MAX,
    }
}

struct Row {
    project: String,
    label: usize,
    x: Vec<(usize, f32)>,
}

fn rows(roots: &[&Path]) -> Result<Vec<Row>, String> {
    let mut out = vec![];
    for root in roots {
        let mut maps: Vec<_> = fs::read_dir(root)
            .map_err(|e| e.to_string())?
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "map"))
            .collect();
        maps.sort();
        for map in maps {
            let (graph, bodies) = data::image(&map.with_extension("elf"))?;
            let project = map.file_name().unwrap().to_string_lossy();
            let project = project.rsplitn(3, '.').last().unwrap().to_owned();
            for line in fs::read_to_string(&map).map_err(|e| e.to_string())?.lines() {
                let Some((head, name)) = line.split_once(":(.text.") else {
                    continue;
                };
                let address = head.split_whitespace().next().unwrap_or("");
                let Ok(address) = u32::from_str_radix(address, 16) else {
                    continue;
                };
                let Ok(i) = graph.ids.binary_search(&address) else {
                    continue;
                };
                let label = verb(name.trim_end_matches(')'));
                if data::eligible(&bodies[i]) && label != usize::MAX {
                    out.push(Row {
                        project: project.clone(),
                        label,
                        x: encode(&bodies[i]),
                    });
                }
            }
        }
    }
    Ok(out)
}

fn encode(b: &Body) -> Vec<(usize, f32)> {
    let local = b.local.iter().map(|&(i, x)| (i as usize, x));
    let peers = b.peers.iter().map(|&(i, x)| (8192 + i as usize, x * 0.5));
    let stats = b.stats.iter().enumerate().map(|(i, &x)| (16384 + i, x));
    local.chain(peers).chain(stats).collect()
}

struct Net(Vec<[f32; VERBS.len()]>, [f32; VERBS.len()]);

impl Net {
    fn scores(&self, x: &[(usize, f32)]) -> [f32; VERBS.len()] {
        let mut s = self.1;
        for &(i, v) in x {
            for (s, w) in s.iter_mut().zip(&self.0[i]) {
                *s += v * w;
            }
        }
        let peak = s.iter().copied().fold(f32::MIN, f32::max);
        let e = s.map(|v| (v - peak).exp());
        let sum: f32 = e.iter().sum();
        e.map(|v| v / sum)
    }
    fn train(rows: &[&Row], steps: usize, seed: u32) -> Self {
        let mut net = Net(vec![[0.; VERBS.len()]; DIM], [0.; VERBS.len()]);
        let mut random = mlp::generator(seed);
        for step in 0..steps {
            let row = rows[random() as usize % rows.len()];
            let rate = 0.5 * (1. - step as f32 / steps as f32) + 0.005;
            let mut g = net.scores(&row.x);
            g[row.label] -= 1.;
            for &(i, v) in &row.x {
                for (w, g) in net.0[i].iter_mut().zip(g) {
                    *w -= rate * (g * v + 2e-6 * *w);
                }
            }
            for (b, g) in net.1.iter_mut().zip(g) {
                *b -= rate * 0.1 * g;
            }
        }
        net
    }
}

/// Repeat with a share of the training projects to see whether more would help.
pub fn study(roots: &[&Path]) -> Result<(), String> {
    let rows = rows(roots)?;
    for share in [4, 2, 1] {
        println!("one training project in {share}");
        measure(&rows, share)?;
    }
    Ok(())
}

fn measure(rows: &[Row], share: usize) -> Result<(), String> {
    let mut sizes = BTreeMap::<&str, usize>::new();
    for r in rows {
        *sizes.entry(&r.project).or_default() += 1;
    }
    let mut names: Vec<_> = sizes.keys().copied().collect();
    names.sort_by_key(|n| std::cmp::Reverse(sizes[n]));
    const FOLDS: usize = 8;
    let fold = |p: &str| names.iter().position(|n| *n == p).unwrap() % FOLDS;
    let order = |p: &str| names.iter().position(|n| *n == p).unwrap() / FOLDS;
    let results: Vec<Vec<(usize, usize, f32)>> = std::thread::scope(|s| {
        let jobs: Vec<_> = (0..FOLDS)
            .map(|k| {
                let (fold, order) = (&fold, &order);
                s.spawn(move || {
                    let train: Vec<_> = rows
                        .iter()
                        .filter(|r| {
                            fold(&r.project) != k
                                && (fold(&r.project) + order(&r.project)).is_multiple_of(share)
                        })
                        .collect();
                    let net = Net::train(&train, 1_000_000, 0x7a3d_1101 + k as u32);
                    rows.iter()
                        .filter(|r| fold(&r.project) == k)
                        .map(|r| {
                            let p = net.scores(&r.x);
                            let best = (1..VERBS.len())
                                .max_by(|&a, &b| p[a].total_cmp(&p[b]))
                                .unwrap();
                            (r.label, best, p[best])
                        })
                        .collect()
                })
            })
            .collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    });
    let all: Vec<_> = results.into_iter().flatten().collect();
    let positive = all.iter().filter(|r| r.0 != 0).count();
    println!(
        "projects={} functions={} with a verb={positive}",
        names.len(),
        all.len()
    );
    // Which verb, given that the name has one? Ignores the cutoff.
    let top = all.iter().filter(|r| r.0 != 0 && r.0 == r.1).count();
    println!("verb chosen correctly={:.3}", top as f64 / positive as f64);
    println!("cutoff\tnamed\tright\tprecision\trecall");
    for cut in [0.3, 0.5, 0.7, 0.8, 0.9, 0.95, 0.98] {
        let named: Vec<_> = all.iter().filter(|r| r.2 >= cut).collect();
        let right = named.iter().filter(|r| r.0 == r.1).count();
        println!(
            "{cut}\t{}\t{right}\t{:.3}\t{:.3}",
            named.len(),
            right as f64 / named.len().max(1) as f64,
            right as f64 / positive as f64
        );
    }
    println!("verb\ttotal\tnamed@0.8\tright");
    for (i, (name, _)) in VERBS.iter().enumerate().skip(1) {
        let total = all.iter().filter(|r| r.0 == i).count();
        let named = all.iter().filter(|r| r.1 == i && r.2 >= 0.8).count();
        let right = all
            .iter()
            .filter(|r| r.1 == i && r.2 >= 0.8 && r.0 == i)
            .count();
        println!("{name}\t{total}\t{named}\t{right}");
    }
    Ok(())
}
