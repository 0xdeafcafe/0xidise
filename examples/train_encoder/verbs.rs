//! Can a function's operation be read from its machine code? Labels are the
//! leading verb in open-source C function names. Whole projects are held out.
use super::{data, facts, mlp, stripped};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};

const VERBS: [(&str, &[&str]); 17] = [
    ("", &[]),
    ("get", &["get", "getter", "peek", "query"]),
    ("set", &["set", "put", "assign"]),
    (
        "init",
        &[
            "init",
            "initialize",
            "initialise",
            "setup",
            "prepare",
            "construct",
            "reinit",
        ],
    ),
    (
        "create",
        &[
            "new", "create", "alloc", "malloc", "calloc", "dup", "clone", "make", "build",
            "allocate",
        ],
    ),
    (
        "destroy",
        &[
            "free",
            "destroy",
            "delete",
            "del",
            "dealloc",
            "cleanup",
            "release",
            "done",
            "finish",
            "fini",
            "finalize",
            "finalise",
            "close",
            "unload",
            "shutdown",
            "term",
            "terminate",
            "dispose",
            "deinit",
            "uninit",
            "unref",
            "teardown",
            "destruct",
            "destructor",
            "dtor",
        ],
    ),
    ("reset", &["reset", "clear", "zero", "rewind", "flush"]),
    ("read", &["read", "load", "fetch", "parse", "scan"]),
    ("write", &["write", "store", "emit", "save", "output"]),
    (
        "print",
        &["print", "printf", "dump", "show", "display", "usage", "log"],
    ),
    (
        "predicate",
        &["is", "has", "can", "valid", "check", "verify", "validate"],
    ),
    ("compare", &["cmp", "compare", "equal", "equals", "eq"]),
    ("copy", &["copy", "memcpy", "move", "cpy"]),
    (
        "hash",
        &[
            "hash", "crc", "crc32", "adler32", "xxh32", "xxh64", "digest", "checksum",
        ],
    ),
    ("find", &["find", "lookup", "search", "locate"]),
    ("add", &["add", "insert", "append", "push", "enqueue"]),
    (
        "remove",
        &["remove", "pop", "unlink", "dequeue", "detach", "erase"],
    ),
];
// Unambiguous when run together with the next word, as in `cleanupdb`.
const PREFIXES: [&str; 20] = [
    "free", "cleanup", "init", "create", "destroy", "delete", "reset", "read", "write", "alloc",
    "print", "copy", "load", "close", "parse", "clear", "find", "remove", "insert", "append",
];
const ENDINGS: [&str; 12] = [
    "er", "or", "ed", "ing", "able", "y", "s", "ial", "ze", "right", "form", "ion",
];

fn token(t: &str) -> Option<usize> {
    let listed = |t: &str| VERBS.iter().position(|(_, words)| words.contains(&t));
    listed(t).or_else(|| {
        let verb = PREFIXES.iter().find(|p| t.starts_with(**p))?;
        let rest = &t[verb.len()..];
        (!ENDINGS.iter().any(|e| rest.starts_with(e)))
            .then(|| listed(verb))
            .flatten()
    })
}
// Instruction bags, then facts about the function, its callees and callers.
const OWN: usize = 8192 * 2 + 48;
const DIM: usize = OWN + 3 * facts::SPACE;
const HIDDEN: usize = 48;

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
    let found: BTreeSet<_> = spaced.split('_').filter_map(token).collect();
    // Two different verbs give no single answer. Leave those out entirely.
    match found.len() {
        0 => 0,
        1 => *found.first().unwrap(),
        _ => usize::MAX,
    }
}

struct Row {
    name: String,
    project: String,
    optimised: bool,
    label: usize,
    x: Vec<(u32, f32)>,
}

fn unit(ids: impl IntoIterator<Item = u32>, base: usize) -> Vec<(u32, f32)> {
    let mut counts = BTreeMap::<u32, f32>::new();
    for id in ids {
        *counts.entry(id).or_default() += 1.;
    }
    for v in counts.values_mut() {
        *v = v.sqrt();
    }
    let norm = counts.values().map(|v| v * v).sum::<f32>().sqrt().max(1e-6);
    counts
        .into_iter()
        .map(|(i, v)| (base as u32 + i, v / norm))
        .collect()
}

// Function names label the rows. They never reach the inputs.
fn image(map: &Path) -> Result<Vec<Row>, String> {
    let bytes = fs::read(map.with_extension("elf")).map_err(|e| e.to_string())?;
    let (graph, bodies) = data::from_bytes(&bytes)?;
    let strings = facts::Image::new(&bytes)?;
    let mut known = BTreeMap::new();
    let input = stripped::read_with(&bytes, |address, code| {
        known.insert(address, facts::read(address, code, &strings));
    })?;
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    for (&from, node) in &input.nodes {
        for &to in &node.calls {
            callers.entry(to).or_default().push(from);
        }
    }
    let name = map.file_name().unwrap().to_string_lossy();
    let mut parts = name.rsplitn(3, '.');
    let optimised = parts.nth(1) == Some("2");
    let project = parts.next().unwrap_or("").to_owned();
    let mut out = vec![];
    for line in fs::read_to_string(map).map_err(|e| e.to_string())?.lines() {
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
        if !data::eligible(&bodies[i]) || label == usize::MAX {
            continue;
        }
        let b = &bodies[i];
        let near = |ids: &mut dyn Iterator<Item = &u32>| -> Vec<u32> {
            ids.filter(|&&id| id != address)
                .take(24)
                .filter_map(|id| known.get(id))
                .flatten()
                .copied()
                .collect()
        };
        let mut x: Vec<_> = b.local.iter().map(|&(i, v)| (u32::from(i), v)).collect();
        x.extend(b.peers.iter().map(|&(i, v)| (8192 + u32::from(i), v)));
        x.extend(
            b.stats
                .iter()
                .enumerate()
                .map(|(i, &v)| (16384 + i as u32, v)),
        );
        x.extend(unit(known[&address].iter().copied(), OWN));
        let callees = near(&mut input.nodes[&address].calls.iter());
        x.extend(unit(callees, OWN + facts::SPACE));
        let used = near(&mut callers.get(&address).into_iter().flatten());
        x.extend(unit(used, OWN + 2 * facts::SPACE));
        out.push(Row {
            name: name.trim_end_matches(')').to_owned(),
            project: project.clone(),
            optimised,
            label,
            x,
        });
    }
    Ok(out)
}

fn rows(roots: &[&Path]) -> Result<Vec<Row>, String> {
    let mut maps = vec![];
    for root in roots {
        for entry in fs::read_dir(root).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            if path.extension().is_some_and(|e| e == "map") {
                maps.push(path);
            }
        }
    }
    maps.sort();
    let next = AtomicUsize::new(0);
    let mut parts: Vec<_> = std::thread::scope(|s| {
        let jobs: Vec<_> = (0..8)
            .map(|_| {
                s.spawn(|| {
                    let mut out = vec![];
                    while let Some(map) = maps.get(next.fetch_add(1, Relaxed)) {
                        match image(map) {
                            Ok(rows) => out.push((map, rows)),
                            Err(e) => eprintln!("skipped {}: {e}", map.display()),
                        }
                    }
                    out
                })
            })
            .collect();
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    parts.sort_by_key(|p| p.0);
    Ok(parts.into_iter().flat_map(|p| p.1).collect())
}

fn setting(name: &str, default: f32) -> f32 {
    std::env::var(name).map_or(default, |v| v.parse().unwrap())
}

type Logits = [f32; VERBS.len()];

/// Sparse inputs into one ReLU layer. Adagrad, since most inputs are rare.
struct Net {
    first: Vec<[f32; HIDDEN]>,
    seen: Vec<[f32; HIDDEN]>,
    last: [[f32; HIDDEN + 1]; VERBS.len()],
    seen_last: [[f32; HIDDEN + 1]; VERBS.len()],
}

impl Net {
    fn new(random: &mut impl FnMut() -> u32) -> Self {
        let mut weight = |scale: f32| (random() as f32 / u32::MAX as f32 - 0.5) * scale;
        Self {
            first: (0..DIM)
                .map(|_| std::array::from_fn(|_| weight(0.2)))
                .collect(),
            seen: vec![[1e-2; HIDDEN]; DIM],
            last: std::array::from_fn(|_| std::array::from_fn(|_| weight(0.2))),
            seen_last: [[1e-2; HIDDEN + 1]; VERBS.len()],
        }
    }

    fn forward(&self, x: &[(u32, f32)]) -> ([f32; HIDDEN], Logits) {
        let mut h = [0.; HIDDEN];
        for &(i, v) in x {
            for (h, w) in h.iter_mut().zip(&self.first[i as usize]) {
                *h += v * w;
            }
        }
        let h = h.map(|v| v.max(0.));
        let s: Logits = std::array::from_fn(|k| {
            let row = &self.last[k];
            h.iter().zip(row).map(|(a, b)| a * b).sum::<f32>() + row[HIDDEN]
        });
        let peak = s.iter().copied().fold(f32::MIN, f32::max);
        let e = s.map(|v| (v - peak).exp());
        let sum: f32 = e.iter().sum();
        (h, e.map(|v| v / sum))
    }

    fn step(&mut self, x: &[(u32, f32)], label: usize, rate: f32, decay: f32) {
        let (h, mut g) = self.forward(x);
        g[label] -= 1.;
        let mut back = [0.; HIDDEN];
        for (k, g) in g.into_iter().enumerate() {
            for j in 0..=HIDDEN {
                let input = if j < HIDDEN { h[j] } else { 1. };
                if j < HIDDEN {
                    back[j] += g * self.last[k][j];
                }
                let d = g * input;
                self.seen_last[k][j] += d * d;
                self.last[k][j] -= rate * d / self.seen_last[k][j].sqrt();
            }
        }
        for (b, h) in back.iter_mut().zip(h) {
            if h <= 0. {
                *b = 0.;
            }
        }
        for &(i, v) in x {
            let (w, seen) = (&mut self.first[i as usize], &mut self.seen[i as usize]);
            for j in 0..HIDDEN {
                let d = back[j] * v + decay * w[j];
                seen[j] += d * d;
                w[j] -= rate * d / seen[j].sqrt();
            }
        }
    }

    fn train(rows: &[&Row], seed: u32) -> Self {
        let mut random = mlp::generator(seed);
        let mut net = Self::new(&mut random);
        let steps = (rows.len() as f32 * setting("EPOCHS", 6.)) as usize;
        let keep = (setting("KEEP", 0.7) * u32::MAX as f32) as u32;
        let decay = setting("DECAY", 1e-3);
        let base = setting("RATE", 0.03);
        for step in 0..steps {
            let row = rows[random() as usize % rows.len()];
            // Drop inputs so that no single cue decides alone.
            let x: Vec<_> = row.x.iter().copied().filter(|_| random() < keep).collect();
            let rate = base * (1. - step as f32 / steps as f32) + 0.001;
            net.step(&x, row.label, rate, decay);
        }
        net
    }
}

#[derive(Clone, Copy)]
struct Guess<'a> {
    name: &'a str,
    project: &'a str,
    fold: usize,
    optimised: bool,
    label: usize,
    verb: usize,
    score: f32,
}

// The lowest cutoff that reaches a precision, measured on other projects.
fn cutoff(guesses: &[Guess<'_>], precision: f64) -> f32 {
    let mut sorted: Vec<_> = guesses
        .iter()
        .map(|g| (g.score, g.label == g.verb))
        .collect();
    sorted.sort_by(|a, b| b.0.total_cmp(&a.0));
    let (mut right, mut best) = (0, f32::INFINITY);
    for (n, (score, ok)) in sorted.into_iter().enumerate() {
        right += usize::from(ok);
        if n >= 30 && right as f64 / (n + 1) as f64 >= precision {
            best = score;
        }
    }
    best
}

/// Cross-validate over whole projects. With `FRESH` set, train on `roots` and
/// score only projects found there instead.
pub fn study(roots: &[&Path]) -> Result<(), String> {
    let mut rows = rows(roots)?;
    let old: BTreeSet<_> = rows.iter().map(|r| r.project.clone()).collect();
    if let Some(fresh) = std::env::var_os("FRESH") {
        let mut new = self::rows(&[Path::new(&fresh)])?;
        new.retain(|r| !old.contains(&r.project));
        rows.extend(new);
    }
    // Vendored copies must not sit on both sides of a split. Ignore the graph
    // neighbourhood here, since a copy can have different callers.
    let mut seen = BTreeSet::new();
    let before = rows.len();
    rows.retain(|r| {
        let body: Vec<_> = r.x.iter().filter(|(i, _)| *i < 8192).collect();
        seen.insert(
            body.iter()
                .map(|(i, v)| (*i, v.to_bits()))
                .collect::<Vec<_>>(),
        )
    });
    println!("dropped {} repeated bodies", before - rows.len());
    let mut sizes = BTreeMap::<&str, usize>::new();
    for r in &rows {
        *sizes.entry(&r.project).or_default() += 1;
    }
    let mut names: Vec<_> = sizes.keys().copied().collect();
    names.sort_by_key(|n| std::cmp::Reverse(sizes[n]));
    const FOLDS: usize = 5;
    // The last fold is only ever scored, by networks trained on all the others.
    let held = old.len() < names.len();
    let jobs_needed = FOLDS + usize::from(held);
    let folds: BTreeMap<_, _> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (*n, if old.contains(*n) { i % FOLDS } else { FOLDS }))
        .collect();
    let guesses: Vec<Guess> = std::thread::scope(|s| {
        let jobs: Vec<_> = (0..jobs_needed)
            .map(|k| {
                let (rows, folds) = (&rows, &folds);
                s.spawn(move || {
                    let inside = |r: &&Row| folds[r.project.as_str()] == k;
                    let train: Vec<_> = rows
                        .iter()
                        .filter(|r| !inside(r) && folds[r.project.as_str()] != FOLDS)
                        .collect();
                    let nets: Vec<_> = (0..setting("NETS", 2.) as u32)
                        .map(|n| Net::train(&train, 0x7a3d_1101 + k as u32 + n * 7919))
                        .collect();
                    fn same(
                        f: impl for<'a> Fn(&'a Row) -> Guess<'a>,
                    ) -> impl for<'a> Fn(&'a Row) -> Guess<'a> {
                        f
                    }
                    let guess = same(|r| {
                        let mut p = [0.; VERBS.len()];
                        for net in &nets {
                            for (p, v) in p.iter_mut().zip(net.forward(&r.x).1) {
                                *p += v / nets.len() as f32;
                            }
                        }
                        let verb = (1..VERBS.len())
                            .max_by(|&a, &b| p[a].total_cmp(&p[b]))
                            .unwrap();
                        Guess {
                            name: &r.name,
                            project: &r.project,
                            fold: k,
                            optimised: r.optimised,
                            label: r.label,
                            verb,
                            score: p[verb],
                        }
                    });
                    rows.iter()
                        .filter(inside)
                        .map(|r| guess(r))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    println!("projects={} functions={}", names.len(), rows.len());
    if let Ok(path) = std::env::var("WORST") {
        let mut wrong: Vec<_> = guesses.iter().filter(|g| g.optimised).collect();
        wrong.sort_by(|a, b| b.score.total_cmp(&a.score));
        let line = |g: &&Guess<'_>| {
            let actual = VERBS[g.label].0;
            format!(
                "{:.3}\t{}\t{actual}\t{}\t{}\n",
                g.score, VERBS[g.verb].0, g.project, g.name
            )
        };
        fs::write(path, wrong.iter().map(line).collect::<String>()).map_err(|e| e.to_string())?;
    }
    println!("build\ttarget\tverbs\tnamed\tright\tprecision\trecall");
    if held {
        for target in [0.6, 0.7, 0.8, 0.9] {
            let of = |fresh: bool| -> Vec<_> {
                let wanted = |g: &Guess<'_>| g.optimised && (g.fold == FOLDS) == fresh;
                guesses.iter().copied().filter(wanted).collect()
            };
            let (tuned, fresh) = (of(false), of(true));
            let cut = cutoff(&tuned, target);
            let verbs = fresh.iter().filter(|g| g.label != 0).count();
            let named = fresh.iter().filter(|g| g.score >= cut).count();
            let right = fresh
                .iter()
                .filter(|g| g.score >= cut && g.label == g.verb)
                .count();
            println!(
                "fresh projects\tcutoff={cut:.3}\ttarget={target}\tfunctions={}\tverbs={verbs}\tnamed={named}\tright={right}\tprecision={:.3}",
                fresh.len(),
                right as f64 / named.max(1) as f64
            );
        }
        return Ok(());
    }
    for optimised in [false, true] {
        let part: Vec<_> = guesses
            .iter()
            .copied()
            .filter(|g| g.optimised == optimised)
            .collect();
        let positive = part.iter().filter(|g| g.label != 0).count();
        let build = if optimised { "O2" } else { "O0" };
        let top = part.iter().filter(|g| g.label == g.verb).count();
        println!(
            "{build}\tverb chosen correctly {:.3}",
            top as f64 / positive as f64
        );
        for target in [0.6, 0.7, 0.8, 0.9] {
            let mut named: Vec<&Guess> = vec![];
            for k in 0..FOLDS {
                let other: Vec<_> = part.iter().copied().filter(|g| g.fold != k).collect();
                let cut = cutoff(&other, target);
                named.extend(part.iter().filter(|g| g.fold == k && g.score >= cut));
            }
            let right = named.iter().filter(|g| g.label == g.verb).count();
            println!(
                "{build}\t{target}\t{positive}\t{}\t{right}\t{:.3}\t{:.3}",
                named.len(),
                right as f64 / named.len().max(1) as f64,
                right as f64 / positive as f64
            );
            if optimised && target == 0.8 {
                for (i, (name, _)) in VERBS.iter().enumerate().skip(1) {
                    let total = part.iter().filter(|g| g.label == i).count();
                    let mine = named.iter().filter(|g| g.verb == i);
                    let (n, ok) =
                        mine.fold((0, 0), |(n, ok), g| (n + 1, ok + usize::from(g.label == i)));
                    println!("  {name}\t{total}\t{n}\t{ok}");
                }
            }
        }
    }
    Ok(())
}
