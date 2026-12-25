//! train_roles TRAIN.tsv VALIDATION.tsv TEST.tsv CHECKPOINT_DIR > roles-v3.bin
//! train_roles --counted CORPUS_DIR CHECKPOINT_DIR > candidate.bin
//! The second form reads the tables from `role_corpus --registry` and keeps
//! what the previous weights, `train_roles/teacher.bin`, already knew.
#[allow(dead_code)]
#[path = "../src/ir/naming/features.rs"]
mod features;
#[allow(dead_code)]
#[path = "../src/mlp.rs"]
mod mlp;
#[path = "train_roles/families.rs"]
mod patterns;
use features::{
    Feature::{self, *},
    *,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Write},
    path::Path,
};

const STEPS: usize = 10_000_000;
const INTERVAL: usize = 250_000;
type Rows = BTreeMap<u32, usize>;
fn input(bits: u32) -> [f32; WIDTH] {
    std::array::from_fn(|i| f32::from(bits & (1 << i) != 0))
}
fn read(path: &str) -> Rows {
    let mut rows = Rows::new();
    for line in fs::read_to_string(path).unwrap().lines() {
        let (role, names) = line.split_once('\t').unwrap();
        let label = ROLES
            .iter()
            .position(|&s| s == role)
            .expect("unknown label");
        let bits = names.split(',').fold(0, |bits, name| {
            bits | 1
                << NAMES
                    .iter()
                    .position(|&s| s == name)
                    .expect("unknown feature")
        });
        assert!(rows.insert(bits, label).is_none(), "duplicate vector");
    }
    assert!(!rows.is_empty());
    rows
}

fn synthetic() -> Rows {
    let more: &[&[&[Feature]]] = &[
        &[
            &[FloatArithmetic],
            &[FloatArithmetic, Square],
            &[FloatCompare],
            &[FloatConvert],
            &[FloatArithmetic, FloatCompare],
            &[FloatArithmetic, FloatConvert],
            &[FloatArithmetic, FloatCompare, Square],
        ],
        &[&[DivideBy]],
        &[&[LowMask, Indexed, Scaled]],
        &[
            &[CopyFrom, Deref],
            &[CopyFrom, Displaced],
            &[CopyFrom, Deref, Displaced],
        ],
        &[
            &[CopyTo, Deref],
            &[CopyTo, Displaced],
            &[CopyTo, Deref, Displaced],
        ],
    ];
    let mut rows = Rows::new();
    let mut seeds = Vec::new();
    let mut add = |bits: u32, label: usize| {
        for noise in 0..64 {
            let mut mask = bits;
            for (i, f) in [Compared, ZeroTest, Narrow, Passed, Stored, Forwarded]
                .iter()
                .enumerate()
            {
                if noise & (1 << i) != 0 {
                    mask |= 1 << *f as usize;
                }
            }
            rows.entry(mask).or_insert(label);
        }
    };
    for (label, family) in patterns::families().iter().chain(more).enumerate() {
        for pattern in *family {
            let bits = pattern.iter().fold(0, |b, &f| b | 1 << f as usize);
            add(bits, label);
            if label != 0 {
                seeds.push((bits, label));
            }
        }
    }
    // Mixed uses are negatives unless already explained by a positive seed.
    for &(x, a) in &seeds {
        for &(y, b) in &seeds {
            if a < b {
                add(x | y, 0);
            }
        }
    }
    rows
}

// Allocate a whole observation to exactly one synthetic split.
fn bucket(bits: u32) -> u32 {
    bits.wrapping_mul(0x9e3779b9)
        .rotate_left(11)
        .wrapping_mul(0x85ebca6b)
        % 10
}

fn warm_start() -> Structural {
    assert_eq!(ROLES[..LABELS.len()], LABELS);
    let mut net = Structural::default();
    let (weights, tail) = include_bytes!("../models/roles-v2.bin").as_chunks::<4>();
    assert!(tail.is_empty());
    let mut old = weights.iter().copied().map(f32::from_le_bytes);
    let offsets = 32 * (WIDTH + 1 + ROLES.len());
    for (i, p) in net.parameters().enumerate() {
        if (i < 32 * WIDTH && i % WIDTH < INPUTS)
            || (32 * WIDTH..32 * (WIDTH + 1 + LABELS.len())).contains(&i)
            || (offsets..offsets + LABELS.len()).contains(&i)
        {
            *p = old.next().unwrap();
        } else if i >= offsets {
            *p = -4.;
        }
    }
    assert!(old.next().is_none());
    net
}
fn serialize(net: &mut Structural) -> Vec<u8> {
    net.parameters()
        .flat_map(|x| {
            assert!(x.is_finite());
            x.to_le_bytes()
        })
        .collect()
}

fn evaluate(name: &str, net: &Structural, rows: &Rows) -> f64 {
    let (mut correct, mut wrong, mut missed) = (0, 0, 0);
    for (&bits, &label) in rows {
        let guess = classify(net, &input(bits));
        correct += usize::from(guess != 0 && guess == label);
        wrong += usize::from(guess != 0 && guess != label);
        missed += usize::from(label != 0 && guess != label);
    }
    let score = (5 * correct) as f64 / (5 * correct + 4 * wrong + missed).max(1) as f64;
    eprintln!(
        "{name} n={} correct={correct} wrong={wrong} missed={missed} F0.5={score:.6}",
        rows.len()
    );
    score
}

/// Features, label, then the number of project families that agree.
type Votes = Vec<(u32, usize, f64)>;

fn counted(path: &Path) -> Votes {
    let text = fs::read_to_string(path).unwrap();
    text.lines()
        .map(|line| {
            let column: Vec<_> = line.split('\t').collect();
            let [role, names, _, families] = column.as_slice() else {
                panic!("expected four columns")
            };
            let at = |list: &[&str], s: &str| list.iter().position(|&x| x == s).unwrap();
            let bits = names.split(',').fold(0, |b, n| b | 1 << at(&NAMES, n));
            (bits, at(&ROLES, role), families.parse().unwrap())
        })
        .collect()
}

#[derive(Default, Clone, Copy)]
struct Tally {
    correct: f64,
    wrong: f64,
    abstained: f64,
}

impl Tally {
    fn score(self) -> f64 {
        5. * self.correct / (5. * self.correct + 5. * self.wrong + self.abstained).max(1.)
    }
}

fn tally(rows: &Votes, guess: impl Fn(u32) -> usize) -> [Tally; ROLES.len()] {
    let mut out = [Tally::default(); ROLES.len()];
    for &(bits, label, weight) in rows {
        let t = &mut out[label];
        match guess(bits) {
            0 => t.abstained += weight,
            g if g == label => t.correct += weight,
            _ => t.wrong += weight,
        }
    }
    out
}

// Every role counts equally, however common it is.
fn macro_score(tallies: &[Tally]) -> f64 {
    let seen: Vec<_> = tallies
        .iter()
        .filter(|t| t.correct + t.wrong + t.abstained > 0.)
        .collect();
    seen.iter().map(|t| t.score()).sum::<f64>() / seen.len().max(1) as f64
}

fn report(name: &str, tallies: &[Tally]) {
    let sum = |f: fn(&Tally) -> f64| tallies.iter().map(f).sum::<f64>();
    eprintln!(
        "{name}\tmacro={:.4}\tcorrect={}\twrong={}\tabstained={}",
        macro_score(tallies),
        sum(|t| t.correct),
        sum(|t| t.wrong),
        sum(|t| t.abstained)
    );
}

fn train_counted(corpus: &Path, out: &Path) -> io::Result<()> {
    fs::create_dir_all(out)?;
    let train = counted(&corpus.join("train.tsv"));
    let validation = counted(&corpus.join("validation.tsv"));
    let known: BTreeSet<_> = train.iter().chain(&validation).map(|r| r.0).collect();
    let mut groups = vec![Vec::new(); ROLES.len()];
    let (mut valid, mut holdout) = (Rows::new(), Rows::new());
    for (bits, label) in synthetic() {
        match bucket(bits) {
            _ if known.contains(&bits) => {}
            0 => drop(holdout.insert(bits, label)),
            1 => drop(valid.insert(bits, label)),
            _ => groups[label].push(input(bits)),
        }
    }
    // Draw a role evenly, then a pattern by how many projects support it.
    let mut real = vec![Vec::new(); ROLES.len()];
    for &(bits, label, weight) in &train {
        let total = real[label].last().map_or(0., |&(_, t)| t) + weight;
        real[label].push((input(bits), total));
    }
    real.retain(|rows| !rows.is_empty());
    let label_of: Vec<_> = {
        let present: BTreeSet<_> = train.iter().map(|r| r.1).collect();
        present.into_iter().collect()
    };

    let mut teacher = Structural::default();
    let weights = include_bytes!("train_roles/teacher.bin").as_chunks::<4>().0;
    for (p, w) in teacher.parameters().zip(weights) {
        *p = f32::from_le_bytes(*w);
    }
    // The commonest training label for a pattern is the ceiling for exact
    // matches: no network over these inputs can use anything more.
    let mut votes = BTreeMap::<u32, BTreeMap<usize, f64>>::new();
    for &(bits, label, weight) in &train {
        *votes.entry(bits).or_default().entry(label).or_default() += weight;
    }
    let lookup = |bits: u32| {
        votes.get(&bits).map_or(0, |v| {
            *v.iter().max_by(|a, b| a.1.total_cmp(b.1)).unwrap().0
        })
    };

    // Rust syntax never shows most combinations a binary produces. Replay the
    // previous model's confident answers there so new data can't erase them.
    let mut replay = vec![Vec::new(); ROLES.len()];
    let mut retained = Vec::new();
    let mut random = mlp::generator(0x51f0_aa27);
    let mut visited = BTreeSet::new();
    while visited.len() < 400_000 {
        let size = 1 + random() as usize % 8;
        let bits = (0..size).fold(0, |b, _| b | 1 << (random() as usize % WIDTH));
        if !visited.insert(bits) || known.contains(&bits) {
            continue;
        }
        let label = classify(&teacher, &input(bits));
        match bucket(bits) {
            0 => {}
            1 => retained.push((bits, label)),
            _ => replay[label].push(input(bits)),
        }
    }
    let kept = |net: &Structural| {
        let total = retained.iter().filter(|r| r.1 != 0).count();
        let same = retained
            .iter()
            .filter(|r| r.1 != 0 && classify(net, &input(r.0)) == r.1)
            .count();
        same as f64 / total as f64
    };
    let seeds: Vec<u32> = (1..=8)
        .map(|n| 0xa566_71c3 ^ (n * 0x9e37_79b9_u32 >> 3))
        .collect();
    let runs: Vec<_> = std::thread::scope(|scope| {
        let workers: Vec<_> = seeds
            .iter()
            .map(|&seed| {
                let (groups, real, label_of) = (&groups, &real, &label_of);
                let (replay, kept) = (&replay, &kept);
                let (validation, valid) = (&validation, &valid);
                scope.spawn(move || {
                    let mut net = warm_start();
                    let mut random = mlp::generator(seed);
                    let mut best: Option<(f64, usize, Vec<u8>)> = None;
                    let mut trace = String::new();
                    for step in 0..=2 * STEPS {
                        if step % INTERVAL == 0 {
                            let a = macro_score(&tally(validation, |b| classify(&net, &input(b))));
                            let rows: Votes = valid.iter().map(|(&b, &l)| (b, l, 1.)).collect();
                            let positive = |b| classify(&net, &input(b));
                            let b = macro_score(&tally(&rows, positive));
                            let c = kept(&net);
                            trace += &format!("{step}\t{a:.6}\t{b:.6}\t{c:.6}\n");
                            if best.as_ref().is_none_or(|(s, _, _)| a + b + c > *s) {
                                best = Some((a + b + c, step, serialize(&mut net)));
                            }
                        }
                        let rate = 0.0002 + 0.0098 * (1. - step as f32 / (2 * STEPS) as f32);
                        if step % 3 == 0 {
                            let role = random() as usize % real.len();
                            let rows = &real[role];
                            let at =
                                f64::from(random()) / f64::from(u32::MAX) * rows.last().unwrap().1;
                            let i = rows.partition_point(|r| r.1 < at).min(rows.len() - 1);
                            net.update_with_rate(&rows[i].0, label_of[role], rate);
                        } else {
                            let groups = if step % 3 == 1 { groups } else { replay };
                            let label = if step % 4 == 1 {
                                0
                            } else {
                                random() as usize % groups.len()
                            };
                            let rows = &groups[label];
                            net.update_with_rate(
                                &rows[random() as usize % rows.len()],
                                label,
                                rate,
                            );
                        }
                    }
                    (seed, trace, best.unwrap())
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    for (seed, trace, (score, step, bytes)) in &runs {
        fs::write(out.join(format!("{seed:08x}.tsv")), trace)?;
        fs::write(out.join(format!("{seed:08x}.bin")), bytes)?;
        eprintln!("seed {seed:08x} step={step} validation={score:.6}");
    }
    let (_, _, (_, _, bytes)) = runs.iter().max_by(|a, b| a.2.0.total_cmp(&b.2.0)).unwrap();
    let mut net = Structural::default();
    for (p, w) in net.parameters().zip(bytes.as_chunks::<4>().0) {
        *p = f32::from_le_bytes(*w);
    }
    let test = counted(&corpus.join("test.tsv"));
    let novel: Votes = test
        .iter()
        .copied()
        .filter(|r| !known.contains(&r.0))
        .collect();
    for (set, rows) in [("test", &test), ("test unseen patterns", &novel)] {
        report(
            &format!("{set}: teacher"),
            &tally(rows, |b| classify(&teacher, &input(b))),
        );
        report(&format!("{set}: lookup"), &tally(rows, lookup));
        report(
            &format!("{set}: trained"),
            &tally(rows, |b| classify(&net, &input(b))),
        );
    }
    eprintln!("kept {:.4} of the teacher's confident answers", kept(&net));
    let old = tally(&test, |b| classify(&teacher, &input(b)));
    let new = tally(&test, |b| classify(&net, &input(b)));
    for (i, (a, b)) in old.iter().zip(&new).enumerate().skip(1) {
        eprintln!(
            "{}\tteacher {}/{}/{}\ttrained {}/{}/{}",
            ROLES[i], a.correct, a.wrong, a.abstained, b.correct, b.wrong, b.abstained
        );
    }
    for (name, model) in [("teacher", &teacher), ("trained", &net)] {
        eprintln!("{name}");
        evaluate("synthetic test", model, &holdout);
    }
    io::stdout().lock().write_all(bytes)
}

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [mode, corpus, out] = args.as_slice()
        && mode == "--counted"
    {
        return train_counted(Path::new(corpus), Path::new(out));
    }
    let [train, validation, test, out] = args.as_slice() else {
        panic!("expected TRAIN VALIDATION TEST CHECKPOINT_DIR")
    };
    let out = Path::new(out);
    fs::create_dir_all(out)?;
    let train = read(train);
    let validation = read(validation);
    let mut seen: BTreeSet<_> = train.keys().copied().collect();
    let mut groups = vec![Vec::new(); ROLES.len()];
    let (mut valid, mut holdout) = (Rows::new(), Rows::new());
    for (bits, label) in synthetic() {
        if train.contains_key(&bits) || validation.contains_key(&bits) {
            continue;
        }
        match bucket(bits) {
            0 => {
                holdout.insert(bits, label);
            }
            1 => {
                valid.insert(bits, label);
            }
            _ => {
                groups[label].push((input(bits), label));
                seen.insert(bits);
            }
        }
    }
    let real: Vec<_> = train
        .iter()
        .map(|(&bits, &label)| (input(bits), label))
        .collect();
    let novel = |rows: &Rows| {
        rows.clone()
            .into_iter()
            .filter(|(k, _)| !seen.contains(k))
            .collect::<Rows>()
    };
    let validation = novel(&validation);
    assert!(!validation.is_empty() && groups.iter().all(|g| !g.is_empty()));
    eprintln!(
        "train Rust={} total={} synthetic by label={:?}",
        real.len(),
        seen.len(),
        groups.iter().map(Vec::len).collect::<Vec<_>>()
    );
    let mut net = warm_start();
    let mut random = mlp::generator(0xa566_71c3);
    let mut best = None;
    for step in 0..=STEPS {
        if step % INTERVAL == 0 {
            eprintln!("step {step}");
            let score = evaluate("synthetic validation", &net, &valid)
                + evaluate("Rust validation unseen", &net, &validation);
            let bytes = serialize(&mut net);
            fs::write(out.join(format!("{step}.bin")), &bytes)?;
            if best.as_ref().is_none_or(|(s, _, _)| score > *s) {
                best = Some((score, step, bytes));
            }
        }
        if step == STEPS {
            break;
        }
        let group = if step % 10 == 0 {
            &real
        } else if step % 4 == 0 {
            &groups[0]
        } else {
            &groups[random() as usize % groups.len()]
        };
        let (x, label) = &group[random() as usize % group.len()];
        net.update_with_rate(
            x,
            *label,
            0.0005 + 0.0095 * (1. - step as f32 / STEPS as f32),
        );
    }
    let (_, step, bytes) = best.unwrap();
    eprintln!("selected step {step}");
    for (p, w) in net.parameters().zip(bytes.as_chunks::<4>().0) {
        *p = f32::from_le_bytes(*w);
    }
    let test = read(test);
    let mut unseen = novel(&test);
    unseen.retain(|bits, _| !validation.contains_key(bits) && !valid.contains_key(bits));
    for (name, model) in [("warm start", &warm_start()), ("selected", &net)] {
        eprintln!("{name}");
        evaluate("synthetic test", model, &holdout);
        evaluate("Rust test", model, &test);
        evaluate("Rust test unseen", model, &unseen);
    }
    io::stdout().lock().write_all(&bytes)
}

#[test]
fn legacy_logits_survive_expansion() {
    let mut old = Model::default();
    for (p, w) in old
        .parameters()
        .zip(include_bytes!("../models/roles-v2.bin").as_chunks::<4>().0)
    {
        *p = f32::from_le_bytes(*w);
    }
    let expanded = warm_start();
    for bits in [0, 1, 7, 0xdeadbeef] {
        let x = input(bits);
        assert_eq!(
            old.forward(x[..INPUTS].try_into().unwrap()).1,
            expanded.forward(&x).1[..LABELS.len()]
        );
    }
}
