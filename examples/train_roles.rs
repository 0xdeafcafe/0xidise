//! train_roles TRAIN.tsv VALIDATION.tsv TEST.tsv CHECKPOINT_DIR > roles-v3.bin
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

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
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
