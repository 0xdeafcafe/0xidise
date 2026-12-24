//! Synthetic-only reference run. Use proposal_study --scalar for the bundled checkpoint.
//! The labels describe the synthetic source expressions before assembly.
#[path = "../src/mlp.rs"]
#[allow(dead_code)]
pub(crate) mod mlp;
#[path = "../src/binary/proposals.rs"]
#[allow(dead_code)]
pub(crate) mod proposals;

use iced_x86::{Decoder, DecoderOptions};
use proposals::{Features, Model, features, predict};
use std::io::{self, Write};

type Row = (Features, usize);

// Each source primitive has an arity, a result count, and two encodings.
// Test programs compose a distinct family of spill/reload expressions with
// alternate memory widths, arithmetic, comparison and register choices.
const PARTS: &[(i32, i32, [&[u8]; 2])] = &[
    (0, 1, [&[0xd9, 0x00], &[0xdd, 0x47, 0x18]]), // float constant from memory
    (0, 1, [&[0xd9, 0xe8], &[0xdb, 0x45, 0xf8]]),
    (0, 1, [&[0xd9, 0xee], &[0xdf, 0x43, 0x04]]),
    (1, 2, [&[0xd9, 0xc0], &[0xd9, 0xc0]]),
    (2, 3, [&[0xd9, 0xc1], &[0xd9, 0xc1]]),
    (1, 0, [&[0xd9, 0x18], &[0xdd, 0x5f, 0x10]]),
    (1, 0, [&[0xdd, 0xd8], &[0xdb, 0x5d, 0xf0]]),
    (2, 1, [&[0xdd, 0xd9], &[0xdd, 0xd9]]),
    (1, 1, [&[0xd9, 0x10], &[0xdd, 0x55, 0xfc]]),
    (2, 2, [&[0xdd, 0xd1], &[0xdd, 0xd1]]),
    (1, 1, [&[0xd8, 0x08], &[0xdc, 0x63, 0x08]]),
    (2, 2, [&[0xd8, 0xc1], &[0xdc, 0xc9]]),
    (2, 1, [&[0xde, 0xc9], &[0xde, 0xe9]]),
    (2, 1, [&[0xde, 0xc1], &[0xde, 0xf9]]),
    (1, 0, [&[0xd8, 0x18], &[0xdc, 0x5b, 0x08]]),
    (2, 1, [&[0xd8, 0xd9], &[0xdd, 0xe9]]),
    (2, 0, [&[0xde, 0xd9], &[0xda, 0xe9]]),
    (2, 2, [&[0xd9, 0xc9], &[0xd9, 0xc9]]),
    (1, 1, [&[0xd9, 0xe1], &[0xd9, 0xfa]]),
];

pub(crate) fn encode(bytes: &[u8], label: usize) -> Row {
    encode_from(bytes, 0, label)
}
fn encode_from(bytes: &[u8], entry: u32, label: usize) -> Row {
    let code = Decoder::new(32, bytes, DecoderOptions::NONE)
        .into_iter()
        .map(|i| (i.ip32(), i))
        .collect();
    (features(entry, &code), label)
}

// Build expression trees bottom up. Each branch produces one temporary.
// Integer spills deliberately change ESP without touching the FP stack.
fn tree(r: &mut impl FnMut() -> u32, depth: u32, bytes: &mut Vec<u8>) {
    if depth == 0 || r().is_multiple_of(4) {
        bytes.extend(PARTS[(r() % 3) as usize].2[0]);
    } else {
        tree(r, depth - 1, bytes);
        bytes.push(0x56);
        tree(r, depth - 1, bytes);
        bytes.extend([0x5e, 0xde, if r().is_multiple_of(2) { 0xc1 } else { 0xc9 }]);
    }
    if r().is_multiple_of(3) {
        bytes.extend([0xd9, 0xe1]);
    }
}

pub(crate) fn expression(r: &mut impl FnMut() -> u32, unseen: bool) -> Row {
    let input = r() % 3;
    let output = r() % 3;
    let mut body = Vec::new();
    if input == 2 {
        body.extend([0xde, 0xc1]);
    }
    if input > 0 {
        body.extend([0xd9, 0xe1]);
    }
    // An unseen family uses a Horner polynomial with a stack argument,
    // a separate register spill, and a chain of multiply-add memory forms.
    if unseen {
        body.extend([0x52, 0xd9, 0x44, 0x24, 0x0c]);
        for _ in 0..1 + r() % 6 {
            body.extend([0xd8, 0x4a, (r() % 32) as u8, 0xd8, 0x42, (r() % 32) as u8]);
        }
        body.push(0x5a);
    } else {
        let n = 1 + r() % 3;
        tree(r, n, &mut body);
    }
    if input > 0 {
        body.extend([0xde, 0xc9]);
    }
    if output == 0 {
        body.extend([0xdd, 0x18]);
    }
    if output == 2 {
        body.extend([0xd9, 0xc0]);
    }
    body.push(0xc3);
    let mut bytes = Vec::new();
    for _ in 0..if unseen { 3 } else { r() % 3 } {
        // push ebx; call helper; pop ebx; ret
        bytes.extend([0x53, 0xe8, 2, 0, 0, 0, 0x5b, 0xc3]);
    }
    bytes.extend(body);
    encode(&bytes, (3 * input + output) as usize)
}

// Scalar kernels weight the conventional floating return heavily. The
// signature is chosen before generating the body, independent of decoding.
fn scalar(r: &mut impl FnMut() -> u32) -> Row {
    let (a, b) = match r() % 60 {
        0 => (1, 0),
        1 => (2, 1),
        2 => (0, 2),
        3 => (0, 0),
        4..=6 => (1, 1),
        _ => (0, 1),
    };
    let mut body = vec![0x55, 0x89, 0xe5, 0x83, 0xec, 0x10];
    if a == 0 && r().is_multiple_of(3) {
        // Integer argument, optional external scalar call and an integer spill.
        body.extend([0x8b, 0x45, 8, 0x50, 0xe8, 0, 0x10, 0, 0, 0x59]);
        body.extend([0xdd, 0x5d, 0xf0]);
    }
    match a {
        2 => body.extend([0xde, 0xc1]),
        1 => body.extend([0xd9, 0xe0]),
        _ => {
            let form = [0xdb, 0xdf, 0xd9, 0xdd][r() as usize % 4];
            body.extend([form, 0x45, 8]);
        }
    }
    let count = r() % [2, 4, 8, 16, 24][r() as usize % 5];
    for _ in 0..count {
        match r() % 14 {
            0 => body.extend([0x50, 0xdb, 0x04, 0x24, 0x58, 0xde, 0xc9]),
            1 => body.extend([0xd9, 0xc0, 0xde, 0xc9]),
            2 => body.extend([0xdd, 0x5d, 0xf0, 0x8b, 0x55, 8, 0xdd, 0x45, 0xf0]),
            3 => body.extend([0x85, 0xc0, 0x74, 2, 0xd9, 0xe0]),
            4 => body.extend([0xd9, 0x55, 0xf8, 0x8b, 0x45, 0xf8]),
            5 => body.extend([0xd9, 0xe1, 0xd9, 0xfa]),
            8 if a == 0 => body.extend([0xd9, 0x5d, 0xf8, 0xe8, 0, 0x10, 0, 0]), // external returns a scalar
            9 => body.extend([0xd9, 0x45, 8, 0xd8, 0x4d, 12, 0xde, 0xc1]),
            10 => body.extend([0x85, 0xc9, 0x74, 5, 0xd9, 0x45, 8, 0xde, 0xe9]),
            11 => body.extend([0xdd, 0x45, 12, 0xde, 0xc1, 0xd9, 0xe1]),
            6 => {
                let depth = 1 + r() % 3;
                tree(r, depth, &mut body);
                body.extend([0xde, 0xc1]);
            }
            7 => body.extend([0xd9, 0x45, 12, 0xd9, 0xc9, 0xde, 0xe9]),
            _ => body.extend([
                if r().is_multiple_of(2) { 0xdc } else { 0xd8 },
                [0x45, 0x4d, 0x65, 0x75][r() as usize % 4],
                12,
            ]),
        }
    }
    if b == 0 {
        body.extend([0xd9, 0x1a]);
    }
    if b == 2 {
        body.extend([0xd9, 0x45, 0x10]);
    }
    body.extend([0xc9, 0xc3]);
    if r().is_multiple_of(5) {
        let entry = body.len() as u32;
        body.push(0xe8);
        body.extend((0u32.wrapping_sub(entry + 5)).to_le_bytes());
        body.push(0xc3);
        return encode_from(&body, entry, 3 * a + b);
    }
    if r().is_multiple_of(4) {
        let mut wrapper = vec![0xe8, 1, 0, 0, 0, 0xc3];
        wrapper.extend(body);
        body = wrapper;
    }
    encode(&body, 3 * a + b)
}

pub(crate) fn mixed(random: &mut impl FnMut() -> u32) -> Row {
    match random() % 20 {
        0..=1 => sample(random, false),
        2 => expression(random, false),
        3 => {
            // Short side-effect-only expressions with a balanced FP stack.
            let mut buf = Vec::new();
            tree(random, 1, &mut buf);
            buf.extend(PARTS[5 + random() as usize % 2].2[random() as usize % 2]);
            buf.push(0xc3);
            encode(&buf, 0)
        }
        _ => scalar(random),
    }
}

pub(crate) fn sample(random: &mut impl FnMut() -> u32, held: bool) -> Row {
    let mut bytes = Vec::new();
    let mut level = 0;
    let mut inputs = 0;
    let mut maximum = 0;
    let length = 1 + random() % [1, 3, 6, 12, 24][random() as usize % 5];
    for step in 0..length {
        if random().is_multiple_of(3) {
            bytes.extend([0x8b, 0xf1]);
        }
        let idx = if step == 0 || !random().is_multiple_of(4) {
            random() as usize % PARTS.len()
        } else if level + inputs < 2 {
            0
        } else {
            5
        };
        let (arity, results, variants) = PARTS[idx];
        inputs = inputs.max(arity - level);
        level += results - arity;
        maximum = maximum.max(level);
        bytes.extend(variants[usize::from(held)]);
        if held && step == length / 2 {
            // Independently materialise an integer, square it, and save
            // the result to a double. This expression consumes no inputs.
            bytes.extend([0xdb, 0x44, 0x24, 0x08, 0xd8, 0xc8, 0xdd, 0x5d, 0xf8]);
            maximum = maximum.max(level + 1);
        }
    }
    bytes.push(0xc3);
    let outputs = level + inputs;
    let label = if inputs > 2 || outputs > 2 || maximum + inputs > 8 {
        9
    } else {
        (3 * inputs + outputs) as usize
    };
    encode(&bytes, label)
}

fn score(model: &Model, rows: &[Row]) -> (usize, usize, usize) {
    let (mut hits, mut guesses, mut eligible) = (0, 0, 0);
    for (x, label) in rows {
        eligible += usize::from((1..9).contains(label));
        if let Some((a, b)) = predict(model, x) {
            guesses += 1;
            hits += usize::from((3 * a + b) as usize == *label);
        }
    }
    (hits, guesses, eligible)
}

fn main() -> io::Result<()> {
    let mut random = mlp::generator(0x649b_cc32);
    let mut net = Model::new(&mut random);
    let mut validation = mlp::generator(0x523b_176a);
    let valid: Vec<_> = (0..8192).map(|_| mixed(&mut validation)).collect();
    let mut best = Vec::new();
    let mut best_score = 0;
    let mut checkpoint = 0;
    for epoch in 1..=40 {
        for _ in 0..10000 {
            let (x, y) = mixed(&mut random);
            net.update_with_rate(&x, y, 0.015 / (1. + epoch as f32 * 0.09));
        }
        // One proposal per candidate. Wrong contracts are rejected
        // independently, so select for absolute accepted volume.
        let (hits, _, _) = score(&net, &valid);
        if hits > best_score {
            best_score = hits;
            best = net.parameters().map(|w| *w).collect();
            checkpoint = epoch;
        }
    }
    for (weight, w) in net.parameters().zip(best) {
        *weight = w;
    }
    eprintln!("Selected checkpoint {checkpoint} by number of correct validation proposals");
    // These disjoint streams never influence the checkpoint. The constant
    // comparator uses the same labels and is never part of export.
    let mut held = mlp::generator(0x0a19_7c98);
    for (name, rows) in [
        ("validation", valid.clone()),
        (
            "scalar",
            valid.iter().copied().filter(|(_, y)| *y == 1).collect(),
        ),
        (
            "other",
            valid.iter().copied().filter(|(_, y)| *y != 1).collect(),
        ),
        ("mixed", (0..20000).map(|_| mixed(&mut held)).collect()),
        (
            "spills",
            (0..20000).map(|_| sample(&mut held, true)).collect(),
        ),
        (
            "wrappers",
            (0..20000).map(|_| expression(&mut held, true)).collect(),
        ),
    ] {
        let (hits, guesses, eligible) = score(&net, &rows);
        let constant = rows.iter().filter(|(_, label)| *label == 1).count();
        eprintln!(
            "{name}: {hits} correct / {guesses} proposals, {eligible} eligible / {} total, fixed 0->1 correct {constant}",
            rows.len()
        );
    }
    let mut out = io::stdout().lock();
    for w in net.parameters() {
        out.write_all(&w.to_le_bytes())?;
    }
    Ok(())
}
