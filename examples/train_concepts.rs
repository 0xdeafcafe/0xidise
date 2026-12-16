//! Train on synthetic typed functions. Only the weights go to stdout.
#[path = "../src/ir/concepts/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
mod mlp;

use features::{Model, observe};
use ir::{
    Binary::*,
    Block, Exit, Function, Op,
    Type::U32,
    Value::{self, Slot},
};
use oxidise::ir;
use std::io::{self, Write};

fn sample(rand: &mut impl FnMut() -> u32, kind: u32) -> (Function, usize) {
    let c = [Ult, Slt][(rand() % 2) as usize];
    let (a, b, z) = (Slot(0), Slot(1), Slot(2));
    let lo = Value::from(rand() % 24);
    let hi = Value::from(30 + rand() % 100);
    let choose = |i, yes, no| Op::Select {
        condition: Slot(i),
        yes,
        no,
    };
    let mut ops = Vec::new();
    let (label, value) = match kind {
        0..=5 => {
            let b = if rand().is_multiple_of(2) { b } else { lo };
            let (yes, no, label) = match kind {
                0 => (a, b, 2),
                1 => (b, a, 3),
                2 => (a, z, 0),
                3 => (z, b, 0),
                4 => (b, z, 0),
                _ => (z, a, 0),
            };
            ops.extend([Op::Binary(c, a, b), choose(4, yes, no)]);
            (label, Slot(5))
        }
        6..=11 => {
            // Vary the direction, signedness and subject of the second bound.
            let (other, x, y, label) = match kind {
                6 | 7 => (c, a, hi, 1),
                8 => (c, hi, a, 0),
                9 => (c, b, hi, 0),
                10 => (if c == Slt { Ult } else { Slt }, a, hi, 0),
                _ => (c, a, hi, 0),
            };
            ops.extend([Op::Binary(c, lo, a), Op::Binary(other, x, y)]);
            if kind == 11 {
                ops.extend([
                    choose(5, 17u32.into(), 0u32.into()),
                    choose(4, Slot(6), 0u32.into()),
                ]);
                (label, Slot(7))
            } else {
                ops.push(Op::Binary(And, Slot(4), Slot(5)));
                (label, Slot(6))
            }
        }
        12..=16 | 24..=29 => {
            let (lo, hi) = if rand().is_multiple_of(2) {
                (b, z)
            } else {
                (lo, hi)
            };
            if matches!(kind, 12 | 13 | 24 | 25) {
                // Either order of the two bounds. Two minima or two maxima
                // in a row are deliberately outside the positive examples.
                let first_max = matches!(kind, 12 | 24);
                let last_min = matches!(kind, 12 | 25);
                let (l, h) = if first_max { (lo, hi) } else { (hi, lo) };
                ops.push(Op::Binary(c, a, l));
                ops.push(if first_max {
                    choose(4, l, a)
                } else {
                    choose(4, a, l)
                });
                ops.push(Op::Binary(c, Slot(5), h));
                ops.push(if last_min {
                    choose(6, Slot(5), h)
                } else {
                    choose(6, h, Slot(5))
                });
                (if first_max == last_min { 4 } else { 0 }, Slot(7))
            } else {
                let v = if kind == 15 { Slot(3) } else { a };
                let upper_first = matches!(kind, 27 | 28);
                let (first, last) = if upper_first { (hi, lo) } else { (lo, hi) };
                ops.push(Op::Binary(c, a, first));
                let reversed = matches!(kind, 26 | 28);
                let (left, right) = if reversed { (last, v) } else { (v, last) };
                let other = if kind == 29 {
                    if c == Slt { Ult } else { Slt }
                } else {
                    c
                };
                ops.push(Op::Binary(other, left, right));
                ops.push(if upper_first {
                    choose(5, right, left)
                } else {
                    choose(5, left, right)
                });
                ops.push(if upper_first {
                    choose(4, Slot(6), first)
                } else {
                    choose(4, if kind == 16 { hi } else { first }, Slot(6))
                });
                (if matches!(kind, 14 | 26..=28) { 4 } else { 0 }, Slot(7))
            }
        }
        17..=22 => {
            ops.push(Op::Load {
                address: a,
                ty: U32,
            });
            let k = if kind == 18 { 7 } else { 1u32 };
            ops.push(Op::Binary(
                Add,
                if kind == 19 { b } else { Slot(4) },
                k.into(),
            ));
            if kind != 20 {
                ops.push(Op::Store {
                    address: if kind == 21 { b } else { a },
                    value: Slot(5),
                });
            }
            if kind == 22 {
                ops.push(Op::Store {
                    address: b,
                    value: z,
                });
            }
            (if kind == 17 { 5 } else { 0 }, Slot(5))
        }
        23 => {
            ops.push(Op::Binary(c, a, b));
            (0, Slot(4))
        }
        _ => (0, a),
    };
    (
        Function {
            inputs: ["a", "b", "z", "w"].map(|s| (s.into(), U32)).to_vec(),
            body: Block {
                ops,
                exit: Exit::Return(value),
            },
        },
        label,
    )
}

fn main() -> io::Result<()> {
    let mut rand = mlp::generator(0x7114_39bd);
    let mut model = Model::new(&mut rand);
    for _ in 0..50_000 {
        let kind = match rand() % 10 {
            0 => 0,
            1 => 1,
            2 => 6,
            3 => 12 + rand() % 3,
            4 => 17,
            _ => rand() % 31,
        };
        let (f, label) = sample(&mut rand, kind);
        model.update(&observe(&f).unwrap(), label);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for w in model.parameters() {
        out.write_all(&w.to_le_bytes())?;
    }
    out.flush()
}
