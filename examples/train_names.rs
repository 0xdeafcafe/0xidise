//! Rebuild the bundled role model offline. Standard output is binary.
#[path = "../src/ir/naming/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
mod mlp;
use features::{
    Feature::{self, *},
    INPUTS, LABELS, Model,
};
use mlp::generator;
use std::io::{self, Write};
// Hand-labelled use patterns with random incidental uses. Negative rows
// cover common near misses, e.g. x + 1 passed elsewhere is not a counter.
fn train() -> Model {
    let families: &[&[&[Feature]]] = &[
        &[
            &[],
            &[Compared],
            &[Increment],
            &[Decrement],
            &[StoredBack],
            &[Scaled],
            &[Aligned],
            &[SparseMask],
            &[MaskTest],
            &[MaskAddress],
            &[Passed, Forwarded],
            &[Indexed],
            &[Compared, ZeroTest],
        ],
        &[
            &[Deref],
            &[Displaced],
            &[Deref, Displaced],
            &[Aligned, MaskAddress],
            &[Displaced, Increment],
            &[Displaced, Decrement],
        ],
        &[&[Scaled, Indexed]],
        &[
            &[BitTest],
            &[SparseMask, MaskTest],
            &[SparseMask, BitChange, StoredBack],
            &[BitChange],
            &[BitTest, BitChange],
            &[BitChange, StoredBack],
        ],
        &[&[Compared, Alternatives]],
        &[
            &[Increment, StoredBack],
            &[Decrement, StoredBack],
            &[Increment, Decrement, StoredBack],
        ],
        &[&[ShiftAmount]],
        &[&[UpperBound]],
        &[&[IndirectCall]],
    ];
    let mut random = generator(0x75b1_0da3);
    let mut net = Model::new(&mut random);
    for step in 0..96_000 {
        let label = if step % 4 == 0 {
            0
        } else {
            random() as usize % families.len()
        };
        let rows = families[label];
        let mut sample = [0.0; INPUTS];
        for &feature in rows[random() as usize % rows.len()] {
            sample[feature as usize] = 1.;
        }
        // Train the unknown class on conflicting evidence from two roles.
        if label == 0 && random().is_multiple_of(2) {
            let a = 1 + random() as usize % (LABELS.len() - 1);
            let b = 1 + (a + random() as usize % (LABELS.len() - 2)) % (LABELS.len() - 1);
            for family in [families[a], families[b]] {
                for &feature in family[random() as usize % family.len()] {
                    sample[feature as usize] = 1.;
                }
            }
        }
        for feature in [ZeroTest, Narrow, Passed, Stored, Compared, Forwarded] {
            if random().is_multiple_of(3) {
                sample[feature as usize] = 1.;
            }
        }
        net.update(&sample, label);
    }
    net
}

fn main() -> io::Result<()> {
    let mut model = train();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for parameter in model.parameters() {
        out.write_all(&parameter.to_le_bytes())?;
    }
    out.flush()
}
