//! Learn record ownership from synthetic registration and reflection tables.
//! Names are represented by row indices. No input files or annotations.
#[path = "../src/ir/layouts/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
mod mlp;

use features::{Facts, Model};
use std::io::{self, Write};

// Each row lists the callbacks for one owner. A reflection table instead
// associates a single callback list with a sequence of named word offsets.
struct Table {
    owners: Vec<Vec<usize>>,
    offsets: Vec<usize>,
}

impl Table {
    fn observe(&self, fields: usize, writes: usize, returned: bool) -> Facts {
        let callbacks = &self.owners[0];
        let others = &self.owners[1..];
        let reflection = !self.offsets.is_empty();
        let repeated_columns = (0..callbacks.len())
            .filter(|&col| others.iter().any(|row| row.len() > col))
            .count();
        let shared = others.iter().flatten().any(|id| callbacks.contains(id));
        let matches = self
            .offsets
            .iter()
            .filter(|&&offset| offset / 4 < fields)
            .count();
        Facts {
            rows: if reflection {
                self.offsets.len()
            } else {
                self.owners.len()
            },
            callbacks: callbacks.len(),
            repeated_columns: if reflection { 0 } else { repeated_columns },
            fields,
            writes,
            returned,
            shared,
            reflection,
            matches,
        }
    }
}

fn sample(rand: &mut impl FnMut() -> u32) -> (Facts, usize) {
    let mut draw = |n: usize| rand() as usize % n;
    let reflection = draw(2) == 1;
    let rows = if reflection { 1 } else { 2 + draw(7) };
    let cols = 1 + usize::from(reflection) + draw(4);
    let mut fields = 2 + usize::from(reflection) + draw(12);
    let mut writes = 2 + draw(fields - 1);
    let mut returned = true;
    let mut table = Table {
        owners: (0..rows)
            .map(|row| (0..cols).map(|col| row * cols + col).collect())
            .collect(),
        offsets: if reflection {
            (0..fields).map(|i| 4 * i).collect()
        } else {
            vec![]
        },
    };
    // Some callback slots are optional across the other records.
    for row in &mut table.owners[1..] {
        row.truncate(1 + draw(cols));
    }

    // Pair each real owner with plausible distractors. Change one source of
    // evidence at a time so abundant fields cannot mask an ambiguous owner.
    let own = draw(3) == 0;
    if !own {
        match draw(if reflection { 9 } else { 7 }) {
            0 => returned = false,           // observer
            1 => writes = draw(2),           // incidental access
            2 => table.owners.push(vec![0]), // common helper
            3 => table.owners[0].clear(),    // data without code
            4 if reflection => table.owners[0].truncate(1),
            5 if reflection => {
                fields = 2;
                writes = 2;
                table.offsets.truncate(2);
            }
            6 if reflection => table.offsets[0] = fields * 4,
            7 | 8 if reflection => {
                if draw(2) == 0 {
                    table.offsets.pop();
                } else {
                    table.offsets.push(fields * 4);
                }
            }
            4 => table.owners.truncate(1), // isolated entry
            5 => {
                for row in &mut table.owners[1..] {
                    row.clear();
                }
            }
            _ => {
                fields = 1;
                writes = 1;
            }
        }
    }
    (table.observe(fields, writes, returned), usize::from(own))
}

fn main() -> io::Result<()> {
    let mut rand = mlp::generator(0x6972_6162);
    let mut model = Model::new(&mut rand);
    for _ in 0..96_000 {
        let (facts, owner) = sample(&mut rand);
        model.update(&facts.input(), owner);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for parameter in model.parameters() {
        out.write_all(&parameter.to_le_bytes())?;
    }
    out.flush()
}
