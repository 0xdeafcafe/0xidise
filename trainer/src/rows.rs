//! Training rows and batches.
use std::{fs, path::Path};

pub const LENGTH: usize = 192;
pub const BATCH: usize = 64;
pub const VOCABULARY: usize = 8192 + 4096 + 4096 + 1;
const WORD_SLOTS: usize = 24 + 12 + 16;
const LABELS: usize = 6;

pub fn generator(mut seed: u32) -> impl FnMut() -> u32 {
    move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    }
}

pub struct Rows {
    part: Vec<u8>,
    tokens: Vec<[u16; LENGTH]>,
    pub labels: Vec<Vec<u16>>,
}

impl Rows {
    pub fn read(path: &Path) -> Self {
        let bytes = fs::read(path).unwrap();
        let size = 2 + 2 * (LENGTH + LABELS);
        assert_eq!(bytes.len() % size, 0, "row size");
        let mut rows = Self {
            part: vec![],
            tokens: vec![],
            labels: vec![],
        };
        for row in bytes.chunks_exact(size) {
            let word = |i: usize| u16::from_le_bytes([row[2 + 2 * i], row[3 + 2 * i]]);
            rows.part.push(row[0]);
            rows.tokens.push(std::array::from_fn(word));
            let labels = (LENGTH..LENGTH + LABELS).map(word);
            rows.labels
                .push(labels.filter(|&l| l != u16::MAX).collect());
        }
        rows
    }

    pub fn split(&self, part: u8) -> Vec<usize> {
        (0..self.part.len())
            .filter(|&i| self.part[i] == part)
            .collect()
    }
}

pub struct Batch {
    pub tokens: Vec<i32>,
    pub targets: Vec<f32>,
}

impl Batch {
    pub fn exact(rows: &Rows, ids: &[usize], words: usize) -> Self {
        let mut batch = Self {
            tokens: vec![0; BATCH * LENGTH],
            targets: vec![0.; BATCH * words],
        };
        for (i, &row) in ids.iter().enumerate() {
            batch.put(rows, i, row, words);
        }
        batch
    }

    fn put(&mut self, rows: &Rows, i: usize, row: usize, words: usize) {
        let into = &mut self.tokens[i * LENGTH..(i + 1) * LENGTH];
        for (t, &id) in into.iter_mut().zip(&rows.tokens[row]) {
            *t = i32::from(id);
        }
        for &l in &rows.labels[row] {
            self.targets[i * words + usize::from(l)] = 1.;
        }
    }

    /// Hide some inputs so the model can't lean on one string or opcode.
    pub fn random(
        rows: &Rows,
        from: &[usize],
        words: usize,
        random: &mut impl FnMut() -> u32,
    ) -> Self {
        let mut batch = Self::exact(rows, &[], words);
        for i in 0..BATCH {
            batch.put(rows, i, from[random() as usize % from.len()], words);
            let into = &mut batch.tokens[i * LENGTH..(i + 1) * LENGTH];
            let no_strings = random() % 5 == 0;
            for (slot, t) in into.iter_mut().enumerate() {
                if random() % 8 == 0 || (no_strings && slot < WORD_SLOTS) {
                    *t = 0;
                }
            }
        }
        batch
    }
}
