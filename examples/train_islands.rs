//! Train independent candidates. Only the selected weights go to stdout.
#[path = "../src/ir/islands/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
#[allow(dead_code)] // This trainer uses disjoint counter streams instead of the shared xorshift.
mod mlp;

use features::{Kind, MIN_SCORE, Model, Pairs, score};
use std::collections::BTreeMap;
use std::io::{self, Write};

// The high word identifies the stream, the low word its draw number.
// Mix the full counter with the SplitMix64 finalizer. Reusing the state
// of one xorshift as the seed of another gives shifted copies.
fn stream(key: u32) -> impl FnMut() -> u32 {
    let mut draw = 0u32;
    move || {
        draw = draw.checked_add(1).expect("exhausted training stream");
        let mut x = ((key as u64) << 32) | u64::from(draw);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        (x ^ (x >> 31)) as u32
    }
}

struct Sample {
    input: [f32; 12],
    same: bool,
    eligible: bool,
}

// Vary module sizes and generate both private resources and shared
// services. A service can expose several correlated pieces of evidence
// to the same clients, even when those clients belong to different modules.
fn corpus(seed: u32, graphs: usize, hard: bool) -> Vec<Sample> {
    let mut random = stream(seed);
    let mut data = Vec::new();
    for _ in 0..graphs {
        let modules = 6 + random() % 9;
        let size = 5 + random() % 12;
        let mut pairs = Pairs::default();
        for _ in 0..modules * size * 2 {
            let home = random() % modules;
            let shared = random() % 100 < if hard { 42 } else { 30 };
            let count = 2 + random() % if shared { 18 } else { size.min(8) };
            let kind = match random() % 10 {
                0..=2 => Kind::Caller,
                3..=4 => Kind::Callee,
                5 => Kind::Table,
                6 => Kind::Text,
                _ => Kind::Global,
            };
            let mut users = BTreeMap::new();
            for _ in 0..count {
                let owner = if shared || random() % 100 < if hard { 12 } else { 6 } {
                    random() % modules
                } else {
                    home
                };
                let id = owner * size + random() % size;
                let writes =
                    matches!(kind, Kind::Global) && random() % 100 < if shared { 12 } else { 40 };
                *users.entry(id).or_insert(false) |= writes;
            }
            pairs.witness(kind, &users, |_| true);
            if shared && random() % 100 < if hard { 25 } else { 12 } {
                pairs.witness(Kind::Callee, &users, |_| true);
            }
        }
        assert!(!pairs.overflow);
        for ((a, b), e) in pairs.links {
            data.push(Sample {
                input: e.input(),
                same: a / size == b / size,
                eligible: e.eligible(),
            });
        }
    }
    data
}

#[derive(Default)]
struct Metrics {
    correct: usize,
    wrong: usize,
    missed: usize,
}
impl Metrics {
    fn evaluate(data: &[Sample], accept: impl Fn(&Sample) -> bool) -> Self {
        let mut m = Self::default();
        for sample in data {
            match (accept(sample), sample.same) {
                (true, true) => m.correct += 1,
                (true, false) => m.wrong += 1,
                (false, true) => m.missed += 1,
                _ => {}
            }
        }
        m
    }
    fn precision(&self) -> f64 {
        self.correct as f64 / (self.correct + self.wrong).max(1) as f64
    }
    fn recall(&self) -> f64 {
        self.correct as f64 / (self.correct + self.missed).max(1) as f64
    }
    fn quality(&self) -> f64 {
        // F0.5 gives false joins more weight than missed joins.
        (5 * self.correct) as f64 / (5 * self.correct + 4 * self.wrong + self.missed).max(1) as f64
    }
    fn report(&self, label: &str) {
        eprintln!(
            "{label}\t{}\t{}\t{}\t{:.6}\t{:.6}\t{:.6}",
            self.correct,
            self.wrong,
            self.missed,
            self.precision(),
            self.recall(),
            self.quality()
        );
    }
}

fn main() -> io::Result<()> {
    let validation = corpus(0x9b237a1c, 48, true);
    let evaluate = |model: &Model, data: &[Sample]| {
        Metrics::evaluate(data, |s| s.eligible && score(model, &s.input) >= MIN_SCORE)
    };
    let mut best = None;
    eprintln!("iteration\ttrue_pairs\tfalse_pairs\tmissed_pairs\tprecision\trecall\tf0.5");
    for iteration in 1..=500 {
        let mut random = stream(3 * iteration);
        let mut model = Model::new(&mut random);
        let mut training = corpus(3 * iteration + 1, 4, false);
        training.extend(corpus(3 * iteration + 2, 4, true));
        for _ in 0..8192 {
            let row = &training[random() as usize % training.len()];
            model.update(&row.input, usize::from(row.same));
        }
        let m = evaluate(&model, &validation);
        m.report(&iteration.to_string());
        if m.precision() >= 0.97
            && best
                .as_ref()
                .is_none_or(|(quality, _, _)| m.quality() > *quality)
        {
            best = Some((m.quality(), iteration, model));
        }
    }
    let (_, winner, mut model) = best.expect("no candidate met the validation precision floor");
    eprintln!("selected\t{winner}");
    for (name, data) in [
        ("test", corpus(0x87b25c19, 48, false)),
        ("stress", corpus(0x3eaf98d1, 48, true)),
    ] {
        Metrics::evaluate(&data, |s| s.eligible).report(&format!("{name}-filter"));
        evaluate(&model, &data).report(name);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for x in model.parameters() {
        out.write_all(&x.to_le_bytes())?;
    }
    out.flush()
}
