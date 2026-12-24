//! Train independent candidates. Only the selected weights go to stdout.
#[path = "../src/ir/islands/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
#[allow(dead_code)] // This trainer uses disjoint counter streams instead of the shared xorshift.
mod mlp;

#[path = "islands/corpus.rs"]
mod corpus;
use corpus::stream;
use features::{MIN_SCORE, Model, score};
use std::io::{self, Write};
struct Sample {
    input: [f32; 12],
    same: bool,
    eligible: bool,
}
fn corpus(seed: u32, graphs: usize, hard: bool) -> Vec<Sample> {
    let mut random = stream(seed);
    let mut data = Vec::new();
    for _ in 0..graphs {
        let (_, size, pairs) = corpus::graph(&mut random, hard);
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
