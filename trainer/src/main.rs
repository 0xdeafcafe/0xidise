//! Trains the name model on Metal, from nothing. No Python, no pretrained
//! weights. `oxidise-trainer DATA_DIR RUN_DIR STEPS [CHECKPOINT]`
//!
//! Input: 192 token slots per function (see `names.rs` in the exporter).
//! Output: the probability that each vocabulary word is in its name.
mod graph;
mod rows;

use graph::{Model, Shape};
use rows::{BATCH, Batch, LENGTH, Rows};
use std::{fs, path::Path, time::Instant};

const EVERY: usize = 2_500;

/// Precision and recall of single words, and how many functions get one.
struct Score {
    cutoff: f32,
    named: usize,
    guesses: usize,
    right: usize,
    truth: usize,
}

fn evaluate(model: &Model, rows: &Rows, part: &[usize], words: usize) -> Vec<Score> {
    let mut scored = vec![];
    let mut truth = 0;
    for ids in part.chunks(BATCH) {
        let batch = Batch::exact(rows, ids, words);
        let p = model.predict(&batch.tokens);
        for (i, &row) in ids.iter().enumerate() {
            let labels = &rows.labels[row];
            truth += labels.len();
            for (w, &p) in p[i * words..(i + 1) * words].iter().enumerate() {
                if p >= 0.2 {
                    scored.push((p, row, labels.contains(&(w as u16))));
                }
            }
        }
    }
    [0.3, 0.5, 0.7, 0.8, 0.9]
        .map(|cutoff| {
            let kept: Vec<_> = scored.iter().filter(|s| s.0 >= cutoff).collect();
            let named: std::collections::BTreeSet<_> = kept.iter().map(|s| s.1).collect();
            Score {
                cutoff,
                named: named.len(),
                guesses: kept.len(),
                right: kept.iter().filter(|s| s.2).count(),
                truth,
            }
        })
        .into()
}

// Rewards precision: a wrong name costs more than a missing one.
fn quality(s: &[Score]) -> f64 {
    let s = &s[1];
    let (tp, fp) = (s.right as f64, (s.guesses - s.right) as f64);
    1.25 * tp / (1.25 * tp + 0.25 * (s.truth as f64 - tp) + fp).max(1.)
}

fn table(name: &str, functions: usize, scores: &[Score]) {
    println!("{name}: {functions} functions");
    println!("cutoff\tnamed\twords\tright\tprecision\trecall");
    for s in scores {
        println!(
            "{}\t{}\t{}\t{}\t{:.3}\t{:.3}",
            s.cutoff,
            s.named,
            s.guesses,
            s.right,
            s.right as f64 / s.guesses.max(1) as f64,
            s.right as f64 / s.truth.max(1) as f64
        );
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [data, run, steps, rest @ ..] = args.as_slice() else {
        panic!("oxidise-trainer DATA_DIR RUN_DIR STEPS [CHECKPOINT]")
    };
    let steps: usize = steps.parse().unwrap();
    let run = Path::new(run);
    fs::create_dir_all(run).unwrap();
    let words = fs::read_to_string(Path::new(data).join("words.txt")).unwrap();
    let words: Vec<_> = words.lines().collect();
    let rows = Rows::read(&Path::new(data).join("rows.bin"));
    let [train, validation, test] = [0, 1, 2].map(|k| rows.split(k));
    let shape = Shape {
        vocabulary: rows::VOCABULARY,
        length: LENGTH,
        width: 128,
        heads: 4,
        layers: 3,
        words: words.len(),
        batch: BATCH,
    };
    let checkpoint = rest.first().map(|p| fs::read(p).unwrap());
    let model = Model::new(shape, checkpoint.as_deref());
    println!(
        "train={} validation={} parameters={}",
        train.len(),
        validation.len(),
        model.count()
    );
    if steps > 0 {
        let mut random = rows::generator(0x6d2b_79f5);
        let (mut best, mut loss, clock) = (0., 0., Instant::now());
        for step in 1..=steps {
            let batch = Batch::random(&rows, &train, words.len(), &mut random);
            let warm = (step as f32 / 1000.).min(1.);
            let done = step as f32 / steps as f32;
            let rate =
                4e-4 * warm * (0.02 + 0.98 * 0.5 * (1. + (done * std::f32::consts::PI).cos()));
            loss += model.step(&batch, rate);
            if step == 200 || step == 1000 {
                println!(
                    "{:.1} steps a second, loss {:.4}",
                    step as f32 / clock.elapsed().as_secs_f32(),
                    loss / step as f32
                );
            }
            if step % EVERY == 0 || step == steps {
                let scores = evaluate(&model, &rows, &validation, words.len());
                let q = quality(&scores);
                println!(
                    "{step}\tloss {:.5}\tvalidation {q:.4}\tat 0.5: {} of {} right\t{:.0}s",
                    loss / EVERY as f32,
                    scores[1].right,
                    scores[1].guesses,
                    clock.elapsed().as_secs_f32()
                );
                assert!(loss.is_finite(), "training diverged");
                loss = 0.;
                if q > best {
                    best = q;
                    fs::write(run.join("best.bin"), model.weights()).unwrap();
                }
                fs::write(run.join("last.bin"), model.weights()).unwrap();
            }
        }
        if let Ok(bytes) = fs::read(run.join("best.bin")) {
            model.load(&bytes);
        }
    }
    table(
        "validation",
        validation.len(),
        &evaluate(&model, &rows, &validation, words.len()),
    );
    table(
        "test",
        test.len(),
        &evaluate(&model, &rows, &test, words.len()),
    );
}
