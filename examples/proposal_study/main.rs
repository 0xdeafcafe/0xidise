//! Offline experiments only. The production predictor never opens a corpus.
mod compiler;
#[path = "../train_proposals.rs"]
#[allow(dead_code)]
mod synthetic;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use synthetic::{
    mlp,
    proposals::{Features, predict},
};

type Net<const H: usize> = mlp::Mlp<76, 10, H>;
type Row = (Features, usize);

fn compiled(dir: &Path, split: &str, families: &mut BTreeSet<String>) -> io::Result<Vec<Row>> {
    let mut keys = BTreeSet::new();
    let mut rows = vec![];
    for line in fs::read_to_string(dir.join(format!("{split}.tsv")))?.lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let [group, label, hex, _] = fields.as_slice() else {
            return Err(Error::other("expected four fields"));
        };
        if families.contains(*group) {
            return Err(Error::other(format!(
                "source family {group} crosses splits"
            )));
        }
        keys.insert((*group).to_owned());
        let y = match *label {
            "0" => 0,
            "1" => 1,
            _ => return Err(Error::other("expected a balanced or scalar result")),
        };
        if hex.is_empty() || !hex.len().is_multiple_of(2) || !hex.is_ascii() {
            return Err(Error::other("invalid hex body"));
        }
        let bytes = (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).map_err(Error::other))
            .collect::<io::Result<Vec<_>>>()?;
        rows.push(synthetic::encode(&bytes, y));
    }
    if rows.is_empty() {
        return Err(Error::other("empty compiled split"));
    }
    eprintln!("{split} families {} functions {}", keys.len(), rows.len());
    families.extend(keys);
    Ok(rows)
}

// Only one vote per observed feature vector across the private corpus.
// Reject contradictory labels instead of letting linker duplicates win.
fn private(paths: &[PathBuf]) -> io::Result<Vec<Row>> {
    let mut unique = BTreeMap::new();
    for file in paths {
        let examples =
            oxidise::binary::teacher::examples(&fs::read(file)?).map_err(Error::other)?;
        eprintln!(
            "{} verified examples from {}",
            examples.len(),
            file.display()
        );
        for (x, y) in examples {
            unique
                .entry(x.map(f32::to_bits))
                .and_modify(|l| {
                    if *l != Some(y) {
                        *l = None
                    }
                })
                .or_insert(Some(y));
        }
    }
    Ok(unique
        .into_iter()
        .filter_map(|(x, y)| Some((x.map(f32::from_bits), y?)))
        .collect())
}

#[derive(Default)]
struct Metrics {
    hits: usize,
    eligible: usize,
    attempts: usize,
    total: usize,
}
impl Metrics {
    fn new(rows: &[Row], classify: impl Fn(&Features) -> Option<usize>) -> Self {
        let mut m = Self::default();
        for (x, y) in rows {
            m.total += 1;
            m.eligible += usize::from((1..9).contains(y));
            if let Some(label) = classify(x) {
                m.attempts += 1;
                m.hits += usize::from(label == *y);
            }
        }
        m
    }
    fn recall(&self) -> f64 {
        self.hits as f64 / self.eligible.max(1) as f64
    }
    fn f1(&self) -> f64 {
        2. * self.hits as f64 / (self.eligible + self.attempts).max(1) as f64
    }
}
fn guess<const H: usize>(net: &Net<H>, x: &Features) -> Option<usize> {
    predict(net, x).map(|(i, o)| usize::from(3 * i + o))
}

struct Corpus {
    train: Vec<Row>,
    public: Vec<Row>,
    valid: Vec<Row>,
    unusual: Vec<Row>,
    mixed: Vec<Row>,
}

fn evaluate<const H: usize>(net: &Net<H>, data: &Corpus) -> [f64; 4] {
    let compiled = Metrics::new(&data.valid, |x| guess(net, x));
    let unusual = Metrics::new(&data.unusual, |x| guess(net, x));
    let mixed = Metrics::new(&data.mixed, |x| guess(net, x));
    // Agreement with the requested interface and abstention on negative
    // controls both matter. Keep rare contracts visible in model selection.
    let score = (compiled.f1() + unusual.f1() + mixed.f1()) / 3.;
    [score, compiled.f1(), unusual.f1(), mixed.f1()]
}

fn weights<const H: usize>(net: &mut Net<H>) -> Vec<u8> {
    net.parameters().flat_map(|x| x.to_le_bytes()).collect()
}
fn restore<const H: usize>(net: &mut Net<H>, bytes: &[u8]) {
    assert_eq!(net.parameters().count() * 4, bytes.len());
    for (p, w) in net.parameters().zip(bytes.as_chunks::<4>().0) {
        *p = f32::from_le_bytes(*w);
    }
}

struct Candidate {
    score: f64,
    name: String,
    step: usize,
    weights: Vec<u8>,
}

fn run<const H: usize>(
    data: &Corpus,
    out: &Path,
    mode: &str,
    log: &mut fs::File,
) -> io::Result<Candidate> {
    let name = format!("{mode}-{H}");
    let mut init = mlp::generator(0x649b_cc32);
    let mut net = Net::<H>::new(&mut init);
    let mut best = Candidate {
        score: -1.,
        name: name.clone(),
        step: 0,
        weights: vec![],
    };
    let mut stream = mlp::generator(0xd293_e683);
    let mut sampler = mlp::generator(0x73eb_2315);
    for epoch in 1..=500 {
        let lr = 0.015 / (1. + epoch as f32 * 0.09);
        for _ in 0..10_000 {
            let (x, y) = if epoch <= 40 {
                synthetic::mixed(&mut init)
            } else {
                let pick = sampler() % 100;
                if mode != "synthetic" && pick < 30 {
                    data.train[sampler() as usize % data.train.len()]
                } else if mode == "archive" && pick < 40 && !data.public.is_empty() {
                    data.public[sampler() as usize % data.public.len()]
                } else {
                    synthetic::mixed(&mut stream)
                }
            };
            net.update_with_rate(&x, y, lr);
        }
        if epoch % 10 != 0 {
            continue;
        }
        let step = epoch * 10_000;
        if H == 32 && epoch == 40 {
            // Identical prefix for all small runs, independent of the installed
            // model or any private images supplied to this study.
            fs::write(out.join("synthetic-400k.bin"), weights(&mut net))?;
        }
        let [score, c, u, m] = evaluate(&net, data);
        writeln!(log, "{name}\t{step}\t{score:.7}\t{c:.7}\t{u:.7}\t{m:.7}")?;
        if score > best.score {
            best.score = score;
            best.step = step;
            best.weights = weights(&mut net);
        }
    }
    fs::write(out.join(format!("{name}.bin")), &best.weights)?;
    eprintln!(
        "{} best at {} steps, score {:.5}",
        name, best.step, best.score
    );
    Ok(best)
}

fn report<W: Write>(
    w: &mut W,
    rows: &[Row],
    split: &str,
    best: &Candidate,
    initial: &[u8],
) -> io::Result<()> {
    let mut baseline = Net::<32>::default();
    restore(&mut baseline, initial);
    let mut small = Net::<32>::default();
    let mut wide = Net::<64>::default();
    let large = best.name.ends_with("-64");
    if large {
        restore(&mut wide, &best.weights)
    } else {
        restore(&mut small, &best.weights)
    }
    let selected = Metrics::new(rows, |x| {
        if large {
            guess(&wide, x)
        } else {
            guess(&small, x)
        }
    });
    for (name, m) in [
        ("fixed", Metrics::new(rows, |_| Some(1))),
        (
            "synthetic-400k",
            Metrics::new(rows, |x| guess(&baseline, x)),
        ),
        ("selected", selected),
    ] {
        writeln!(
            w,
            "{split}\t{name}\t{}\t{}\t{}\t{}\t{:.5}\t{:.5}",
            m.hits,
            m.eligible,
            m.attempts,
            m.total,
            m.recall(),
            m.f1()
        )?;
    }
    Ok(())
}

fn train(dir: &Path, out: &Path, files: &[PathBuf], scalar: bool) -> io::Result<()> {
    let mut families = BTreeSet::new();
    let mut train = compiled(dir, "train", &mut families)?;
    let mut valid = compiled(dir, "valid", &mut families)?;
    if scalar {
        // The exporter consults this model only after ordinary lifting fails.
        // Study a positive-only compiler stream. Synthetic negatives remain.
        train.retain(|(_, label)| *label == 1);
        valid.retain(|(_, label)| *label == 1);
        if train.is_empty() || valid.is_empty() {
            return Err(Error::other("missing scalar compiler examples"));
        }
    }
    let public = private(files)?;
    eprintln!("{} distinct unambiguous archive examples", public.len());
    let mut r = mlp::generator(0x9bae_76e1);
    let unusual = (0..8192)
        .map(|_| synthetic::sample(&mut r, false))
        .filter(|(_, y)| *y != 1)
        .collect();
    let mixed = (0..8192).map(|_| synthetic::mixed(&mut r)).collect();
    let data = Corpus {
        train,
        public,
        valid,
        unusual,
        mixed,
    };
    fs::create_dir(out)?;
    let mut log = fs::File::create(out.join("validation.tsv"))?;
    writeln!(
        log,
        "run\tupdates\tmean_f1\tcompiled_f1\tunusual_f1\tmixed_f1"
    )?;
    let best = if scalar {
        run::<32>(&data, out, "conditioned", &mut log)?
    } else {
        let mut best = run::<32>(&data, out, "synthetic", &mut log)?;
        for mode in ["compiled", "archive"] {
            if mode == "archive" && data.public.is_empty() {
                continue;
            }
            let candidate = run::<32>(&data, out, mode, &mut log)?;
            if candidate.score > best.score {
                best = candidate
            }
        }
        let mode = if data.public.is_empty() {
            "compiled"
        } else {
            "archive"
        };
        let wide = run::<64>(&data, out, mode, &mut log)?;
        if wide.score > best.score { wide } else { best }
    };
    fs::write(out.join("selected.bin"), &best.weights)?;
    fs::write(
        out.join("selected.txt"),
        format!("{} {} {:.7}\n", best.name, best.step, best.score),
    )?;
    let initial = fs::read(out.join("synthetic-400k.bin"))?;
    let test = compiled(dir, "test", &mut families)?;
    let mut report_file = fs::File::create(out.join("test.tsv"))?;
    writeln!(
        report_file,
        "split\tmodel\thits\teligible\tattempts\ttotal\trecall\tf1"
    )?;
    report(&mut report_file, &test, "compiled", &best, &initial)?;
    let mut r = mlp::generator(0x997d_fcee);
    let spills: Vec<_> = (0..20000)
        .map(|_| synthetic::sample(&mut r, true))
        .collect();
    let wrappers: Vec<_> = (0..20000)
        .map(|_| synthetic::expression(&mut r, true))
        .collect();
    report(&mut report_file, &spills, "spills", &best, &initial)?;
    report(&mut report_file, &wrappers, "wrappers", &best, &initial)
}

fn main() -> io::Result<()> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    match args.as_slice() {
        [dir] => compiler::generate(dir),
        [flag, dir, out] if flag == Path::new("--scalar") => train(dir, out, &[], true),
        [flag, ..] if flag == Path::new("--scalar") => {
            Err(Error::other("expected --scalar CORPUS NEW_OUTPUT"))
        }
        [dir, out, files @ ..] => train(dir, out, files, false),
        _ => Err(Error::other(
            "expected CORPUS [NEW_OUTPUT [TRAINING_IMAGES...]]",
        )),
    }
}
