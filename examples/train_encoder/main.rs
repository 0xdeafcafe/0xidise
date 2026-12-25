//! Offline contrastive pretraining on paired stripped i386 builds.
mod affinity;
#[path = "../../src/retrieval/data.rs"]
mod body;
mod data;
#[path = "../../src/retrieval/encoder.rs"]
mod encoder;
mod facts;
#[path = "../../src/retrieval/features.rs"]
mod features;
#[path = "../../src/retrieval/graph.rs"]
#[allow(dead_code)]
mod graph;
mod matcher;
#[path = "../../src/mlp.rs"]
#[allow(dead_code)]
mod mlp;
mod names;
#[path = "../../src/retrieval/ranker.rs"]
mod ranker;
mod score;
#[path = "../../src/retrieval/search.rs"]
mod search;
#[path = "../../src/retrieval/stripped.rs"]
#[allow(dead_code)]
mod stripped;
#[path = "../../src/retrieval/structure.rs"]
mod structure;
mod verbs;

use encoder::{BATCH, Encoder};
use std::{fmt::Write as _, fs, path::Path};
const STEPS: usize = 100_000;

fn train(root: &Path, out: &Path) -> Result<(), String> {
    let mut seen = data::Seen::new();
    let train = data::load(root, "train", &mut seen)?;
    let valid = data::load(root, "valid", &mut seen)?;
    fs::create_dir(out).map_err(|e| e.to_string())?;
    let mut rng = mlp::generator(0x3cd18a);
    let mut net = Encoder::new(&mut rng);
    let mut log = "step\tmean_loss\tvalidation_mrr\n".to_string();
    let mut best = (0, -1.);
    let mut loss = 0.;
    let pool: Vec<_> = train
        .iter()
        .filter(|p| p.pairs.len() >= BATCH)
        .flat_map(|p| std::iter::repeat_n(p, p.pairs.len()))
        .collect();
    if pool.is_empty() {
        return Err("no training batches".into());
    }
    for step in 1..=STEPS {
        let p = pool[rng() as usize % pool.len()];
        let mut ids = [0; BATCH];
        for i in 0..BATCH {
            loop {
                let j = rng() as usize % p.pairs.len();
                if !ids[..i].contains(&j) {
                    ids[i] = j;
                    break;
                }
            }
        }
        let batch = std::array::from_fn(|i| {
            let pair = &p.pairs[ids[i % BATCH]];
            if i < BATCH {
                &p.left[pair.left]
            } else {
                &p.right[pair.right]
            }
        });
        let rate = 0.012 / (1. + step as f32 / 20_000.);
        loss += net.step(batch, rate);
        if step % 10_000 != 0 {
            continue;
        }
        let mrr = score::validation(&valid, &net);
        if !loss.is_finite() || !mrr.is_finite() {
            return Err("unstable training".into());
        }
        writeln!(log, "{step}\t{:.6}\t{mrr:.6}", loss / 10_000.).unwrap();
        eprintln!("{step} loss {:.4} validation MRR {mrr:.4}", loss / 10_000.);
        loss = 0.;
        fs::write(out.join("validation.tsv"), &log).map_err(|e| e.to_string())?;
        if mrr > best.1 {
            best = (step, mrr);
            fs::write(out.join("encoder.bin"), net.encode()).map_err(|e| e.to_string())?;
            fs::write(out.join("selected.txt"), format!("{step}\n")).map_err(|e| e.to_string())?;
        }
    }
    net.restore(&fs::read(out.join("encoder.bin")).map_err(|e| e.to_string())?)?;
    let gap = matcher::calibrate(&valid, &net);
    fs::write(out.join("margin.txt"), format!("{gap}\n")).map_err(|e| e.to_string())?;
    Ok(())
}
fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    use matcher::refine;
    if let [cmd, out, roots @ ..] = &args[..]
        && cmd == "names"
        && roots.len() >= 2
    {
        let roots: Vec<_> = roots.iter().map(Path::new).collect();
        return names::export(Path::new(out), &roots);
    }
    if let [cmd, roots @ ..] = &args[..]
        && cmd == "verbs"
        && !roots.is_empty()
    {
        return verbs::study(&roots.iter().map(Path::new).collect::<Vec<_>>());
    }
    if let [cmd, run, from, to] = &args[..]
        && cmd == "review"
    {
        return refine::review(Path::new(run), Path::new(from), Path::new(to));
    }
    if let [cmd, root, base, out, steps, extra @ ..] = &args[..]
        && cmd == "refine-wide"
        && extra.len() <= 1
    {
        let updates = steps
            .to_str()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .ok_or("expected a positive update count")?;
        return refine::train(
            Path::new(root),
            Path::new(base),
            Path::new(out),
            updates,
            true,
            extra.first().map(Path::new),
        );
    }
    if let [cmd, root, base, out, budget @ ..] = &args[..]
        && cmd == "refine"
    {
        let steps = match budget {
            [] => 200_000,
            [value] => value
                .to_str()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n > 0)
                .ok_or("expected a positive update count")?,
            _ => return Err("refine IMAGES BASE NEW_RUN [UPDATES]".into()),
        };
        return refine::train(
            Path::new(root),
            Path::new(base),
            Path::new(out),
            steps,
            false,
            None,
        );
    }
    if let [cmd, run, from, to] = &args[..]
        && cmd == "match"
    {
        return matcher::report(Path::new(run), Path::new(from), Path::new(to));
    }
    let [cmd, root, out] = &args[..] else {
        return Err("train_encoder train|test|audit|audit-test IMAGES RUN, refine IMAGES BASE NEW_RUN [UPDATES], refine-wide IMAGES BASE NEW_RUN UPDATES [EXTRA_IMAGES], match|review RUN LEFT.elf RIGHT.elf, or group RUN INPUT.elf".into());
    };
    let (root, out) = (Path::new(root), Path::new(out));
    if cmd == "group" {
        refine::group(root, out)
    } else if cmd == "audit" || cmd == "audit-test" {
        refine::audit(root, out, cmd == "audit-test")
    } else if cmd == "train" {
        train(root, out)
    } else if cmd == "test" {
        score::evaluate(root, out)
    } else {
        Err("expected train, test, group, audit or audit-test".into())
    }
}
