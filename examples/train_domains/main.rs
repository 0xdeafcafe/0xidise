//! Offline experiment. No weights or domain vocabulary enter the exporter.
mod archive;
mod data;
#[path = "../../src/retrieval/features.rs"]
mod features;
#[allow(dead_code)]
#[path = "../../src/mlp.rs"]
mod mlp;
mod score;
use data::{Project, Seen};
use std::{fs, path::Path};

type Model = mlp::Mlp<{ features::WIDTH }, 4, 32>;
const INTERVAL: usize = 100_000;
const STEPS: usize = 400_000;

fn train(
    model: &mut Model,
    random: &mut impl FnMut() -> u32,
    train: &[Project],
    valid: &[Project],
    out: &Path,
) -> Result<usize, String> {
    // Equal weight per domain and per project within a domain. A big
    // library shouldn't be able to dominate a label by sheer size.
    let mut groups: [Vec<_>; 4] = std::array::from_fn(|_| vec![]);
    for p in train {
        groups[p.class].push(&p.graph.inputs);
    }
    let mut best = (0, f64::NEG_INFINITY);
    for step in 1..=STEPS {
        let class = random() as usize % 4;
        let projects = &groups[class];
        let rows = projects[random() as usize % projects.len()];
        let mut x = rows[random() as usize % rows.len()];
        // Inverted feature dropout during training only.
        for value in &mut x {
            if random().is_multiple_of(8) {
                *value = 0.;
            } else {
                *value *= 8. / 7.;
            }
        }
        let rate = 0.02 / (1. + step as f32 / 50_000.);
        model.update_with_rate(&x, class, rate);
        if step % INTERVAL == 0 {
            let value = score::measure(model, valid, &out.join(format!("valid-{step}.tsv")))?;
            let bytes = model
                .parameters()
                .flat_map(|p| p.to_le_bytes())
                .collect::<Vec<_>>();
            fs::write(out.join(format!("{step}.bin")), bytes).map_err(|e| e.to_string())?;
            if value > best.1 {
                best = (step, value);
            }
            eprintln!("{step} updates, validation {:.2}%", 100. * value);
        }
    }
    Ok(best.0)
}

fn run(root: &Path, out: &Path) -> Result<(), String> {
    let mut seen = Seen::new();
    let training = data::load(root, "train", &mut seen)?;
    let validation = data::load(root, "valid", &mut seen)?;
    let mut random = mlp::generator(0x49ce201);
    let mut model = Model::new(&mut random);
    fs::create_dir(out).map_err(|e| format!("fresh output directory {}: {e}", out.display()))?;
    let best = train(&mut model, &mut random, &training, &validation, out)?;
    let bytes = fs::read(out.join(format!("{best}.bin"))).map_err(|e| e.to_string())?;
    if bytes.len() != model.parameters().count() * 4 {
        return Err("wrong checkpoint length".into());
    }
    for (weight, word) in model.parameters().zip(bytes.as_chunks::<4>().0) {
        *weight = f32::from_le_bytes(*word);
    }
    fs::write(out.join("selected.txt"), format!("{best}\n")).map_err(|e| e.to_string())?;
    // The test archives are opened only after the weights have been frozen.
    let test = data::load(root, "test", &mut seen)?;
    score::measure(&model, &training, &out.join("train.tsv"))?;
    let result = score::measure(&model, &test, &out.join("test.tsv"))?;
    score::audit_groups(&model, &test, &out.join("components.tsv"))?;
    println!("selected {best} updates, test {:.2}%", 100. * result);
    Ok(())
}
fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [root, out] = &args[..] else {
        return Err("train_domains ARCHIVE_DIR NEW_OUTPUT_DIR".into());
    };
    run(Path::new(root), Path::new(out))
}
