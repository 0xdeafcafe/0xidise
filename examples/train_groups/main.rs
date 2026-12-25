mod benchmark;
#[path = "../../src/retrieval/features.rs"]
mod features;
#[path = "../../src/retrieval/graph.rs"]
mod graph;
#[path = "../../src/mlp.rs"]
#[allow(dead_code)]
mod mlp;
mod reports;
#[path = "../../src/retrieval/stripped.rs"]
mod stripped;
use benchmark::{Project, pairs};
use graph::Model;
use std::{collections::BTreeSet, fmt::Write as _, fs, path::Path};

type Result<T> = std::result::Result<T, String>;
fn save(model: &mut Model, path: &Path) -> Result<()> {
    fs::write(
        path,
        model
            .parameters()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>(),
    )
    .map_err(|e| e.to_string())
}
fn load<const I: usize, const O: usize, const H: usize>(path: &Path) -> Result<mlp::Mlp<I, O, H>> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut net = mlp::Mlp::default();
    if bytes.len() != net.parameters().count() * 4 {
        return Err("bad checkpoint size".into());
    }
    for (p, w) in net.parameters().zip(bytes.as_chunks::<4>().0) {
        *p = f32::from_le_bytes(*w);
        if !p.is_finite() {
            return Err("nonfinite weight".into());
        }
    }
    Ok(net)
}

fn objects(p: &Project) -> usize {
    p.labels
        .iter()
        .copied()
        .filter(|&v| v != usize::MAX)
        .collect::<BTreeSet<_>>()
        .len()
}

fn fit(train: &[Project], valid: &[Project], out: &Path) -> Result<()> {
    let mut rng = mlp::generator(7122991);
    let mut net = Model::new(&mut rng);
    let mut sets: [Vec<Vec<_>>; 2] = [vec![], vec![]];
    for p in train {
        let mut local = [vec![], vec![]];
        for e in &p.graph.edges {
            let (a, b) = (p.labels[e.a], p.labels[e.b]);
            if a != usize::MAX && b != usize::MAX {
                local[usize::from(a == b)].push(&e.x);
            }
        }
        for (samples, bucket) in local.into_iter().zip(&mut sets) {
            if !samples.is_empty() {
                bucket.push(samples);
            }
        }
    }
    if sets.iter().any(Vec::is_empty) {
        return Err("missing training class".into());
    }
    let mut best = (0, 0., 0, -1.);
    let mut baseline = (0., -1.);
    let mut log = "step\tresolution\tpower\tvalidation_f1\n".to_string();
    let valid: Vec<_> = valid.iter().filter(|p| objects(p) > 1).collect();
    if valid.is_empty() {
        return Err("no multi-object validation projects".into());
    }
    for step in 1..=400_000 {
        let label = rng() as usize % 2;
        let projects = &sets[label];
        let rows = &projects[rng() as usize % projects.len()];
        net.update_with_rate(
            rows[rng() as usize % rows.len()],
            label,
            0.015 / (1. + step as f32 / 80_000.),
        );
        if step % 100_000 != 0 {
            continue;
        }
        save(&mut net, &out.join(format!("{step}.bin")))?;
        let scores: Vec<_> = valid.iter().map(|p| p.graph.scores(&net)).collect();
        for power in 0..=4 {
            if power == 3 || (power == 0 && step != 100_000) {
                continue;
            }
            for resolution in [0.25, 0.5, 1., 2., 4., 8.] {
                let f1 = valid
                    .iter()
                    .zip(&scores)
                    .map(|(p, s)| pairs(&p.labels, &p.graph.communities(s, resolution, power)).f1())
                    .sum::<f64>()
                    / valid.len() as f64;
                writeln!(log, "{step}\t{resolution}\t{power}\t{f1:.6}").unwrap();
                if power == 0 {
                    if f1 > baseline.1 {
                        baseline = (resolution, f1);
                    }
                } else if f1 > best.3 {
                    best = (step, resolution, power, f1);
                }
            }
        }
    }
    fs::write(out.join("validation.tsv"), log).map_err(|e| e.to_string())?;
    println!(
        "selected {} updates, resolution {}, power {}, validation F1 {:.3}, uniform {:.3}",
        best.0, best.1, best.2, best.3, baseline.1
    );
    fs::write(
        out.join("selected.txt"),
        format!("{} {} {} {}\n", best.0, best.1, best.2, baseline.0),
    )
    .map_err(|e| e.to_string())
}

fn selected(out: &Path) -> Result<(Model, f32, usize, f32)> {
    let spec = fs::read_to_string(out.join("selected.txt")).map_err(|e| e.to_string())?;
    let fields: Vec<_> = spec.split_whitespace().collect();
    let [step, t, p, b] = fields[..] else {
        return Err("bad selection".into());
    };
    let step = step.parse::<usize>().map_err(|e| e.to_string())?;
    let power = p.parse::<usize>().map_err(|e| e.to_string())?;
    let resolution = t.parse::<f32>().map_err(|e| e.to_string())?;
    let baseline = b.parse::<f32>().map_err(|e| e.to_string())?;
    if !(1..=4).contains(&power)
        || ![resolution, baseline]
            .iter()
            .all(|x| (0.25..=8.).contains(x))
    {
        return Err("bad selection".into());
    }
    Ok((
        load(&out.join(format!("{step}.bin")))?,
        resolution,
        power,
        baseline,
    ))
}

fn evaluate(test: &[Project], out: &Path) -> Result<()> {
    let (net, resolution, power, baseline) = selected(out)?;
    let mut log="project\tnodes\tmatched\tobjects\tedges\tgroups\tactual_pairs\tpredicted_pairs\tcorrect_pairs\tf1\tuncut_f1\tuniform_f1\tshuffle_f1\tdomain_rows\tsingle_hits\tpooled_hits\twritten\tdefined\tassigned\tpure\tmean_shuffled_hits\n".to_string();
    let mut random = mlp::generator(12451);
    for p in test {
        let g = &p.graph;
        let mut scores = g.scores(&net);
        let groups = g.communities(&scores, resolution, power);
        let metric = pairs(&p.labels, &groups);
        let uncut = pairs(&p.labels, &g.groups(&scores, 0.)).f1();
        let uniform = pairs(&p.labels, &g.communities(&scores, baseline, 0)).f1();
        let mut shuffled = 0.;
        for _ in 0..50 {
            for i in (1..scores.len()).rev() {
                scores.swap(i, random() as usize % (i + 1));
            }
            shuffled += pairs(&p.labels, &g.communities(&scores, resolution, power)).f1();
        }
        writeln!(
            log,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.6}\t{uncut:.6}\t{uniform:.6}\t{:.6}\t{}",
            p.name,
            g.ids.len(),
            p.labels.iter().filter(|&&id| id != usize::MAX).count(),
            objects(p),
            g.edges.len(),
            groups.iter().collect::<BTreeSet<_>>().len(),
            metric.actual,
            metric.predicted,
            metric.hit,
            metric.f1(),
            shuffled / 50.,
            benchmark::auxiliary(p, &groups)
        )
        .unwrap();
    }
    fs::write(out.join("test.tsv"), log).map_err(|e| e.to_string())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let usage = "train_groups train ELF_DIR NEW_RUN | test ELF_DIR RUN DOMAIN_BIN | report RUN WORKSPACE NEW_OUTPUT";
    match args.as_slice() {
        [mode, root, out] if mode == "train" => {
            let out = Path::new(out);
            let train = benchmark::load(Path::new(root), "train", None)?;
            let valid = benchmark::load(Path::new(root), "valid", None)?;
            fs::create_dir(out).map_err(|e| e.to_string())?;
            fit(&train, &valid, out)
        }
        [mode, root, out, weights] if mode == "test" => {
            let domain = load(Path::new(weights))?;
            let test = benchmark::load(Path::new(root), "test", Some(&domain))?;
            evaluate(&test, Path::new(out))?;
            let (net, resolution, power, baseline) = selected(Path::new(out))?;
            benchmark::mixed(
                Path::new(root),
                Path::new(out),
                &domain,
                &net,
                resolution,
                power,
                baseline,
            )
        }
        [mode, run, workspace, out] if mode == "report" => {
            let (net, t, p, _) = selected(Path::new(run))?;
            reports::write(&net, t, p, Path::new(workspace), Path::new(out))
        }
        _ => Err(usage.into()),
    }
}
