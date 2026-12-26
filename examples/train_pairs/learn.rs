use super::*;
use std::collections::BTreeSet;
type Net = mlp::Mlp<N, 2, 24>;
struct Row {
    split: String,
    opt: String,
    project: String,
    x: [f32; N],
    baseline: [bool; K],
    y: [bool; K],
}
fn parse(path: &Path) -> Function {
    let mut files = Files::default();
    let [f] = files.read(path) else {
        panic!("expected one function in {}", path.display())
    };
    f.clone()
}
fn rows(root: &Path) -> Vec<Row> {
    let mut projects = BTreeMap::new();
    let mut seen = BTreeMap::<String, BTreeSet<String>>::new();
    let mut raw = Vec::new();
    for line in include_str!("projects.tsv").lines() {
        let cols: Vec<_> = line.split('\t').collect();
        let (split, project) = (cols[0], cols[1]);
        assert!(projects.insert(project, split).is_none());
        for opt in ["2", "s", "i586"] {
            let path = root.join(split).join(project).join(opt).join("pairs");
            if !path.exists() {
                continue;
            }
            let mut paths: Vec<_> = fs::read_dir(path)
                .unwrap()
                .map(|e| e.unwrap().path())
                .collect();
            paths.sort();
            for dir in paths {
                let c = parse(&dir.join("clean.rs"));
                let r = parse(&dir.join("rough.rs"));
                seen.entry(c.body.clone())
                    .or_default()
                    .insert(split.to_owned());
                raw.push((
                    c.body,
                    Row {
                        split: split.into(),
                        opt: opt.into(),
                        project: project.into(),
                        x: r.features,
                        baseline: r.labels,
                        y: c.labels,
                    },
                ));
            }
        }
    }
    let mut unique = BTreeSet::new();
    raw.into_iter()
        .filter(|(body, row)| {
            seen[body].len() == 1 && unique.insert((body.clone(), row.opt.clone()))
        })
        .map(|(_, r)| r)
        .collect()
}
#[derive(Default, Copy, Clone)]
struct Score {
    tp: u32,
    fp: u32,
    miss: u32,
}
impl Score {
    fn add(&mut self, guess: bool, truth: bool) {
        match (guess, truth) {
            (true, true) => self.tp += 1,
            (true, false) => self.fp += 1,
            (false, true) => self.miss += 1,
            _ => {}
        }
    }
    fn f1(self) -> f32 {
        (2 * self.tp) as f32 / (2 * self.tp + self.fp + self.miss).max(1) as f32
    }
}
fn prob(net: &Net, x: &[f32; N]) -> f32 {
    let (_, [no, yes]) = net.forward(x);
    1. / (1. + (no - yes).exp())
}
fn score(rows: &[&Row], net: &Net, k: usize, threshold: f32) -> (Score, Score) {
    let (mut predicted, mut baseline) = (Score::default(), Score::default());
    for r in rows {
        predicted.add(prob(net, &r.x) >= threshold, r.y[k]);
        baseline.add(r.baseline[k], r.y[k]);
    }
    (predicted, baseline)
}
pub(super) fn train(root: &Path, out: &Path) {
    let all = rows(root);
    let select = |s: &str| all.iter().filter(|r| r.split == s).collect::<Vec<_>>();
    let (train, valid, test) = (select("train"), select("validation"), select("test"));
    eprintln!(
        "train {} validation {} test {}",
        train.len(),
        valid.len(),
        test.len()
    );
    assert!(
        !train.is_empty() && !valid.is_empty() && !test.is_empty(),
        "missing split"
    );
    let mut curve = String::from("label\tupdates\tvalidation_f1\tthreshold\n");
    let mut bytes = b"OXPAIR01".to_vec();
    println!(
        "label\topt\tn\ttrain_positive\tvalid_positive\ttp\tfp\tfn\tf1\trough_f1\tthreshold\tproject"
    );
    for (k, name) in LABELS.iter().enumerate() {
        let mut rng = mlp::generator(424242 + k as u32);
        let mut net = Net::new(&mut rng);
        let mut order = train.clone();
        let positives = train.iter().filter(|r| r.y[k]).count();
        let support = valid.iter().filter(|r| r.y[k]).count();
        let mut steps = vec![train.len() * 30, 100_000, 200_000, 400_000];
        steps.sort_unstable();
        steps.dedup();
        let mut threshold = 2.0_f32;
        let mut best = -1.0_f32;
        let mut saved = Vec::new();
        let mut chosen = 0;
        for update in 1..=*steps.last().unwrap() {
            let at = (update - 1) % order.len();
            if at == 0 {
                for i in (1..order.len()).rev() {
                    order.swap(i, rng() as usize % (i + 1));
                }
            }
            let r = order[at];
            let epoch = (update - 1) / order.len();
            net.update_with_rate(&r.x, usize::from(r.y[k]), 0.012 / (1. + epoch as f32 / 10.));
            if !steps.contains(&update) {
                continue;
            }
            let mut cutoff = 2.0;
            let mut point = 0.;
            if positives >= 5 && support >= 2 && positives < train.len() {
                for step in (1..=19).rev() {
                    let t = step as f32 / 20.;
                    let f1 = score(&valid, &net, k, t).0.f1();
                    if f1 > point {
                        cutoff = t;
                        point = f1;
                    }
                }
            }
            curve.push_str(&format!("{name}\t{update}\t{point:.5}\t{cutoff}\n"));
            if point > best {
                best = point;
                threshold = cutoff;
                chosen = update;
                saved = net.parameters().map(|x| *x).collect();
            }
        }
        for (p, value) in net.parameters().zip(saved) {
            *p = value;
        }
        eprintln!("{name} selected {chosen} updates, validation F1 {best:.4}");
        bytes.extend(threshold.to_le_bytes());
        for value in net.parameters() {
            bytes.extend(value.to_le_bytes());
        }
        for opt in ["2", "s", "i586"] {
            for project in test
                .iter()
                .map(|r| r.project.as_str())
                .collect::<BTreeSet<_>>()
            {
                let sample = test
                    .iter()
                    .copied()
                    .filter(|r| r.opt == opt && r.project == project)
                    .collect::<Vec<_>>();
                let (s, b) = score(&sample, &net, k, threshold);
                println!(
                    "{name}\t{opt}\t{}\t{positives}\t{support}\t{}\t{}\t{}\t{:.4}\t{:.4}\t{threshold}\t{project}",
                    sample.len(),
                    s.tp,
                    s.fp,
                    s.miss,
                    s.f1(),
                    b.f1()
                );
            }
        }
    }
    fs::write(out.join("validation.tsv"), curve).unwrap();
    fs::write(out.join("structure.bin"), bytes).unwrap();
}
pub(super) fn suggest(model: &Path, root: &Path) {
    let bytes = fs::read(model).unwrap();
    let mut words = bytes
        .strip_prefix(b"OXPAIR01")
        .expect("unknown model")
        .chunks_exact(4);
    let mut next = || f32::from_le_bytes(words.next().unwrap().try_into().unwrap());
    let nets = LABELS.map(|name| {
        let threshold = next();
        let mut net = Net::default();
        for p in net.parameters() {
            *p = next();
        }
        (name, threshold, net)
    });
    assert!(words.next().is_none() && words.remainder().is_empty());
    println!("entry\tlabel\tprobability");
    for (entry, f) in rough(root) {
        for (name, t, net) in &nets {
            let p = prob(net, &f.features);
            if p >= *t {
                println!("{entry}\t{name}\t{p:.5}");
            }
        }
    }
}
