use super::{
    data::Project,
    encoder::{Encoder, dot},
};
use std::path::Path;
fn ranks(n: usize, score: impl Fn(usize, usize) -> f32) -> [f64; 3] {
    let mut totals = [0.; 3];
    for i in 0..n {
        let truth = score(i, i);
        let mut rank = 1;
        for j in 0..n {
            if i != j && score(i, j) >= truth {
                rank += 1;
            }
        }
        totals[0] += f64::from(rank == 1);
        totals[1] += f64::from(rank <= 5);
        totals[2] += 1. / rank as f64;
    }
    totals.map(|x| x / n as f64)
}
fn retrieval(p: &Project, net: &Encoder, context: bool) -> [f64; 3] {
    let left: Vec<_> = p
        .pairs
        .iter()
        .map(|x| net.vector(&p.left[x.left], context))
        .collect();
    let right: Vec<_> = p
        .pairs
        .iter()
        .map(|x| net.vector(&p.right[x.right], context))
        .collect();
    ranks(left.len(), |i, j| dot(&left[i], &right[j]))
}
pub fn validation(projects: &[Project], net: &Encoder) -> f64 {
    projects
        .iter()
        .map(|p| retrieval(p, net, true)[2])
        .sum::<f64>()
        / projects.len() as f64
}
use super::{
    data::{self, Bag},
    mlp,
};
use std::{collections::BTreeMap, fmt::Write as _, fs};

pub(super) fn sparse_dot(a: &Bag, b: &Bag) -> f32 {
    let (mut j, mut result) = (0, 0.);
    for &(k, v) in a {
        while j < b.len() && b[j].0 < k {
            j += 1;
        }
        if j < b.len() && b[j].0 == k {
            result += v * b[j].1;
        }
    }
    result
}

// Score every labelled pair, even functions with no graph connection.
// Avoid rewarding a trivial all-in-one answer on single-file projects.
fn module_f1(p: &Project, groups: &[usize]) -> Option<f64> {
    pair_f1(p.pairs.iter().map(|p| (p.right, p.unit)), groups)
}
pub(super) fn pair_f1(
    labels: impl Iterator<Item = (usize, usize)>,
    groups: &[usize],
) -> Option<f64> {
    let (hits, guess, truth, n) = pair_counts(labels, groups);
    (n > 1 && truth > 0).then(|| 2. * hits as f64 / (truth + guess) as f64)
}
pub(super) fn pair_counts(
    labels: impl Iterator<Item = (usize, usize)>,
    groups: &[usize],
) -> (u64, u64, u64, usize) {
    let mut actual = BTreeMap::new();
    let mut predicted = BTreeMap::new();
    let mut both = BTreeMap::new();
    let (mut truth, mut guess, mut hits) = (0u64, 0u64, 0u64);
    for (right, unit) in labels {
        let g = groups[right];
        let a = actual.entry(unit).or_insert(0);
        let b = predicted.entry(g).or_insert(0);
        let c = both.entry((unit, g)).or_insert(0);
        truth += *a;
        guess += *b;
        hits += *c;
        *a += 1;
        *b += 1;
        *c += 1;
    }
    (hits, guess, truth, actual.len())
}

pub(super) fn weights(p: &Project, net: &Encoder) -> Vec<f32> {
    let vecs: Vec<_> = p.right.iter().map(|b| net.vector(b, true)).collect();
    p.graph
        .edges
        .iter()
        .map(|e| (0.5 + 0.5 * dot(&vecs[e.a], &vecs[e.b])).clamp(0., 1.))
        .collect()
}

fn tune(valid: &[Project], net: &Encoder) -> Result<[(f32, usize); 2], String> {
    let scores: Vec<_> = valid.iter().map(|p| weights(p, net)).collect();
    let mut best = [(-1., (0., 0)); 2];
    for power in [0, 1, 2, 4] {
        for res in [0.25, 0.5, 1., 2., 4., 8.] {
            let f: Vec<_> = valid
                .iter()
                .zip(&scores)
                .filter_map(|(p, s)| module_f1(p, &p.graph.communities(s, res, power)))
                .collect();
            if f.is_empty() {
                return Err("no validation objects".into());
            }
            let avg = f.iter().sum::<f64>() / f.len() as f64;
            let record = &mut best[usize::from(power != 0)];
            if avg > record.0 {
                *record = (avg, (res, power));
            }
        }
    }
    eprintln!("validation module F1, (resolution, power) {best:?}");
    Ok(best.map(|x| x.1))
}

fn comparisons(p: &Project, net: &Encoder, initial: &Encoder) -> [(&'static str, [f64; 3]); 6] {
    let baseline = |method: usize| {
        ranks(p.pairs.len(), |i, j| {
            let a = &p.left[p.pairs[i].left];
            let b = &p.right[p.pairs[j].right];
            match method {
                0 => a.stats.iter().zip(b.stats).map(|(x, y)| x * y).sum(),
                1 => sparse_dot(&a.histogram, &b.histogram),
                _ => sparse_dot(&a.local, &b.local),
            }
        })
    };
    [
        ("statistics", baseline(0)),
        ("mnemonics", baseline(1)),
        ("shapes_pairs", baseline(2)),
        ("random_table", retrieval(p, initial, true)),
        ("body", retrieval(p, net, false)),
        ("graph", retrieval(p, net, true)),
    ]
}

pub fn evaluate(root: &Path, out: &Path) -> Result<(), String> {
    let initial = Encoder::new(&mut mlp::generator(0x3cd18a));
    let mut net = Encoder::new(&mut mlp::generator(0x3cd18a));
    net.restore(&fs::read(out.join("encoder.bin")).map_err(|e| e.to_string())?)?;
    let mut seen = data::Seen::new();
    drop(data::load(root, "train", &mut seen)?);
    let valid = data::load(root, "valid", &mut seen)?;
    let settings = tune(&valid, &net)?;
    let cutoff = super::matcher::cutoff(out)?;
    let test = data::load(root, "test", &mut seen)?;
    super::matcher::check(&test, &net, cutoff, out)?;
    let mut table = "project\tpairs\tmethod\ttop1\ttop5\tmrr\n".to_string();
    let mut modules = "project\tpaired_bodies\tuniform_f1\tencoder_f1\n".to_string();
    for p in &test {
        if p.pairs.is_empty() {
            return Err(format!("no test pairs for {}", p.name));
        }
        for (method, [one, five, mrr]) in comparisons(p, &net, &initial) {
            writeln!(
                table,
                "{}\t{}\t{method}\t{one:.7}\t{five:.7}\t{mrr:.7}",
                p.name,
                p.pairs.len()
            )
            .unwrap();
        }
        let s = weights(p, &net);
        let [base, learned] =
            settings.map(|(res, power)| module_f1(p, &p.graph.communities(&s, res, power)));
        if let (Some(a), Some(b)) = (base, learned) {
            writeln!(modules, "{}\t{}\t{a:.7}\t{b:.7}", p.name, p.pairs.len()).unwrap();
        }
    }
    for (name, body) in [
        ("retrieval.tsv", table),
        ("modules.tsv", modules),
        ("grouping.txt", format!("{settings:?}\n")),
    ] {
        fs::write(out.join(name), body).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ties_rank_last_in_the_tied_set() {
        let [one, five, mrr] = ranks(4, |_, _| 1.);
        assert_eq!([one, five, mrr], [0., 1., 0.25]);
    }
}
