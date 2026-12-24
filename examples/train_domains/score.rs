//! All comparisons use the same frozen weights. A neighbour contributes
//! only its own prediction, never its label or another pooled prediction.
use super::{
    Model,
    data::{LABELS, Project},
};
use std::{collections::BTreeSet, fmt::Write as _, fs, path::Path};

type Votes = [f32; 4];
fn probabilities(logits: Votes) -> Votes {
    let peak = logits.into_iter().fold(f32::NEG_INFINITY, f32::max);
    let exp = logits.map(|v| (v - peak).exp());
    let total = exp.iter().sum::<f32>();
    exp.map(|v| v / total)
}

fn pooled(scores: &[Votes], i: usize, peers: &BTreeSet<usize>) -> Votes {
    if peers.is_empty() {
        return scores[i];
    }
    let mut total = [0.; 4];
    for &p in peers {
        for (sum, x) in total.iter_mut().zip(scores[p]) {
            *sum += x;
        }
    }
    std::array::from_fn(|k| 0.5 * (scores[i][k] + total[k] / peers.len() as f32))
}

// Same-sized random groups within the archive. This is an evaluation
// control for the fact that an entire library carries a single weak label.
fn control(random: &mut impl FnMut() -> u32, n: usize, i: usize, count: usize) -> BTreeSet<usize> {
    let mut peers = BTreeSet::new();
    while peers.len() < count {
        let p = random() as usize % n;
        if p != i {
            peers.insert(p);
        }
    }
    peers
}

fn winner(scores: Votes) -> usize {
    (0..4)
        .max_by(|&a, &b| scores[a].total_cmp(&scores[b]))
        .unwrap()
}

pub fn measure(model: &Model, projects: &[Project], path: &Path) -> Result<f64, String> {
    let mut report = String::from(
        "project\tdomain\tn\tcall_users\tdata_users\tlinked\tsingle\tcalls\tdata\tcombined\trandom\tlinked_single\tlinked_combined\n",
    );
    let mut rng = super::mlp::generator(16723);
    let mut totals = [[0.; 5]; 4];
    let mut counts = [0usize; 4];
    for p in projects {
        let g = &p.graph;
        let scores: Vec<_> = g
            .inputs
            .iter()
            .map(|row| probabilities(model.forward(row).1))
            .collect();
        let n = scores.len();
        let mut hits = [0usize; 5];
        let mut linked = [0usize; 3];
        for i in 0..n {
            let calls = &g.calls[i];
            let data = &g.data[i];
            let both = calls.union(data).copied().collect();
            let combined = pooled(&scores, i, &both);
            let random = control(&mut rng, n, i, both.len());
            let predictions = [
                scores[i],
                pooled(&scores, i, calls),
                pooled(&scores, i, data),
                combined,
                pooled(&scores, i, &random),
            ];
            for (hit, v) in hits.iter_mut().zip(predictions) {
                *hit += usize::from(winner(v) == p.class);
            }
            if !both.is_empty() {
                linked[0] += 1;
                linked[1] += usize::from(winner(scores[i]) == p.class);
                linked[2] += usize::from(winner(combined) == p.class);
            }
        }
        let users = |sets: &[BTreeSet<usize>]| sets.iter().filter(|s| !s.is_empty()).count();
        let rates = hits.map(|k| k as f64 / n as f64);
        write!(
            report,
            "{}\t{}\t{n}\t{}\t{}\t{}",
            p.name,
            LABELS[p.class],
            users(&g.calls),
            users(&g.data),
            linked[0]
        )
        .unwrap();
        for r in rates {
            write!(report, "\t{r:.6}").unwrap();
        }
        writeln!(report, "\t{}\t{}", linked[1], linked[2]).unwrap();
        for (total, r) in totals[p.class].iter_mut().zip(rates) {
            *total += r;
        }
        counts[p.class] += 1;
    }
    // Average within project, then within domain, then across domains.
    let mean: [f64; 5] =
        std::array::from_fn(|k| (0..4).map(|d| totals[d][k] / counts[d] as f64).sum::<f64>() / 4.);
    println!(
        "{} single {:.3} calls {:.3} data {:.3} combined {:.3} random {:.3}",
        path.display(),
        mean[0],
        mean[1],
        mean[2],
        mean[3],
        mean[4]
    );
    fs::write(path, report).map_err(|e| e.to_string())?;
    Ok(mean[3])
}

// Diagnostic only. Collapse whole connected components, then shuffle
// their membership within the project while keeping group sizes fixed.
fn components(graph: &super::data::Graph) -> Vec<Vec<usize>> {
    let mut seen = vec![false; graph.inputs.len()];
    let mut groups = Vec::new();
    for i in 0..seen.len() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        let mut group = vec![i];
        let mut next = 0;
        while next < group.len() {
            let j = group[next];
            next += 1;
            for &k in graph.calls[j].union(&graph.data[j]) {
                if !std::mem::replace(&mut seen[k], true) {
                    group.push(k);
                }
            }
        }
        groups.push(group);
    }
    groups
}

pub fn audit_groups(model: &Model, projects: &[Project], path: &Path) -> Result<(), String> {
    let mut report = String::from(
        "project\tdomain\tgroups\tlargest\tlinked\tsingle_hits\tgroup_hits\tmean_shuffled_hits\n",
    );
    let mut random = super::mlp::generator(48215);
    for p in projects {
        let scores: Vec<_> = p
            .graph
            .inputs
            .iter()
            .map(|row| probabilities(model.forward(row).1))
            .collect();
        let correct = |group: &[usize]| {
            let sums = std::array::from_fn(|k| group.iter().map(|&i| scores[i][k]).sum::<f32>());
            usize::from(winner(sums) == p.class) * group.len()
        };
        let groups: Vec<_> = components(&p.graph)
            .into_iter()
            .filter(|g| g.len() > 1)
            .collect();
        let mut members = groups.iter().flatten().copied().collect::<Vec<_>>();
        let single = members
            .iter()
            .filter(|&&i| winner(scores[i]) == p.class)
            .count();
        let hits: usize = groups.iter().map(|g| correct(g)).sum();
        let mut shuffled = 0;
        for _ in 0..100 {
            for i in (1..members.len()).rev() {
                members.swap(i, random() as usize % (i + 1));
            }
            let mut rows = members.as_slice();
            for g in &groups {
                let (head, tail) = rows.split_at(g.len());
                shuffled += correct(head);
                rows = tail;
            }
        }
        writeln!(
            report,
            "{}\t{}\t{}\t{}\t{}\t{single}\t{hits}\t{:.2}",
            p.name,
            LABELS[p.class],
            groups.len(),
            groups.iter().map(Vec::len).max().unwrap_or(0),
            members.len(),
            shuffled as f64 / 100.
        )
        .unwrap();
    }
    fs::write(path, report).map_err(|e| e.to_string())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn one_vote_per_peer_and_no_votes_for_isolated_nodes() {
        let scores = [[1., 0., 0., 0.], [0., 1., 0., 0.], [0., 0., 1., 0.]];
        assert_eq!(pooled(&scores, 0, &BTreeSet::new()), scores[0]);
        assert_eq!(
            pooled(&scores, 0, &BTreeSet::from([1, 1, 2])),
            [0.5, 0.25, 0.25, 0.]
        );
    }

    #[test]
    fn components_join_both_edge_types_and_keep_isolates() {
        let graph = super::super::data::Graph {
            inputs: vec![[0.; super::super::features::WIDTH]; 4],
            calls: vec![
                BTreeSet::from([1]),
                BTreeSet::from([0]),
                BTreeSet::new(),
                BTreeSet::new(),
            ],
            data: vec![
                BTreeSet::new(),
                BTreeSet::from([3]),
                BTreeSet::new(),
                BTreeSet::from([1]),
            ],
        };
        assert_eq!(components(&graph), [vec![0, 1, 3], vec![2]]);
    }
}
