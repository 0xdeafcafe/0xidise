//! Secondary check on the same held-out projects. Pool before revealing
//! source identities. Shuffling assignments keeps each body and label paired.
use super::{Domain, Graph, Map, Path, fs, mlp, predictions, ranges, stripped};
use std::fmt::Write as _;

fn classify(votes: &[Option<[f32; 4]>], groups: &[usize]) -> Vec<usize> {
    let mut scores = vec![[0.; 4]; groups.len()];
    for (v, &g) in votes.iter().zip(groups) {
        if let Some(v) = v {
            for (s, x) in scores[g].iter_mut().zip(v) {
                *s += x;
            }
        }
    }
    groups
        .iter()
        .map(|&g| {
            (0..4)
                .max_by(|&a, &b| scores[g][a].total_cmp(&scores[g][b]))
                .unwrap()
        })
        .collect()
}

pub fn mixed(
    root: &Path,
    out: &Path,
    domain: &Domain,
    net: &crate::graph::Model,
    resolution: f32,
    power: usize,
    baseline: f32,
) -> Result<(), String> {
    let mut report = String::from(
        "mix\tproject\tdomain\tn\tsingle_hits\tpooled_hits\tuniform_hits\tmean_shuffled_hits\n",
    );
    let mut random = mlp::generator(842563);
    for m in 1..=3 {
        let raw = fs::read(root.join(format!("mix{m}.elf"))).map_err(|e| e.to_string())?;
        let input = stripped::read(&raw)?;
        let graph = Graph::from(&input.nodes)?;
        let votes = predictions(&graph, &input, Some(domain));
        let eligible: Vec<_> = (0..votes.len()).filter(|&i| votes[i].is_some()).collect();
        let scores = graph.scores(net);
        let mut groups = graph.communities(&scores, resolution, power);
        let single = classify(&votes, &(0..votes.len()).collect::<Vec<_>>());
        let pooled = classify(&votes, &groups);
        let uniform = classify(&votes, &graph.communities(&scores, baseline, 0));
        let mut shuffle = vec![[0usize; 4]; votes.len()];
        for _ in 0..50 {
            for i in (1..eligible.len()).rev() {
                groups.swap(eligible[i], eligible[random() as usize % (i + 1)]);
            }
            for (counts, predicted) in shuffle.iter_mut().zip(classify(&votes, &groups)) {
                counts[predicted] += 1;
            }
        }
        let map =
            fs::read_to_string(root.join(format!("mix{m}.map"))).map_err(|e| e.to_string())?;
        let truth = ranges(&map, true)?;
        let mut hits = Map::new();
        let manifest: Vec<_> = include_str!("../train_domains/sources.tsv")
            .lines()
            .map(|s| s.split('\t').collect::<Vec<_>>())
            .collect();
        for i in eligible {
            let addr = graph.ids[i];
            let &(_, p) = truth
                .range(..=addr)
                .next_back()
                .filter(|(_, r)| addr < r.0)
                .ok_or("unmapped vote")?
                .1;
            let fields = &manifest[p];
            if fields[0] != "test" {
                return Err("non-test input".into());
            }
            let class = ["image", "compression", "text", "audio"]
                .iter()
                .position(|&s| s == fields[1])
                .ok_or("unknown class")?;
            let result = hits.entry((fields[2], fields[1])).or_insert([0usize; 5]);
            result[0] += 1;
            result[1] += usize::from(single[i] == class);
            result[2] += usize::from(pooled[i] == class);
            result[3] += usize::from(uniform[i] == class);
            result[4] += shuffle[i][class];
        }
        if hits.len() != 4 {
            return Err("missing project in mixed test".into());
        }
        for ((key, label), [n, s, p, u, r]) in hits {
            writeln!(
                report,
                "{m}\t{key}\t{label}\t{n}\t{s}\t{p}\t{u}\t{:.2}",
                r as f64 / 50.
            )
            .unwrap();
        }
    }
    fs::write(out.join("mixed.tsv"), report).map_err(|e| e.to_string())
}
