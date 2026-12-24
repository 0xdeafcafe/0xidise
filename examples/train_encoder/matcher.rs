//! Map-free search. A mutual, separated match is a review candidate only.
use super::{
    data::{self, Body, Project},
    encoder::{Encoder, dot},
    mlp,
};
use std::{fmt::Write as _, fs, path::Path};

#[path = "refine.rs"]
pub mod refine;

#[derive(Clone, Copy)]
struct Top {
    ids: [usize; 5],
    scores: [f32; 5],
}
impl Default for Top {
    fn default() -> Self {
        Self {
            ids: [usize::MAX; 5],
            scores: [f32::NEG_INFINITY; 5],
        }
    }
}
impl Top {
    fn offer(&mut self, id: usize, score: f32) {
        if score <= self.scores[4] {
            return;
        }
        let pos = self.scores.partition_point(|&s| s >= score);
        self.scores[pos..].rotate_right(1);
        self.ids[pos..].rotate_right(1);
        self.scores[pos] = score;
        self.ids[pos] = id;
    }
    fn gap(self) -> f32 {
        if self.scores[1].is_finite() {
            self.scores[0] - self.scores[1]
        } else {
            0.
        }
    }
}
struct Search {
    forward: Vec<Top>,
    reverse: Vec<Top>,
}
impl Search {
    fn new(model: &Encoder, left: &[Body], right: &[Body]) -> Self {
        let embed = |rows: &[Body]| {
            rows.iter()
                .enumerate()
                .filter(|(_, b)| data::eligible(b))
                .map(|(i, b)| (i, model.vector(b, true)))
                .collect::<Vec<_>>()
        };
        let mut forward = vec![Top::default(); left.len()];
        let mut reverse = vec![Top::default(); right.len()];
        let targets = embed(right);
        for (i, x) in embed(left) {
            for (j, y) in &targets {
                let s = dot(&x, y);
                forward[i].offer(*j, s);
                reverse[*j].offer(i, s);
            }
        }
        Self { forward, reverse }
    }
    fn margin(&self, i: usize) -> f32 {
        let top = self.forward[i];
        if let Some(back) = self.reverse.get(top.ids[0])
            && back.ids[0] == i
        {
            top.gap().min(back.gap())
        } else {
            0.
        }
    }
}

pub fn calibrate(valid: &[Project], net: &Encoder) -> f32 {
    let mut trials = vec![];
    for p in valid {
        let search = Search::new(net, &p.left, &p.right);
        for x in &p.pairs {
            trials.push((
                search.margin(x.left),
                search.forward[x.left].ids[0] == x.right,
            ));
        }
    }
    // Lowest gap reaching 90% empirical precision on at least 30
    // validation queries with known counterparts. Otherwise flag nothing.
    for step in 1..=200 {
        let t = step as f32 / 100.;
        let mut total = 0;
        let mut hits = 0;
        for &(gap, hit) in &trials {
            if gap >= t {
                total += 1;
                hits += usize::from(hit);
            }
        }
        if total >= 30 && hits * 10 >= 9 * total {
            eprintln!("validation gap {t}, {hits}/{total} correct");
            return t;
        }
    }
    3.
}
pub fn check(test: &[Project], net: &Encoder, cutoff: f32, out: &Path) -> Result<(), String> {
    let mut table="project\tqueries\ttarget_pool\ttop1_hits\ttop5_hits\tflagged\tcorrect_flags\tother_queries\tother_flags\n".to_string();
    let mut open = String::from(
        "project\tqueries\teligible_counterpart\tflagged\tcorrect_flags\tflagged_missing\tother_flags\n",
    );
    for (index, p) in test.iter().enumerate() {
        let search = Search::new(net, &p.left, &p.right);
        let mut hits = [0usize; 4];
        for x in &p.pairs {
            let top = search.forward[x.left];
            let flag = search.margin(x.left) >= cutoff;
            hits[0] += usize::from(top.ids[0] == x.right && top.gap() > 0.);
            hits[1] += usize::from(top.ids.contains(&x.right));
            hits[2] += usize::from(flag);
            hits[3] += usize::from(flag && top.ids[0] == x.right);
        }
        // Unrelated-target stress test, same queries and frozen cutoff.
        let other = &test[(index + 1) % test.len()];
        let unrelated = Search::new(net, &p.left, &other.right);
        let flags = p
            .pairs
            .iter()
            .filter(|x| unrelated.margin(x.left) >= cutoff)
            .count();
        let (mut all, mut paired, mut review, mut right, mut missing, mut other_flags) =
            (0, 0, 0, 0, 0, 0);
        for (i, b) in p.left.iter().enumerate() {
            if !data::eligible(b) {
                continue;
            }
            all += 1;
            let truth = p.counterparts[i];
            paired += usize::from(truth.is_some());
            other_flags += usize::from(unrelated.margin(i) >= cutoff);
            if search.margin(i) >= cutoff {
                review += 1;
                right += usize::from(truth == Some(search.forward[i].ids[0]));
                missing += usize::from(truth.is_none());
            }
        }
        writeln!(
            open,
            "{}\t{all}\t{paired}\t{review}\t{right}\t{missing}\t{other_flags}",
            p.name
        )
        .unwrap();
        let [one, five, n, correct] = hits;
        writeln!(
            table,
            "{}\t{}\t{}\t{one}\t{five}\t{n}\t{correct}\t{}\t{flags}",
            p.name,
            p.pairs.len(),
            p.right.iter().filter(|b| data::eligible(b)).count(),
            p.pairs.len()
        )
        .unwrap();
    }
    fs::write(out.join("all-queries.tsv"), open).map_err(|e| e.to_string())?;
    fs::write(out.join("full-pool.tsv"), table).map_err(|e| e.to_string())
}

pub fn cutoff(run: &Path) -> Result<f32, String> {
    let cutoff = fs::read_to_string(run.join("margin.txt"))
        .map_err(|e| e.to_string())?
        .trim()
        .parse::<f32>()
        .map_err(|e| e.to_string())?;
    if !(0.01..=3.).contains(&cutoff) {
        return Err("invalid gap".into());
    }
    Ok(cutoff)
}

pub fn report(run: &Path, from: &Path, to: &Path) -> Result<(), String> {
    let mut net = Encoder::new(&mut mlp::generator(1));
    net.restore(&fs::read(run.join("encoder.bin")).map_err(|e| e.to_string())?)?;
    let cutoff = cutoff(run)?;
    let (a, left) = data::image(from)?;
    let (b, right) = data::image(to)?;
    let search = Search::new(&net, &left, &right);
    println!("entry\tbest\tcosine\tmutual_gap\tpriority\tshortlist");
    for (i, top) in search.forward.iter().enumerate() {
        let Some(&best) = b.ids.get(top.ids[0]) else {
            continue;
        };
        let gap = search.margin(i);
        let list = top
            .ids
            .iter()
            .filter_map(|&id| b.ids.get(id))
            .map(|v| format!("{v:08x}"))
            .collect::<Vec<_>>();
        let label = if gap >= cutoff { "review" } else { "abstain" };
        println!(
            "{:08x}\t{best:08x}\t{:.6}\t{gap:.6}\t{label}\t{}",
            a.ids[i],
            top.scores[0],
            list.join(",")
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ties_one_candidate_and_nonreciprocal_matches_abstain() {
        let mut a = Top::default();
        a.offer(0, 0.9);
        assert_eq!(a.gap(), 0.);
        a.offer(1, 0.8);
        let mut b = Top::default();
        b.offer(0, 0.88);
        b.offer(1, 0.86);
        let mut s = Search {
            forward: vec![a],
            reverse: vec![b],
        };
        assert!((s.margin(0) - 0.02).abs() < 1e-6);
        s.reverse[0].offer(2, 0.88);
        assert_eq!(s.margin(0), 0.);
        s.reverse[0].offer(3, 0.99);
        assert_eq!(s.margin(0), 0.);
    }
    #[test]
    fn ranks_keep_only_the_five_closest() {
        let mut t = Top::default();
        for i in [1, 3, 4, 0, 6, 5, 2] {
            t.offer(i, i as f32);
        }
        assert_eq!(t.ids, [6, 5, 4, 3, 2]);
    }
}
