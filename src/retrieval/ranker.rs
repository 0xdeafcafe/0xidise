//! Shared scoring path for reference matching and offline model evaluation.
use super::{
    data::{self, Body, sparse_dot},
    encoder::{Encoder, dot},
    graph::Graph,
    mlp,
    search::{Search, Top},
};
pub(crate) type Net = mlp::Mlp<48, 2, 32>;
pub(crate) type X = [f32; 48];

pub(crate) fn score(net: &Net, x: &X) -> f32 {
    let [no, yes] = net.forward(x).1;
    1. / (1. + (no - yes).exp())
}

pub(crate) fn common(a: &Body, b: &Body, cos: f32) -> X {
    let mut x = [0.; 48];
    for ((l, r), features) in a
        .cues
        .iter()
        .zip(&b.cues)
        .zip(x[40..].as_chunks_mut::<4>().0)
    {
        let hits = l.intersection(r).count() as f32;
        features.copy_from_slice(&[
            hits / (l.len().max(1) as f32),
            hits / (r.len().max(1) as f32),
            hits.ln_1p(),
            (l.len().abs_diff(r.len()) as f32).ln_1p(),
        ]);
    }
    x[..5].copy_from_slice(&[
        cos,
        sparse_dot(&a.local, &b.local),
        sparse_dot(&a.histogram, &b.histogram),
        sparse_dot(&a.peers, &b.peers),
        a.stats.iter().zip(b.stats).map(|(x, y)| x * y).sum(),
    ]);
    x
}

pub(crate) fn adjacency(g: &Graph) -> Vec<Vec<usize>> {
    let mut lists = vec![vec![]; g.ids.len()];
    for e in &g.edges {
        lists[e.a].push(e.b);
        lists[e.b].push(e.a);
    }
    for row in &mut lists {
        row.sort_unstable()
    }
    lists
}

// How many neighbours independently point into the proposed neighbourhood?
pub(crate) fn support(src: &[usize], dst: &[usize], tops: &[Top]) -> [f32; 2] {
    let mut count = 0.;
    let mut strong = 0.;
    for &i in src {
        let top = tops[i];
        if top.gap() > 0. && dst.binary_search(&top.ids[0]).is_ok() {
            count += 1.;
            strong += (top.gap() * 12.).min(1.);
        }
    }
    let n = (src.len() + 1) as f32;
    [count / n, strong / n]
}
pub(crate) struct Query {
    pub(crate) i: usize,
    #[allow(dead_code)] // Margin-only baseline in the training benchmark.
    pub(crate) margin: f32,
    pub(crate) choices: Vec<(usize, X)>,
}
impl Query {
    pub(crate) fn rank(&self, net: &Net) -> Option<(usize, f32)> {
        let mut best = None;
        let mut second = 0f32;
        for (j, x) in &self.choices {
            let v = score(net, x);
            if best.is_none_or(|(_, s)| v > s) {
                second = best.map_or(0., |(_, s)| s);
                best = Some((*j, v));
            } else {
                second = second.max(v);
            }
        }
        // With no alternative, or an exact tie, abstain.
        best.filter(|(_, s)| self.choices.len() > 1 && *s > second)
            .map(|(j, s)| (j, s * (1. - second)))
    }
}
pub(crate) fn queries(
    enc: &Encoder,
    a: &Graph,
    left: &[Body],
    b: &Graph,
    right: &[Body],
    wide: bool,
) -> Vec<Query> {
    let search = Search::new(enc, left, right);
    let index = wide.then(|| super::structure::Index::new(left, right));
    let targets: Vec<_> = right
        .iter()
        .map(|b| (wide && data::eligible(b)).then(|| (enc.vector(b, true), enc.vector(b, false))))
        .collect();
    let l = adjacency(a);
    let r = adjacency(b);
    let nl = left.iter().filter(|v| data::eligible(v)).count();
    let nr = right.iter().filter(|v| data::eligible(v)).count();
    let anchors = (0..left.len())
        .filter(|&i| search.margin(i) >= 0.05)
        .count();
    let mut rows = vec![];
    for (i, &t) in search.forward.iter().enumerate() {
        if !data::eligible(&left[i]) {
            continue;
        }
        let mut choices = vec![];
        let v = enc.vector(&left[i], false);
        let mut candidates: Vec<_> = t
            .ids
            .iter()
            .copied()
            .zip(t.scores)
            .filter(|(id, _)| *id != usize::MAX)
            .collect();
        let hits = index.as_ref().map(|idx| idx.lookup(&left[i]));
        if let Some(hits) = &hits {
            let mut local = Top::default();
            let graph = enc.vector(&left[i], true);
            for (j, pair) in targets.iter().enumerate() {
                if let Some((_, body)) = pair {
                    local.offer(j, dot(&v, body));
                }
            }
            // Keep the original prefix intact for the margin control.
            for j in hits.extra().chain(local.ids) {
                if let Some(Some((vec, _))) = targets.get(j)
                    && !candidates.iter().any(|&(id, _)| id == j)
                {
                    candidates.push((j, dot(&graph, vec)));
                }
            }
        }
        for (j, cos) in candidates {
            let Some(body) = right.get(j) else { continue };
            let back = search.reverse[j];
            let mut x = common(&left[i], body, cos);
            let lead = |top: Top, id: usize| {
                let other = usize::from(top.ids[0] == id);
                if top.scores[other].is_finite() {
                    ((cos - top.scores[other]) * 10.).clamp(-2., 2.)
                } else {
                    0.
                }
            };
            let [lf, ls] = support(&l[i], &r[j], &search.forward);
            let [rf, rs] = support(&r[j], &l[i], &search.reverse);
            let self_anchor = usize::from(search.margin(i) >= 0.05);
            x[22..40].copy_from_slice(&[
                1.,
                lead(t, j),
                lead(back, i),
                targets[j].as_ref().map_or_else(
                    || dot(&v, &enc.vector(body, false)),
                    |(_, local)| dot(&v, local),
                ),
                lf,
                ls,
                rf,
                rs,
                lf.min(rf),
                ls.min(rs),
                (anchors - self_anchor) as f32 * 5. / (nl.min(nr) + 5) as f32,
                (l[i].len().min(r[j].len()) + 1) as f32 / (l[i].len().max(r[j].len()) + 1) as f32,
                f32::from(l[i].is_empty()),
                f32::from(r[j].is_empty()),
                (t.gap() * 10.).min(2.),
                (back.gap() * 10.).min(2.),
                f32::from(t.ids[0] == j),
                f32::from(back.ids[0] == i),
            ]);
            // The group task uses these slots for edge features. Match
            // rows and group rows have distinct task indicators.
            if let Some(hits) = &hits {
                x[6..22].copy_from_slice(&hits.features(j, &left[i], body));
            }
            choices.push((j, x));
        }
        rows.push(Query {
            i,
            margin: search.margin(i),
            choices,
        });
    }
    rows
}

// Require an unambiguous winner per target as well as per query.
pub(crate) fn rank(rows: &[Query], net: &Net) -> Vec<Option<(usize, f32)>> {
    let mut result: Vec<_> = rows.iter().map(|q| q.rank(net)).collect();
    let mut winners = std::collections::BTreeMap::new();
    for &(j, s) in result.iter().flatten() {
        let (best, tie) = winners.entry(j).or_insert((-1., false));
        if s > *best {
            *best = s;
            *tie = false
        } else if s == *best {
            *tie = true
        }
    }
    for r in &mut result {
        *r = r.filter(|(j, s)| winners[j] == (*s, false))
    }
    result
}

pub(crate) fn decode(bytes: &[u8]) -> Result<Net, String> {
    let mut net = Net::default();
    if !(bytes.starts_with(b"OXPAIR01") || bytes.starts_with(b"OXPAIR02"))
        || bytes.len() != 8 + 4 * net.parameters().count()
    {
        return Err("bad pair model".into());
    }
    for (w, b) in net.parameters().zip(bytes[8..].as_chunks::<4>().0) {
        *w = f32::from_le_bytes(*b);
        if !w.is_finite() {
            return Err("bad pair weight".into());
        }
    }
    Ok(net)
}
