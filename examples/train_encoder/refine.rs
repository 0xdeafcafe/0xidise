//! A single task-conditioned binary classifier on a frozen encoder.
//! Build inputs from stripped views before attaching any supervision.
use super::{Body, Encoder, Project, Search, Top, data, dot, mlp};
use crate::{
    affinity,
    graph::Graph,
    score::{pair_f1, sparse_dot, weights},
};
use std::{fmt::Write as _, fs, path::Path};

type Net = mlp::Mlp<48, 2, 32>;
type X = [f32; 48];

fn score(net: &Net, x: &X) -> f32 {
    let [no, yes] = net.forward(x).1;
    1. / (1. + (no - yes).exp())
}

fn common(a: &Body, b: &Body, cos: f32) -> X {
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

fn edges(enc: &Encoder, g: &Graph, bodies: &[Body]) -> Vec<X> {
    let vectors: Vec<_> = bodies.iter().map(|b| enc.vector(b, true)).collect();
    g.edges
        .iter()
        .map(|e| {
            let mut x = common(
                &bodies[e.a],
                &bodies[e.b],
                dot(&vectors[e.a], &vectors[e.b]),
            );
            x[5] = 1.;
            x[6..22].copy_from_slice(&e.x);
            x
        })
        .collect()
}

fn adjacency(g: &Graph) -> Vec<Vec<usize>> {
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
fn support(src: &[usize], dst: &[usize], tops: &[Top]) -> [f32; 2] {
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
struct Query {
    i: usize,
    margin: f32,
    choices: Vec<(usize, X)>,
}
impl Query {
    fn rank(&self, net: &Net) -> Option<(usize, f32)> {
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
fn queries(
    enc: &Encoder,
    a: &Graph,
    left: &[Body],
    b: &Graph,
    right: &[Body],
    wide: bool,
) -> Vec<Query> {
    let search = Search::new(enc, left, right);
    let index = wide.then(|| crate::structure::Index::new(left, right));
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

struct Rows {
    same: Vec<Query>,
    other: Vec<Query>,
    links: Vec<X>,
}
fn prepare(enc: &Encoder, projects: &[Project], wide: bool) -> Vec<Rows> {
    projects
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let search =
                |q: &Project| queries(enc, &p.left_graph, &p.left, &q.graph, &q.right, wide);
            Rows {
                same: search(p),
                other: search(&projects[(i + 1) % projects.len()]),
                links: edges(enc, &p.graph, &p.right),
            }
        })
        .collect()
}

type Pool = [Vec<X>; 4];
fn samples(projects: &[Project], rows: &[Rows]) -> Pool {
    let mut pool: Pool = std::array::from_fn(|_| vec![]);
    for (p, r) in projects.iter().zip(rows) {
        for (e, x) in p.graph.edges.iter().zip(&r.links) {
            if let (Some(a), Some(b)) = (p.units[e.a], p.units[e.b]) {
                pool[usize::from(a == b)].push(*x)
            }
        }
        for q in &r.same {
            for &(j, x) in &q.choices {
                pool[2 + usize::from(p.counterparts[q.i] == Some(j))].push(x)
            }
        }
        for q in &r.other {
            if let Some((_, x)) = q.choices.first() {
                pool[2].push(*x)
            }
        }
    }
    pool
}

fn balanced_loss(net: &Net, pool: &Pool) -> f64 {
    pool.iter()
        .enumerate()
        .map(|(k, rows)| {
            rows.iter()
                .map(|x| {
                    let y = score(net, x);
                    -f64::from(if k % 2 == 1 { y } else { 1. - y })
                        .max(1e-10)
                        .ln()
                })
                .sum::<f64>()
                / rows.len() as f64
        })
        .sum::<f64>()
        / 4.
}

// Require an unambiguous winner per target as well as per query.
fn rank(rows: &[Query], net: &Net) -> Vec<Option<(usize, f32)>> {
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

#[derive(Clone, Copy, Default)]
struct Stats {
    n: usize,
    paired: usize,
    flagged: usize,
    correct: usize,
    missing: usize,
    unrelated: usize,
}
impl Stats {
    fn fields(self) -> String {
        let Self {
            n,
            paired,
            flagged,
            correct,
            missing,
            unrelated,
        } = self;
        format!("{n}\t{paired}\t{flagged}\t{correct}\t{missing}\t{unrelated}")
    }
}
struct Trial {
    truth: Option<usize>,
    same: Option<(usize, f32)>,
    other: Option<(usize, f32)>,
}
fn trials(p: &Project, r: &Rows, net: Option<&Net>) -> Vec<Trial> {
    let select = |qs: &[Query]| match net {
        None => qs
            .iter()
            .map(|q| q.choices.first().map(|(j, _)| (*j, q.margin)))
            .collect(),
        Some(net) => rank(qs, net),
    };
    r.same
        .iter()
        .zip(select(&r.same))
        .zip(select(&r.other))
        .map(|((q, same), other)| Trial {
            truth: p.counterparts[q.i],
            same,
            other,
        })
        .collect()
}
// Pool all validation queries and one unrelated target per query.
// Each true counterpart contributes at most once. A missing prediction
// contributes zero. Equal scores enter together, independent of file order.
fn average_precision(ts: &[Trial]) -> f64 {
    let mut ranked = Vec::new();
    let mut positives = 0;
    for t in ts {
        positives += usize::from(t.truth.is_some());
        if let Some((id, s)) = t.same {
            ranked.push((s, t.truth == Some(id)))
        }
        if let Some((_, s)) = t.other {
            ranked.push((s, false))
        }
    }
    ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
    let (mut n, mut hits, mut sum) = (0, 0, 0.);
    for tied in ranked.chunk_by(|a, b| a.0 == b.0) {
        let correct = tied.iter().filter(|(_, ok)| *ok).count();
        n += tied.len();
        hits += correct;
        sum += correct as f64 * hits as f64 / n as f64;
    }
    sum / positives.max(1) as f64
}

fn measure(ts: &[Trial], threshold: f32) -> Stats {
    let mut s = Stats::default();
    for t in ts {
        s.n += 1;
        s.paired += usize::from(t.truth.is_some());
        if let Some((j, v)) = t.same
            && v >= threshold
        {
            s.flagged += 1;
            s.correct += usize::from(t.truth == Some(j));
            s.missing += usize::from(t.truth.is_none());
        }
        s.unrelated += usize::from(t.other.is_some_and(|(_, v)| v >= threshold));
    }
    s
}
fn threshold(ts: &[Trial]) -> f32 {
    // The full validation pool includes missing counterparts and a second
    // search against another library for every eligible query.
    (1..=1000)
        .map(|k| k as f32 / 1000.)
        .find(|&v| {
            let s = measure(ts, v);
            s.flagged >= 30 && 10 * s.correct >= 9 * s.flagged && s.unrelated * 100 <= s.n
        })
        .unwrap_or(2.)
}
fn modules(p: &Project, groups: &[usize]) -> Option<f64> {
    pair_f1(
        p.units
            .iter()
            .enumerate()
            .filter_map(|(i, &u)| Some((i, u?))),
        groups,
    )
}
fn tune(
    valid: &[Project],
    graphs: &[(&Graph, &[f32])],
    powers: &[usize],
) -> Result<(f32, usize), String> {
    let mut best = None;
    for &power in powers {
        for res in [0.25, 0.5, 1., 2., 4., 8.] {
            let f: Vec<_> = valid
                .iter()
                .zip(graphs)
                .filter_map(|(p, (g, s))| modules(p, &g.communities(s, res, power)))
                .collect();
            if f.is_empty() {
                return Err("no validation objects".into());
            }
            let mean = f.iter().sum::<f64>() / f.len() as f64;
            if best.is_none_or(|(v, _)| mean > v) {
                best = Some((mean, (res, power)))
            }
        }
    }
    best.map(|(_, args)| args)
        .ok_or_else(|| "empty resolution search".into())
}

fn encode(net: &mut Net, wide: bool) -> Vec<u8> {
    (if wide { b"OXPAIR02" } else { b"OXPAIR01" })
        .iter()
        .copied()
        .chain(net.parameters().flat_map(|x| x.to_le_bytes()))
        .collect()
}
fn decode(bytes: &[u8]) -> Result<Net, String> {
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
fn encoder(run: &Path) -> Result<Encoder, String> {
    let mut net = Encoder::new(&mut mlp::generator(1));
    net.restore(&fs::read(run.join("encoder.bin")).map_err(|e| e.to_string())?)?;
    Ok(net)
}
fn save(out: &Path, name: &str, bytes: impl AsRef<[u8]>) -> Result<(), String> {
    fs::write(out.join(name), bytes).map_err(|e| e.to_string())
}
pub fn train(
    root: &Path,
    base: &Path,
    out: &Path,
    steps: usize,
    wide: bool,
    extra: Option<&Path>,
) -> Result<(), String> {
    let mut enc = encoder(base)?;
    let gap = super::cutoff(base)?;
    let mut seen = data::Seen::new();
    let training = data::load(root, "train", &mut seen)?;
    let valid = data::load(root, "valid", &mut seen)?;
    let mut pool = samples(&training, &prepare(&enc, &training, wide));
    if let Some(extra) = extra {
        let more = data::load(extra, "train", &mut data::Seen::new())?;
        let extra_pool = samples(&more, &prepare(&enc, &more, wide));
        for (dst, src) in pool.iter_mut().zip(extra_pool) {
            dst.extend(src)
        }
    }
    let rows = prepare(&enc, &valid, wide);
    let check = samples(&valid, &rows);
    if pool.iter().chain(&check).any(Vec::is_empty) {
        return Err("empty task class".into());
    }
    fs::create_dir(out).map_err(|e| e.to_string())?;
    save(out, "encoder.bin", enc.encode())?;
    save(out, "margin.txt", format!("{gap}\n"))?;
    let mut rng = mlp::generator(0x58ab917);
    let mut net = Net::new(&mut rng);
    let mut log = if wide {
        "step\tbalanced_validation_loss\taverage_precision\tflags\tcorrect\tunrelated\n"
    } else {
        "step\tbalanced_validation_loss\n"
    }
    .to_string();
    let mut best = (f64::INFINITY, 0, vec![]);
    eprintln!(
        "train {:?}, valid {:?}",
        pool.each_ref().map(Vec::len),
        check.each_ref().map(Vec::len)
    );
    for step in 1..=steps {
        let class = rng() as usize % 4;
        let part = &pool[class];
        net.update_with_rate(
            &part[rng() as usize % part.len()],
            class % 2,
            0.012 / (1. + step as f32 / 60_000.),
        );
        if step % 10_000 == 0 || step == steps {
            let loss = balanced_loss(&net, &check);
            if !loss.is_finite() {
                return Err("unstable pair training".into());
            }
            let objective = if wide {
                let ts: Vec<_> = valid
                    .iter()
                    .zip(&rows)
                    .flat_map(|(p, r)| trials(p, r, Some(&net)))
                    .collect();
                let ap = average_precision(&ts);
                let stats = measure(&ts, threshold(&ts));
                writeln!(
                    log,
                    "{step}\t{loss:.8}\t{ap:.8}\t{}\t{}\t{}",
                    stats.flagged, stats.correct, stats.unrelated
                )
                .unwrap();
                // Prefer checkpoints with a qualifying review threshold.
                f64::from(stats.flagged == 0) - ap
            } else {
                writeln!(log, "{step}\t{loss:.8}").unwrap();
                loss
            };
            eprintln!("{step} validation loss {loss:.5}");
            if objective < best.0 {
                best = (objective, step, encode(&mut net, wide))
            }
        }
    }
    save(out, "pair-validation.tsv", log)?;
    // Calibrate each snapshot on the same validation projects. The last
    // update is a control and never replaces an earlier winner by default.
    write_checkpoint(out, &enc, &valid, &rows, best.1, &best.2)?;
    let last = out.join("last");
    fs::create_dir(&last).map_err(|e| e.to_string())?;
    save(&last, "encoder.bin", enc.encode())?;
    save(&last, "margin.txt", format!("{gap}\n"))?;
    write_checkpoint(&last, &enc, &valid, &rows, steps, &encode(&mut net, wide))
}
fn write_checkpoint(
    out: &Path,
    enc: &Encoder,
    valid: &[Project],
    rows: &[Rows],
    step: usize,
    bytes: &[u8],
) -> Result<(), String> {
    let net = decode(bytes)?;
    let ts: Vec<_> = valid
        .iter()
        .zip(rows)
        .flat_map(|(p, r)| trials(p, r, Some(&net)))
        .collect();
    let cutoff = threshold(&ts);
    let mut curve = "cutoff\tqueries\tpaired\tflagged\tcorrect\tmissing\tunrelated\n".to_string();
    for i in 1..=1000 {
        let v = i as f32 / 1000.;
        writeln!(curve, "{v}\t{}", measure(&ts, v).fields()).unwrap();
    }
    save(out, "validation-curve.tsv", curve)?;
    let sims: Vec<_> = valid.iter().map(|p| weights(p, enc)).collect();
    let links: Vec<Vec<f32>> = rows
        .iter()
        .map(|r| r.links.iter().map(|x| score(&net, x)).collect())
        .collect();
    let extended: Vec<_> = valid
        .iter()
        .map(|p| affinity::extend(&p.graph, &p.right))
        .collect();
    let extra: Vec<_> = extended.iter().map(|(g, s)| (g, s.as_slice())).collect();
    let sim: Vec<_> = valid
        .iter()
        .zip(&sims)
        .map(|(p, s)| (&p.graph, s.as_slice()))
        .collect();
    let links: Vec<_> = valid
        .iter()
        .zip(&links)
        .map(|(p, s)| (&p.graph, s.as_slice()))
        .collect();
    let params = [
        tune(valid, &sim, &[0])?,
        tune(valid, &sim, &[1, 2, 4])?,
        tune(valid, &links, &[1, 2, 4])?,
        tune(valid, &extra, &[1, 2, 4])?,
    ];
    let mut config = format!("{cutoff}\n");
    for (res, power) in params {
        writeln!(config, "{res} {power}").unwrap()
    }
    eprintln!(
        "step {step} cutoff {cutoff} stats {} groups {params:?}",
        measure(&ts, cutoff).fields()
    );
    save(out, "pair-selected.txt", format!("{step}\n"))?;
    save(out, "pair.bin", bytes)?;
    save(out, "pair-settings.txt", config)
}
struct Model {
    wide: bool,
    enc: Encoder,
    net: Net,
    cutoff: f32,
    params: [(f32, usize); 4],
}
impl Model {
    fn read(run: &Path) -> Result<Self, String> {
        let bytes = fs::read(run.join("pair.bin")).map_err(|e| e.to_string())?;
        let wide = bytes.starts_with(b"OXPAIR02");
        let net = decode(&bytes)?;
        let settings =
            fs::read_to_string(run.join("pair-settings.txt")).map_err(|e| e.to_string())?;
        let mut args = settings.split_whitespace();
        let cutoff = args
            .next()
            .and_then(|v| v.parse::<f32>().ok())
            .filter(|v| (0.001..=1.).contains(v) || *v == 2.)
            .ok_or("invalid review threshold")?;
        let mut params = [(0., 0); 4];
        for (i, p) in params.iter_mut().enumerate() {
            let res = args
                .next()
                .and_then(|v| v.parse::<f32>().ok())
                .filter(|v| [0.25, 0.5, 1., 2., 4., 8.].contains(v))
                .ok_or("invalid resolution")?;
            let power = args
                .next()
                .and_then(|v| v.parse::<usize>().ok())
                .filter(|&v| {
                    if i == 0 {
                        v == 0
                    } else {
                        matches!(v, 1 | 2 | 4)
                    }
                })
                .ok_or("invalid power")?;
            *p = (res, power)
        }
        if args.next().is_some() {
            return Err("trailing settings".into());
        }
        Ok(Self {
            wide,
            enc: encoder(run)?,
            net,
            cutoff,
            params,
        })
    }
    fn groups(&self, g: &Graph, links: &[X]) -> Vec<usize> {
        let scores: Vec<_> = links.iter().map(|x| score(&self.net, x)).collect();
        let (res, power) = self.params[2];
        g.communities(&scores, res, power)
    }
}

pub fn review(run: &Path, from: &Path, to: &Path) -> Result<(), String> {
    let m = Model::read(run)?;
    let (a, left) = data::image(from)?;
    let (b, right) = data::image(to)?;
    let qs = queries(&m.enc, &a, &left, &b, &right, m.wide);
    println!("entry\tpriority\ttarget\tscore");
    for (q, choice) in qs.iter().zip(rank(&qs, &m.net)) {
        let addr = a.ids[q.i];
        if let Some((j, s)) = choice
            && s >= m.cutoff
        {
            println!("{addr:08x}\treview\t{:08x}\t{s:.6}", b.ids[j])
        } else {
            println!("{addr:08x}\tabstain\t-\t-")
        }
    }
    Ok(())
}

pub fn group(run: &Path, path: &Path) -> Result<(), String> {
    let m = Model::read(run)?;
    let (g, b) = data::image(path)?;
    let learned = m.groups(&g, &edges(&m.enc, &g, &b));
    let (extended, scores) = affinity::extend(&g, &b);
    let (res, power) = m.params[3];
    let groups = extended.communities(&scores, res, power);
    println!("entry\tlearned_group\textended_group");
    for ((addr, group), old) in g.ids.iter().zip(groups).zip(learned) {
        println!("{addr:08x}\t{:08x}\t{:08x}", g.ids[old], g.ids[group])
    }
    Ok(())
}

// The audit path does no selection. Both controls and learned settings are
// fixed on the original validation split and compared on identical queries.
pub fn audit(root: &Path, run: &Path, original: bool) -> Result<(), String> {
    let m = Model::read(run)?;
    let gap = super::cutoff(run)?;
    let projects = data::load(
        root,
        if original { "test" } else { "fresh" },
        &mut data::Seen::new(),
    )?;
    let rows = prepare(&m.enc, &projects, m.wide);
    let mut ranked = vec![];
    let mut table =
        String::from("project\tmethod\tqueries\tpaired\tflagged\tcorrect\tmissing\tunrelated\n");
    let mut groups = String::from(
        "project\tlabelled\tuniform\tcosine\tlearned\tconnected_pairs\ttrue_pairs\textended_f1\textended_reachable\tuniform_hits\tuniform_false\textended_hits\textended_false\n",
    );
    let mut detail = String::from("project\tentry\ttruth\tproposed\tscore\tstatus\ttruth_rank\n");
    for (p, r) in projects.iter().zip(&rows) {
        for (name, net, cut) in [("margin", None, gap), ("learned", Some(&m.net), m.cutoff)] {
            let ts = trials(p, r, net);
            writeln!(table, "{}\t{name}\t{}", p.name, measure(&ts, cut).fields()).unwrap();
            if net.is_some() {
                for (q, t) in r.same.iter().zip(ts) {
                    if let Some((j, s)) = t.same {
                        ranked.push((s, t.truth == Some(j)));
                    }
                    let truth = t
                        .truth
                        .map(|j| format!("{:08x}", p.graph.ids[j]))
                        .unwrap_or_else(|| "-".into());
                    let (guess, s, status) = match t.same {
                        Some((j, s)) if s >= cut => (
                            format!("{:08x}", p.graph.ids[j]),
                            s,
                            if t.truth == Some(j) {
                                "correct"
                            } else if t.truth.is_none() {
                                "missing"
                            } else {
                                "wrong"
                            },
                        ),
                        _ => ("-".into(), 0., "abstain"),
                    };
                    writeln!(
                        detail,
                        "{}\t{:08x}\t{truth}\t{guess}\t{s:.6}\t{status}\t{}",
                        p.name,
                        p.left_graph.ids[q.i],
                        q.choices
                            .iter()
                            .position(|(id, _)| Some(*id) == t.truth)
                            .map_or(0, |i| i + 1)
                    )
                    .unwrap()
                }
            }
        }
        let sims = weights(p, &m.enc);
        let baseline = |(res, power)| modules(p, &p.graph.communities(&sims, res, power));
        if let (Some(a), Some(b), Some(c)) = (
            baseline(m.params[0]),
            baseline(m.params[1]),
            modules(p, &m.groups(&p.graph, &r.links)),
        ) {
            let components = p.graph.groups(&sims, 0.);
            let (connected, _, total) = affinity::counts(&p.units, &components);
            let (extended, scores) = affinity::extend(&p.graph, &p.right);
            let (res, power) = m.params[3];
            let prediction = extended.communities(&scores, res, power);
            let extended_f1 = modules(p, &prediction).unwrap();
            let (reach, _, _) = affinity::counts(&p.units, &extended.groups(&scores, 0.));
            let (hits, guesses, _) = affinity::counts(&p.units, &prediction);
            let (res, power) = m.params[0];
            let (base, all, _) =
                affinity::counts(&p.units, &p.graph.communities(&sims, res, power));
            writeln!(
                groups,
                "{}\t{}\t{a:.6}\t{b:.6}\t{c:.6}\t{connected}\t{total}\t{extended_f1:.6}\t{reach}\t{base}\t{}\t{hits}\t{}",
                p.name,p.units.iter().flatten().count(),all-base,guesses-hits
            )
            .unwrap();
        }
    }
    save(run, "audit-ranking.tsv", ranking_curve(ranked))?;
    save(run, "audit.tsv", table)?;
    save(run, "audit-groups.tsv", groups)?;
    save(run, "audit-queries.tsv", detail)
}

// Compare at equal review budgets, independent of validation cutoffs.
// Never use the label or the entry address to break a tie at the boundary.
fn ranking_curve(mut ranked: Vec<(f32, bool)>) -> String {
    ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
    let mut report = String::from("suggestions\tcorrect\tprecision\n");
    let (mut n, mut hits) = (0usize, 0usize);
    for tied in ranked.chunk_by(|a, b| a.0 == b.0) {
        n += tied.len();
        hits += tied.iter().filter(|(_, hit)| *hit).count();
        writeln!(report, "{n}\t{hits}\t{:.6}", hits as f64 / n as f64).unwrap();
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ranking_counts_all_ties_before_reporting_precision() {
        let curve = ranking_curve(vec![(0.2, true), (0.7, false), (0.7, true)]);
        assert_eq!(
            curve,
            "suggestions\tcorrect\tprecision\n2\t1\t0.500000\n3\t2\t0.666667\n"
        );
    }
    #[test]
    fn average_precision_penalises_unrelated_hits_and_abstentions() {
        let ts = [
            Trial {
                truth: Some(1),
                same: Some((1, 0.8)),
                other: Some((0, 0.8)),
            },
            Trial {
                truth: Some(2),
                same: None,
                other: None,
            },
        ];
        assert_eq!(average_precision(&ts), 0.25);
        assert_eq!(average_precision(&[]), 0.);
    }
    #[test]
    fn both_checkpoint_versions_round_trip() {
        let mut net = Net::new(&mut mlp::generator(11));
        let mut bytes = encode(&mut net, true);
        assert_eq!(encode(&mut decode(&bytes).unwrap(), true), bytes);
        bytes[7] = b'3';
        assert!(decode(&bytes).is_err());
    }
    #[test]
    fn invalid_models_are_rejected() {
        let mut net = Net::new(&mut mlp::generator(2));
        let mut bytes = encode(&mut net, false);
        assert_eq!(encode(&mut decode(&bytes).unwrap(), false), bytes);
        assert!(decode(&bytes[1..]).is_err());
        bytes[8..12].copy_from_slice(&f32::NAN.to_le_bytes());
        assert!(decode(&bytes).is_err());
    }
    #[test]
    fn missing_or_unrelated_flags_prevent_calibration() {
        let mut ts: Vec<_> = (0..100)
            .map(|i| Trial {
                truth: Some(i),
                same: Some((i, 0.8)),
                other: None,
            })
            .collect();
        assert!(threshold(&ts) <= 0.8);
        ts[0].other = Some((1, 0.9));
        ts[1].other = Some((2, 0.9));
        assert_eq!(threshold(&ts), 2.);
        ts[0].other = None;
        for row in &mut ts[..11] {
            row.truth = None
        }
        assert_eq!(threshold(&ts), 2.);
        assert_eq!(measure(&ts, 0.8).missing, 11);
    }
    #[test]
    fn collisions_ties_and_singletons_do_not_get_recommendations() {
        let mut net = Net::default();
        let first = 48 * 32 + 32 + 32;
        for (i, p) in net.parameters().enumerate() {
            if i == 0 || i == first {
                *p = 1.
            }
        }
        let row = |v| {
            let mut x = [0.; 48];
            x[0] = v;
            Query {
                i: 0,
                margin: 0.,
                choices: vec![(0, x), (1, [0.; 48])],
            }
        };
        let single = Query {
            i: 3,
            margin: 1.,
            choices: vec![(0, [1.; 48])],
        };
        assert!(single.rank(&net).is_none());
        assert!(row(0.).rank(&net).is_none());
        assert_eq!(rank(&[row(1.), row(1.)], &net), vec![None, None]);
        let results = rank(&[row(1.), row(2.)], &net);
        assert!(results[0].is_none() && results[1].is_some());
    }
}
