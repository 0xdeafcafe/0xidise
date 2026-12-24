#[path = "mixed.rs"]
mod mixture;
use super::{
    graph::{Graph, owner},
    mlp, stripped,
};
pub use mixture::mixed;
use std::{collections::BTreeMap as Map, fs, path::Path};
pub type Domain = mlp::Mlp<48, 4, 32>;

pub struct Project {
    pub name: String,
    pub graph: Graph,
    pub labels: Vec<usize>,
    pub storage: Map<u32, usize>,
    pub class: usize,
    pub votes: Vec<Option<[f32; 4]>>,
}

// LLD's input section ranges give the defining archive member. Ignore
// symbol spellings, padding outside sections and linker-generated entries.
fn ranges(map: &str, by_archive: bool) -> Result<Map<u32, (u32, usize)>, String> {
    let mut ids = Map::new();
    let mut ranges = Map::new();
    for line in map.lines() {
        let Some((head, member)) = line.rsplit_once(".a(") else {
            continue;
        };
        let Some((object, section)) = member.split_once("):(") else {
            continue;
        };
        if ![".text", ".data", ".rodata", ".bss"]
            .iter()
            .any(|kind| section.starts_with(kind))
        {
            continue;
        }
        let mut cols = head.split_whitespace();
        let parse = |word: Option<&str>| {
            u32::from_str_radix(word.unwrap_or(""), 16).map_err(|e| e.to_string())
        };
        let addr = parse(cols.next())?;
        let size = parse(cols.nth(1))?;
        if size == 0 {
            continue;
        }
        let id = if by_archive {
            let archive = head.rsplit('/').next().ok_or("missing archive path")?;
            include_str!("../train_domains/sources.tsv")
                .lines()
                .position(|row| row.split('\t').nth(2) == Some(archive))
                .ok_or_else(|| format!("unknown archive {archive}"))?
        } else {
            let next = ids.len();
            *ids.entry(object).or_insert(next)
        };
        let end = addr.checked_add(size).ok_or("bad map range")?;
        if ranges.insert(addr, (end, id)).is_some() {
            return Err("duplicate input range".into());
        }
    }
    let mut limit = 0;
    for (&addr, &(end, _)) in &ranges {
        if addr < limit {
            return Err("overlapping input sections".into());
        }
        limit = end;
    }
    Ok(ranges)
}

fn truth(map: &str) -> Result<Map<u32, (u32, usize)>, String> {
    ranges(map, false)
}

fn predictions(
    graph: &Graph,
    input: &stripped::Input,
    domain: Option<&Domain>,
) -> Vec<Option<[f32; 4]>> {
    graph
        .ids
        .iter()
        .map(|id| {
            let x = input.stats.get(id)?;
            let logits = domain?.forward(&x.map(|v| 2. * v.sqrt())).1;
            let peak = logits.into_iter().fold(f32::NEG_INFINITY, f32::max);
            let e = logits.map(|v| (v - peak).exp());
            Some(e.map(|v| v / e.iter().sum::<f32>()))
        })
        .collect()
}

pub fn load(root: &Path, split: &str, domain: Option<&Domain>) -> Result<Vec<Project>, String> {
    let mut projects = Vec::new();
    let mut names = std::collections::BTreeSet::new();
    for line in include_str!("../train_domains/sources.tsv").lines() {
        let fields: Vec<_> = line.split('\t').collect();
        let [part, label, name, _, _, _] = fields[..] else {
            return Err("bad manifest".into());
        };
        if !names.insert(name) {
            return Err("repeated project".into());
        }
        if part != split {
            continue;
        }
        let raw = fs::read(root.join(format!("{name}.elf"))).map_err(|e| format!("{name}: {e}"))?;
        let input = stripped::read(&raw).map_err(|e| format!("{name}: {e}"))?;
        let graph = Graph::from(&input.nodes)?;
        let votes = predictions(&graph, &input, domain);
        // Labels are joined after constructing the graph. Every node
        // participates in inference, including unmatched nodes.
        let ranges = truth(
            &fs::read_to_string(root.join(format!("{name}.map"))).map_err(|e| e.to_string())?,
        )?;
        let lookup = |addr: &u32| {
            ranges
                .range(..=*addr)
                .next_back()
                .and_then(|(_, &(end, obj))| (*addr < end).then_some(obj))
        };
        let labels: Vec<_> = graph
            .ids
            .iter()
            .map(|id| lookup(id).unwrap_or(usize::MAX))
            .collect();
        if labels.iter().all(|&id| id == usize::MAX) {
            return Err(format!("no labels for {name}"));
        }
        let storage = graph
            .users
            .keys()
            .filter_map(|id| Some((*id, lookup(id)?)))
            .collect();
        let class = ["image", "compression", "text", "audio"]
            .iter()
            .position(|&s| s == label)
            .ok_or("bad domain")?;
        projects.push(Project {
            name: name.into(),
            graph,
            labels,
            storage,
            class,
            votes,
        });
    }
    Ok(projects)
}

#[derive(Default, Debug, PartialEq)]
pub struct Pairs {
    pub hit: u64,
    pub predicted: u64,
    pub actual: u64,
}
impl Pairs {
    pub fn f1(&self) -> f64 {
        2. * self.hit as f64 / (self.actual + self.predicted).max(1) as f64
    }
}

// Count every pair including disconnected same-object pairs. The model
// can't earn recall just by refusing to consider difficult edges.
pub fn pairs(labels: &[usize], groups: &[usize]) -> Pairs {
    assert_eq!(labels.len(), groups.len());
    let mut joint = Map::new();
    let mut predicted = Map::new();
    let mut actual = Map::new();
    let mut p = Pairs::default();
    fn bump<K: Ord>(map: &mut Map<K, u64>, key: K) -> u64 {
        let n = map.entry(key).or_default();
        *n += 1;
        *n - 1
    }
    for (&l, &g) in labels.iter().zip(groups) {
        if l == usize::MAX {
            continue;
        }
        p.hit += bump(&mut joint, (l, g));
        p.predicted += bump(&mut predicted, g);
        p.actual += bump(&mut actual, l);
    }
    p
}

pub fn auxiliary(p: &Project, groups: &[usize]) -> String {
    let mut sums = vec![[0.; 4]; groups.len()];
    let mut members = Map::<usize, Vec<usize>>::new();
    let winner = |v: [f32; 4]| (0..4).max_by(|&a, &b| v[a].total_cmp(&v[b])).unwrap();
    let (mut n, mut single, mut pooled) = (0, 0, 0);
    for (i, &g) in groups.iter().enumerate() {
        members.entry(g).or_default().push(i);
        if let Some(v) = p.votes[i] {
            n += 1;
            single += usize::from(winner(v) == p.class);
            for (s, x) in sums[g].iter_mut().zip(v) {
                *s += x;
            }
        }
    }
    for (&g, v) in groups.iter().zip(&p.votes) {
        if v.is_some() {
            pooled += usize::from(winner(sums[g]) == p.class)
        }
    }
    // Shuffle only eligible predictions. Every group retains exactly the
    // same number of votes, including groups with no usable bodies.
    let mut random = mlp::generator(14671);
    let mut shuffled = 0usize;
    let mut votes: Vec<_> = p.votes.iter().flatten().copied().collect();
    for _ in 0..50 {
        for i in (1..votes.len()).rev() {
            votes.swap(i, random() as usize % (i + 1));
        }
        let mut rows = votes.as_slice();
        for ids in members.values() {
            let count = ids.iter().filter(|&&i| p.votes[i].is_some()).count();
            let (batch, rest) = rows.split_at(count);
            rows = rest;
            let scores = std::array::from_fn(|k| batch.iter().map(|v| v[k]).sum());
            shuffled += count * usize::from(winner(scores) == p.class);
        }
    }
    let (mut writes, mut matched, mut assigned, mut pure) = (0, 0, 0, 0);
    for (addr, users) in &p.graph.users {
        if !users.iter().any(|u| u.1) {
            continue;
        }
        writes += 1;
        let Some(&defined) = p.storage.get(addr) else {
            continue;
        };
        matched += 1;
        if let Some(g) = owner(users, groups) {
            assigned += 1;
            pure += usize::from(members[&g].iter().all(|&i| p.labels[i] == defined));
        }
    }
    format!(
        "{n}\t{single}\t{pooled}\t{writes}\t{matched}\t{assigned}\t{pure}\t{:.2}",
        shuffled as f64 / 50.
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn disconnected_pairs_count_and_unlabelled_nodes_are_excluded() {
        let p = pairs(&[1, 1, 1, 2, usize::MAX], &[0, 0, 1, 1, 1]);
        assert_eq!(
            p,
            Pairs {
                hit: 1,
                predicted: 2,
                actual: 3
            }
        );
    }
    #[test]
    fn labels_use_only_input_section_ranges() {
        let t=truth("100 100 8 4 path to/a.a(one.o):(.text)\n100 100 8 4 ignored_symbol\n120 120 4 4 a.a(one.o):(.data)\n200 200 4 4 a.a(two.o):(.text.foo)").unwrap();
        assert_eq!(t.len(), 3);
        assert_eq!(t[&256].1, t[&288].1);
        assert_ne!(t[&256].1, t[&512].1);
    }
}
