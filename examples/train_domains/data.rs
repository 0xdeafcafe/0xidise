//! Only a single archive is in scope while resolving edges. Discard
//! repeated feature vectors before building the graph used for evaluation.
use super::{
    archive::{self, Sample},
    features::{self, WIDTH},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

pub type Input = [f32; WIDTH];
pub type Seen = BTreeSet<[u32; WIDTH]>;
pub const LABELS: [&str; 4] = ["image", "compression", "text", "audio"];
const LIMIT: usize = 16;

#[derive(Default)]
pub struct Graph {
    pub inputs: Vec<Input>,
    pub calls: Vec<BTreeSet<usize>>,
    pub data: Vec<BTreeSet<usize>>,
}

pub struct Project {
    pub name: String,
    pub class: usize,
    pub graph: Graph,
}

fn graph(samples: &[Sample], rows: Vec<Option<Input>>, seen: &mut Seen) -> Graph {
    let mut inputs = Vec::new();
    let mut indices = BTreeMap::new();
    let mut users = BTreeMap::<usize, Vec<usize>>::new();
    let mut callers = BTreeMap::<usize, Vec<usize>>::new();
    // Count users before filtering. Dropping a row must not make a hub rare.
    for (id, s) in samples.iter().enumerate() {
        for &to in &s.calls {
            callers.entry(to).or_default().push(id);
        }
        for &addr in &s.data {
            users.entry(addr).or_default().push(id);
        }
        if let Some(row) = rows[id]
            && seen.insert(row.map(f32::to_bits))
        {
            indices.insert(id, inputs.len());
            inputs.push(row.map(|v| 2. * v.sqrt()));
        }
    }
    let mut calls = vec![BTreeSet::new(); inputs.len()];
    let mut data = calls.clone();
    for (to, from) in callers {
        if from.len() > LIMIT {
            continue;
        }
        let Some(&j) = indices.get(&to) else { continue };
        for id in from {
            if let Some(&i) = indices.get(&id)
                && i != j
            {
                calls[i].insert(j);
                calls[j].insert(i);
            }
        }
    }
    for ids in users.values().filter(|v| v.len() <= LIMIT) {
        for i in ids.iter().filter_map(|id| indices.get(id)) {
            for &j in ids.iter().filter_map(|id| indices.get(id)) {
                if *i != j {
                    data[*i].insert(j);
                }
            }
        }
    }
    Graph {
        inputs,
        calls,
        data,
    }
}

pub fn load(root: &Path, split: &str, seen: &mut Seen) -> Result<Vec<Project>, String> {
    let mut projects = Vec::new();
    let mut names = BTreeSet::new();
    let mut checksums = BTreeSet::new();
    for row in include_str!("sources.tsv").lines() {
        let cols = row.split('\t').collect::<Vec<_>>();
        let [part, domain, name, _, sum, _] = cols[..] else {
            return Err(format!("invalid manifest row {row}"));
        };
        if !names.insert(name) || !checksums.insert(sum) {
            return Err(format!("repeated project or package {name}"));
        }
        if part != split {
            continue;
        }
        let class = LABELS
            .iter()
            .position(|&s| s == domain)
            .ok_or("unknown class")?;
        let path = root.join(format!("{name}.a"));
        let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let samples = archive::load(&bytes).map_err(|e| format!("{name}: {e}"))?;
        let rows = samples.iter().map(|s| features::extract(&s.code)).collect();
        let graph = graph(&samples, rows, seen);
        if graph.inputs.is_empty() {
            return Err(format!("no accepted functions for {name}"));
        }
        projects.push(Project {
            name: name.to_owned(),
            class,
            graph,
        });
    }
    for (id, label) in LABELS.iter().enumerate() {
        if !projects.iter().any(|p| p.class == id) {
            return Err(format!("missing {split} class {label}"));
        }
    }
    eprintln!(
        "{split}: {} projects, {} distinct functions",
        projects.len(),
        projects.iter().map(|p| p.graph.inputs.len()).sum::<usize>()
    );
    Ok(projects)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn node(calls: Vec<usize>, data: Vec<usize>) -> Sample {
        Sample {
            code: vec![],
            calls,
            data,
        }
    }
    #[test]
    fn withheld_rows_cannot_supply_context() {
        let mut seen = Seen::new();
        seen.insert([1f32.to_bits(); WIDTH]);
        let samples = [
            node(vec![1], vec![8]),
            node(vec![2], vec![7]),
            node(vec![], vec![7, 8]),
        ];
        let g = graph(
            &samples,
            vec![Some([0.; WIDTH]), Some([1.; WIDTH]), Some([2.; WIDTH])],
            &mut seen,
        );
        assert_eq!(g.inputs.len(), 2);
        assert!(g.calls.iter().all(BTreeSet::is_empty));
        assert_eq!(g.data, [BTreeSet::from([1]), BTreeSet::from([0])]);
        let g = graph(
            &samples,
            vec![Some([0.; WIDTH]), Some([1.; WIDTH]), Some([2.; WIDTH])],
            &mut seen,
        );
        assert!(g.inputs.is_empty());
    }
    #[test]
    fn hub_counts_include_filtered_users() {
        let samples = (0..18)
            .map(|i| node(if i == 0 { vec![] } else { vec![0] }, vec![42]))
            .collect::<Vec<_>>();
        let rows = (0..18)
            .map(|i| (i < 3).then_some([i as f32; WIDTH]))
            .collect();
        let g = graph(&samples, rows, &mut Seen::new());
        assert!(g.calls.iter().chain(&g.data).all(BTreeSet::is_empty));
    }
}
