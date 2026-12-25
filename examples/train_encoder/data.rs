//! Attach labels to independently decoded images for offline training.
pub use super::body::*;
use super::graph::Graph;
use std::{
    collections::{BTreeMap as Map, BTreeSet as Set},
    fs,
    path::Path,
};
pub fn image(path: &Path) -> Result<(Graph, Vec<Body>), String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    from_bytes(&bytes)
}
struct View {
    graph: Graph,
    bodies: Vec<Body>,
    labels: Map<String, usize>,
}

fn read(root: &Path, project: &str, opt: u8) -> Result<View, String> {
    let (graph, bodies) = image(&root.join(format!("{project}.{opt}.elf")))?;
    // Each translation unit compiles with -ffunction-sections. Resolve the
    // input section's start back to a decoded node, never a containing range.
    let marker = format!(".{opt}.o:(.text.");
    let mut labels = Map::new();
    let map =
        fs::read_to_string(root.join(format!("{project}.{opt}.map"))).map_err(|e| e.to_string())?;
    for line in map.lines() {
        let Some((head, suffix)) = line.split_once(&marker) else {
            continue;
        };
        let name = suffix.strip_suffix(')').ok_or("bad section")?;
        let mut cols = head.split_whitespace();
        let addr =
            u32::from_str_radix(cols.next().ok_or("bad map")?, 16).map_err(|e| e.to_string())?;
        let unit = cols.next_back().ok_or("bad unit")?;
        if let Ok(i) = graph.ids.binary_search(&addr)
            && eligible(&bodies[i])
            && labels.insert(format!("{unit}/{name}"), i).is_some()
        {
            return Err(format!("duplicate label {unit}/{name}"));
        }
    }
    Ok(View {
        graph,
        bodies,
        labels,
    })
}

pub struct Pair {
    pub left: usize,
    pub right: usize,
    pub unit: usize,
}
pub struct Project {
    pub name: String,
    pub left: Vec<Body>,
    pub right: Vec<Body>,
    pub graph: Graph,
    pub left_graph: Graph,
    pub units: Vec<Option<usize>>,
    pub pairs: Vec<Pair>,
    // Training targets and evaluation only. Includes identical and repeated bodies.
    pub counterparts: Vec<Option<usize>>,
}
pub type Seen = Set<Vec<(u16, u32)>>;
fn fingerprint(b: &Body) -> Vec<(u16, u32)> {
    b.local.iter().map(|&(i, x)| (i, x.to_bits())).collect()
}

pub fn load(root: &Path, split: &str, seen: &mut Seen) -> Result<Vec<Project>, String> {
    let mut result = vec![];
    let mut names = Set::new();
    let mut hashes = Set::new();
    let mut total = 0;
    for line in include_str!("sources.tsv")
        .lines()
        .chain(include_str!("fresh.tsv").lines())
    {
        let row: Vec<_> = line.split('\t').collect();
        let [part, name, _, hash, _, ..] = row[..] else {
            return Err("bad manifest".into());
        };
        if !names.insert(name) || !hashes.insert(hash) {
            return Err("duplicate source project".into());
        }
        if split != part {
            continue;
        }
        let a = read(root, name, 0)?;
        let b = read(root, name, 2)?;
        let mut counterparts = vec![None; a.bodies.len()];
        let mut objects = Map::new();
        let mut units = vec![None; b.bodies.len()];
        for (key, &idx) in &b.labels {
            let next = objects.len();
            let unit = *objects
                .entry(key.split_once('/').unwrap().0)
                .or_insert(next);
            if units[idx].replace(unit).is_some() {
                return Err(format!("ambiguous unit in {name}"));
            }
        }
        let mut pairs = vec![];
        for (key, &left) in &a.labels {
            let Some(&right) = b.labels.get(key) else {
                continue;
            };
            if counterparts[left].replace(right).is_some() {
                return Err(format!("ambiguous label in {name}"));
            }
            let x = fingerprint(&a.bodies[left]);
            let y = fingerprint(&b.bodies[right]);
            if x == y || seen.contains(&x) || seen.contains(&y) {
                continue;
            }
            seen.insert(x);
            seen.insert(y);
            let unit = units[right].unwrap();
            pairs.push(Pair { left, right, unit });
        }
        eprintln!(
            "{split} {name} {} pairs in {} units",
            pairs.len(),
            objects.len()
        );
        total += pairs.len();
        result.push(Project {
            name: name.into(),
            left: a.bodies,
            right: b.bodies,
            graph: b.graph,
            left_graph: a.graph,
            units,
            pairs,
            counterparts,
        });
    }
    eprintln!("{split} {total} pairs");
    Ok(result)
}
