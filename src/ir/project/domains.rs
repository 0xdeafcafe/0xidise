//! Package names are proposals. Calls impose directed dependencies. A private
//! type shared by two packages requires them to be built together.
use super::{BTreeMap, BTreeSet, LinkedGraph, RecoveredStruct, RustFunction, Unit, families};
use crate::ir::StringIndex;
use std::fmt::Write as _;

type Edges = BTreeMap<String, BTreeSet<String>>;

// Kosaraju with explicit stacks so a long chain of wrappers is harmless.
// Run on the proposed packages, not functions. Grouping a DAG can create cycles.
fn components(edges: &Edges) -> Vec<Vec<&str>> {
    let mut reverse = BTreeMap::<&str, Vec<&str>>::new();
    for (from, targets) in edges {
        reverse.entry(from).or_default();
        for to in targets {
            reverse.entry(to).or_default().push(from);
        }
    }
    let mut seen = BTreeSet::new();
    let mut finish = Vec::new();
    for root in edges.keys() {
        let mut work = vec![(root.as_str(), false)];
        while let Some((id, done)) = work.pop() {
            if done {
                finish.push(id);
            } else if seen.insert(id) {
                work.push((id, true));
                work.extend(edges[id].iter().map(|t| (t.as_str(), false)));
            }
        }
    }
    let mut result = Vec::new();
    while let Some(root) = finish.pop() {
        let mut group = Vec::new();
        let mut work = vec![root];
        while let Some(id) = work.pop() {
            if seen.remove(id) {
                group.push(id);
                work.extend(reverse[id].iter().copied());
            }
        }
        if !group.is_empty() {
            group.sort_unstable();
            result.push(group);
        }
    }
    result
}

// Use facts from the emitter for file names where no subsystem is known.
// The first element is a broad operation family, the second is a file stem.
fn operation(f: &RustFunction) -> Option<(&'static str, &'static str)> {
    let stem = f.symbol.rsplit_once('_').map_or("", |p| p.0);
    Some(match stem {
        "compose_transform" | "cross_product" | "dot_product" => ("math", "vectors"),
        "in_range" | "min" | "max" | "clamp" => ("math", "bounds"),
        "store_f32_sum" => ("math", "sums"),
        "store_f32_product" => ("math", "products"),
        "store_f32_difference" => ("math", "differences"),
        "store_f32_quotient" => ("math", "quotients"),
        "return_constant" | "return_zero" => ("values", "constants"),
        "return_input" => ("values", "identity"),
        "set_fields" => ("records", "initializers"),
        "write_fields" => ("records", "updates"),
        "read_fields" => ("records", "queries"),
        "update_counter" => ("records", "counters"),
        "update_flags" => ("records", "flags"),
        s if s.starts_with("copy_u") => ("memory", "copies"),
        s if s.starts_with("clear_u") => ("memory", "clears"),
        s if s.starts_with("read_indirect_") => ("memory", "indirect"),
        s if s.starts_with("read_u") => ("memory", "loads"),
        s if s.starts_with("write_u") => ("memory", "stores"),
        _ if !f.tables.is_empty() => ("tables", "lookups"),
        _ if f.uses_handle() => ("tables", "handles"),
        _ if f.uses_float32() || f.uses_extended() => ("math", "floating_point"),
        _ if f.uses_wide_memory => ("memory", "wide"),
        _ if f.divides => ("math", "division"),
        _ => return None,
    })
}

fn topic(f: &RustFunction) -> Option<&str> {
    f.symbol.split_once("::").map(|p| p.0)
}

fn hints(
    graph: &LinkedGraph,
    index: &StringIndex,
    shared: &BTreeSet<u32>,
) -> BTreeMap<u32, String> {
    let mut hints = families::infer(graph, index);
    let mut neighbours = BTreeMap::<u32, BTreeSet<u32>>::new();
    let skip = |id| shared.contains(&id) || index.is_excluded(id);
    for (&id, f) in &graph.functions {
        if skip(id) {
            continue;
        }
        if let Some(name) = topic(f)
            && name != "labels"
        {
            hints.insert(id, name.to_owned());
        }
        for &to in &f.linked_targets {
            if !skip(to) {
                neighbours.entry(id).or_default().insert(to);
                neighbours.entry(to).or_default().insert(id);
            }
        }
    }
    // One hop only. Reject competing domains and hubs. These hints affect
    // file placement, never the name or signature of a function.
    let mut inferred = Vec::new();
    for (&id, near) in &neighbours {
        if hints.contains_key(&id) || topic(&graph.functions[&id]).is_some() || near.len() > 8 {
            continue;
        }
        let mut candidates = near.iter().filter_map(|peer| hints.get(peer));
        if let Some(first) = candidates.next()
            && candidates.all(|other| other == first)
        {
            inferred.push((id, first.clone()));
        }
    }
    hints.extend(inferred);
    hints
}

// Modules named by symbols keep their own nodes. Directed calls decide how
// many of them fit in one crate.
const MODULE: &str = "module_";

fn home<'a>(graph: &LinkedGraph, f: &'a RustFunction) -> Option<&'a str> {
    topic(f).filter(|t| graph.homes.contains_key(*t))
}

/// Keep subsystem crates clear of the exporter's own package names.
fn subsystem(name: &str) -> String {
    let reserved = matches!(
        name,
        "engine"
            | "external"
            | "linked"
            | "math"
            | "memory"
            | "pure"
            | "readers"
            | "records"
            | "related"
            | "runtime"
            | "shared"
            | "tables"
            | "values"
            | "writers"
    );
    format!("{name}{}", if reserved { "_system" } else { "" })
}

/// Pool shared by a condensed group. Subsystems that call each other in a
/// cycle have to be built together.
fn pool<'a>(group: &[&str], loose: &'a BTreeMap<String, String>) -> Option<&'a str> {
    let mut named = group
        .iter()
        .filter(|id| id.starts_with(MODULE))
        .map(|&id| loose[id].as_str());
    if let Some(first) = named.next() {
        return Some(if named.all(|other| other == first) {
            first
        } else {
            "engine"
        });
    }
    group
        .iter()
        .all(|&id| loose.contains_key(id))
        .then(|| loose[group[0]].as_str())
}

// Condense first. Count entries into anonymous pools, not individual calls.
// An edge entering a different pool strictly decreases the rank. Every other
// edge is non-increasing. After combining equal (pool, rank) pairs, a cycle
// would have to enter a pool without decreasing rank.
fn levels<'a>(
    parts: &[Vec<&'a str>],
    edges: &Edges,
    loose: &BTreeMap<String, String>,
) -> BTreeMap<&'a str, usize> {
    let mut rank = BTreeMap::new();
    let mut pools = BTreeMap::new();
    // components() returns callers first. Unranked targets are internal.
    for group in parts.iter().rev() {
        let pool = pool(group, loose);
        let depth = group
            .iter()
            .flat_map(|&node| &edges[node])
            .filter_map(|target| {
                let target = target.as_str();
                let &n = rank.get(target)?;
                let dest: Option<&str> = pools[target];
                Some(n + usize::from(dest.is_some() && dest != pool))
            })
            .max()
            .unwrap_or(0);
        for &node in group {
            rank.insert(node, depth);
            pools.insert(node, pool);
        }
    }
    rank
}

/// One crate for each subsystem. Cargo needs an acyclic graph, so
/// subsystems that call each other share `engine`, with a directory each. Code
/// outside those cycles stays in its own crate, above or below it.
fn crates<'a>(
    parts: &[Vec<&'a str>],
    edges: &Edges,
    loose: &'a BTreeMap<String, String>,
) -> BTreeMap<&'a str, &'a str> {
    const ENGINE: &str = "engine";
    let mut labels = BTreeMap::new();
    for group in parts {
        let label = pool(group, loose).unwrap_or(ENGINE);
        labels.extend(group.iter().map(|&node| (node, label)));
    }
    loop {
        let mut between: Edges = labels
            .values()
            .map(|l| ((*l).to_owned(), BTreeSet::new()))
            .collect();
        for (from, targets) in edges {
            for to in targets {
                let (from, to) = (labels[from.as_str()], labels[to.as_str()]);
                if from != to {
                    between.get_mut(from).unwrap().insert(to.to_owned());
                }
            }
        }
        let mut cyclic = BTreeMap::new();
        for (i, group) in components(&between).iter().enumerate() {
            if group.len() > 1 {
                cyclic.extend(group.iter().map(|&label| (label.to_owned(), i)));
            }
        }
        if cyclic.is_empty() {
            return labels;
        }
        // Lift out whatever closes a cycle: code above engine in a subsystem
        // that engine also uses, or the calls between two such subsystems.
        let hub = cyclic.get(ENGINE).copied();
        for group in parts.iter().rev() {
            let closes = |node: &&str| {
                let from = labels[*node];
                if from == ENGINE {
                    return true;
                }
                let Some(cycle) = cyclic.get(from) else {
                    return false;
                };
                edges[*node].iter().any(|to| {
                    let to = labels[to.as_str()];
                    to == ENGINE
                        || hub != Some(*cycle) && to != from && cyclic.get(to) == Some(cycle)
                })
            };
            if group.iter().any(closes) {
                labels.extend(group.iter().map(|&node| (node, ENGINE)));
            }
        }
    }
}

fn pointees(view: &RecoveredStruct) -> impl Iterator<Item = &str> {
    view.fields.iter().filter_map(|f| f.pointee.as_deref())
}

/// Layouts used by several modules can live in the runtime, together with every
/// layout they point to. One that leads to a class type has to stay put.
fn hoist<'a>(
    views: &[&'a RecoveredStruct],
    graph: &LinkedGraph,
    homes: &BTreeMap<&str, String>,
    several: impl Fn(&[u32]) -> bool,
) -> BTreeSet<&'a str> {
    let by_name: BTreeMap<&str, &RecoveredStruct> =
        views.iter().map(|v| (v.name.as_str(), *v)).collect();
    let mut result = BTreeSet::new();
    for view in views.iter().filter(|v| several(&v.functions)) {
        let mut family = BTreeSet::new();
        let mut work = vec![*view];
        let mut free = true;
        while let Some(view) = work.pop() {
            if !family.insert(view.name.as_str()) {
                continue;
            }
            for child in view.fields.iter().filter_map(|f| f.pointee.as_deref()) {
                if graph.types.contains_key(child) {
                    free &= !homes.contains_key(child);
                } else if let Some(child) = by_name.get(child) {
                    work.push(child);
                }
            }
        }
        if free {
            result.extend(family);
        }
    }
    result
}

/// Module of a node. A module cut into pieces has one node for each class or
/// function, with the piece after an `@`.
fn module_of(node: &str) -> Option<&str> {
    let name = node.strip_prefix(MODULE)?;
    Some(name.split_once('@').map_or(name, |(module, _)| module))
}

/// Group nodes with one label in as few layers as the calls allow. The number
/// falls on every edge that changes label and never rises, so the pairs of
/// label and layer form an acyclic graph.
fn layers(
    parts: &[Vec<&str>],
    edges: &Edges,
    owner: &BTreeMap<&str, usize>,
    choices: &[Vec<String>],
) -> Vec<(String, usize)> {
    let targets: Vec<BTreeSet<usize>> = parts
        .iter()
        .enumerate()
        .map(|(i, group)| {
            let all = group.iter().flat_map(|node| &edges[*node]);
            all.map(|to| owner[to.as_str()])
                .filter(|&to| to != i)
                .collect()
        })
        .collect();
    let mut placed = vec![(String::new(), 0); parts.len()];
    // components() returns callers first, so every callee has its layer.
    for i in (0..parts.len()).rev() {
        placed[i] = choices[i]
            .iter()
            .map(|name| {
                let below = targets[i].iter().map(|&to| &placed[to]);
                let layer = below.map(|(other, n)| n + usize::from(other != name));
                (name.clone(), layer.max().unwrap_or(0))
            })
            .min_by_key(|(_, layer)| *layer)
            .unwrap();
    }
    // Lift code towards the highest layer its module needs, as far as the
    // callers allow. That keeps most modules in one piece.
    let mut wanted = BTreeMap::<(&str, String), usize>::new();
    for (group, (name, layer)) in parts.iter().zip(&placed) {
        for module in group.iter().filter_map(|node| module_of(node)) {
            let top = wanted.entry((module, name.clone())).or_default();
            *top = (*top).max(*layer);
        }
    }
    let mut limit = vec![usize::MAX; parts.len()];
    for (i, group) in parts.iter().enumerate() {
        let (name, layer) = placed[i].clone();
        let goal = group
            .iter()
            .filter_map(|node| wanted.get(&(module_of(node)?, name.clone())))
            .max()
            .copied()
            .unwrap_or(layer);
        let layer = goal.min(limit[i]).max(layer);
        for &to in &targets[i] {
            let below = layer - usize::from(placed[to].0 != name);
            limit[to] = limit[to].min(below);
        }
        placed[i] = (name, layer);
    }
    placed
}

/// Split crates so no crate holds modules from two sides, unless one cycle
/// contains both. Every other cycle is broken by dividing a crate in two.
fn separate<'a>(
    parts: &[Vec<&'a str>],
    edges: &Edges,
    labels: &BTreeMap<&'a str, &str>,
    side: impl Fn(&str) -> Option<&'a str>,
) -> BTreeMap<&'a str, String> {
    const ENGINE: &str = "engine";
    let owner: BTreeMap<&str, usize> = parts
        .iter()
        .enumerate()
        .flat_map(|(i, group)| group.iter().map(move |&node| (node, i)))
        .collect();
    let sides: Vec<BTreeSet<&str>> = parts
        .iter()
        .map(|group| group.iter().filter_map(|node| side(node)).collect())
        .collect();
    let every: BTreeSet<&str> = sides.iter().flatten().copied().collect();
    let mut mixed = BTreeMap::<&str, BTreeSet<&str>>::new();
    for (group, sides) in parts.iter().zip(&sides) {
        mixed.entry(labels[group[0]]).or_default().extend(sides);
    }
    let choices: Vec<Vec<String>> = parts
        .iter()
        .zip(&sides)
        .map(|(group, sides)| {
            let label = labels[group[0]];
            match sides.first() {
                _ if sides.len() > 1 => vec!["spanning".to_owned()],
                Some(side) if label == ENGINE => vec![(*side).to_owned()],
                Some(side) if mixed[label].len() > 1 => vec![format!("{label}_{side}")],
                // Common code goes below both sides, or along with the one it uses.
                None if label == ENGINE => std::iter::once(ENGINE)
                    .chain(every.iter().copied())
                    .map(str::to_owned)
                    .collect(),
                _ => vec![label.to_owned()],
            }
        })
        .collect();
    let placed = layers(parts, edges, &owner, &choices);
    let mut units = BTreeMap::<(&str, usize), usize>::new();
    let mut crates = vec![0; parts.len()];
    for i in 0..parts.len() {
        let next = units.len();
        let (name, layer) = &placed[i];
        crates[i] = *units.entry((name, *layer)).or_insert(next);
    }
    let mut out = vec![BTreeSet::new(); units.len()];
    for (from, targets) in edges {
        for to in targets {
            let (from, to) = (crates[owner[from.as_str()]], crates[owner[to.as_str()]]);
            if from != to {
                out[from].insert(to);
            }
        }
    }
    // Join layers of one name again wherever that leaves the graph acyclic.
    let mut into: Vec<usize> = (0..units.len()).collect();
    let reaches = |out: &[BTreeSet<usize>], from: usize, goal: usize| {
        let mut seen = BTreeSet::new();
        // A direct dependency disappears in the join.
        let mut work: Vec<_> = out[from].iter().copied().filter(|&n| n != goal).collect();
        while let Some(n) = work.pop() {
            if n == goal {
                return true;
            }
            if seen.insert(n) {
                work.extend(&out[n]);
            }
        }
        false
    };
    let mut kept = BTreeMap::<&str, Vec<usize>>::new();
    for (&(name, _), &unit) in &units {
        let list = kept.entry(name).or_default();
        let peer = list
            .iter()
            .copied()
            .find(|&peer| !reaches(&out, peer, unit) && !reaches(&out, unit, peer));
        let Some(peer) = peer else {
            list.push(unit);
            continue;
        };
        into[unit] = peer;
        let moved = std::mem::take(&mut out[unit]);
        out[peer].extend(moved);
        for targets in &mut out {
            if targets.remove(&unit) {
                targets.insert(peer);
            }
        }
        out[peer].remove(&peer);
    }
    let mut result = BTreeMap::new();
    for (group, &unit) in parts.iter().zip(&crates) {
        let home = into[unit];
        let (name, at) = kept
            .iter()
            .find_map(|(name, list)| Some((name, list.iter().position(|&u| u == home)?)))
            .unwrap();
        let name = if at == 0 {
            (*name).to_owned()
        } else {
            format!("{name}_{}", at + 1)
        };
        result.extend(group.iter().map(|&node| (node, name.clone())));
    }
    result
}

/// List every function on a side whose crate had to hold another side too.
fn spans<'a>(
    parts: &[Vec<&str>],
    calls: &Edges,
    proposed: &BTreeMap<String, Unit<'_>>,
    side: impl Fn(&str) -> Option<&'a str>,
) -> String {
    let mut out = String::from("entry\tsymbol\tmodule\tside\treason\n");
    // Cycles made of calls alone, without shared types.
    let cycles = components(calls);
    let cycle: BTreeMap<&str, usize> = cycles
        .iter()
        .enumerate()
        .flat_map(|(i, group)| group.iter().map(move |&node| (node, i)))
        .collect();
    let mixed = |group: &[&str]| {
        group
            .iter()
            .filter_map(|node| side(node))
            .collect::<BTreeSet<_>>()
            .len()
            > 1
    };
    for group in parts.iter().filter(|group| mixed(group)) {
        for node in group {
            let (Some(side), Some(module)) = (side(node), module_of(node)) else {
                continue;
            };
            let reason = if mixed(&cycles[cycle[node]]) {
                "class methods in a call cycle"
            } else {
                "shared type"
            };
            for (id, f) in &proposed[*node].functions {
                writeln!(out, "{id:08x}\t{}\t{module}\t{side}\t{reason}", f.symbol).unwrap();
            }
        }
    }
    out
}

struct Links<'a> {
    edges: Edges,
    /// The part of `edges` that comes from calls.
    calls: Edges,
    /// Nodes that need the same private layout.
    types: Edges,
    /// Node that holds the methods of each class.
    type_homes: BTreeMap<&'a str, String>,
    shared_records: Vec<&'a RecoveredStruct>,
    placed: Vec<(String, &'a RecoveredStruct)>,
}

/// Find what each node needs from the others.
fn connect<'a, 'n>(
    graph: &'a LinkedGraph,
    owner: &BTreeMap<u32, String>,
    views: &[&'a RecoveredStruct],
    nodes: impl Iterator<Item = &'n String>,
) -> Links<'a> {
    let mut edges: Edges = nodes.map(|k| (k.clone(), BTreeSet::new())).collect();
    for (&id, f) in &graph.functions {
        for target in &f.linked_targets {
            if owner[&id] != owner[target] {
                edges
                    .get_mut(&owner[&id])
                    .unwrap()
                    .insert(owner[target].clone());
            }
        }
    }
    let calls = edges.clone();
    // A type with methods lives beside them, and Rust needs its definition in
    // the same crate. Every crate that names it then depends on that one.
    let mut type_homes = BTreeMap::<&str, String>::new();
    for (id, c) in &graph.contracts {
        if let Some(class) = &c.class {
            type_homes.insert(class, owner[id].clone());
        }
    }
    loop {
        let mut added = Vec::new();
        for (name, ty) in &graph.types {
            if type_homes.contains_key(name.as_str()) {
                continue;
            }
            let child = ty
                .fields
                .iter()
                .filter_map(|f| type_homes.get(f.pointee.as_deref()?))
                .min();
            if let Some(key) = child {
                added.push((name.as_str(), key.clone()));
            }
        }
        if added.is_empty() {
            break;
        }
        type_homes.extend(added);
    }
    let mut link = |from: &str, ty: &str| {
        if let Some(to) = type_homes.get(ty)
            && to != from
        {
            edges.get_mut(from).unwrap().insert(to.clone());
        }
    };
    for (name, ty) in &graph.types {
        for id in &ty.functions {
            link(&owner[id], name);
        }
        if let Some(from) = type_homes.get(name.as_str()) {
            for child in ty.fields.iter().filter_map(|f| f.pointee.as_deref()) {
                link(from, child);
            }
        }
    }
    for (id, c) in &graph.contracts {
        for name in super::typed::shapes(c).filter_map(|s| s.nominal()) {
            link(&owner[id], name);
        }
    }
    for view in views {
        for child in view.fields.iter().filter_map(|f| f.pointee.as_deref()) {
            for id in &view.functions {
                link(&owner[id], child);
            }
        }
    }
    let mut types = Edges::new();
    let mut tie = |left: &str, right: &str| {
        if left != right {
            types
                .entry(left.to_owned())
                .or_default()
                .insert(right.to_owned());
            types
                .entry(right.to_owned())
                .or_default()
                .insert(left.to_owned());
            edges.get_mut(left).unwrap().insert(right.into());
            edges.get_mut(right).unwrap().insert(left.into());
        }
    };
    // Structural recovery can identify a common record in otherwise
    // independent domains. Its methods depend only on runtime primitives.
    // Keep typed pointer chains and private user layouts in their owners.
    let families: BTreeSet<_> = graph.relations.iter().map(|r| r.view.as_str()).collect();
    let children: BTreeSet<_> = views
        .iter()
        .flat_map(|v| v.fields.iter().filter_map(|f| f.pointee.as_deref()))
        .collect();
    let hoisted = if graph.homes.is_empty() {
        BTreeSet::new()
    } else {
        hoist(views, graph, &type_homes, |ids| {
            let mut owners = ids.iter().filter_map(|id| owner.get(id));
            let first = owners.next();
            owners.any(|other| Some(other) != first)
        })
    };
    let mut shared_records = Vec::new();
    let mut placed = Vec::new();
    let mut definitions = BTreeMap::new();
    for &view in views {
        let mut users = view.functions.iter().filter_map(|id| owner.get(id));
        if let Some(first) = users.next() {
            let several = users.clone().any(|other| other != first);
            if hoisted.contains(view.name.as_str()) {
                shared_records.push(view);
                continue;
            }
            if families.contains(view.name.as_str())
                && !children.contains(view.name.as_str())
                && view.fields.iter().all(|f| f.pointee.is_none())
                && several
            {
                shared_records.push(view);
                continue;
            }
            definitions.insert(&view.name, first);
            for other in users {
                tie(first, other);
            }
            placed.push((first.clone(), view));
        }
    }
    for view in views {
        if let Some(&parent) = definitions.get(&view.name) {
            for child in view.fields.iter().filter_map(|f| f.pointee.as_ref()) {
                if let Some(&target) = definitions.get(child) {
                    tie(parent, target);
                }
            }
        }
    }
    Links {
        edges,
        calls,
        types,
        type_homes,
        shared_records,
        placed,
    }
}

pub(super) fn arrange<'a>(
    graph: &'a LinkedGraph,
    units: BTreeMap<String, Unit<'a>>,
    index: &StringIndex,
    shared: &BTreeSet<u32>,
    pages: &BTreeMap<u32, u32>,
    report: &mut String,
    clusters: &mut super::clusters::Clusters,
) -> BTreeMap<String, Unit<'a>> {
    let hints = hints(graph, index, shared);
    let assignments = clusters.find(graph, index, shared, &hints, &units);
    let mut loose = BTreeMap::new();
    let mut proposed = BTreeMap::<String, Unit>::new();
    let mut owner = BTreeMap::new();
    // Reserve operation files before removing learned islands. Taking one
    // pair out of a page must not move every subsequent function.
    let mut counts = BTreeMap::new();
    let mut sizes = BTreeMap::new();
    let mut fixed = BTreeMap::new();
    for &id in pages.keys() {
        let f = &graph.functions[&id];
        if let Some((area, stem)) = operation(f)
            && f.linked_targets.is_empty()
            && !f.calls_host
        {
            let count = counts.entry(area).or_insert(0);
            let block = *count / 1024;
            *count += 1;
            let name = if block == 0 {
                area.to_owned()
            } else {
                format!("{area}_{}", block + 1)
            };
            let (page, len, bytes) = sizes.entry((area, block, stem)).or_insert((id, 0, 0));
            if *len > 0 && super::full(*len, *bytes + f.source.len()) {
                (*page, *len, *bytes) = (id, 0, 0);
            }
            *len += 1;
            *bytes += f.source.len();
            fixed.insert(id, (name, *page));
        }
    }
    let mut views = Vec::new();
    for (original, unit) in units {
        let fallback = matches!(
            original.split('_').next(),
            Some("pure" | "writers" | "readers")
        );
        let cut = unit.functions.keys().any(|id| {
            assignments
                .get(id)
                .is_some_and(|new| new.package != original)
        });
        let split = (cut && !fallback && !original.starts_with("related"))
            || (original.starts_with("group_") || unit.functions.len() > 32)
                && original != "shared"
                && !original.starts_with("related")
                && unit
                    .functions
                    .iter()
                    .any(|(id, f)| topic(f).is_some() || hints.contains_key(id));
        let head = *unit.functions.keys().next().unwrap();
        views.extend(unit.views);
        for (id, f) in unit.functions {
            let hint = hints.get(&id);
            let section = operation(f);
            let module = home(graph, f);
            let name = if let Some(module) = module {
                let key = format!("{MODULE}{module}");
                loose.insert(key.clone(), subsystem(&graph.homes[module]));
                key
            } else if let Some(cluster) = assignments.get(&id) {
                cluster.package.clone()
            } else if split {
                if let Some(domain) = topic(f).or(hint.map(String::as_str)) {
                    format!("topic_{domain}")
                } else {
                    let key = format!("loose_{id:08x}");
                    let pool = if original.starts_with("group_") || original.starts_with("topic_") {
                        format!("group_{head:08x}")
                    } else {
                        original.clone()
                    };
                    loose.insert(key.clone(), pool);
                    key
                }
            } else if fallback && let Some(domain) = hint {
                format!("topic_{domain}")
            } else if fallback && let Some((name, _)) = fixed.get(&id) {
                name.clone()
            } else {
                original.clone()
            };
            let package = proposed.entry(name.clone()).or_default();
            owner.insert(id, name);
            package.functions.insert(id, f);
            if module.is_some() {
                continue;
            }
            if let Some(cluster) = assignments.get(&id)
                && topic(f).is_none()
                && !cluster.package.starts_with("related")
            {
                package.sections.insert(id, cluster.section.into());
            } else if topic(f).is_none()
                && !original.starts_with("related")
                && let Some(stem) = hint.map(String::as_str).or_else(|| section.map(|p| p.1))
            {
                package.sections.insert(id, stem.into());
                if fallback
                    && hint.is_none()
                    && let Some(&(_, page)) = fixed.get(&id)
                {
                    package.pages.insert(id, page);
                }
            } else if let Some(&page) = unit.pages.get(&id) {
                package.pages.insert(id, page);
            }
        }
    }

    let side = |node: &str| graph.sides.get(module_of(node)?).map(String::as_str);
    let mut links = connect(graph, &owner, &views, proposed.keys());
    // Whole modules often call each other in a circle where their functions do
    // not. Cut the modules of a circle that joins two sides into pieces.
    if !graph.sides.is_empty() {
        let mut cut = BTreeSet::new();
        for group in components(&links.edges) {
            let sides: BTreeSet<_> = group.iter().filter_map(|node| side(node)).collect();
            if sides.len() > 1 {
                let modules = group.iter().filter(|node| module_of(node).is_some());
                cut.extend(modules.map(|&node| node.to_owned()));
            }
        }
        for node in &cut {
            let pool = loose[node].clone();
            for (id, f) in proposed.remove(node).unwrap().functions {
                // Rust needs the methods of a class in one crate.
                let class = graph.contracts.get(&id).and_then(|c| c.class.as_ref());
                let piece = class.cloned().unwrap_or_else(|| format!("{id:08x}"));
                let key = format!("{node}@{piece}");
                loose.insert(key.clone(), pool.clone());
                owner.insert(id, key.clone());
                proposed.entry(key).or_default().functions.insert(id, f);
            }
        }
        if !cut.is_empty() {
            links = connect(graph, &owner, &views, proposed.keys());
        }
    }
    let Links {
        edges,
        calls,
        types,
        type_homes,
        shared_records,
        placed,
    } = links;
    for (node, view) in placed {
        proposed.get_mut(&node).unwrap().views.push(view);
    }
    let mut result = BTreeMap::new();
    writeln!(
        report,
        "crate\tproposed_crate\tfunctions\tcalls\tprivate_types"
    )
    .unwrap();
    let mut taken = edges.keys().cloned().collect::<BTreeSet<_>>();
    let groups = components(&edges);
    let ranks = levels(&groups, &edges, &loose);
    let named = (!graph.homes.is_empty()).then(|| {
        let labels = crates(&groups, &edges, &loose);
        if graph.sides.is_empty() {
            labels
                .into_iter()
                .map(|(node, name)| (node, name.to_owned()))
                .collect()
        } else {
            clusters.spans = spans(&groups, &calls, &proposed, side);
            separate(&groups, &edges, &labels, side)
        }
    });
    // Pieces of one module share a row.
    let mut pieces = BTreeMap::<(String, &str), (usize, BTreeSet<&str>)>::new();
    for parts in groups {
        let anchored = parts
            .iter()
            .copied()
            .filter(|&p| !loose.contains_key(p))
            .collect::<Vec<_>>();
        let name = if let Some(named) = &named {
            named[parts[0]].to_owned()
        } else if let Some(pool) = pool(&parts, &loose) {
            let rank = ranks[parts[0]];
            if rank == 0 {
                pool.to_owned()
            } else {
                format!("{pool}_layer_{rank}")
            }
        } else if anchored.len() == 1 {
            anchored[0].to_owned()
        } else {
            let topics = parts
                .iter()
                .filter_map(|s| s.strip_prefix("topic_"))
                .collect::<Vec<_>>();
            let id = parts
                .iter()
                .map(|&s| *proposed[s].functions.keys().next().unwrap())
                .min()
                .unwrap();
            let mut n =
                if !topics.is_empty() && topics.iter().map(|t| t.len() + 1).sum::<usize>() <= 80 {
                    format!("group_{}", topics.join("_"))
                } else {
                    format!("group_{id:08x}")
                };
            if !taken.insert(n.clone()) {
                n = format!("cluster_{id:08x}");
            }
            n
        };
        let merged = result.entry(name.clone()).or_insert_with(Unit::default);
        for part in parts {
            let unit = proposed.remove(part).unwrap();
            if part.contains('@') {
                let row = pieces.entry((name.clone(), module_of(part).unwrap()));
                let (count, targets) = row.or_default();
                *count += unit.functions.len();
                targets.extend(calls[part].iter().map(|to| module_of(to).unwrap_or(to)));
            } else {
                writeln!(
                    report,
                    "{name}\t{part}\t{}\t{}\t{}",
                    unit.functions.len(),
                    calls[part].iter().cloned().collect::<Vec<_>>().join(","),
                    types
                        .get(part)
                        .into_iter()
                        .flatten()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(",")
                )
                .unwrap();
            }
            merged.functions.extend(unit.functions);
            merged.views.extend(unit.views);
            merged.sections.extend(unit.sections);
            merged.pages.extend(unit.pages);
            merged
                .types
                .extend(
                    type_homes
                        .iter()
                        .filter(|(_, key)| *key == part)
                        .map(|(&name, _)| {
                            (
                                name,
                                graph
                                    .homes
                                    .get_key_value(module_of(part).unwrap())
                                    .unwrap()
                                    .0
                                    .as_str(),
                            )
                        }),
                );
        }
    }
    for ((name, module), (count, targets)) in pieces {
        let targets = targets.into_iter().collect::<Vec<_>>().join(",");
        writeln!(report, "{name}\t{MODULE}{module}\t{count}\t{targets}\t").unwrap();
    }
    // Only publish records still crossing a crate boundary after genuine
    // call cycles have been condensed.
    let final_owners: BTreeMap<_, _> = result
        .iter()
        .flat_map(|(name, unit)| unit.functions.keys().map(move |id| (*id, name.clone())))
        .collect();
    let mut crossing = BTreeSet::new();
    let mut work = Vec::new();
    let users = |view: &RecoveredStruct| -> BTreeSet<&String> {
        view.functions.iter().map(|id| &final_owners[id]).collect()
    };
    for &view in &shared_records {
        if users(view).len() > 1 {
            work.push(view);
        }
    }
    // A shared layout needs everything it points to beside it.
    while let Some(view) = work.pop() {
        if crossing.insert(view.name.as_str()) {
            let pointees: BTreeSet<_> = pointees(view).collect();
            work.extend(
                shared_records
                    .iter()
                    .filter(|v| pointees.contains(v.name.as_str())),
            );
        }
    }
    for &view in &shared_records {
        for name in users(view) {
            let unit = result.get_mut(name).unwrap();
            if crossing.contains(view.name.as_str()) {
                unit.shared_views.insert(&view.name, view);
            } else {
                unit.views.push(view);
            }
        }
    }
    for unit in result.values_mut() {
        let needed: BTreeSet<_> = unit.views.iter().flat_map(|v| pointees(v)).collect();
        for view in &shared_records {
            if crossing.contains(view.name.as_str()) && needed.contains(view.name.as_str()) {
                unit.shared_views.insert(&view.name, view);
            }
        }
    }
    result
}

#[test]
fn packaging_every_four_node_call_graph_leaves_a_dag() {
    use crate::ir::{Block, Function};

    // Two proposed domains and two anonymous helpers. Vary all twelve
    // directed edges, including calls back through either or both helpers.
    let mut graph = LinkedGraph::default();
    let mut index = StringIndex::default();
    for (id, name) in [
        (0, "codec::read"),
        (1, "device::open"),
        (2, "helper"),
        (3, "other"),
    ] {
        let mut f = Function {
            inputs: vec![],
            body: Block::returning(0u32.into()),
        }
        .compile()
        .unwrap();
        f.symbol = name.into();
        graph.functions.insert(id, f);
        index.exclude_from_grouping(id);
    }
    for mask in 0..(1 << 12) {
        let mut bit = 1;
        for (&id, f) in &mut graph.functions {
            f.linked_targets.clear();
            for target in (0..4).filter(|&t| t != id) {
                if mask & bit != 0 {
                    f.linked_targets.push(target);
                }
                bit <<= 1;
            }
        }
        let unit = Unit {
            functions: graph.functions.iter().map(|(&id, f)| (id, f)).collect(),
            ..Unit::default()
        };
        let result = arrange(
            &graph,
            BTreeMap::from([("group_00000000".into(), unit)]),
            &index,
            &BTreeSet::new(),
            &BTreeMap::new(),
            &mut String::new(),
            &mut super::clusters::Clusters::default(),
        );

        // Independently remove complete leaf crates. A remaining component
        // without a leaf would prevent Cargo from building the workspace.
        let mut remaining: BTreeSet<_> = graph.functions.keys().copied().collect();
        while !remaining.is_empty() {
            let before = remaining.len();
            for unit in result.values() {
                if unit
                    .functions
                    .values()
                    .flat_map(|f| &f.linked_targets)
                    .all(|id| unit.functions.contains_key(id) || !remaining.contains(id))
                {
                    remaining.retain(|id| !unit.functions.contains_key(id));
                }
            }
            assert!(
                remaining.len() < before,
                "cycle or lost definition for {mask:#x}"
            );
        }
    }
}

#[test]
fn sides_stay_apart_when_only_their_modules_form_a_cycle() {
    use crate::ir::{Block, Function};

    let mut graph = LinkedGraph::default();
    // paint calls clock and clock calls paint, but no function calls itself.
    for (id, name, targets) in [
        (0, "paint::draw", vec![2, 4]),
        (1, "paint::mix", vec![4]),
        (2, "clock::now", vec![4]),
        (3, "clock::tick", vec![1]),
        (4, "words::length", vec![]),
    ] {
        let mut f = Function {
            inputs: vec![],
            body: Block::returning(0u32.into()),
        }
        .compile()
        .unwrap();
        f.symbol = name.into();
        f.linked_targets = targets;
        graph.functions.insert(id, f);
    }
    for (module, side) in [("paint", "wet"), ("clock", "dry"), ("words", "")] {
        graph.homes.insert(module.into(), "tools".into());
        if !side.is_empty() {
            graph.sides.insert(module.into(), side.into());
        }
    }
    let mut clusters = super::clusters::Clusters::default();
    let unit = Unit {
        functions: graph.functions.iter().map(|(&id, f)| (id, f)).collect(),
        ..Unit::default()
    };
    let result = arrange(
        &graph,
        BTreeMap::from([("group_00000000".into(), unit)]),
        &StringIndex::default(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        &mut String::new(),
        &mut clusters,
    );
    let home = |id| {
        let mut units = result.iter();
        units
            .find(|(_, u)| u.functions.contains_key(&id))
            .unwrap()
            .0
    };
    for wet in [0, 1] {
        for dry in [2, 3] {
            assert_ne!(home(wet), home(dry));
        }
    }
    assert_eq!(clusters.spans.lines().count(), 1);
    // Every crate can be built after the crates it calls.
    let edges = result
        .iter()
        .map(|(name, unit)| {
            let targets = unit.functions.values().flat_map(|f| &f.linked_targets);
            let others = targets.map(|&id| home(id).clone()).filter(|to| to != name);
            (name.clone(), others.collect())
        })
        .collect();
    assert!(components(&edges).iter().all(|group| group.len() == 1));
}
