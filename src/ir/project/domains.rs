//! Package names are proposals. Calls impose directed dependencies. A private
//! type shared by two packages requires them to be built together.
use super::{BTreeMap, BTreeSet, LinkedGraph, RecoveredStruct, RustFunction, Unit, families};
use crate::ir::StringIndex;
use std::fmt::Write as _;

type Edges = BTreeMap<String, BTreeSet<String>>;

/// Lines of functions in one crate, as far as calls allow. The compiler's
/// memory grows with the crate, since it keeps the body of every generic
/// function until the end.
const CRATE_LINES: usize = 100_000;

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

/// Cut every (pool, rank) pair that is too long for one crate. Going from
/// callees to callers, each component joins the last part or starts the next,
/// so calls inside a pair only lead to the same part or an earlier one. No
/// call leaves a pair and comes back, so the parts can't form a cycle.
fn parts<'a>(
    groups: &[Vec<&'a str>],
    ranks: &BTreeMap<&str, usize>,
    loose: &BTreeMap<String, String>,
    lines: impl Fn(&str) -> usize,
    budget: usize,
) -> BTreeMap<&'a str, usize> {
    let mut last = BTreeMap::<(&str, usize), (usize, usize)>::new();
    let mut result = BTreeMap::new();
    for group in groups.iter().rev() {
        let Some(pool) = pool(group, loose) else {
            continue;
        };
        let size = group.iter().map(|&node| lines(node)).sum::<usize>();
        let (part, filled) = last.entry((pool, ranks[group[0]])).or_insert((1, 0));
        if *filled > 0 && *filled + size > budget {
            *part += 1;
            *filled = 0;
        }
        *filled += size;
        result.insert(group[0], *part);
    }
    result
}

fn lines(unit: &Unit) -> usize {
    let functions = unit.functions.values();
    functions.map(|f| f.source.lines().count()).sum()
}

/// Name and first address of domains that have to share a crate.
fn title(parts: &[&str], units: &BTreeMap<String, Unit>) -> (String, u32) {
    let topics = parts
        .iter()
        .filter_map(|s| s.strip_prefix("topic_"))
        .collect::<Vec<_>>();
    let id = parts
        .iter()
        .map(|&s| *units[s].functions.keys().next().unwrap())
        .min()
        .unwrap();
    let short = topics.iter().map(|t| t.len() + 1).sum::<usize>() <= 80;
    let name = if !topics.is_empty() && short {
        format!("group_{}", topics.join("_"))
    } else {
        format!("group_{id:08x}")
    };
    (name, id)
}

/// Named domains that call each other share a crate, and that can be too long
/// for the compiler. Their functions seldom call each other in a cycle, so
/// let each one stand alone in a pool under the shared name. Returns whether
/// anything changed.
fn dissolve(
    edges: &Edges,
    units: &mut BTreeMap<String, Unit>,
    owner: &mut BTreeMap<u32, String>,
    loose: &mut BTreeMap<String, String>,
    budget: usize,
) -> bool {
    let mut large = Vec::new();
    for group in components(edges) {
        let size = group.iter().map(|&node| lines(&units[node])).sum::<usize>();
        if size > budget && pool(&group, loose).is_none() {
            let name = match group.as_slice() {
                [node] => (*node).to_owned(),
                _ => {
                    let (name, id) = title(&group, units);
                    let used = units.contains_key(&name) || loose.values().any(|l| *l == name);
                    if used {
                        format!("cluster_{id:08x}")
                    } else {
                        name
                    }
                }
            };
            large.extend(group.iter().map(|&node| (node.to_owned(), name.clone())));
        }
    }
    let changed = !large.is_empty();
    for (node, pool) in large {
        if let Some(old) = loose.get_mut(&node) {
            *old = pool;
            continue;
        }
        let mut unit = units.remove(&node).unwrap();
        for (id, f) in std::mem::take(&mut unit.functions) {
            let key = format!("loose_{id:08x}");
            let mut alone = Unit::default();
            alone.functions.insert(id, f);
            alone
                .sections
                .extend(unit.sections.remove(&id).map(|s| (id, s)));
            alone.pages.extend(unit.pages.remove(&id).map(|p| (id, p)));
            units.insert(key.clone(), alone);
            owner.insert(id, key.clone());
            loose.insert(key, pool.clone());
        }
    }
    changed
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

pub(super) fn pointees(view: &RecoveredStruct) -> impl Iterator<Item = &str> {
    view.fields.iter().filter_map(|f| f.pointee.as_deref())
}

/// Layouts used by several modules can live in the runtime, together with every
/// layout they point to. One that leads to a class type has to stay put.
pub(super) fn hoist<'a>(
    views: &[&'a RecoveredStruct],
    graph: &LinkedGraph,
    homes: &BTreeMap<&str, String>,
    several: impl Fn(&RecoveredStruct) -> bool,
) -> BTreeSet<&'a str> {
    let by_name: BTreeMap<&str, &RecoveredStruct> =
        views.iter().map(|v| (v.name.as_str(), *v)).collect();
    let mut result = BTreeSet::new();
    for view in views.iter().filter(|v| several(v)) {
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

/// Layouts that join the nodes of a component too long for one crate. In the
/// runtime crate they leave only calls to hold it together.
fn joints<'a>(
    links: &Links<'a>,
    graph: &LinkedGraph,
    owner: &BTreeMap<u32, String>,
    views: &[&'a RecoveredStruct],
    lines: impl Fn(&str) -> usize,
    budget: usize,
) -> BTreeSet<&'a str> {
    let mut large = BTreeSet::new();
    for group in components(&links.edges) {
        if group.len() > 1 && group.iter().map(|&node| lines(node)).sum::<usize>() > budget {
            large.extend(group);
        }
    }
    if large.is_empty() {
        return BTreeSet::new();
    }
    let homes: BTreeMap<_, _> = links
        .placed
        .iter()
        .map(|(node, view)| (view.name.as_str(), node))
        .collect();
    hoist(views, graph, &links.type_homes, |view| {
        let Some(&home) = homes.get(view.name.as_str()) else {
            return false;
        };
        let users = view.functions.iter().filter_map(|id| owner.get(id));
        let children = pointees(view).filter_map(|child| homes.get(child).copied());
        large.contains(home.as_str()) && users.chain(children).any(|node| node != home)
    })
}

/// Find what each node needs from the others.
fn connect<'a, 'n>(
    graph: &'a LinkedGraph,
    owner: &BTreeMap<u32, String>,
    views: &[&'a RecoveredStruct],
    apart: &BTreeSet<&str>,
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
        apart.clone()
    } else {
        hoist(views, graph, &type_homes, |view| {
            let mut owners = view.functions.iter().filter_map(|id| owner.get(id));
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

    let mut apart = BTreeSet::new();
    let links = loop {
        let links = connect(graph, &owner, &views, &apart, proposed.keys());
        if !graph.homes.is_empty() {
            break links;
        }
        if dissolve(
            &links.edges,
            &mut proposed,
            &mut owner,
            &mut loose,
            CRATE_LINES,
        ) {
            continue;
        }
        let size = |n: &str| lines(&proposed[n]);
        let more = joints(&links, graph, &owner, &views, size, CRATE_LINES);
        let before = apart.len();
        apart.extend(more);
        if apart.len() == before {
            break links;
        }
    };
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
    let cut = parts(
        &groups,
        &ranks,
        &loose,
        |n| lines(&proposed[n]),
        CRATE_LINES,
    );
    let named = (!graph.homes.is_empty()).then(|| crates(&groups, &edges, &loose));
    for parts in groups {
        let mut part = None;
        let anchored = parts
            .iter()
            .copied()
            .filter(|&p| !loose.contains_key(p))
            .collect::<Vec<_>>();
        let name = if let Some(named) = &named {
            named[parts[0]].to_owned()
        } else if let Some(pool) = pool(&parts, &loose) {
            let rank = ranks[parts[0]];
            let mut name = pool.to_owned();
            if rank > 0 {
                write!(name, "_layer_{rank}").unwrap();
            }
            let n = cut[parts[0]];
            if n > 1 {
                part = Some((name.clone(), n));
                write!(name, "_part_{n}").unwrap();
            }
            name
        } else if anchored.len() == 1 {
            anchored[0].to_owned()
        } else {
            let (mut n, id) = title(&parts, &proposed);
            if !taken.insert(n.clone()) {
                n = format!("cluster_{id:08x}");
            }
            n
        };
        let merged = result.entry(name.clone()).or_insert_with(Unit::default);
        merged.part = part;
        for part in parts {
            let unit = proposed.remove(part).unwrap();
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
                                    .get_key_value(part.strip_prefix(MODULE).unwrap())
                                    .unwrap()
                                    .0
                                    .as_str(),
                            )
                        }),
                );
        }
    }
    // Only publish records still crossing a crate boundary after genuine
    // call cycles have been condensed.
    let final_owners: BTreeMap<_, _> = result
        .iter()
        .flat_map(|(name, unit)| unit.functions.keys().map(move |id| (*id, name.clone())))
        .collect();
    let mut crossing = BTreeSet::new();
    let mut work = Vec::new();
    let mut users = BTreeMap::<&str, BTreeSet<&String>>::new();
    // A crate that holds a layout also uses every layout it points to.
    let mut reach: Vec<_> = views
        .iter()
        .flat_map(|v| {
            v.functions
                .iter()
                .filter_map(|id| Some((*v, final_owners.get(id)?)))
        })
        .collect();
    let by_name: BTreeMap<_, _> = views.iter().map(|v| (v.name.as_str(), *v)).collect();
    while let Some((view, name)) = reach.pop() {
        if users.entry(&view.name).or_default().insert(name) {
            reach.extend(pointees(view).filter_map(|v| Some((*by_name.get(v)?, name))));
        }
    }
    for &view in &shared_records {
        if users[view.name.as_str()].len() > 1 {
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
        for &name in &users[view.name.as_str()] {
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
fn long_domains_that_call_each_other_come_apart() {
    use crate::ir::{Block, Function};
    // a::one calls b::one and b::two calls a::two. Only the domains form a
    // cycle.
    let mut functions = Vec::new();
    for _ in 0..4 {
        let body = Block::returning(0u32.into());
        let inputs = vec![];
        functions.push(Function { inputs, body }.compile().unwrap());
    }
    let mut units = BTreeMap::<String, Unit>::new();
    let mut owner = BTreeMap::new();
    for (id, f) in (0u32..).zip(&functions) {
        let name = if id < 2 { "topic_a" } else { "topic_b" };
        let unit = units.entry(name.into()).or_default();
        unit.functions.insert(id, f);
        unit.sections.insert(id, format!("section_{id}"));
        owner.insert(id, name.to_owned());
    }
    let both = |from: &str, to: &str| (from.to_owned(), BTreeSet::from([to.to_owned()]));
    let edges = Edges::from([both("topic_a", "topic_b"), both("topic_b", "topic_a")]);
    let mut loose = BTreeMap::new();
    let total = units.values().map(lines).sum::<usize>();
    assert!(!dissolve(&edges, &mut units, &mut owner, &mut loose, total));
    assert!(dissolve(
        &edges,
        &mut units,
        &mut owner,
        &mut loose,
        total - 1
    ));
    assert_eq!(units.len(), 4);
    for id in 0..4 {
        assert_eq!(loose[&owner[&id]], "group_a_b");
        assert_eq!(units[&owner[&id]].sections[&id], format!("section_{id}"));
    }
}

#[test]
fn a_long_pool_is_cut_without_a_cycle() {
    let names = ["a", "b", "c", "d", "e"].map(str::to_owned);
    let loose: BTreeMap<_, _> = names.iter().map(|n| (n.clone(), "pool".into())).collect();
    // Every direction of the ten possible calls. The last three nodes can
    // call each other in a cycle, which has to stay together.
    for mask in 0..(1u32 << 10) {
        let mut edges: Edges = names.iter().map(|n| (n.clone(), BTreeSet::new())).collect();
        let mut bit = 0;
        for i in 0..5 {
            for j in i + 1..5 {
                let (from, to) = if mask >> bit & 1 == 0 { (i, j) } else { (j, i) };
                edges
                    .get_mut(&names[from])
                    .unwrap()
                    .insert(names[to].clone());
                bit += 1;
            }
        }
        let groups = components(&edges);
        let ranks = levels(&groups, &edges, &loose);
        let cut = parts(&groups, &ranks, &loose, |_| 40, 100);
        let part: BTreeMap<_, _> = groups
            .iter()
            .flat_map(|g| g.iter().map(|&n| (n, cut[g[0]])))
            .collect();
        for (from, targets) in &edges {
            for to in targets {
                assert!(part[to.as_str()] <= part[from.as_str()], "{mask:#x}");
            }
        }
        for n in part.values() {
            let members = part.iter().filter(|(_, p)| *p == n);
            let whole = groups.iter().any(|g| g.len() > 2);
            assert!(whole || members.count() <= 2, "{mask:#x}");
        }
    }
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
fn shared_layouts_leave_a_component_that_is_too_long() {
    use crate::ir::{Block, Function, Type, views::RecoveredField};
    let mut graph = LinkedGraph::default();
    for id in 0..3 {
        let body = Block::returning(0u32.into());
        let inputs = vec![];
        let f = Function { inputs, body }.compile().unwrap();
        graph.functions.insert(id, f);
    }
    // 0 and 1 share a layout, which points to one that only 2 reads.
    let layout = |name: &str, functions: &[u32], pointee: Option<&str>| RecoveredStruct {
        name: name.into(),
        inference: None,
        functions: functions.into(),
        fields: vec![RecoveredField {
            name: "word".into(),
            offset: 0,
            ty: Type::U32,
            pointee: pointee.map(str::to_owned),
            reads: 1,
            writes: 0,
            readers: functions.iter().copied().collect(),
            writers: BTreeSet::new(),
        }],
        source: String::new(),
    };
    let node = layout("Node", &[0, 1], Some("Next"));
    let next = layout("Next", &[2], None);
    let views = [&node, &next];
    let owner: BTreeMap<_, _> = (0..3).map(|id| (id, format!("loose_{id}"))).collect();

    let links = connect(&graph, &owner, &views, &BTreeSet::new(), owner.values());
    assert_eq!(components(&links.edges).len(), 1);
    let within = joints(&links, &graph, &owner, &views, |_| 40, 120);
    assert!(within.is_empty());

    let apart = joints(&links, &graph, &owner, &views, |_| 40, 119);
    assert_eq!(apart, BTreeSet::from(["Node", "Next"]));
    let links = connect(&graph, &owner, &views, &apart, owner.values());
    assert_eq!(components(&links.edges).len(), 3);
    assert_eq!(links.shared_records.len(), 2);
    assert!(links.placed.is_empty());
}
