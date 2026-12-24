//! Infer families of guest address views. Only names and method placement
//! are shared. Each original address, reload and fault remains independent.
mod features;
mod transfer;
use super::{validate::Plan, *};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
pub(super) use transfer::Transfer;

#[derive(Debug)]
pub struct Relation {
    pub view: String,
    pub left: u32,
    pub right: u32,
    pub displacement: Option<u32>,
    pub fields: usize,
    pub globals: usize,
    pub callees: usize,
    pub strings: usize,
    pub score: f32,
}

pub(super) fn report(edges: &[Relation]) -> String {
    let mut out = String::from(
        "view\tleft\tright\tlabel_displacement\tfields\tshared_globals\tshared_callees\tshared_strings\tscore\n",
    );
    for e in edges {
        let displacement = e.displacement.map_or(String::new(), |n| format!("{n:#x}"));
        writeln!(
            out,
            "{}\t{:08x}\t{:08x}\t{}\t{}\t{}\t{}\t{}\t{:.5}",
            e.view,
            e.left,
            e.right,
            displacement,
            e.fields,
            e.globals,
            e.callees,
            e.strings,
            e.score
        )
        .unwrap();
    }
    out
}

#[derive(Default)]
struct Node<'a> {
    global: BTreeSet<u32>,
    calls: BTreeSet<u32>,
    strings: BTreeSet<&'a str>,
    anchor: Option<(u32, u32)>,
    topic: Option<&'a str>,
}

fn anchors(
    bodies: &[(u32, Function, Plan)],
    symbols: &Symbols,
    index: &StringIndex,
) -> BTreeMap<u32, (u32, u32)> {
    // Use real addresses, never ranks in the sorted function list. A label
    // is an anchor only when the function returns the actual string address.
    let mut labels = BTreeMap::new();
    for (id, f, p) in bodies {
        if index.is_excluded(*id) || symbols.functions.contains_key(id) {
            continue;
        }
        if let Some(path) = symbols.path(*id, f, p, "sub")
            && let Some((topic, _)) = path.split_once("::")
            && topic != "labels"
            && path.ends_with("_label_addr")
        {
            labels.insert(*id, topic.to_owned());
        }
    }
    let mut positions = BTreeMap::new();
    let mut last = None;
    for (slot, id) in index.callback_slots() {
        if let Some(topic) = labels.get(&id) {
            last = Some((slot, id, topic));
        } else if let Some((addr, anchor, topic)) = last
            && slot - addr <= 128 * 4
            && symbols.modules.get(&id) == Some(topic)
        {
            positions.insert(id, (anchor, slot - addr));
        }
    }
    // A repeated callback can play several roles. It proves none of them.
    let mut seen = BTreeSet::new();
    for (_, id) in index.callback_slots() {
        if !seen.insert(id) {
            positions.remove(&id);
        }
    }
    positions
}

fn trace(body: &Block, plan: &mut Plan, traces: &mut BTreeMap<String, Vec<(u32, bool)>>) {
    for (&i, site) in &plan.fields {
        traces
            .entry(site.name())
            .or_default()
            .push((site.offset, matches!(body.ops[i], Op::Store { .. })));
    }
    views::children(body, plan, |b, p| trace(b, p, traces));
}

fn propose(
    a: &Node,
    b: &Node,
    fanout: &BTreeMap<u32, usize>,
    mut e: features::Evidence,
) -> Option<(features::Evidence, Option<u32>, f32)> {
    let displacement = match (a.anchor, b.anchor) {
        (Some((left, x)), Some((right, y))) if left != right && x == y => Some(x),
        _ => None,
    };
    e.same_slot = displacement.is_some();
    e.shared_globals = a.global.intersection(&b.global).count();
    e.ubiquitous =
        e.shared_globals > 0 && a.global.intersection(&b.global).all(|id| fanout[id] > 32);
    e.shared_callees = a.calls.intersection(&b.calls).count();
    e.shared_strings = a.strings.intersection(&b.strings).count();
    // Require two independent witnesses. A common service or a global
    // accessed by most functions cannot create a family on its own.
    let witnesses = [
        e.same_slot,
        e.shared_globals > 0,
        e.shared_strings > 0,
        e.shared_callees > 0,
    ];
    if witnesses.into_iter().filter(|v| *v).count() < 2
        || !e.same_access
        || (!e.same_slot && e.ubiquitous && e.shared_strings == 0)
    {
        return None;
    }
    let score = features::score(&e);
    (score >= features::MIN_SCORE).then_some((e, displacement, score))
}

fn rename(body: &Block, plan: &mut Plan, names: &BTreeMap<String, String>) {
    for (&i, site) in &plan.fields {
        if let Some(name) = names.get(&site.name()) {
            plan.labels.insert(
                i,
                views::Label {
                    owner: Some(name.clone()),
                    stem: None,
                    field: None,
                },
            );
        }
    }
    views::children(body, plan, |b, p| rename(b, p, names));
}

fn type_name(topics: &BTreeSet<&str>, id: u32, taken: &mut BTreeSet<String>) -> String {
    let mut name = String::from("Shared");
    if topics.len() <= 3 && topics.iter().map(|t| t.len()).sum::<usize>() <= 48 {
        for t in topics {
            for word in t.split('_').filter(|w| !w.is_empty()) {
                name.push_str(&word[..1].to_ascii_uppercase());
                name.push_str(&word[1..]);
            }
        }
    }
    name.push_str("Fields");
    if !topics.is_empty() && name != "SharedFields" && taken.insert(name.clone()) {
        return name;
    }
    let mut candidate = format!("{name}{id:08x}");
    while !taken.insert(candidate.clone()) {
        candidate.push('X');
    }
    candidate
}

pub(super) fn recover(
    graph: &mut LinkedGraph,
    bodies: &mut [(u32, Function, Plan)],
    symbols: &Symbols,
    index: &StringIndex,
) {
    let slots = anchors(bodies, symbols, index);
    let mut fanout = BTreeMap::<u32, usize>::new();
    let mut nodes = BTreeMap::new();
    let mut traces = BTreeMap::new();
    for (id, f, p) in bodies.iter_mut() {
        trace(&f.body, p, &mut traces);
        let global: BTreeSet<_> = index.read_globals(*id).collect();
        for &a in &global {
            *fanout.entry(a).or_default() += 1;
        }
        nodes.insert(
            *id,
            Node {
                global,
                anchor: slots.get(id).copied(),
                calls: index
                    .callees(*id)
                    .filter(|&t| !index.is_excluded(t))
                    .collect(),
                strings: index.referenced_strings(*id).collect(),
                topic: symbols
                    .modules
                    .get(id)
                    .map(String::as_str)
                    .filter(|t| symbols::module_name(t) && *t != "labels"),
            },
        );
    }
    let mut taken = BTreeSet::new();
    let mut groups = BTreeMap::<String, Vec<usize>>::new();
    for view in &graph.structs {
        taken.insert(view.name.clone());
        taken.extend(view.fields.iter().filter_map(|f| f.pointee.clone()));
    }
    let targets: BTreeSet<_> = graph
        .structs
        .iter()
        .flat_map(|v| v.fields.iter().filter_map(|f| f.pointee.as_deref()))
        .collect();
    for (i, v) in graph.structs.iter().enumerate() {
        if v.functions.len() != 1
            || v.fields.len() < 2
            || index.is_excluded(v.functions[0])
            || v.inference.is_some()
            || !v.name.starts_with("View")
            || targets.contains(v.name.as_str())
            || v.fields.iter().any(|f| f.pointee.is_some())
        {
            continue;
        }
        // This is the complete canonical method set, including access mode,
        // word width, offset and any specialised counter operations.
        groups
            .entry(v.source.replace(&v.name, "View"))
            .or_default()
            .push(i);
    }
    let mut names = BTreeMap::new();
    let mut removed = BTreeSet::new();
    for members in groups.values() {
        if !(2..=128).contains(&members.len()) {
            continue;
        }
        let entry = |i: usize| graph.structs[i].functions[0];
        let topics: BTreeSet<_> = members
            .iter()
            .filter_map(|&i| nodes[&entry(i)].topic)
            .collect();
        let mut edges = BTreeMap::new();
        for (n, &i) in members.iter().enumerate() {
            let left = entry(i);
            let v = &graph.structs[i];
            for &j in &members[n + 1..] {
                let right = entry(j);
                if left == right {
                    continue;
                }
                let evidence = features::Evidence {
                    fields: v.fields.len(),
                    peers: members.len(),
                    topics: topics.len(),
                    same_access: traces[&v.name] == traces[&graph.structs[j].name],
                    ..Default::default()
                };
                if let Some(edge) = propose(&nodes[&left], &nodes[&right], &fanout, evidence) {
                    edges.insert((i, j), edge);
                }
            }
        }
        let mut families: Vec<Vec<usize>> = Vec::new();
        for &i in members {
            if let Some(family) = families
                .iter_mut()
                .find(|f| f.iter().all(|&j| edges.contains_key(&(j, i))))
            {
                family.push(i);
            } else {
                families.push(vec![i]);
            }
        }
        for family in families.into_iter().filter(|f| f.len() > 1) {
            let first = family[0];
            let entry = |i: usize| graph.structs[i].functions[0];
            let topics = family
                .iter()
                .filter_map(|&i| nodes[&entry(i)].topic)
                .collect();
            let name = type_name(&topics, entry(first), &mut taken);
            for (n, &i) in family.iter().enumerate() {
                names.insert(graph.structs[i].name.clone(), name.clone());
                for &j in &family[n + 1..] {
                    let (e, displacement, score) = edges[&(i, j)];
                    graph.relations.push(Relation {
                        view: name.clone(),
                        left: entry(i),
                        right: entry(j),
                        displacement,
                        score,
                        fields: e.fields,
                        globals: e.shared_globals,
                        callees: e.shared_callees,
                        strings: e.shared_strings,
                    });
                }
            }
            for &other in &family[1..] {
                let (head, tail) = graph.structs.split_at_mut(other);
                let root = &mut head[first];
                root.functions.extend_from_slice(&tail[0].functions);
                for (field, extra) in root.fields.iter_mut().zip(&tail[0].fields) {
                    field.reads += extra.reads;
                    field.writes += extra.writes;
                }
                removed.insert(other);
            }
            let root = &mut graph.structs[first];
            root.functions.sort_unstable();
            root.source = root.source.replace(&root.name, &name);
            root.name = name;
        }
    }
    graph.structs = std::mem::take(&mut graph.structs)
        .into_iter()
        .enumerate()
        .filter_map(|(i, v)| (!removed.contains(&i)).then_some(v))
        .collect();
    for (_, f, p) in bodies.iter_mut() {
        rename(&f.body, p, &names);
    }
    transfer::factor(graph, bodies);
}
