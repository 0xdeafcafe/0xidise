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
        if let Some(path) = symbols.recovered_path(*id, f, p, "sub")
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

fn type_name<'a>(mut topics: impl Iterator<Item = Option<&'a str>>, read_only: bool) -> String {
    // Sharing a layout doesn't imply sharing a domain. Only use a short
    // module hint when every member carries the same hint.
    let topic = topics.next().flatten();
    let unanimous =
        topic.filter(|&t| topics.next() == Some(Some(t)) && topics.all(|other| other == Some(t)));
    domain_name(unanimous, read_only)
}

fn domain_name(topic: Option<&str>, read_only: bool) -> String {
    let mut name = String::new();
    if let Some(topic) = topic
        && topic.len() <= 24
    {
        for word in topic.split('_').filter(|w| !w.is_empty()) {
            name.push_str(&word[..1].to_ascii_uppercase());
            name.push_str(&word[1..]);
        }
    }
    if matches!(name.as_str(), "" | "View" | "Fields") {
        name = "Record".into();
    }
    let suffix = if read_only { "Fields" } else { "View" };
    if !name.ends_with(suffix) {
        name.push_str(suffix);
    }
    name
}

struct TypeNames {
    taken: BTreeSet<String>,
    next: BTreeMap<String, usize>,
}

impl TypeNames {
    fn new(symbols: &Symbols, views: &[RecoveredStruct]) -> Self {
        let mut taken: BTreeSet<_> = symbols
            .records
            .values()
            .map(|r| r.name.to_owned())
            .collect();
        for view in views {
            taken.insert(view.name.clone());
            taken.extend(view.fields.iter().filter_map(|f| f.pointee.clone()));
        }
        if let Some(table) = &symbols.signatures {
            taken.extend(table.types.keys().cloned());
        }
        Self {
            taken,
            next: BTreeMap::new(),
        }
    }

    fn claim(&mut self, base: String) -> String {
        if self.taken.insert(base.clone()) {
            return base;
        }
        let n = self.next.entry(base.clone()).or_insert(2);
        loop {
            let candidate = format!("{base}{n}");
            *n += 1;
            if self.taken.insert(candidate.clone()) {
                return candidate;
            }
        }
    }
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
    // A private record can inherit a topic from unambiguous nearby users.
    // Do not feed this weaker cue into family scoring or propagate it again.
    let mut neighbours = BTreeMap::<u32, BTreeSet<u32>>::new();
    for (&id, node) in &nodes {
        if index.is_excluded(id) {
            continue;
        }
        for &peer in &node.calls {
            if nodes.contains_key(&peer) && id != peer {
                neighbours.entry(id).or_default().insert(peer);
                neighbours.entry(peer).or_default().insert(id);
            }
        }
    }
    let nearby = |id: u32| {
        let peers = neighbours.get(&id)?;
        if peers.len() > 8 {
            return None;
        }
        let mut topics = peers.iter().filter_map(|peer| nodes[peer].topic);
        let first = topics.next()?;
        topics.all(|topic| topic == first).then_some(first)
    };
    let mut type_names = TypeNames::new(symbols, &graph.structs);
    let mut groups = BTreeMap::<String, Vec<usize>>::new();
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
            || symbols.shared_type(&v.name)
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
    drop(targets);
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
            let topics = family.iter().map(|&i| nodes[&entry(i)].topic);
            let read_only = graph.structs[first].fields.iter().all(|f| f.writes == 0);
            let name = type_names.claim(type_name(topics, read_only));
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
                    field.readers.extend(&extra.readers);
                    field.writers.extend(&extra.writers);
                }
                removed.insert(other);
            }
            let root = &mut graph.structs[first];
            root.functions.sort_unstable();
            root.source = root.source.replace(&root.name, &name);
            root.name = name;
        }
    }
    let explicit: BTreeSet<_> = symbols.records.values().map(|r| r.name).collect();
    // A view need not have an identical sibling to have a known consumer.
    // Keep distinct layouts distinct. Leave pointer chains, inferred records
    // and adapter-provided names alone.
    for members in groups.values() {
        for &i in members {
            let view = &mut graph.structs[i];
            if removed.contains(&i)
                || view.functions.len() != 1
                || explicit.contains(view.name.as_str())
            {
                continue;
            }
            let Some(topic) = nodes[&view.functions[0]]
                .topic
                .or_else(|| nearby(view.functions[0]))
                .filter(|t| t.len() <= 24)
            else {
                continue;
            };
            let read_only = view.fields.iter().all(|f| f.writes == 0);
            let name = type_names.claim(domain_name(Some(topic), read_only));
            names.insert(view.name.clone(), name.clone());
            view.source = view.source.replace(&view.name, &name);
            view.name = name;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_unanimous_topics_name_the_view() {
        let topics = [Some("audio_buffer"); 3];
        assert_eq!(type_name(topics.into_iter(), true), "AudioBufferFields");
        assert_eq!(type_name(topics.into_iter(), false), "AudioBufferView");
        assert_eq!(
            type_name([Some("audio_fields"); 2].into_iter(), true),
            "AudioFields"
        );
    }

    #[test]
    fn weak_or_conflicting_hints_only_name_the_access_role() {
        for topics in [
            [Some("reader"), Some("reader"), Some("stream")],
            [Some("reader"), None, Some("reader")],
            [None; 3],
            [Some("an_excessively_long_module_hint"); 3],
        ] {
            assert_eq!(type_name(topics.into_iter(), true), "RecordFields");
            assert_eq!(type_name(topics.into_iter(), false), "RecordView");
        }
    }

    #[test]
    fn suffixes_skip_explicit_and_previously_claimed_names() {
        let mut symbols = Symbols::default();
        symbols.records.insert(
            (1, 0),
            Record {
                name: "RecordFields",
                fields: &[],
            },
        );
        let view = RecoveredStruct {
            name: "RecordFields3".into(),
            inference: None,
            functions: vec![2],
            fields: vec![],
            source: String::new(),
        };
        let mut names = TypeNames::new(&symbols, &[view]);
        assert_eq!(names.claim("RecordFields".into()), "RecordFields2");
        assert_eq!(names.claim("RecordFields".into()), "RecordFields4");
        assert_eq!(names.claim("AudioView".into()), "AudioView");
        assert_eq!(names.claim("AudioView".into()), "AudioView2");
    }
}
