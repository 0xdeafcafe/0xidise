//! Give every chosen crate one package. Code never moves to break a cycle:
//! a dependency that points the wrong way is left out and listed instead.
use super::typed::shapes;
use super::{BTreeMap, BTreeSet, LinkedGraph, RecoveredStruct, Unit};
use crate::ir::contracts::mentioned;
use crate::ir::homes::UNPLACED;
use std::fmt::Write as _;

#[derive(Default)]
pub(super) struct Layout {
    /// One row for each dependency that points the wrong way.
    pub(super) conflicts: String,
    pub(super) rows: usize,
    /// The crate pairs behind them, as (user, used).
    pub(super) omitted: BTreeSet<(String, String)>,
}

/// Lower sides never depend on higher ones. Code without a crate is on top,
/// so nothing placed can come to rely on it.
fn rank(graph: &LinkedGraph, name: &str) -> usize {
    match graph.sides.get(name).map(String::as_str) {
        _ if name == UNPLACED => 3,
        Some("renderer") => 2,
        Some("simulation") => 1,
        _ => 0,
    }
}

/// Order crates from the lowest up so that few uses point upwards. Sides are
/// fixed. Within one, move a crate wherever that leaves fewer.
fn order<'a>(
    graph: &LinkedGraph,
    crates: impl Iterator<Item = &'a str>,
    uses: &BTreeMap<(&str, &str), usize>,
) -> Vec<&'a str> {
    let mut order: Vec<_> = crates.collect();
    order.sort_by_key(|name| (rank(graph, name), *name));
    // What putting `low` below `high` costs.
    let cost = |low: &str, high: &str| uses.get(&(low, high)).copied().unwrap_or(0);
    loop {
        let mut moved = false;
        for name in order.clone() {
            let at = order.iter().position(|n| *n == name).unwrap();
            let side = rank(graph, name);
            let (mut best, mut to) = (0, at);
            for step in [-1, 1] {
                let mut gain = 0;
                let mut i = at;
                while let Some(next) = i.checked_add_signed(step)
                    && let Some(other) = order.get(next)
                    && rank(graph, other) == side
                {
                    // Going up mends its own uses and breaks the others'.
                    let mends = cost(name, other) as isize - cost(other, name) as isize;
                    gain += mends * step;
                    if gain > best {
                        (best, to) = (gain, next);
                    }
                    i = next;
                }
            }
            if to != at {
                order.remove(at);
                order.insert(to, name);
                moved = true;
            }
        }
        if !moved {
            return order;
        }
    }
}

/// Crate and module that define each shared type. One with methods lives
/// beside them. One that a single crate uses lives there. The runtime keeps
/// the others, and it can only hold types that lead to no crate.
fn types<'a>(
    graph: &'a LinkedGraph,
    users: &BTreeMap<&'a str, BTreeSet<u32>>,
    home: impl Fn(u32) -> (&'a str, &'a str),
) -> BTreeMap<&'a str, (&'a str, &'a str)> {
    let mut fixed = BTreeMap::new();
    for (id, c) in &graph.contracts {
        if let Some(class) = &c.class
            && graph.functions.contains_key(id)
        {
            fixed.insert(class.as_str(), home(*id));
        }
    }
    let mut sole = BTreeMap::new();
    for (&name, ids) in users.iter().filter(|(name, _)| !fixed.contains_key(*name)) {
        let crates: BTreeSet<_> = ids.iter().map(|&id| home(id).0).collect();
        if crates.len() == 1 {
            sole.insert(name, home(*ids.first().unwrap()));
        }
    }
    let children: BTreeMap<_, _> = graph
        .types
        .iter()
        .map(|(name, ty)| (name.as_str(), mentioned(&ty.source, &graph.types)))
        .collect();
    loop {
        let mut changed = false;
        for (&name, inner) in &children {
            if fixed.contains_key(name) || sole.contains_key(name) {
                continue;
            }
            for &child in inner {
                if let Some(&at) = fixed.get(child) {
                    fixed.insert(name, at);
                    changed = true;
                    break;
                }
                changed |= sole.remove(child).is_some();
            }
        }
        if !changed {
            fixed.extend(sole);
            return fixed;
        }
    }
}

pub(super) fn arrange<'a>(
    graph: &'a LinkedGraph,
    units: BTreeMap<String, Unit<'a>>,
    report: &mut String,
) -> (BTreeMap<String, Unit<'a>>, Layout) {
    let views: Vec<&RecoveredStruct> = units.into_values().flat_map(|unit| unit.views).collect();
    let module = |id: u32| {
        let symbol = &graph.functions[&id].symbol;
        symbol.split_once("::").map_or(UNPLACED, |p| p.0)
    };
    let home = |id: u32| {
        let module = module(id);
        let name = graph.crates.get(module).map_or(UNPLACED, String::as_str);
        (name, module)
    };
    let mut result = BTreeMap::<String, Unit>::new();
    for (&id, f) in &graph.functions {
        let unit = result.entry(home(id).0.to_owned()).or_default();
        unit.functions.insert(id, f);
    }

    let mut users = BTreeMap::<&str, BTreeSet<u32>>::new();
    for (&id, f) in &graph.functions {
        let declared = graph.contracts.get(&id).into_iter();
        let declared = declared.flat_map(|c| shapes(c).filter_map(|s| s.nominal()));
        for name in mentioned(&f.source, &graph.types)
            .into_iter()
            .chain(declared)
        {
            if let Some((name, _)) = graph.types.get_key_value(name) {
                users.entry(name).or_default().insert(id);
            }
        }
    }
    for view in &views {
        for name in mentioned(&view.source, &graph.types) {
            let known = view.functions.iter();
            let known = known.filter(|id| graph.functions.contains_key(id));
            users.entry(name).or_default().extend(known);
        }
    }
    let homes = types(graph, &users, home);
    for (&name, &(owner, module)) in &homes {
        let unit = result.get_mut(owner).unwrap();
        unit.types.insert(name, module);
    }

    // The runtime holds a layout that several crates read. One that leads to
    // a crate's own type is copied into each user instead.
    let names = homes.iter().map(|(&name, at)| (name, at.0.to_owned()));
    let shared = super::domains::hoist(&views, graph, &names.collect(), |view| {
        let ids = view
            .functions
            .iter()
            .filter(|id| graph.functions.contains_key(id));
        ids.map(|&id| home(id).0).collect::<BTreeSet<_>>().len() > 1
    });
    let by_name: BTreeMap<&str, &RecoveredStruct> =
        views.iter().map(|v| (v.name.as_str(), *v)).collect();
    for unit in result.values_mut() {
        let mut work: Vec<_> = views
            .iter()
            .filter(|v| v.functions.iter().any(|id| unit.functions.contains_key(id)))
            .copied()
            .collect();
        let mut seen = BTreeSet::new();
        while let Some(view) = work.pop() {
            if !seen.insert(view.name.as_str()) {
                continue;
            }
            if shared.contains(view.name.as_str()) {
                unit.shared_views.insert(&view.name, view);
            } else {
                unit.views.push(view);
                let children = super::domains::pointees(view);
                work.extend(children.filter_map(|name| by_name.get(name)));
            }
        }
        unit.views.sort_by_key(|v| (v.functions.first(), &v.name));
    }

    // Everything one crate needs from another, with the number of sites.
    let mut needs = BTreeMap::<(&str, String, String), (&str, &str, usize)>::new();
    let mut need = |kind, user: String, used: String, from, to| {
        if from != to {
            needs.entry((kind, user, used)).or_insert((from, to, 0)).2 += 1;
        }
    };
    for (&id, f) in &graph.functions {
        for &target in &f.linked_targets {
            let (user, used) = (format!("{id:08x}"), format!("{target:08x}"));
            need("call", user, used, home(id).0, home(target).0);
        }
    }
    for (&name, &(to, _)) in &homes {
        for &id in users.get(name).into_iter().flatten() {
            need("type", format!("{id:08x}"), name.into(), home(id).0, to);
        }
    }
    for (&name, &(from, _)) in &homes {
        for child in mentioned(&graph.types[name].source, &graph.types) {
            if let Some(&(to, _)) = homes.get(child) {
                need("type", name.into(), child.into(), from, to);
            }
        }
    }
    let mut uses = BTreeMap::new();
    for &(from, to, sites) in needs.values() {
        *uses.entry((from, to)).or_default() += sites;
    }
    let order = order(graph, result.keys().map(String::as_str), &uses);
    let place: BTreeMap<_, _> = order.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let mut layout = Layout {
        conflicts: "kind\tcaller\tcallee\tcaller_crate\tcallee_crate\tdirection\tsites\n".into(),
        ..Layout::default()
    };
    for ((kind, user, used), (from, to, sites)) in needs {
        if place[from] > place[to] {
            continue;
        }
        let direction = if to == UNPLACED {
            "into unplaced code"
        } else if rank(graph, from) < rank(graph, to) {
            "into a higher side"
        } else {
            "crate cycle"
        };
        writeln!(
            layout.conflicts,
            "{kind}\t{user}\t{used}\t{from}\t{to}\t{direction}\t{sites}"
        )
        .unwrap();
        layout.rows += 1;
        layout.omitted.insert((from.to_owned(), to.to_owned()));
    }

    writeln!(
        report,
        "crate\tproposed_crate\tfunctions\tcalls\tprivate_types"
    )
    .unwrap();
    for (name, unit) in &result {
        let mut modules = BTreeMap::<_, (usize, BTreeSet<&str>)>::new();
        for (&id, f) in &unit.functions {
            let (count, calls) = modules.entry(module(id)).or_default();
            *count += 1;
            calls.extend(f.linked_targets.iter().map(|&to| module(to)));
        }
        for (module, (count, mut calls)) in modules {
            calls.remove(module);
            let calls = calls.into_iter().collect::<Vec<_>>().join(",");
            writeln!(report, "{name}\t{module}\t{count}\t{calls}\t").unwrap();
        }
    }
    (result, layout)
}

#[test]
fn chosen_crates_stay_whole_and_list_uses_that_point_the_wrong_way() {
    use crate::ir::{Block, Function};

    let mut graph = LinkedGraph::default();
    for (id, name, targets) in [
        (0, "canvas::draw", vec![2, 3]),
        (1, "canvas::mix", vec![4]),
        (2, "clock::now", vec![5, 5]),
        // The simulation cannot call into the renderer.
        (3, "clock::tick", vec![1]),
        (4, "stray::length", vec![]),
        (5, "door::open", vec![6]),
        (6, "clock::wait", vec![]),
        (7, "door::shut", vec![2, 3]),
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
    for (module, name, side) in [
        ("canvas", "art", "renderer"),
        ("clock", "time", "simulation"),
        ("door", "objects", "simulation"),
    ] {
        graph.crates.insert(module.into(), name.into());
        graph.sides.insert(name.into(), side.into());
    }
    let (units, layout) = arrange(&graph, BTreeMap::new(), &mut String::new());
    let held: BTreeMap<_, Vec<_>> = units
        .iter()
        .map(|(name, unit)| (name.as_str(), unit.functions.keys().copied().collect()))
        .collect();
    assert_eq!(
        held,
        BTreeMap::from([
            ("art", vec![0, 1]),
            ("objects", vec![5, 7]),
            ("time", vec![2, 3, 6]),
            ("unplaced", vec![4]),
        ])
    );
    // Three calls go from objects to time and two back, so those two lose.
    assert_eq!(
        layout.conflicts,
        "kind\tcaller\tcallee\tcaller_crate\tcallee_crate\tdirection\tsites\n\
         call\t00000001\t00000004\tart\tunplaced\tinto unplaced code\t1\n\
         call\t00000002\t00000005\ttime\tobjects\tcrate cycle\t2\n\
         call\t00000003\t00000001\ttime\tart\tinto a higher side\t1\n"
    );
    assert_eq!(layout.rows, 3);
    assert_eq!(layout.omitted.len(), 3);
}
