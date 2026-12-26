//! Give every function a module once symbols name some of them. A helper
//! belongs with the code that calls it, and an object file is contiguous.
use super::{HostTarget, LinkedGraph, validate::Plan, *};
use crate::signatures::Table;
use std::collections::{BTreeMap, BTreeSet};

/// Module for functions with no caller or neighbour to follow.
pub(super) const UNPLACED: &str = "unplaced";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    /// Named by its symbol.
    Symbol,
    /// Shares the module of its nearest named callers, this many calls away.
    Caller(usize),
    /// Between two functions of the same object file.
    Neighbour,
    Unplaced,
}

/// Callers of every emitted function, including calls through the host.
fn callers(bodies: &[(u32, Function, Plan)], graph: &LinkedGraph) -> BTreeMap<u32, BTreeSet<u32>> {
    fn visit(plan: &Plan, id: u32, out: &mut BTreeMap<u32, BTreeSet<u32>>) {
        if let Some(link) = &plan.link {
            out.entry(link.target).or_default().insert(id);
        }
        for child in &plan.children {
            visit(child, id, out);
        }
    }
    let mut out = BTreeMap::new();
    for (id, _, plan) in bodies {
        visit(plan, *id, &mut out);
    }
    for site in &graph.boundaries {
        if let HostTarget::Missing(to) | HostTarget::Recursive(to) | HostTarget::Explicit(to) =
            site.target
        {
            out.entry(to).or_default().insert(site.caller);
        }
    }
    out
}

pub(super) fn place(
    bodies: &[(u32, Function, Plan)],
    graph: &LinkedGraph,
    table: &Table,
) -> BTreeMap<u32, (String, Placement)> {
    let callers = callers(bodies, graph);
    let ids = || bodies.iter().map(|(id, ..)| *id);
    settle(ids().collect(), &callers, table)
}

/// Spread modules from callers to the functions they call, nearest first.
/// Returns the functions no named caller reaches.
fn follow(
    ids: &BTreeSet<u32>,
    callers: &BTreeMap<u32, BTreeSet<u32>>,
    placed: &mut BTreeMap<u32, (String, Placement)>,
) -> BTreeSet<u32> {
    let mut open: BTreeSet<_> = ids
        .iter()
        .filter(|id| !placed.contains_key(id))
        .copied()
        .collect();
    loop {
        // Settle one distance at a time so the nearest names win.
        let mut round = Vec::new();
        for id in &open {
            let mut votes = BTreeMap::<&str, (usize, usize)>::new();
            for caller in callers.get(id).into_iter().flatten() {
                if let Some((module, how)) = placed.get(caller) {
                    let far = match how {
                        Placement::Caller(n) => n + 1,
                        _ => 1,
                    };
                    let vote = votes.entry(module).or_insert((0, far));
                    *vote = (vote.0 + 1, vote.1.min(far));
                }
            }
            let most = votes.values().map(|v| v.0).max();
            if let Some((module, (_, far))) = votes.into_iter().find(|(_, v)| Some(v.0) == most) {
                round.push((*id, (module.to_owned(), Placement::Caller(far))));
            }
        }
        if round.is_empty() {
            return open;
        }
        for (id, home) in round {
            open.remove(&id);
            placed.insert(id, home);
        }
    }
}

fn settle(
    ids: BTreeSet<u32>,
    callers: &BTreeMap<u32, BTreeSet<u32>>,
    table: &Table,
) -> BTreeMap<u32, (String, Placement)> {
    // A named function that did not lift still marks its object file.
    let mut placed: BTreeMap<u32, (String, Placement)> = table
        .contracts
        .iter()
        .map(|(id, c)| (*id, (c.module.clone(), Placement::Symbol)))
        .collect();
    let rest = follow(&ids, callers, &mut placed);
    let mut near = Vec::new();
    for id in rest {
        if let Some((_, before)) = table.contracts.range(..id).next_back()
            && let Some((_, after)) = table.contracts.range(id..).next()
            && before.unit == after.unit
        {
            near.push((id, (before.module.clone(), Placement::Neighbour)));
        }
    }
    placed.extend(near);
    // Helpers of those functions can follow them now.
    for id in follow(&ids, callers, &mut placed) {
        placed.insert(id, (UNPLACED.into(), Placement::Unplaced));
    }
    placed.retain(|id, _| ids.contains(id));
    placed
}

/// One row per emitted function with its module and the reason for it.
pub(super) fn report(graph: &LinkedGraph) -> String {
    let mut out = String::from("entry\tmodule\tsubsystem\treason\tdistance\n");
    for (id, (module, how)) in &graph.placements {
        let (reason, distance) = match how {
            Placement::Symbol => ("symbol", 0),
            Placement::Caller(n) => ("caller", *n),
            Placement::Neighbour => ("neighbour", 0),
            Placement::Unplaced => ("unplaced", 0),
        };
        let area = graph.homes.get(module).map_or("", String::as_str);
        out.push_str(&format!(
            "{id:08x}\t{module}\t{area}\t{reason}\t{distance}\n"
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helpers_follow_their_nearest_named_callers() {
        let table = Table::from_tsv(
            "00000010\tkiln\t?a\tvoid __cdecl fire(void)\n\
             00000020\tglaze\t?b\tvoid __cdecl dip(void)\n\
             00000040\tglaze\t?c\tvoid __cdecl dry(void)\n",
        )
        .unwrap();
        let callers = BTreeMap::from([
            (0x11, BTreeSet::from([0x10])),
            // Two of three callers live in glaze.
            (0x12, BTreeSet::from([0x10, 0x20, 0x40])),
            // One step away beats two.
            (0x13, BTreeSet::from([0x11])),
            (0x61, BTreeSet::from([0x30])),
            (0x51, BTreeSet::from([0x51])),
        ]);
        let ids = [0x10, 0x11, 0x12, 0x13, 0x30, 0x51, 0x61].into();
        let placed = settle(ids, &callers, &table);
        let at = |id: u32| (placed[&id].0.as_str(), placed[&id].1);
        assert_eq!(at(0x10), ("kiln", Placement::Symbol));
        assert_eq!(at(0x11), ("kiln", Placement::Caller(1)));
        assert_eq!(at(0x12), ("glaze", Placement::Caller(1)));
        assert_eq!(at(0x13), ("kiln", Placement::Caller(2)));
        assert_eq!(at(0x30), ("glaze", Placement::Neighbour));
        assert_eq!(at(0x61), ("glaze", Placement::Caller(1)));
        assert_eq!(at(0x51), ("unplaced", Placement::Unplaced));
    }
}
