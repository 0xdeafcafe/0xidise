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
    /// Named by a fact from outside the image.
    Fact,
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
    units: &BTreeMap<u32, String>,
) -> (BTreeMap<u32, (String, Placement)>, String) {
    // A named function that did not lift still marks its object file.
    let mut known = BTreeMap::new();
    for (id, module) in units {
        if module != UNPLACED && symbols::module_name(module) {
            known.insert(*id, (module.clone(), Placement::Fact));
        }
    }
    for (id, c) in &table.contracts {
        known.insert(*id, (c.module.clone(), Placement::Symbol));
    }
    let callers = callers(bodies, graph);
    let ids = bodies.iter().map(|(id, ..)| *id).collect();
    if table.crates.is_empty() {
        (settle(ids, &callers, table, known), String::new())
    } else {
        claim(ids, &callers, table, known)
    }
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
    mut placed: BTreeMap<u32, (String, Placement)>,
) -> BTreeMap<u32, (String, Placement)> {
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

/// Crates that can reach each function without a crate of its own. `None`
/// stands for code no crate claims.
fn reaching(
    ids: &BTreeSet<u32>,
    callers: &BTreeMap<u32, BTreeSet<u32>>,
    placed: &BTreeMap<u32, (String, Placement)>,
    crates: &BTreeMap<String, String>,
) -> BTreeMap<u32, BTreeSet<Option<String>>> {
    let mut sets = BTreeMap::<u32, BTreeSet<Option<String>>>::new();
    let from = |id: u32| {
        callers
            .get(&id)
            .into_iter()
            .flatten()
            .filter(move |c| *c != &id)
    };
    for (id, (module, _)) in placed {
        sets.insert(*id, [crates.get(module).cloned()].into());
    }
    let mut open = Vec::new();
    for id in ids.iter().filter(|id| !placed.contains_key(id)) {
        open.push(*id);
        // Reached only through a pointer, or from code that did not lift.
        let blind = from(*id).next().is_none()
            || from(*id).any(|c| !ids.contains(c) && !placed.contains_key(c));
        sets.insert(*id, blind.then_some(None).into_iter().collect());
    }
    loop {
        let mut grew = false;
        for id in &open {
            let mut all = sets[id].clone();
            for caller in from(*id).filter_map(|c| sets.get(c)) {
                all.extend(caller.iter().cloned());
            }
            if all.len() > sets[id].len() {
                sets.insert(*id, all);
                grew = true;
            }
        }
        if !grew {
            sets.retain(|id, _| !placed.contains_key(id));
            return sets;
        }
    }
}

/// Place code for chosen crates. A helper joins a crate only when every path
/// to it starts there, or when it lies inside one of its object files. The
/// rest stays unplaced, with the crates that call it.
fn claim(
    ids: BTreeSet<u32>,
    callers: &BTreeMap<u32, BTreeSet<u32>>,
    table: &Table,
    mut placed: BTreeMap<u32, (String, Placement)>,
) -> (BTreeMap<u32, (String, Placement)>, String) {
    let settle = |placed: &mut BTreeMap<_, _>| {
        let sets = reaching(&ids, callers, placed, &table.crates);
        let one = |set: &BTreeSet<Option<String>>| set.len() == 1 && !set.contains(&None);
        let sole = sets.iter().filter(|(_, set)| one(set)).map(|(id, _)| *id);
        // Every caller is in the right crate, so the vote picks only a file.
        follow(&sole.collect(), callers, placed);
        sets
    };
    settle(&mut placed);
    let near: Vec<_> = ids
        .iter()
        .filter(|id| !placed.contains_key(id))
        .filter_map(|&id| {
            let (_, before) = table.contracts.range(..id).next_back()?;
            let (_, after) = table.contracts.range(id..).next()?;
            let home = table.crates.get(&before.module)?;
            (before.unit == after.unit && table.crates.get(&after.module) == Some(home))
                .then(|| (id, (before.module.clone(), Placement::Neighbour)))
        })
        .collect();
    placed.extend(near);
    let sets = settle(&mut placed);
    let mut report = String::from("entry\tmodule\treason\tcrates\n");
    for id in &ids {
        if let Some((module, _)) = placed.get(id) {
            if !table.crates.contains_key(module) {
                report.push_str(&format!("{id:08x}\t{module}\tmodule has no crate\t\n"));
            }
            continue;
        }
        let names: Vec<_> = sets[id].iter().flatten().map(String::as_str).collect();
        let reason = match names.len() {
            0 if callers.get(id).is_none_or(|c| c.iter().all(|c| c == id)) => {
                "no symbol and no direct caller"
            }
            0 => "no symbol and no placed caller",
            1 => "some callers are unplaced",
            _ => "called from several crates",
        };
        report.push_str(&format!("{id:08x}\t\t{reason}\t{}\n", names.join(",")));
        placed.insert(*id, (UNPLACED.into(), Placement::Unplaced));
    }
    placed.retain(|id, _| ids.contains(id));
    (placed, report)
}

/// One row per emitted function with its module and the reason for it.
pub(super) fn report(graph: &LinkedGraph) -> String {
    let mut out = String::from("entry\tmodule\tsubsystem\treason\tdistance\n");
    for (id, (module, how)) in &graph.placements {
        let (reason, distance) = match how {
            Placement::Symbol => ("symbol", 0),
            Placement::Fact => ("fact", 0),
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

    fn symbols(table: &Table) -> BTreeMap<u32, (String, Placement)> {
        let rows = table.contracts.iter();
        rows.map(|(id, c)| (*id, (c.module.clone(), Placement::Symbol)))
            .collect()
    }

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
        let placed = settle(ids, &callers, &table, symbols(&table));
        let at = |id: u32| (placed[&id].0.as_str(), placed[&id].1);
        assert_eq!(at(0x10), ("kiln", Placement::Symbol));
        assert_eq!(at(0x11), ("kiln", Placement::Caller(1)));
        assert_eq!(at(0x12), ("glaze", Placement::Caller(1)));
        assert_eq!(at(0x13), ("kiln", Placement::Caller(2)));
        assert_eq!(at(0x30), ("glaze", Placement::Neighbour));
        assert_eq!(at(0x61), ("glaze", Placement::Caller(1)));
        assert_eq!(at(0x51), ("unplaced", Placement::Unplaced));
    }

    #[test]
    fn chosen_crates_claim_only_what_they_alone_reach() {
        let mut table = Table::from_tsv(
            "00000010\tkiln\t?a\tvoid __cdecl fire(void)\n\
             00000020\tglaze\t?b\tvoid __cdecl dip(void)\n\
             00000040\tglaze\t?c\tvoid __cdecl dry(void)\n\
             00000050\tstray\t?d\tvoid __cdecl roam(void)\n",
        )
        .unwrap();
        table
            .lay_out("module\tcrate\nkiln\theat\nglaze\tpaint\n")
            .unwrap();
        let callers = BTreeMap::from([
            (0x11, BTreeSet::from([0x10, 0x13])),
            // Two of three callers live in glaze. That is no majority vote.
            (0x12, BTreeSet::from([0x10, 0x20, 0x40])),
            (0x13, BTreeSet::from([0x11])),
            (0x14, BTreeSet::from([0x12])),
            (0x52, BTreeSet::from([0x10, 0x60])),
            (0x53, BTreeSet::from([0x99])),
        ]);
        let ids = [0x10, 0x11, 0x12, 0x13, 0x14, 0x30, 0x50, 0x52, 0x53, 0x60];
        let (placed, report) = claim(ids.into(), &callers, &table, symbols(&table));
        let at = |id: u32| (placed[&id].0.as_str(), placed[&id].1);
        assert_eq!(at(0x11), ("kiln", Placement::Caller(1)));
        assert_eq!(at(0x13), ("kiln", Placement::Caller(2)));
        assert_eq!(at(0x30), ("glaze", Placement::Neighbour));
        for id in [0x12, 0x14, 0x52, 0x53, 0x60] {
            assert_eq!(at(id), ("unplaced", Placement::Unplaced));
        }
        assert_eq!(
            report,
            "entry\tmodule\treason\tcrates\n\
             00000012\t\tcalled from several crates\theat,paint\n\
             00000014\t\tcalled from several crates\theat,paint\n\
             00000050\tstray\tmodule has no crate\t\n\
             00000052\t\tsome callers are unplaced\theat\n\
             00000053\t\tno symbol and no placed caller\t\n\
             00000060\t\tno symbol and no direct caller\t\n"
        );
    }
}
