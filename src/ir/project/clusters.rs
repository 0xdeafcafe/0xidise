//! Look inside call components for smaller groups around mutable state.
//! This is placement evidence only. A fixed address is not a Rust borrow.
use super::{BTreeMap, BTreeSet, Files, LinkedGraph, Unit};
use crate::ir::{
    StringIndex,
    islands::{features, group, placement},
};
use std::fmt::Write as _;

#[derive(Default)]
pub(super) struct Clusters {
    entries: Vec<Cluster>,
    /// Functions whose crate had to mix modules from different sides.
    pub(super) spans: String,
}

pub(super) struct Assignment {
    pub package: String,
    pub section: &'static str,
}

struct Cluster {
    domain: Option<String>,
    members: BTreeSet<u32>,
    writers: BTreeSet<u32>,
    globals: BTreeSet<u32>,
}

fn ids(set: &BTreeSet<u32>) -> String {
    set.iter()
        .map(|id| format!("{id:08x}"))
        .collect::<Vec<_>>()
        .join(",")
}

impl Clusters {
    pub(super) fn find(
        &mut self,
        graph: &LinkedGraph,
        index: &StringIndex,
        shared: &BTreeSet<u32>,
        hints: &BTreeMap<u32, String>,
        units: &BTreeMap<String, Unit<'_>>,
    ) -> BTreeMap<u32, Assignment> {
        // Never shrink a resource's user list by dropping unknown writers.
        let mut resources = BTreeMap::new();
        let mut touches = BTreeMap::<u32, BTreeSet<u32>>::new();
        for (addr, users) in index.global_users() {
            if !(2..=features::MAX_USERS).contains(&users.len())
                || !users.values().any(|&write| write)
                || users
                    .keys()
                    .any(|id| index.is_excluded(*id) || !graph.functions.contains_key(id))
            {
                continue;
            }
            resources.insert(addr, users);
            for &id in users.keys() {
                if !shared.contains(&id) && !graph.functions[&id].symbol.starts_with("labels::") {
                    touches.entry(id).or_default().insert(addr);
                }
            }
        }
        if touches.is_empty() {
            return BTreeMap::new();
        }
        let pairs = index.pairs(|id| touches.contains_key(&id));
        if pairs.overflow {
            return BTreeMap::new();
        }
        let keys: Vec<_> = touches.keys().copied().collect();
        let positions: BTreeMap<_, _> = keys.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let mut parts = keys
            .iter()
            .enumerate()
            .map(|(i, id)| placement::Group {
                members: vec![i],
                size: 1,
                topic: hints.get(id).map(String::as_str),
            })
            .collect::<Vec<_>>();
        let mut edges = BTreeMap::new();
        let (model, _) = group::models();
        let direct: BTreeSet<_> = keys
            .iter()
            .flat_map(|&id| {
                graph.functions[&id]
                    .linked_targets
                    .iter()
                    .map(move |&to| (id.min(to), id.max(to)))
            })
            .collect();
        for ((a, b), e) in pairs.links {
            if !touches[&a]
                .intersection(&touches[&b])
                .any(|addr| resources[addr][&a] || resources[addr][&b])
            {
                continue;
            }
            // A direct call plus the same mutable resource is independent
            // evidence. Otherwise require a confident island-model vote.
            let score = if direct.contains(&(a, b)) {
                1.0
            } else if e.eligible() {
                features::score(model, &e.input())
            } else {
                continue;
            };
            if score >= features::MIN_SCORE {
                edges.insert((positions[&a], positions[&b]), score);
            }
        }
        placement::cluster(&mut parts, &edges);
        let current: BTreeMap<_, _> = units
            .iter()
            .flat_map(|(name, u)| u.functions.keys().map(move |&id| (id, name)))
            .collect();
        let mut assigned = BTreeMap::new();
        for part in parts.into_iter().filter(|p| p.members.len() >= 2) {
            let members: BTreeSet<_> = part.members.iter().map(|&i| keys[i]).collect();
            let head = *members.first().unwrap();
            let mut globals = BTreeSet::new();
            let mut writers = BTreeSet::new();
            for &addr in &touches[&head] {
                let users = resources[&addr];
                if members.iter().all(|id| users.contains_key(id))
                    && users.iter().all(|(id, &w)| !w || members.contains(id))
                {
                    globals.insert(addr);
                    writers.extend(users.iter().filter_map(|(&id, &w)| w.then_some(id)));
                }
            }
            if globals.is_empty() {
                continue;
            }
            let home = current[&head];
            let together = members.iter().all(|id| current[id] == home);
            // The component placement model already declined this domain
            // boundary. A single pair cannot override its wider context.
            if part.topic.is_some() && !together {
                continue;
            }
            let name = if let Some(domain) = part.topic {
                format!("topic_{domain}")
            } else if together
                && (home.starts_with("related")
                    || (home.starts_with("group_") && units[home].functions.len() == members.len()))
            {
                // Preserve an existing isolated island or its reserved file.
                home.clone()
            } else {
                format!("state_{:08x}", globals.first().unwrap())
            };
            for &id in &members {
                let section = if writers.contains(&id) {
                    "state_writers"
                } else {
                    "state_readers"
                };
                assigned.insert(
                    id,
                    Assignment {
                        package: name.clone(),
                        section,
                    },
                );
            }
            self.entries.push(Cluster {
                domain: part.topic.map(str::to_owned),
                members,
                writers,
                globals,
            });
        }
        assigned
    }

    pub(super) fn write(&self, graph: &LinkedGraph, files: &mut Files, readme: &mut String) {
        let mut incoming = BTreeMap::<u32, BTreeSet<u32>>::new();
        for (&id, f) in &graph.functions {
            for &to in &f.linked_targets {
                incoming.entry(to).or_default().insert(id);
            }
        }
        let mut report =
            String::from("cluster\tdomain\tcrate\tmembers\twriters\tglobals\tcallers\tcallees\n");
        for c in &self.entries {
            let head = c.members.first().unwrap();
            let mut callers = BTreeSet::new();
            let mut callees = BTreeSet::new();
            for id in &c.members {
                if let Some(from) = incoming.get(id) {
                    callers.extend(from.difference(&c.members).copied());
                }
                callees.extend(
                    graph.functions[id]
                        .linked_targets
                        .iter()
                        .filter(|t| !c.members.contains(t))
                        .copied(),
                );
            }
            writeln!(
                report,
                "{head:08x}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                c.domain.as_deref().unwrap_or(""),
                files.index[head].0,
                ids(&c.members),
                ids(&c.writers),
                ids(&c.globals),
                ids(&callers),
                ids(&callees)
            )
            .unwrap();
        }
        writeln!(readme,"\n[State clusters](clusters.tsv) lists {} groups, their observed writers and calls crossing the group boundary.",self.entries.len()).unwrap();
        files.add("clusters.tsv", report);
    }
}
