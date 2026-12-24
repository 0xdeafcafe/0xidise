//! Partition the emitted Rust by static dependencies. These groups describe
//! what can be compiled together, not ownership of the guest's memory.
pub(super) mod features;
pub(super) mod group;
pub(super) mod placement;
use super::{HostBoundary, LinkedGraph, RecoveredStruct, RustFunction};
use std::collections::{BTreeMap, BTreeSet};

/// One connected component of the generated Rust. Functions are borrowed
/// so exploring a split does not duplicate their source.
#[derive(Debug, Default)]
pub struct Island<'a> {
    pub functions: BTreeMap<u32, &'a RustFunction>,
    pub structs: Vec<&'a RecoveredStruct>,
    /// Direct calls to definitions registered before this link.
    pub imports: BTreeSet<u32>,
    /// Dispatch sites remain visible, including unresolved indirect calls.
    pub boundaries: Vec<HostBoundary>,
}

impl LinkedGraph {
    /// Group functions linked in this batch by direct calls and shared
    /// views. Earlier definitions are imports and host dispatch is external.
    /// Groups are sorted by lowest guest address, regardless of root order.
    pub fn islands(&self) -> Vec<Island<'_>> {
        self.partition(None)
    }

    // Project crates share one namespace per inferred topic. Calls to
    // independent shared leaves become imports instead of joining callers.
    pub(super) fn partition(&self, shared: Option<&BTreeSet<u32>>) -> Vec<Island<'_>> {
        let mut neighbours: BTreeMap<u32, Vec<u32>> =
            self.functions.keys().map(|&id| (id, Vec::new())).collect();
        let mut connect = |a, b| {
            if a != b && self.functions.contains_key(&a) && self.functions.contains_key(&b) {
                neighbours.get_mut(&a).unwrap().push(b);
                neighbours.get_mut(&b).unwrap().push(a);
            }
        };
        let mut topics = BTreeMap::new();
        for (&id, function) in &self.functions {
            if shared.is_some()
                && let Some((topic, _)) = function.symbol.split_once("::")
                && let Some(peer) = topics.insert(topic, id)
            {
                connect(id, peer);
            }
            for &target in &function.linked_targets {
                if !shared.is_some_and(|s| s.contains(&target)) {
                    connect(id, target);
                }
            }
        }
        // A chain connects all users of the view without building a clique.
        for view in &self.structs {
            for pair in view.functions.windows(2) {
                connect(pair[0], pair[1]);
            }
        }
        let mut groups = Vec::new();
        let mut owner = BTreeMap::new();
        while let Some(&first) = neighbours.keys().next() {
            let mut group = Island::default();
            let mut work = vec![first];
            while let Some(id) = work.pop() {
                let Some(edges) = neighbours.remove(&id) else {
                    continue;
                };
                work.extend(edges);
                let f = &self.functions[&id];
                group.imports.extend(
                    f.linked_targets
                        .iter()
                        .copied()
                        .filter(|t| !self.functions.contains_key(t)),
                );
                group.functions.insert(id, f);
                owner.insert(id, groups.len());
            }
            groups.push(group);
        }
        for view in &self.structs {
            if let Some(i) = view.functions.iter().find_map(|id| owner.get(id)) {
                groups[*i].structs.push(view);
            }
        }
        for site in &self.boundaries {
            if let Some(&i) = owner.get(&site.caller) {
                groups[i].boundaries.push(*site);
            }
        }
        groups
    }
}
