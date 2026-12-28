use std::collections::{BTreeMap, BTreeSet};

/// Strongly connected components, callees first.
pub(crate) fn components(
    calls: &BTreeMap<u32, BTreeSet<u32>>,
    nodes: &BTreeSet<u32>,
) -> Vec<Vec<u32>> {
    let (mut index, mut low) = (BTreeMap::new(), BTreeMap::new());
    let (mut stack, mut open) = (Vec::new(), BTreeSet::new());
    let mut out = Vec::new();
    let next = |id: u32| -> Vec<u32> {
        let to = calls.get(&id).into_iter().flatten().copied();
        to.filter(|to| nodes.contains(to)).collect()
    };
    for &start in nodes {
        if index.contains_key(&start) {
            continue;
        }
        let mut work = vec![(start, next(start), 0)];
        index.insert(start, index.len());
        low.insert(start, index[&start]);
        stack.push(start);
        open.insert(start);
        while let Some((id, to, at)) = work.last_mut() {
            let id = *id;
            if let Some(&callee) = to.get(*at) {
                *at += 1;
                if !index.contains_key(&callee) {
                    index.insert(callee, index.len());
                    low.insert(callee, index[&callee]);
                    stack.push(callee);
                    open.insert(callee);
                    let all = next(callee);
                    work.push((callee, all, 0));
                } else if open.contains(&callee) {
                    let least = low[&id].min(index[&callee]);
                    low.insert(id, least);
                }
                continue;
            }
            work.pop();
            if let Some((parent, ..)) = work.last() {
                let least = low[parent].min(low[&id]);
                low.insert(*parent, least);
            }
            if low[&id] == index[&id] {
                let mut one = Vec::new();
                while let Some(member) = stack.pop() {
                    open.remove(&member);
                    one.push(member);
                    if member == id {
                        break;
                    }
                }
                one.sort_unstable();
                out.push(one);
            }
        }
    }
    out
}
