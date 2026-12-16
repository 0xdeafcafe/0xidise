//! Close the direct call graph before handing it to the IR linker.
//! A skipped dependency cannot turn into a host stub in standalone Rust.
use super::{
    STACK,
    discover::Discovery,
    lift::{self, Abi, Context, PRIMARY},
};
use crate::ir::{self, Function, Linker};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Batch {
    pub functions: BTreeMap<u32, Function>,
    pub skipped: BTreeMap<u32, &'static str>,
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
}

pub(super) fn lower(d: &Discovery) -> Result<Batch, String> {
    let mut batch = Batch::default();
    let mut abis = BTreeMap::<u32, Abi>::new();
    let mut order = Vec::new();
    // Suspend on the first unknown target and retry after resolving it.
    // Keep guest recursion off the compiler stack. Each retry resolves
    // one more dependency or rejects the caller.
    for &root in &d.entries {
        let mut work = vec![root];
        let mut active = BTreeSet::new();
        while let Some(&id) = work.last() {
            if abis.contains_key(&id) || batch.skipped.contains_key(&id) {
                work.pop();
                active.remove(&id);
                continue;
            }
            active.insert(id);
            let mut cx = Context::new(&abis, [true; 7]);
            let result = lift::lift(id, &d.code, &mut cx).and_then(|f| {
                ir::check_stack(&f, STACK).map_err(|e| e.message)?;
                Ok(f)
            });
            if let Some(target) = cx.missing {
                if active.contains(&target) {
                    batch.skipped.insert(id, "recursive call");
                } else if !d.entries.contains(&target) {
                    batch.skipped.insert(id, "missing call target");
                } else if batch.skipped.contains_key(&target) {
                    batch.skipped.insert(id, "unsupported callee");
                } else {
                    work.push(target);
                }
                continue;
            }
            match result {
                Ok(f) => {
                    batch.functions.insert(id, f);
                    order.push(id);
                    abis.insert(id, cx.abi);
                }
                Err(reason) => {
                    batch.skipped.insert(id, reason);
                }
            }
        }
    }

    // Every entry exposes EAX. A caller may also consume a changed register,
    // including via another call's inputs. Grow demands until none are new.
    let mut needed: BTreeMap<_, _> = order.iter().map(|&id| (id, PRIMARY)).collect();
    loop {
        let mut links = Linker::default();
        let mut changed = false;
        for &id in &order {
            let outputs = needed[&id];
            links
                .track_results(
                    id,
                    &batch.functions[&id],
                    STACK,
                    &outputs,
                    |callee, index| {
                        let slot = &mut needed.get_mut(&callee).unwrap()[index];
                        changed |= !*slot;
                        *slot = true;
                    },
                )
                .map_err(|e| format!("call analysis at {id:#x}: {e}"))?;
        }
        if !changed {
            break;
        }
    }

    // Rebuild with compact result slots. No dead register plumbing and no
    // assumption that a non-EAX register is preserved by a calling convention.
    for (&id, abi) in &mut abis {
        abi.outputs = needed[&id];
        let extra: Vec<_> = lift::RESULTS
            .iter()
            .enumerate()
            .skip(1)
            .filter(|(i, _)| abi.outputs[*i])
            .map(|(_, &r)| lift::INPUTS[r])
            .collect();
        if !extra.is_empty() {
            batch.extra_registers.insert(id, extra);
        }
    }
    for (id, f) in &mut batch.functions {
        let mut cx = Context::new(&abis, needed[id]);
        *f = lift::lift(*id, &d.code, &mut cx)
            .map_err(|e| format!("compact lift at {id:#x}: {e}"))?;
    }
    Ok(batch)
}
