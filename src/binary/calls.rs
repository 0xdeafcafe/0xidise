//! Close the direct call graph before handing it to the IR linker.
//! A skipped dependency cannot turn into a host stub in standalone Rust.
use super::{
    Profile, STACK,
    discover::Discovery,
    lift::{self, Abi, Context, PRIMARY},
    profile::ResultRegisters,
};
use crate::ir::{self, Function, Linker};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Batch {
    pub functions: BTreeMap<u32, Function>,
    pub bridges: BTreeMap<u32, u16>,
    pub host_reasons: BTreeMap<(u32, u32), &'static str>,
    pub skipped: BTreeMap<u32, &'static str>,
    pub blocked_by: BTreeMap<u32, super::BlockedCall>,
    pub blocked_at: BTreeMap<u32, (u32, String)>,
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
}

// Full register file, continuation and cleanup. Distinct from the
// eight- or forty-two-word signatures of direct x86 calls.
pub(super) fn linker(profile: &Profile, reasons: &BTreeMap<(u32, u32), &'static str>) -> Linker {
    let mut links = Linker::default();
    if profile.analysis.bridge_calls {
        links = links.with_word_calls();
        for &(_, target) in reasons.keys() {
            links.host_signature(target, lift::INPUTS.len() + 2);
        }
    }
    links
}

pub(super) fn lower(
    d: &Discovery,
    profile: &Profile,
    slots: &super::externals::Slots,
) -> Result<Batch, String> {
    let mut headers = BTreeMap::new();
    for i in d.code.values() {
        if lift::direct_branch(i) && i.near_branch32() <= i.ip32() {
            // Ordered by address, so the final insertion is the last possible latch.
            headers.insert(i.near_branch32(), i.ip32());
        }
    }
    let mut batch = Batch::default();
    let mut bridges = BTreeMap::new();
    let mut checked = BTreeSet::new();
    let mut sites = BTreeMap::<u32, BTreeMap<u32, u16>>::new();
    let mut retry_sites = BTreeSet::new();
    let mut abis = BTreeMap::<u32, Abi>::new();
    let mut order = Vec::new();
    // Freeze the complete graph first. Exploring a previously blocked path
    // earlier can change which loop callees are available during discovery.
    for bridge in [false, true] {
        if bridge {
            if !profile.analysis.bridge_calls {
                break;
            }
            for id in batch.blocked_by.keys() {
                batch.skipped.remove(id);
            }
            for id in &retry_sites {
                batch.skipped.remove(id);
            }
            batch.blocked_by.clear();
        }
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
                let mut cx = Context::new(&abis, [true; 7], profile);
                cx.host_sites = sites.get(&id);
                cx.slots = Some(slots);
                cx.bridges = Some(&bridges);
                cx.headers = Some(&headers);
                let result = lift::lift(id, &d.code, &mut cx).and_then(|f| {
                    let uses = ir::checked_inputs(&f, STACK).map_err(|e| e.message)?;
                    cx.abi.record_inputs(&uses);
                    Ok(f)
                });
                if result.is_err()
                    && let Some(i) = d.code.get(&cx.pc)
                {
                    batch
                        .blocked_at
                        .insert(id, (cx.pc, format!("{:?}", i.code())));
                }
                // A back edge or missing SIMD argument can make just this
                // call impossible to link. Never demote all callers of the
                // same function. The host must provide any missing state.
                let boundary = cx
                    .missing
                    .filter(|t| active.contains(t))
                    .map(|t| (t, "recursive call"))
                    .or_else(|| cx.missing_lanes.map(|t| (t, "unavailable XMM argument")));
                if let Some((target, reason)) = boundary {
                    if !bridge {
                        retry_sites.insert(id);
                    } else if let Some(n) = return_cleanup(d, target, profile) {
                        let pc = cx.pc;
                        sites.entry(id).or_default().insert(pc, n);
                        batch.host_reasons.insert((id, target), reason);
                        batch.bridges.insert(target, n);
                        continue;
                    }
                }
                if let Some(target) = cx.missing {
                    if active.contains(&target) {
                        batch.skipped.insert(id, "recursive call");
                    } else if !d.entries.contains(&target) {
                        batch.skipped.insert(id, "missing call target");
                    } else if batch.skipped.contains_key(&target) {
                        if bridge
                            && checked.insert(target)
                            && let Some(n) = return_cleanup(d, target, profile)
                        {
                            bridges.insert(target, n);
                            continue;
                        }
                        batch.skipped.insert(id, "unsupported callee");
                        // The target has already failed. Reuse its first blocker
                        // in constant space even for a very deep dependency chain.
                        let (root, depth) = batch
                            .blocked_by
                            .get(&target)
                            .map_or((target, 1), |cause| (cause.root, cause.depth + 1));
                        batch.blocked_by.insert(
                            id,
                            super::BlockedCall {
                                target,
                                root,
                                depth,
                            },
                        );
                    } else {
                        work.push(target);
                    }
                    continue;
                }
                match result {
                    Ok(f) => {
                        batch.blocked_at.remove(&id);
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
    }

    // Every entry exposes EAX. A caller may also consume a changed register,
    // including via another call's inputs. Grow demands until none are new.
    let mut entry_outputs = PRIMARY;
    entry_outputs[2] = profile.target.result == ResultRegisters::EaxEdx;
    let mut needed: BTreeMap<_, _> = order.iter().map(|&id| (id, entry_outputs)).collect();
    loop {
        let mut links = linker(profile, &batch.host_reasons);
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
        let mut cx = Context::new(&abis, needed[id], profile);
        cx.host_sites = sites.get(id);
        cx.slots = Some(slots);
        cx.bridges = Some(&bridges);
        cx.headers = Some(&headers);
        *f = lift::lift(*id, &d.code, &mut cx)
            .map_err(|e| format!("compact lift at {id:#x}: {e}"))?;
    }
    batch.bridges.extend(bridges);
    Ok(batch)
}

// A skipped callee has no validated IR frame. Inspect reachable returns
// independently of arithmetic support. An unresolved exit, differing cleanup
// or exhausted budget rules the bridge out. This is a contract for the host
// to check on return, not proof that the callee actually balances its stack.
fn return_cleanup(d: &Discovery, target: u32, profile: &Profile) -> Option<u16> {
    use iced_x86::{Code, FlowControl};
    let mut seen = BTreeSet::new();
    let mut work = vec![target];
    let mut result = None;
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        if seen.len() > profile.analysis.max_expanded_instructions {
            return None;
        }
        let i = d.code.get(&pc)?;
        if lift::direct_branch(i) {
            work.push(i.near_branch32());
            if !i.is_jmp_short_or_near() {
                work.push(i.next_ip32());
            }
        } else if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) {
            let n = if i.code() == Code::Retnd {
                0
            } else {
                i.immediate16()
            };
            if (n != 0 && profile.target.abi == super::profile::Abi::Cdecl)
                || *result.get_or_insert(n) != n
            {
                return None;
            }
        } else if matches!(
            i.flow_control(),
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            work.push(i.next_ip32());
        } else {
            return None;
        }
    }
    result
}
