//! Say for each vector lane what a caller finds in it after the call.
use super::{Batch, XMM_LANES, lanes::Traffic, results};
use crate::binary::{discover::Discovery, image::Image, lift::xmm_input, regions};
use iced_x86::{FlowControl, InstructionInfoFactory};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Lanes that a call may change.
#[derive(Clone, Copy, Default)]
pub(super) struct Written {
    /// By the function's own code or by a linked callee.
    pub lanes: u32,
    /// Code on the other side of the host runs too, and can change any lane.
    pub host: bool,
}

pub(super) fn written(
    d: &Discovery,
    image: &Image<'_>,
    batch: &Batch,
    traffic: &BTreeMap<u32, Traffic>,
) -> BTreeMap<u32, Written> {
    let mut info = InstructionInfoFactory::new();
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    let mut out = BTreeMap::new();
    for (&id, f) in &batch.functions {
        if let Some(known) = traffic.get(&id) {
            // This covers all it can reach, on either side of the host.
            let lanes = known.writes;
            out.insert(id, Written { lanes, host: false });
            continue;
        }
        let mut callees = Vec::new();
        regions::callees(&f.body, &batch.functions, &mut callees);
        let mut callees: BTreeSet<_> = callees.into_iter().collect();
        let (code, unknown) = results::body(d, image, id);
        // A callee that was copied into this body makes no call through the host.
        let bridged = regions::leaves(&f.body, &batch.functions);
        let mut own = Written {
            lanes: if unknown { u32::MAX } else { 0 },
            host: false,
        };
        for i in &code {
            match i.flow_control() {
                FlowControl::Call => {
                    let target = i.near_branch32();
                    if let Some(known) = traffic.get(&target) {
                        own.lanes |= known.writes;
                        continue;
                    }
                    if callees.contains(&target) {
                        continue;
                    }
                    if batch.host_reasons.contains_key(&(id, target)) {
                        own.host = true;
                    } else if batch.functions.contains_key(&target) {
                        // A small callee is part of the caller's own body.
                        callees.insert(target);
                    } else {
                        own.host |= bridged;
                        let (code, unknown) = results::body(d, image, target);
                        let writes = code.iter().map(|i| xmm_input::writes(i, &mut info));
                        own.lanes |= writes.fold(0, |a, b| a | b);
                        let opaque = unknown || !bridged && code.iter().any(|i| i.is_call_near());
                        own.lanes |= if opaque { u32::MAX } else { 0 };
                    }
                }
                FlowControl::IndirectCall | FlowControl::IndirectBranch => {
                    // The cases of a jump table are part of the code above.
                    own.host |= i.memory_index_scale() != 4 || i.is_call_near_indirect();
                }
                _ => own.lanes |= xmm_input::writes(i, &mut info),
            }
        }
        for callee in callees {
            callers.entry(callee).or_default().push(id);
        }
        out.insert(id, own);
    }
    let mut work: Vec<u32> = out.keys().copied().collect();
    while let Some(id) = work.pop() {
        let from = out[&id];
        for caller in callers.get(&id).into_iter().flatten() {
            let to = out.get_mut(caller).unwrap();
            if from.lanes & !to.lanes != 0 || from.host && !to.host {
                to.lanes |= from.lanes;
                to.host |= from.host;
                work.push(*caller);
            }
        }
    }
    out
}

/// One row per lane of every function, in address order.
pub(super) fn report(batch: &Batch, written: &BTreeMap<u32, Written>) -> String {
    let callers = results::callers(batch);
    let mut rows = String::from("entry\tlane\tstatus\tcaller_count\n");
    for (id, w) in written {
        let names = (batch.extra_registers.get(id)).map_or(&[][..], Vec::as_slice);
        for (n, name) in XMM_LANES.iter().enumerate() {
            let own = w.lanes & (1 << n) != 0;
            let (status, count) = if names.contains(name) {
                ("returned", String::new())
            } else if !own && !w.host {
                ("unchanged", String::new())
            } else if !batch.outside.contains(id) {
                let count = callers.get(id).copied().unwrap_or(0);
                ("dropped_all_callers_known", count.to_string())
            } else if !own {
                // Nothing on this side touches it, so the host has it.
                ("host", String::new())
            } else {
                ("unproven", String::new())
            };
            writeln!(rows, "{id:08x}\t{name}\t{status}\t{count}").unwrap();
        }
    }
    rows
}
