//! MEASUREMENT ONLY. What code without a converted form does with each vector lane.
use super::{results, switch};
use crate::binary::{discover::Discovery, image::Image, lift, lift::xmm_input};
use iced_x86::{FlowControl, InstructionInfoFactory};
use std::collections::BTreeMap;

/// Lanes that can still hold the entry value, and lanes that can come from a call.
pub(super) type Lanes = (u32, u32);

#[derive(Default)]
pub(super) struct Uses {
    pub reads: Lanes,
    pub leaves: Lanes,
    /// Direct target, or none for a call by address.
    pub calls: Vec<(Option<u32>, Lanes)>,
    pub unknown: bool,
}

pub(super) fn uses(d: &Discovery, image: &Image<'_>, id: u32) -> Uses {
    let (code, unknown) = results::body(d, image, id);
    let code: BTreeMap<u32, _> = code.into_iter().map(|i| (i.ip32(), i)).collect();
    let mut info = InstructionInfoFactory::new();
    let mut at = BTreeMap::from([(id, (u32::MAX, 0u32))]);
    let mut work = vec![id];
    let mut out = Uses { unknown, ..Uses::default() };
    let mut calls = BTreeMap::new();
    let join = |a: &mut Lanes, b: Lanes| {
        let old = *a;
        *a = (a.0 | b.0, a.1 | b.1);
        *a != old
    };
    while let Some(pc) = work.pop() {
        let Some(i) = code.get(&pc) else { continue };
        let mut now = at[&pc];
        let flow = i.flow_control();
        let mut next = Vec::new();
        let mut budget = 65536;
        let mut by_address = matches!(flow, FlowControl::IndirectCall | FlowControl::IndirectBranch);
        if let Some(table) = switch::table(image, i, &mut budget) {
            next.extend(table.cases);
            by_address = false;
        } else if i.is_jmp_near_indirect() && i.memory_index_scale() == 4
            && let Some(cases) = switch::private_cases(image, id, i.memory_displacement32(), &mut budget)
        {
            next.extend(cases);
            by_address = false;
        }
        if flow == FlowControl::Call || by_address {
            let target = (flow == FlowControl::Call).then(|| i.near_branch32());
            join(&mut calls.entry(pc).or_insert((target, (0, 0))).1, now);
            now.1 = u32::MAX;
            if flow == FlowControl::IndirectBranch {
                join(&mut out.leaves, now);
            }
        } else {
            let read = xmm_input::reads(i, &mut info);
            join(&mut out.reads, (read & now.0, read & now.1));
            let wrote = xmm_input::writes(i, &mut info);
            now = (now.0 & !wrote, now.1 & !wrote);
        }
        if flow == FlowControl::Return {
            join(&mut out.leaves, now);
        }
        if lift::direct_branch(i) {
            next.push(i.near_branch32());
        }
        if !matches!(flow, FlowControl::Return | FlowControl::UnconditionalBranch | FlowControl::IndirectBranch | FlowControl::Exception) {
            next.push(i.next_ip32());
        }
        for to in next {
            let new = !at.contains_key(&to);
            if join(at.entry(to).or_default(), now) || new {
                work.push(to);
            }
        }
    }
    let mut merged = BTreeMap::<Option<u32>, Lanes>::new();
    for (target, lanes) in calls.into_values() {
        join(merged.entry(target).or_default(), lanes);
    }
    out.calls = merged.into_iter().collect();
    out
}

/// Every literal call target in a converted body.
pub(super) fn targets(b: &crate::ir::Block, out: &mut Vec<u32>) {
    use crate::ir::{Exit, Value};
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { target, next, .. } | Exit::CallMany { target, next, .. } => {
                if let Value::Literal(_, id) = target { out.push(*id as u32) }
                work.push(next);
            }
            Exit::TailCall { target: Value::Literal(_, id), .. } => out.push(*id as u32),
            _ => {}
        }
    }
}
