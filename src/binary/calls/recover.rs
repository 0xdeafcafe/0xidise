//! Decide where missing floating-point state has to cross a call.
//! Each decision only widens an interface. The function is lifted again and
//! has to pass every ordinary check with the new contract.
use super::super::lift::{Context, Loss, transfer::Site};
use iced_x86::{FlowControl, Instruction};
use std::collections::{BTreeMap, BTreeSet};

type Code = BTreeMap<u32, Instruction>;

pub(super) enum Step {
    Retry,
    /// Leave this linked call to the host and exchange the vector lanes.
    Host {
        pc: u32,
        target: u32,
    },
    /// Lift the callees in [Recovery::stale] first.
    Later,
    Stuck,
}

/// Which x87 calls of a function might combine two operands, last choice first,
/// and what was known before the first attempt.
struct Trial {
    contract: Option<(u8, u8)>,
    sites: Option<BTreeMap<u32, Site>>,
    choices: Vec<Vec<u32>>,
}

type Before = (Option<BTreeMap<u32, Site>>, Option<(u8, u8)>);

fn restore<T>(map: &mut BTreeMap<u32, T>, id: u32, value: Option<T>) {
    match value {
        Some(value) => map.insert(id, value),
        None => map.remove(&id),
    };
}

/// Contracts outlive one lift of a function and its callers.
#[derive(Default)]
pub(super) struct Recovery {
    pub states: BTreeMap<u32, BTreeMap<u32, Site>>,
    /// x87 inputs and results of each function.
    pub contracts: BTreeMap<u32, (u8, u8)>,
    /// Lanes that a caller reads after calling each function.
    pub lanes: BTreeMap<u32, u32>,
    /// A direct request failed too. A speculative failure alone does
    /// not preclude a later direct request through a host call.
    refused: BTreeMap<u32, u32>,
    /// Lanes asked for only because unknown code may call the function.
    vouched: BTreeMap<u32, u32>,
    /// Lanes that some return cannot supply. Other lanes of the same
    /// register can still be results, even if requested later.
    pub unproven: BTreeMap<u32, u32>,
    /// Sites and x87 contracts from before the first such lane.
    before: BTreeMap<u32, Before>,
    /// Contracts of functions before a caller asked for other x87 results.
    asked: BTreeMap<u32, Option<(u8, u8)>>,
    /// Functions that were asked once. Their answer stands.
    settled: BTreeSet<u32>,
    combined: BTreeMap<u32, Trial>,
    /// Calls made with two live values in any lift so far. One lift may stop
    /// on a path that does not reach them.
    operands: BTreeMap<u32, BTreeSet<u32>>,
    first: BTreeMap<u32, &'static str>,
    changed: BTreeSet<u32>,
    pub frozen: bool,
}

impl Recovery {
    /// Every body that depends on a changed signature, directly or not.
    pub fn stale(&mut self, callers: &BTreeMap<u32, BTreeSet<u32>>) -> BTreeSet<u32> {
        let mut stale = std::mem::take(&mut self.changed);
        let mut work: Vec<_> = stale.iter().copied().collect();
        while let Some(id) = work.pop() {
            for &caller in callers.get(&id).into_iter().flatten() {
                if stale.insert(caller) {
                    work.push(caller);
                }
            }
        }
        stale
    }

    /// Forget choices made for another shape of this function.
    pub fn restart(&mut self, id: u32) {
        self.combined.remove(&id);
        self.operands.remove(&id);
        self.states.remove(&id);
        self.contracts.remove(&id);
        self.first.remove(&id);
    }

    /// The reason to report if widening the interface did not help.
    pub fn original(&mut self, id: u32, reason: &'static str) -> &'static str {
        self.contracts.remove(&id);
        self.first.get(&id).copied().unwrap_or(reason)
    }

    /// Ask for lanes that no direct caller needs. A lane that cannot be
    /// supplied is given up alone, and the function keeps its other results.
    pub fn vouch(&mut self, id: u32, lanes: u32) -> bool {
        let known = self.lanes.get(&id).copied().unwrap_or(0);
        let given_up = self.unproven.get(&id).copied().unwrap_or(0);
        let lanes = lanes & !known & !given_up;
        if lanes == 0 {
            return false;
        }
        let states = self.states.get(&id).cloned();
        let contract = self.contracts.get(&id).copied();
        self.before.entry(id).or_insert((states, contract));
        self.lanes.insert(id, known | lanes);
        *self.vouched.entry(id).or_default() |= lanes;
        self.changed.insert(id);
        true
    }

    /// Forwarding may ask a callee for lanes beyond its own public result.
    /// If that fails the forwarding caller still owes those lanes, but a
    /// decorated word callee owes only the lanes a direct reader requested.
    pub fn unproven_results(mut self, clean: &super::CleanResults) -> BTreeMap<u32, u32> {
        self.unproven.retain(|id, mask| {
            if clean.word_abi.contains(id) {
                *mask &= self.refused.get(id).copied().unwrap_or(0);
            }
            *mask != 0
        });
        self.unproven
    }

    fn give_up(&mut self, id: u32, lanes: u32) -> bool {
        let Some(known) = self.lanes.get_mut(&id) else {
            return false;
        };
        let lanes = lanes & *known;
        if lanes == 0 {
            return false;
        }
        *known &= !lanes;
        let optional = self.vouched.get(&id).copied().unwrap_or(0);
        *self.refused.entry(id).or_default() |= lanes & !optional;
        if let Some(vouched) = self.vouched.get_mut(&id) {
            *vouched &= !lanes;
        }
        *self.unproven.entry(id).or_default() |= lanes;
        true
    }

    /// The function no longer converts. Go back to its form without the lanes
    /// that only unknown code could read.
    pub fn withdraw(&mut self, id: u32) -> bool {
        let optional = self.vouched.get(&id).copied().unwrap_or(0);
        if !self.give_up(id, optional) {
            return false;
        }
        self.restart(id);
        if let Some((states, contract)) = self.before.remove(&id) {
            restore(&mut self.states, id, states);
            restore(&mut self.contracts, id, contract);
        }
        true
    }

    fn site(&mut self, id: u32, pc: u32) -> &mut Site {
        self.states.entry(id).or_default().entry(pc).or_default()
    }

    pub fn step(&mut self, id: u32, reason: &'static str, cx: &Context<'_>, code: &Code) -> Step {
        self.operands.entry(id).or_default().extend(&cx.operands);
        let step = match reason {
            "unknown XMM input" => self.vectors(id, cx, code),
            "missing x87 result" => {
                let step = self.supply(cx, code, id);
                self.combine(id, cx, step)
            }
            "unexpected live x87 result" => self.combine(id, cx, Step::Stuck),
            "unknown x87 input" | "unavailable x87 argument" => {
                let step = self.operand(id, cx, code);
                self.combine(id, cx, step)
            }
            "live x87 stack at boundary" => {
                let step = self.result(id, cx, code);
                self.combine(id, cx, step)
            }
            // A wrong x87 contract can also show up as another refusal.
            _ if self.first.get(&id).is_some_and(|r| r.contains("x87")) => {
                self.combine(id, cx, Step::Stuck)
            }
            _ => return Step::Stuck,
        };
        if matches!(step, Step::Stuck)
            && let Some(contract) = self.asked.remove(&id)
        {
            // The callers have to manage without.
            restore(&mut self.contracts, id, contract);
            return Step::Retry;
        }
        if !matches!(step, Step::Stuck) {
            self.first.entry(id).or_insert(reason);
        }
        step
    }

    fn vectors(&mut self, id: u32, cx: &Context<'_>, code: &Code) -> Step {
        let missing = cx.missing_xmm(code);
        let mut progress = false;
        let mut pending = false;
        let mut failed = missing == 0;
        let flow = cx.fetch(code, cx.pc).map(|i| i.flow_control());
        let vouched = match flow {
            Some(FlowControl::Return) => self.vouched.get(&id).copied().unwrap_or(0),
            _ => 0,
        };
        // A host transfer supplies the entire register file. Check all
        // required lanes before widening any linked result. A later register
        // can force this same call through the host on every retry.
        let mut requests = [None; 8];
        let mut gone = 0;
        for (reg, request) in requests.iter_mut().enumerate() {
            let Loss { pc, reg: from } = cx.lost.xmm[reg];
            // Resolve a scalar before any speculative upper lanes.
            let wanted = missing & 0xf << (4 * reg);
            let required = wanted & !vouched;
            let wanted = if required != 0 { required } else { wanted };
            let lanes = (wanted >> (4 * reg)) << (4 * from);
            if lanes == 0 {
                continue;
            }
            if pc == 0 || cx.is_external(code, pc) {
                failed = true;
                gone |= wanted;
            } else if let Some(target) = cx.linked_at(code, pc) {
                let known = self.lanes.get(&target).copied().unwrap_or(0);
                if lanes & !cx.returned_lanes(target) == 0 {
                    failed = true;
                    gone |= wanted;
                } else if required != 0
                    && (self.refused.get(&target).is_some_and(|mask| mask & lanes != 0)
                        || self.frozen && lanes & !known != 0)
                {
                    self.site(id, pc).xmm = true;
                    return Step::Host { pc, target };
                } else {
                    *request = Some((target, from, lanes, required == 0));
                }
            } else {
                let site = self.site(id, pc);
                if site.xmm {
                    failed = true;
                    gone |= wanted;
                }
                site.xmm = true;
                progress = true;
            }
        }
        for (reg, request) in requests.into_iter().enumerate() {
            let Some((target, from, lanes, optional)) = request else {
                continue;
            };
            if optional {
                pending |= self.vouch(target, lanes);
                let known = self.lanes.get(&target).copied().unwrap_or(0);
                if lanes & !known != 0 {
                    failed = true;
                    // Map the refused lanes back to their positions at this return.
                    gone |= ((lanes & !known) >> (4 * from)) << (4 * reg);
                }
            } else {
                if let Some(optional) = self.vouched.get_mut(&target) {
                    *optional &= !lanes;
                }
                if let Some(unproven) = self.unproven.get_mut(&target) {
                    *unproven &= !lanes;
                }
                *self.lanes.entry(target).or_default() |= lanes;
                self.changed.insert(target);
                pending = true;
            }
        }
        if !failed {
            return if pending {
                Step::Later
            } else if progress {
                Step::Retry
            } else {
                Step::Stuck
            };
        }
        if flow == Some(FlowControl::Return) {
            // A missing scratch lane must not discard a proven scalar or
            // another caller's vector word. Retry the remaining contract.
            // Without a loss location we cannot isolate the failed lanes.
            let failed = if missing == 0 { u32::MAX } else { gone };
            if self.give_up(id, failed) {
                return if pending { Step::Later } else { Step::Retry };
            }
        }
        if flow == Some(FlowControl::Call) && cx.linked_at(code, cx.pc).is_none() {
            let site = self.site(id, cx.pc);
            if !site.partial {
                site.partial = true;
                return Step::Retry;
            }
        }
        Step::Stuck
    }

    // Runtime helpers such as pow take two x87 operands and leave one. If no
    // other contract balances the stack, assume that once for every call made
    // with two live values. The host has to return exactly that many.
    fn combine(&mut self, id: u32, cx: &Context<'_>, step: Step) -> Step {
        if !matches!(step, Step::Stuck) {
            return step;
        }
        // One helper may be among other calls that leave the operands alone.
        let mut trial = match self.combined.remove(&id) {
            Some(trial) => {
                // That was wrong too. Leave no trace for the next attempt.
                restore(&mut self.contracts, id, trial.contract);
                restore(&mut self.states, id, trial.sites.clone());
                trial
            }
            None => {
                // A linked callee can hide the same helper behind its own
                // signature.
                let mut asked = false;
                for &target in &cx.linked {
                    let two = (cx.callees.get(&target)).is_some_and(|c| c.fp_contract == (2, 2));
                    asked |= two && self.ask(target, (2, 1));
                }
                if asked {
                    self.contracts.remove(&id);
                    return Step::Later;
                }
                let calls: Vec<_> = self
                    .operands
                    .get(&id)
                    .into_iter()
                    .flatten()
                    .copied()
                    .collect();
                let mut choices: Vec<_> = calls.iter().map(|&pc| vec![pc]).collect();
                if calls.len() > 1 {
                    choices.push(calls);
                }
                Trial {
                    contract: self.contracts.get(&id).copied(),
                    sites: self.states.get(&id).cloned(),
                    choices,
                }
            }
        };
        let Some(calls) = trial.choices.pop() else {
            return step;
        };
        self.combined.insert(id, trial);
        if !self.asked.contains_key(&id) {
            self.contracts.remove(&id);
        }
        for pc in calls {
            self.site(id, pc).x87 = -1;
        }
        Step::Retry
    }

    /// Lift a callee again with the x87 results that a caller relies on.
    fn ask(&mut self, target: u32, contract: (u8, u8)) -> bool {
        if self.frozen || !self.settled.insert(target) {
            return false;
        }
        let before = self.contracts.insert(target, contract);
        self.asked.insert(target, before);
        self.changed.insert(target);
        true
    }

    /// A path without the promised result ends in a call that has to leave it.
    fn supply(&mut self, cx: &Context<'_>, code: &Code, id: u32) -> Step {
        let pc = cx.lost.call;
        if pc == 0 || cx.is_external(code, pc) {
            return Step::Stuck;
        }
        if let Some(target) = cx.linked_at(code, pc) {
            let none = cx.callees[&target].fp_contract == (0, 0);
            return if none && self.ask(target, (0, 1)) {
                Step::Later
            } else {
                Step::Stuck
            };
        }
        let site = self.site(id, pc);
        if site.x87 != 0 {
            return Step::Stuck;
        }
        site.x87 = 1;
        Step::Retry
    }

    // An underflow after a host call consumes that call's result. Without
    // one, the value came from this function's own caller.
    fn operand(&mut self, id: u32, cx: &Context<'_>, code: &Code) -> Step {
        let pc = cx.lost.call;
        if pc != 0 && cx.is_external(code, pc) {
            return Step::Stuck;
        }
        if pc != 0 && cx.linked_at(code, pc).is_none() {
            let site = self.site(id, pc);
            if site.x87 < 2 {
                site.x87 += 1;
                return Step::Retry;
            }
            return Step::Stuck;
        }
        if let Some(target) = cx.linked_at(code, pc)
            && cx.callees[&target].fp_contract == (0, 0)
            && self.ask(target, (0, 1))
        {
            return Step::Later;
        }
        let contract = self.contracts.entry(id).or_default();
        if contract.0 < 2 {
            contract.0 += 1;
            return Step::Retry;
        }
        Step::Stuck
    }

    fn result(&mut self, id: u32, cx: &Context<'_>, code: &Code) -> Step {
        if cx.fetch(code, cx.pc).map(|i| i.flow_control()) != Some(FlowControl::Return) {
            return Step::Stuck;
        }
        let contract = self.contracts.entry(id).or_default();
        if contract.1 != 0 || cx.lost.depth > 2 {
            return Step::Stuck;
        }
        contract.1 = cx.lost.depth;
        Step::Retry
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_forwarded_scalar_does_not_depend_on_the_upper_lanes() {
        use crate::binary::{Profile, lift::Abi};
        use iced_x86::{Decoder, DecoderOptions};

        let mut decoder = Decoder::with_ip(
            32,
            &[0xe8, 0x1b, 0, 0, 0, 0xc3],
            0x1000,
            DecoderOptions::NONE,
        );
        let code = Code::from([(0x1000, decoder.decode()), (0x1005, decoder.decode())]);
        let abis = BTreeMap::from([(0x1020, Abi::default())]);
        let profile = Profile::default();
        for required in [0, 1] {
            let mut cx = Context::new(&abis, [true; 7], &profile);
            cx.pc = 0x1005;
            cx.lost.xmm[2] = Loss { pc: 0x1000, reg: 0 };
            cx.xmm_outputs = 0xf00;
            cx.lost.lanes = 0xf00;

            let mut recovery = Recovery::default();
            recovery.lanes.insert(0x1000, required << 8);
            recovery.vouch(0x1000, 0xf00);
            recovery.unproven.insert(0x1020, 0xe);
            recovery.refused.insert(0x1020, 0xe);
            assert!(matches!(recovery.vectors(0x1000, &cx, &code), Step::Later));
            assert_eq!(recovery.lanes[&0x1020], 1);
            assert_eq!(recovery.lanes[&0x1000] & 0x100, 0x100);
            if required == 0 {
                assert_eq!(recovery.unproven[&0x1000], 0xe00);
            }
        }
    }

    #[test]
    fn one_missing_lane_does_not_cancel_the_rest_of_a_result() {
        let mut recovery = Recovery::default();
        recovery.lanes.insert(1, 0b0011);
        assert!(recovery.vouch(1, 0b0100));
        assert!(recovery.give_up(1, 0b0010));
        assert_eq!(recovery.lanes[&1], 0b0101);
        assert_eq!(recovery.unproven[&1], 0b0010);
        assert!(recovery.vouch(1, 0b1010));
        assert_eq!(recovery.lanes[&1], 0b1101);
        assert!(recovery.withdraw(1));
        assert_eq!(recovery.lanes[&1], 1);
        assert_eq!(recovery.unproven[&1], 0b1110);
        assert_eq!(recovery.refused[&1], 0b0010);
        assert!(!recovery.give_up(1, !1));
    }
}
