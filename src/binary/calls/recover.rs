//! Decide where missing floating-point state has to cross a call.
//! Each decision only widens an interface. The function is lifted again and
//! has to pass every ordinary check with the new contract.
use super::super::lift::{Context, transfer::Site};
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

/// Contracts outlive one lift of a function and its callers.
#[derive(Default)]
pub(super) struct Recovery {
    pub states: BTreeMap<u32, BTreeMap<u32, Site>>,
    /// x87 inputs and results of each function.
    pub contracts: BTreeMap<u32, (u8, u8)>,
    /// Lanes that a caller reads after calling each function.
    pub lanes: BTreeMap<u32, u32>,
    refused: BTreeSet<u32>,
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
        self.states.remove(&id);
        self.contracts.remove(&id);
        self.first.remove(&id);
    }

    /// The reason to report if widening the interface did not help.
    pub fn original(&mut self, id: u32, reason: &'static str) -> &'static str {
        self.contracts.remove(&id);
        self.first.get(&id).copied().unwrap_or(reason)
    }

    fn site(&mut self, id: u32, pc: u32) -> &mut Site {
        self.states.entry(id).or_default().entry(pc).or_default()
    }

    pub fn step(&mut self, id: u32, reason: &'static str, cx: &Context<'_>, code: &Code) -> Step {
        let step = match reason {
            "unknown XMM input" => self.vectors(id, cx, code),
            "unknown x87 input" | "unavailable x87 argument" => self.operand(id, cx, code),
            "live x87 stack at boundary" => self.result(id, cx, code),
            _ => return Step::Stuck,
        };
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
        let mut host = None;
        for reg in 0..8 {
            let lanes = missing & (0xf << (4 * reg));
            let pc = cx.lost.xmm[reg];
            if lanes == 0 {
                continue;
            }
            if pc == 0 || cx.is_import(code, pc) {
                failed = true;
            } else if let Some(target) = cx.linked_at(code, pc) {
                let known = self.lanes.get(&target).copied().unwrap_or(0);
                if lanes & !cx.returned_lanes(target) == 0 {
                    failed = true;
                } else if self.refused.contains(&target) || (self.frozen && lanes & !known != 0) {
                    host = Some((pc, target));
                } else {
                    self.lanes.insert(target, known | lanes);
                    self.changed.insert(target);
                    pending = true;
                }
            } else {
                let site = self.site(id, pc);
                failed |= site.xmm;
                site.xmm = true;
                progress = true;
            }
        }
        if !failed {
            return match host {
                _ if pending => Step::Later,
                Some((pc, target)) => {
                    self.site(id, pc).xmm = true;
                    Step::Host { pc, target }
                }
                None if progress => Step::Retry,
                None => Step::Stuck,
            };
        }
        let flow = cx.fetch(code, cx.pc).map(|i| i.flow_control());
        if flow == Some(FlowControl::Return) && self.lanes.remove(&id).is_some() {
            // Some exit has no value to return. Keep the original signature.
            self.refused.insert(id);
            return Step::Retry;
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

    // An underflow after a host call consumes that call's result. Without
    // one, the value came from this function's own caller.
    fn operand(&mut self, id: u32, cx: &Context<'_>, code: &Code) -> Step {
        let pc = cx.lost.call;
        if pc != 0 && !cx.is_import(code, pc) && cx.linked_at(code, pc).is_none() {
            let site = self.site(id, pc);
            if site.x87 < 2 {
                site.x87 += 1;
                return Step::Retry;
            }
            return Step::Stuck;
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
