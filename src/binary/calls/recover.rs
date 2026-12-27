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
    refused: BTreeSet<u32>,
    /// Lanes asked for only because unknown code may call the function.
    vouched: BTreeMap<u32, u32>,
    /// Lanes of that kind that some return cannot supply.
    unproven: BTreeMap<u32, u32>,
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
        if lanes == 0 || self.refused.contains(&id) {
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

    fn give_up(&mut self, id: u32, lanes: u32) -> bool {
        let Some(vouched) = self.vouched.get_mut(&id) else {
            return false;
        };
        let lanes = lanes & *vouched;
        *vouched &= !lanes;
        if lanes != 0 {
            *self.unproven.entry(id).or_default() |= lanes;
            *self.lanes.entry(id).or_default() &= !lanes;
        }
        lanes != 0
    }

    /// The function no longer converts. Go back to its form without the lanes
    /// that only unknown code could read.
    pub fn withdraw(&mut self, id: u32) -> bool {
        if !self.give_up(id, u32::MAX) {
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
        let mut host = None;
        let flow = cx.fetch(code, cx.pc).map(|i| i.flow_control());
        let vouched = match flow {
            Some(FlowControl::Return) => self.vouched.get(&id).copied().unwrap_or(0),
            _ => 0,
        };
        let mut gone = 0;
        for reg in 0..8 {
            let Loss { pc, reg: from } = cx.lost.xmm[reg];
            // Ask for the register that held the value at the call.
            let wanted = missing & 0xf << (4 * reg);
            let lanes = (wanted >> (4 * reg)) << (4 * from);
            if lanes == 0 {
                continue;
            }
            // No direct caller needs any of these.
            let optional = wanted & !vouched == 0;
            if pc == 0 || cx.is_import(code, pc) {
                failed = true;
                gone |= wanted;
            } else if let Some(target) = cx.linked_at(code, pc) {
                let known = self.lanes.get(&target).copied().unwrap_or(0);
                if lanes & !cx.returned_lanes(target) == 0 {
                    failed = true;
                    gone |= wanted;
                } else if optional {
                    if self.vouch(target, lanes) {
                        pending = true;
                    }
                    let known = self.lanes.get(&target).copied().unwrap_or(0);
                    if lanes & !known != 0 {
                        failed = true;
                        gone |= wanted;
                    }
                } else if self.refused.contains(&target) || (self.frozen && lanes & !known != 0) {
                    host = Some((pc, target));
                } else {
                    self.lanes.insert(target, known | lanes);
                    self.changed.insert(target);
                    pending = true;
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
        if gone & vouched != 0 {
            let at: Vec<_> = (0..8).filter(|r| missing >> (4 * r) & 0xf != 0).map(|r| { let pc = cx.lost.xmm[r].pc; let t = cx.linked_at(code, pc); format!("{r}:{pc:x}:{}", if pc == 0 { "none" } else if cx.is_import(code, pc) { "import" } else if t.is_some_and(|t| missing & !cx.returned_lanes(t) == 0) { "returned" } else if t.is_some() { "linked" } else { "host" }) }).collect();
            eprintln!("GAVEUP\t{id:08x}\t{:08x}\t{}\t{:08x}", gone & vouched, at.join(","), cx.pc);
        }
        if self.give_up(id, gone & vouched) {
            return if pending { Step::Later } else { Step::Retry };
        }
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
        if pc == 0 || cx.is_import(code, pc) {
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
        if pc != 0 && !cx.is_import(code, pc) && cx.linked_at(code, pc).is_none() {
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
