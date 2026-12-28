//! Lower 32-bit x86 functions to the portable IR.
//! Conditional arms can yield changed registers to a shared continuation.
//! Keep separate copies of the paths when their state cannot be reconciled.
mod carry;
mod compare;
mod dispatch;
mod divide;
mod float_call;
mod frame;
mod instructions;
mod join;
mod loops;
mod machine;
mod mmx;
mod packed;
mod probe;
mod processor;
mod scalar;
mod stack_helper;
mod thunk;
pub(super) mod transfer;
mod vouch;
mod x87;
pub(super) mod xmm_input;
use super::profile::{self, ControlChange, Direction, Profile, Target};
use crate::ir::{Binary as B, Block, Cast, Exit, Function, Op, Type, Unary, Value};
use iced_x86::{Code, CodeSize, ConditionCode as C, Instruction, Mnemonic as M, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet};

/// The callee can leave through a jump that nobody has inspected.
pub(super) const OPEN_CALLEE: &str = "inconsistent callee cleanup";

type Result<T> = std::result::Result<T, &'static str>;
#[cfg(test)]
pub(super) type Lifted = Result<Function>;
pub(super) const INPUTS: [&str; 8] = ["eax", "ecx", "edx", "ebx", "stack", "ebp", "esi", "edi"];

// ESP is accounted for by the checked frame and RET immediate. The
// remaining registers have a fixed slot order during liveness analysis.
pub(super) const RESULTS: [usize; 7] = [0, 1, 2, 3, 5, 6, 7];
pub(super) const PRIMARY: [bool; 7] = [true, false, false, false, false, false, false];

#[derive(Default)]
pub(super) struct Abi {
    // Replay the same lowering when compacting the signature.
    loop_exits: bool,
    share_tails: bool,
    blocks: bool,
    pub leaf_outputs: bool,
    /// No path returns. Callers see EAX only, and never read it.
    pub(super) diverges: bool,
    pub(super) fp_contract: (u8, u8),
    volatile: u8,
    xmm_preserved: u32,
    // Lanes returned after the integer registers, low bit first. Each one
    // is defined on every exit.
    pub xmm_outputs: u32,
    // Highest number of live x87 slots, including inputs.
    fp_peak: u8,
    // None uses the original eight-word signature. Otherwise bits select
    // demanded words in XMM0..7 (low word first), then FS and GS bases.
    extra_inputs: Option<u64>,
    pub outputs: [bool; 7],
    pub(super) changed: [bool; 7],
    pub(super) xmm0_result: bool,
    cleanup: Option<u16>,
    direction: Direction,
    depth: usize,
    /// Some return may follow a comparison in generated code, or a call to
    /// unknown code. The processor's status word misses such a comparison.
    compared: bool,
}

pub(super) struct Context<'a> {
    pub image: Option<&'a super::image::Image<'a>>,
    pub frame_bytes: u32,
    pub fp_contract: (u8, u8),
    pub xmm_outputs: u32,
    // Explicit state exchanged at individual host calls.
    pub states: Option<&'a BTreeMap<u32, transfer::Site>>,
    // XMM lanes that each function reads before writing them.
    pub vectors: Option<&'a BTreeMap<u32, u32>>,
    // Where the instruction at `pc` would have found its missing input.
    pub lost: Lost,
    // Set when `states` already holds every choice made by the first lift.
    pub settled: bool,
    pub sites: BTreeMap<u32, transfer::Site>,
    // Direct callees, linked or not. A change to one invalidates this body.
    pub linked: BTreeSet<u32>,
    pub loop_cleanup: Option<(u32, u16)>,
    in_case: bool,
    continuations: usize,
    loop_exits: bool,
    share_tails: bool,
    /// Lower as a loop over basic blocks instead of recovering structure.
    pub blocks: bool,
    /// Return ESP as a result. For code entered inside another frame.
    pub explicit_stack: bool,
    /// Put an [ir::Op::CheckTarget] on a u64 literal before each instruction.
    /// Only for reports. Such a body cannot be linked.
    pub mark: bool,
    machine: Option<machine::Machine>,
    /// Indirect cleanups proposed by the block lowering.
    pub site_cleanups: BTreeMap<u32, u16>,
    pub loop_members: Option<BTreeSet<u32>>,
    pub slots: Option<&'a super::externals::Slots>,
    external_sites: BTreeSet<u32>,
    pub external_failure: Option<(u32, &'static str)>,
    profile: &'a Profile,
    pub private_entry: bool,
    pub private_code: BTreeMap<u32, u32>,
    pub recursive: Option<&'a BTreeMap<u32, Abi>>,
    pub callees: &'a BTreeMap<u32, Abi>,
    pub missing: Option<u32>,
    pub missing_lanes: Option<u32>,
    pub depth_boundary: Option<(u32, u16)>,
    pub indirect: bool,
    // Set by a refusal that only a guest host can resolve.
    pub wants_host: bool,
    /// An MMX instruction was lowered on some path.
    mmx: bool,
    pub indirect_sites: BTreeMap<u32, u16>,
    pub pushed: BTreeMap<u32, u16>,
    pub push_starts: BTreeMap<u32, Option<u32>>,
    pub host_sites: Option<&'a BTreeMap<u32, u16>>,
    pub bridges: Option<&'a BTreeMap<u32, u16>>,
    /// Calls made with two or more live x87 values.
    pub operands: BTreeSet<u32>,
    /// Callees that leave only through a jump nobody can follow. Each call
    /// settles its own cleanup, as an indirect call does.
    pub open: Option<&'a BTreeSet<u32>>,
    pub pc: u32,
    pub headers: Option<&'a BTreeMap<u32, u32>>,
    pub abi: Abi,
    /// Entry of the function being lowered.
    entry: u32,
    pub inlined_leave: bool,
    /// End a path at a call that never returns. The bytes after it belong to
    /// something else.
    pub stops: bool,
    /// Such a call was lowered as if it returned.
    pub passed_stop: bool,
    /// Count arguments by [Self::carried] instead of [Self::pushed].
    pub regroup: bool,
    /// Registers that some POP in the function restores.
    pops: u8,
    /// Bytes pushed before each call on every path to it, not only in its own
    /// straight-line fragment.
    pub carried: BTreeMap<u32, u16>,
    /// Bytes pushed before an indirect call that the next direct callee removes.
    pub owed: BTreeMap<u32, u16>,
    saw_return: bool,
    budget: usize,
}

/// The register that held an undefined value when the call at `pc` discarded it.
/// A zero address means that no call did.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Loss {
    pub pc: u32,
    pub reg: u8,
}

impl Loss {
    fn call(pc: u32) -> [Self; 8] {
        std::array::from_fn(|reg| Self { pc, reg: reg as u8 })
    }
}

/// Snapshot of missing floating-point state before the current instruction.
#[derive(Clone, Copy, Default)]
pub(super) struct Lost {
    /// Lanes without a value.
    pub lanes: u32,
    /// Where the undefined value of each XMM register came from.
    pub xmm: [Loss; 8],
    /// Last call since entry, or zero.
    pub call: u32,
    pub depth: u8,
}

impl<'a> Context<'a> {
    /// A translated callee tells its host form which state matters. The
    /// final lift replays the choice, since more callees are known by then.
    fn exchange(&self, pc: u32, target: Option<u32>) -> transfer::Site {
        let mut site = self.site(pc);
        if !self.settled
            && let Some(abi) = target.and_then(|t| self.callees.get(&t))
        {
            let (incoming, outgoing) = abi.fp_contract;
            if incoming | outgoing != 0 {
                site.x87 = outgoing as i8 - incoming as i8;
            }
            site.xmm |= abi.xmm_outputs != 0;
        }
        if !self.settled
            && let Some(&needs) = target.and_then(|t| self.vectors?.get(&t))
        {
            site.needs = needs;
            site.xmm |= needs != 0;
        }
        site
    }

    pub(super) fn site(&self, pc: u32) -> transfer::Site {
        self.states
            .and_then(|m| m.get(&pc))
            .copied()
            .unwrap_or_default()
    }

    pub fn new(callees: &'a BTreeMap<u32, Abi>, outputs: [bool; 7], profile: &'a Profile) -> Self {
        Self {
            image: None,
            loop_cleanup: None,
            frame_bytes: 0,
            fp_contract: (0, 0),
            xmm_outputs: 0,
            states: None,
            vectors: None,
            lost: Lost::default(),
            settled: false,
            sites: BTreeMap::new(),
            linked: BTreeSet::new(),
            in_case: false,
            continuations: 0,
            loop_exits: false,
            share_tails: false,
            blocks: false,
            explicit_stack: false,
            mark: false,
            machine: None,
            site_cleanups: BTreeMap::new(),
            loop_members: None,
            slots: None,
            external_sites: BTreeSet::new(),
            external_failure: None,
            profile,
            private_entry: false,
            private_code: BTreeMap::new(),
            recursive: None,
            callees,
            missing: None,
            missing_lanes: None,
            depth_boundary: None,
            indirect: false,
            wants_host: false,
            mmx: false,
            indirect_sites: BTreeMap::new(),
            pushed: BTreeMap::new(),
            push_starts: BTreeMap::new(),
            host_sites: None,
            bridges: None,
            open: None,
            operands: BTreeSet::new(),
            pc: 0,
            headers: None,
            abi: Abi {
                outputs,
                ..Abi::default()
            },
            inlined_leave: false,
            saw_return: false,
            stops: false,
            passed_stop: false,
            regroup: false,
            pops: 0,
            carried: BTreeMap::new(),
            owed: BTreeMap::new(),
            entry: 0,
            budget: profile.analysis.max_expanded_instructions,
        }
    }

    /// Private switch arms are missing from `code`. Decode those directly.
    pub fn fetch(&self, code: &BTreeMap<u32, Instruction>, pc: u32) -> Option<Instruction> {
        code.get(&pc)
            .copied()
            .or_else(|| super::calls::switch::decode(self.image?, pc))
    }

    fn callee(&self, target: u32) -> Option<&'a Abi> {
        self.recursive
            .and_then(|abis| abis.get(&target))
            .or_else(|| self.callees.get(&target))
    }

    /// The established callee whose state can be refined during recovery.
    pub fn linked_at(&self, code: &BTreeMap<u32, Instruction>, pc: u32) -> Option<u32> {
        let i = self.fetch(code, pc)?;
        let target = i.near_branch32();
        (i.code() == Code::Call_rel32_32
            && self.bridge(pc, target).is_none()
            && self.callees.contains_key(&target))
        .then_some(target)
    }

    /// Lanes this body already receives from a linked callee.
    pub fn returned_lanes(&self, target: u32) -> u32 {
        self.callees.get(&target).map_or(0, |abi| abi.xmm_outputs)
    }

    fn external_entry(&self, target: u32) -> Option<&'a super::externals::Signature> {
        super::externals::entry_at(self.slots?, target)
    }

    fn external_call(
        &self,
        i: &Instruction,
        code: &BTreeMap<u32, Instruction>,
    ) -> Option<(u32, &'a super::externals::Signature)> {
        if i.code() == Code::Call_rel32_32 {
            let target = i.near_branch32();
            if let Some(sig) = self.external_entry(target) {
                return Some((target, sig));
            }
        }
        let slot = import_slot(i, code)?;
        let sig = self.slots?.get(&slot).filter(|sig| sig.entry.is_none())?;
        Some((slot, sig))
    }

    /// Declared external calls return only EAX.
    pub fn is_external(&self, code: &BTreeMap<u32, Instruction>, pc: u32) -> bool {
        self.external_sites.contains(&pc)
            || self.external_entry(pc).is_some()
            || self.fetch(code, pc).is_some_and(|i| {
                self.external_call(&i, code).is_some()
                    || direct_branch(&i) && self.external_entry(i.near_branch32()).is_some()
            })
    }

    fn external_boundary(&mut self, pc: u32, target: u32, sig: &super::externals::Signature) -> Result<()> {
        self.external_sites.insert(pc);
        if sig.rejected.is_some() {
            return self.refuse_external(target, "calls an external whose declaration could not be verified");
        }
        if sig.clean && sig.uses_memory() {
            return self.refuse_external(target, "calls an external with memory effects");
        }
        Ok(())
    }

    fn refuse_external<T>(&mut self, target: u32, why: &'static str) -> Result<T> {
        self.external_failure = Some((target, why));
        Err(why)
    }

    /// Lanes that the instruction at `pc` needed and could not find.
    pub fn missing_xmm(&self, code: &BTreeMap<u32, Instruction>) -> u32 {
        let Some(i) = self.fetch(code, self.pc) else {
            return 0;
        };
        let needed = match i.flow_control() {
            iced_x86::FlowControl::Return => self.xmm_outputs,
            iced_x86::FlowControl::Next => {
                xmm_input::reads(&i, &mut iced_x86::InstructionInfoFactory::new())
            }
            _ => self
                .linked_at(code, self.pc)
                .and_then(|target| self.callees[&target].extra_inputs)
                .map_or_else(
                    || {
                        let target = (i.code() == Code::Call_rel32_32).then(|| i.near_branch32());
                        self.exchange(self.pc, target).needs
                    },
                    |mask| mask as u32,
                ),
        };
        needed & self.lost.lanes
    }

    fn indirect_cleanup(&self, pc: u32) -> u16 {
        self.host_sites
            .and_then(|m| m.get(&pc))
            .copied()
            .unwrap_or(0)
    }

    fn is_open(&self, target: u32) -> bool {
        self.open.is_some_and(|open| open.contains(&target))
    }

    fn bridge(&self, pc: u32, target: u32) -> Option<u16> {
        self.host_sites
            .and_then(|m| m.get(&pc))
            .or_else(|| self.bridges.and_then(|m| m.get(&target)))
            .copied()
            .or_else(|| self.is_open(target).then_some(0))
    }

    /// Argument bytes that a direct callee removes.
    pub(super) fn known_cleanup(&self, pc: u32, target: u32) -> Option<u16> {
        if let Some(sig) = self.external_entry(target) {
            return Some(sig.cleanup() as u16);
        }
        if self.is_open(target) {
            return None;
        }
        self.bridge(pc, target)
            .or_else(|| self.callee(target)?.cleanup)
    }

    // No cleanup means an exit through a target that nobody has inspected.
    fn finish(&mut self, state: State, cleanup: Option<u16>, fp: Vec<Value>) -> Result<Exit> {
        self.abi.volatile |= state.volatile;
        self.abi.cleanup = if self.saw_return {
            self.abi.cleanup.filter(|&n| Some(n) == cleanup)
        } else {
            cleanup
        };
        self.abi.direction = if self.saw_return && self.abi.direction != state.direction {
            Direction::Unknown
        } else {
            state.direction
        };
        self.saw_return = true;
        self.abi.xmm0_result |= state.xmm[0][0].is_some_and(|word| word != Value::Slot(INPUTS.len()));
        self.abi.compared |= !state.fp.native;
        let mut values = Vec::new();
        for (i, reg) in RESULTS.into_iter().enumerate() {
            let value = state.regs[reg];
            self.abi.changed[i] |= i == 0 || value != Value::Slot(reg);
            if self.abi.outputs[i] {
                values.push(value);
            }
        }
        for (lane, value) in state.xmm.iter().flatten().take(32).enumerate() {
            if self.xmm_outputs & (1 << lane) != 0 {
                values.push(value.ok_or("unknown XMM input")?);
            }
        }
        values.extend(fp);
        let pointer = state.regs[4];
        Ok(if values.len() == 1 {
            Exit::ReturnWithStack {
                value: values[0],
                pointer,
            }
        } else {
            Exit::ReturnMany {
                values,
                pointer: Some(pointer),
            }
        })
    }
}

pub(super) fn lift(
    entry: u32,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Result<Function> {
    // An accepted body has one known strategy. Trying the others first could
    // stop at a different error now that more callees are known.
    if let Some(known) = cx.callees.get(&entry)
        && known.blocks == cx.blocks
    {
        cx.abi.leaf_outputs = known.leaf_outputs;
        cx.loop_exits = known.loop_exits;
        cx.share_tails = known.share_tails;
        let result = with_inputs(entry, code, cx);
        return finished(result, cx);
    }
    let mut result = with_inputs(entry, code, cx);
    // Resolve a known stack deficit first. Retrying with a fresh CFG here
    // would discard the call site's cleanup before the linker can check it.
    if matches!(result, Err("cycle"))
        && !cx.blocks
        && cx.loop_cleanup.is_none()
        && cx.profile.analysis.shared_loop_exits
    {
        cx.reset();
        cx.loop_exits = true;
        result = with_inputs(entry, code, cx);
    }
    if matches!(
        result,
        Err("expanded instruction limit" | "branch nesting limit")
    ) && !cx.blocks
        && cx.loop_cleanup.is_none()
        && cx.profile.analysis.shared_loop_exits
        && cx.profile.analysis.branch_joins
    {
        cx.reset();
        cx.loop_exits = true;
        cx.share_tails = true;
        result = with_inputs(entry, code, cx);
    }
    // The integer call signature cannot carry flags or computed XMM
    // words. Retry only callers that reached a linked call first.
    if matches!(
        result,
        Err("unknown XMM input" | "unknown condition flags" | "unknown x87 comparison")
    ) && cx.abi.depth > 0
        && cx.profile.analysis.max_leaf_instructions > 0
        && !cx.abi.leaf_outputs
    {
        cx.reset();
        cx.abi.leaf_outputs = true;
        result = with_inputs(entry, code, cx);
    }
    cx.abi.loop_exits = cx.loop_exits;
    cx.abi.share_tails = cx.share_tails;
    cx.abi.blocks = cx.blocks;
    finished(result, cx)
}

fn finished(result: Result<Function>, cx: &mut Context<'_>) -> Result<Function> {
    if result.is_ok() && !cx.saw_return {
        // No path returns, so no caller can observe a cleanup.
        cx.abi.cleanup = Some(0);
        cx.abi.diverges = true;
        cx.abi.direction = cx.profile.target.direction;
        cx.abi.outputs = PRIMARY;
        cx.abi.xmm_outputs = 0;
        cx.abi.xmm_preserved = u32::MAX;
    }
    result
}

// The network chooses one interface. Reconstruct its body from the
// instructions and reject it unless all exits agree. Never search for a
// different contract here. A smaller trial can only disqualify an answer.
pub(super) fn check_proposal(
    entry: u32,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
    contract: (u8, u8),
) -> Result<Function> {
    let (incoming, outgoing) = contract;
    if contract == (0, 0) || incoming > 2 || outgoing > 2 {
        return Err("invalid x87 proposal");
    }
    let trial = |shape| {
        let mut next = Context::new(cx.callees, cx.abi.outputs, cx.profile);
        next.fp_contract = shape;
        next.xmm_outputs = cx.xmm_outputs;
        next.states = cx.states;
        next.image = cx.image;
        next.slots = cx.slots;
        next.headers = cx.headers;
        next.bridges = cx.bridges;
        next.open = cx.open;
        next.indirect = cx.indirect;
        next.host_sites = cx.host_sites;
        next.blocks = cx.blocks;
        next.stops = cx.stops;
        next.regroup = cx.regroup;
        let result = lift(entry, code, &mut next);
        (result, next)
    };
    let (result, mut next) = trial(contract);
    let f = match result {
        Ok(f) if next.saw_return => f,
        Ok(_) => return Err("no returning path"),
        Err(reason) => {
            // A proposed input can expose a dependency the empty-stack
            // walk never reached. Resolve it in the normal worklist.
            if next.missing.is_some() {
                *cx = next;
            }
            return Err(reason);
        }
    };
    if incoming > 0 && outgoing > 0 {
        match trial((incoming - 1, outgoing - 1)).0 {
            Err("unknown x87 input") => {}
            Ok(_) => return Err("redundant x87 input"),
            Err(_) => return Err("unproven x87 input"),
        }
    }
    let uses = crate::ir::checked_inputs(&f, super::STACK).map_err(|e| e.message)?;
    next.abi.record_inputs(&uses);
    *cx = next;
    Ok(f)
}

fn with_inputs(
    entry: u32,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Result<Function> {
    // Keep the small signature on the fast path. Retry only when an
    // instruction or callee needs a lane or segment base. Only proven
    // unchanged lanes survive a call. Segment bases stay fixed.
    if let Some(known) = cx.callees.get(&entry) {
        return lower(entry, code, cx, known.extra_inputs.is_some());
    }
    // A distinct argument count keeps these linked calls apart from the
    // ten-word host form.
    if cx.fp_contract.0 != 0 {
        return lower(entry, code, cx, true);
    }
    let result = lower(entry, code, cx, false);
    match result {
        Err("unknown XMM input") if cx.profile.analysis.xmm_inputs => {}
        Err("unknown segment base") if cx.profile.analysis.segment_inputs => {}
        _ => return result,
    }
    cx.reset();
    lower(entry, code, cx, true)
}

impl Context<'_> {
    /// A host call that carries vector lanes gives away the incoming ones as
    /// well. Only the extended signature can tell those from unknown lanes.
    fn can_carry(&self, site: transfer::Site) -> Result<()> {
        if site.xmm && self.abi.extra_inputs.is_none() && self.profile.analysis.xmm_inputs {
            return Err("unknown XMM input");
        }
        Ok(())
    }

    fn reset(&mut self) {
        let leaf_outputs = self.abi.leaf_outputs;
        *self = Context {
            image: self.image,
            private_entry: self.private_entry,
            private_code: std::mem::take(&mut self.private_code),
            recursive: self.recursive,
            frame_bytes: self.frame_bytes,
            // A rejected attempt also depended on the callees it saw.
            linked: std::mem::take(&mut self.linked),
            sites: std::mem::take(&mut self.sites),
            fp_contract: self.fp_contract,
            xmm_outputs: self.xmm_outputs,
            states: self.states,
            vectors: self.vectors,
            settled: self.settled,
            slots: self.slots,
            headers: self.headers,
            bridges: self.bridges,
            open: self.open,
            operands: std::mem::take(&mut self.operands),
            host_sites: self.host_sites,
            indirect: self.indirect,
            loop_exits: self.loop_exits,
            share_tails: self.share_tails,
            blocks: self.blocks,
            explicit_stack: self.explicit_stack,
            mark: self.mark,
            stops: self.stops,
            regroup: self.regroup,
            ..Context::new(self.callees, self.abi.outputs, self.profile)
        };
        self.abi.leaf_outputs = leaf_outputs;
    }
}

impl Abi {
    /// A back edge forwards all integer registers and assumes no SIMD or x87
    /// value survives. The matching definition must confirm this frame ABI.
    pub(super) fn recursive(cleanup: u16, direction: Direction) -> Self {
        Self {
            compared: true,
            fp_peak: 8,
            cleanup: Some(cleanup),
            direction,
            outputs: [true; 7],
            changed: [true; 7],
            ..Self::default()
        }
    }

    pub(super) fn accepts_recursion(&self, assumed: &Self) -> bool {
        self.cleanup == assumed.cleanup
            && !self.diverges
            && self.extra_inputs.is_none()
            && self.fp_contract == (0, 0)
            && self.xmm_outputs == 0
            && self.volatile == 0
            && (assumed.direction == Direction::Unknown || self.direction == assumed.direction)
    }

    pub(super) fn cleanup(&self) -> Option<u16> {
        self.cleanup
    }

    pub(super) fn record_inputs(&mut self, uses: &[usize]) {
        if let Some(mask) = &mut self.extra_inputs {
            for (lane, &n) in uses[INPUTS.len()..].iter().take(34).enumerate() {
                if n != 0 {
                    *mask |= 1 << lane;
                }
            }
        }
    }

    fn append_inputs(&self, state: &State, arguments: &mut Vec<Value>) -> Result<()> {
        if let Some(mask) = self.extra_inputs {
            let lanes = state.xmm.iter().flatten().take(32);
            let inputs = lanes.chain(&state.segment_bases);
            for (i, word) in inputs.enumerate() {
                // Preserve IR slot positions. Dead operands are discarded by
                // the linker. Never invent a value for a consumed lane.
                arguments.push(if mask & (1 << i) == 0 {
                    0u32.into()
                } else {
                    word.ok_or(if i < 32 {
                        "unknown XMM input"
                    } else {
                        "unknown segment base"
                    })?
                });
            }
        }
        Ok(())
    }
}

fn lower(
    entry: u32,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
    extended: bool,
) -> Result<Function> {
    cx.entry = entry;
    cx.in_case = cx.private_entry;
    let mut inputs: Vec<_> = INPUTS.map(|name| (name.into(), Type::U32)).into();
    let mut xmm = [[None; 4]; VECTORS];
    let mut segment_bases = [None; 2];
    if extended {
        cx.abi.extra_inputs = Some(0);
        for (reg, lanes) in xmm.iter_mut().enumerate().take(8) {
            for (lane, value) in lanes.iter_mut().enumerate() {
                *value = cx
                    .profile
                    .analysis
                    .xmm_inputs
                    .then_some(Value::Slot(inputs.len()));
                inputs.push((format!("xmm{reg}_{lane}"), Type::U32));
            }
        }
        for (base, name) in segment_bases.iter_mut().zip(["fs_base", "gs_base"]) {
            *base = cx
                .profile
                .analysis
                .segment_inputs
                .then_some(Value::Slot(inputs.len()));
            inputs.push((name.into(), Type::U32));
        }
    }
    cx.abi.fp_contract = cx.fp_contract;
    cx.abi.xmm_outputs = cx.xmm_outputs;
    let mut fp = x87::Stack::entry(inputs.len(), cx.fp_contract.0)?;
    fp.native = true;
    for n in 0..cx.fp_contract.0 {
        inputs.push((format!("st{n}"), Type::F80));
    }
    let mut state = State {
        segment_bases,
        volatile: 0,
        regs: std::array::from_fn(Value::Slot),
        direction: cx.profile.target.direction,
        xmm,
        lost: [Loss::default(); 8],
        waiting: 0,
        called: 0,
        saved: 0,
        fp,
        fp_peak: cx.fp_contract.0,
        fp_call: 0,
        status_ax: None,
        region: None,
        followed: None,
        next: inputs.len(),
        flags: None,
    };
    // Keep slot 4 anchored at the owner's return slot. The ordinary
    // return validator must prove that every exit gets back there.
    if cx.frame_bytes != 0 {
        inputs[4].0 = "return_slot".into();
        state.regs[4] = Value::Slot(state.next);
        state.next += 1;
    }
    let mut ops = Vec::new();
    if cx.explicit_stack {
        inputs.push(("eflags".into(), Type::U32));
        debug_assert_eq!(state.next + 1, inputs.len());
        state.next += 1;
    }
    if cx.frame_bytes != 0 {
        ops.push(Op::Binary(B::Sub, Value::Slot(4), cx.frame_bytes.into()));
    }
    if cx.regroup {
        cx.pops = popped(entry, code, cx);
    }
    let body = if cx.blocks {
        let types: Vec<_> = inputs.iter().map(|(_, ty)| *ty).collect();
        machine::lower(state, ops, &types, entry, code, cx)?
    } else {
        let mut body = state.block(code, entry, BTreeSet::new(), 0, cx)?;
        body.ops.splice(0..0, ops);
        body
    };
    if cx.mmx && !mmx::clean(entry, code, cx) {
        return Err("live MMX state at boundary");
    }
    cx.abi.xmm_preserved = xmm_input::preserved(entry, code, cx);
    let mut f = Function { inputs, body };
    vouch::settle(&mut f);
    Ok(f)
}

/// Registers that a POP reachable from `entry` writes.
fn popped(entry: u32, code: &BTreeMap<u32, Instruction>, cx: &Context<'_>) -> u8 {
    use iced_x86::FlowControl as Flow;
    let (mut mask, mut seen, mut work) = (0, BTreeSet::new(), vec![entry]);
    while let Some(pc) = work.pop() {
        if seen.len() > cx.profile.analysis.max_expanded_instructions || !seen.insert(pc) {
            continue;
        }
        let Some(i) = cx.fetch(code, pc) else {
            continue;
        };
        if i.code() == Code::Pop_r32 {
            mask |= index(i.op0_register()).map_or(0, |r| 1 << r);
        }
        if direct_branch(&i) {
            work.push(i.near_branch32());
        }
        if matches!(
            i.flow_control(),
            Flow::Next | Flow::Call | Flow::IndirectCall | Flow::ConditionalBranch
        ) {
            work.push(i.next_ip32());
        }
    }
    mask
}

/// FNSTSW AX, and then an AND that clears C0, C2 and C3.
fn discards_conditions(
    i: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    cx: &Context<'_>,
) -> bool {
    i.code() == Code::Fnstsw_AX
        && cx.fetch(code, i.next_ip32()).is_some_and(|next| {
            next.mnemonic() == M::And
                && next.op0_register() == Register::AX
                && next.op1_kind() != OpKind::Register
                && next.op1_kind() != OpKind::Memory
                && next.immediate(1) & 0x4500 == 0
        })
}

/// The arithmetic flags. The decoder also counts the x87 condition bits, which
/// most x87 instructions change, as flags.
const FLAGS_MASK: u32 = {
    use iced_x86::RflagsBits as R;
    R::OF | R::SF | R::ZF | R::AF | R::CF | R::PF
};

fn reads_flags(i: &Instruction) -> bool {
    i.rflags_read() & FLAGS_MASK != 0
}

fn changes_flags(i: &Instruction) -> bool {
    i.rflags_modified() & FLAGS_MASK != 0
}

/// Rows of four words in the vector state.
const VECTORS: usize = 12;

#[derive(Clone, Copy)]
struct State {
    // ECX and EDX have no defined value after an imported x86 call.
    volatile: u8,
    regs: [Value; 8],
    segment_bases: [Option<Value>; 2],
    direction: Direction,
    // XMM0 to XMM7, then two MMX registers a row.
    xmm: [[Option<Value>; 4]; VECTORS],
    // How each register became undefined.
    lost: [Loss; 8],
    // Bytes pushed since the last call. The maximum means unknown.
    waiting: u16,
    // The last call in this block, if it was indirect.
    called: u32,
    // Nonvolatile registers that this path has pushed and not yet popped.
    saved: u8,
    fp: x87::Stack,
    fp_peak: u8,
    fp_call: u32,
    // The comparison behind the condition bits in AH. EAX holds the whole
    // word, but a direct test needs none of the host-supplied bits.
    status_ax: Option<(Value, Value)>,
    region: Option<loops::Region>,
    followed: Option<float_call::Followed>,
    next: usize,
    flags: Option<Flags>,
}

// Chase only plain, same-width direct jumps. If both sides converge we
// can continue on the fallthrough path after validating the condition.
// Keep the original instructions on that path for budget and cycle checks.
fn jump_destination(code: &BTreeMap<u32, Instruction>, mut pc: u32, cx: &Context<'_>) -> u32 {
    for _ in 0..16 {
        let Some(i) = code.get(&pc) else {
            break;
        };
        if cx.external_entry(pc).is_some()
            || i.ip32() != pc
            || i.code_size() != CodeSize::Code32
            || !i.is_jmp_short_or_near()
            || !direct_branch(i)
            || i.has_segment_prefix()
            || i.has_repne_prefix()
            || i.has_rep_prefix()
            || i.has_lock_prefix()
        {
            break;
        }
        pc = i.near_branch32();
    }
    pc
}

pub(super) fn direct_branch(i: &Instruction) -> bool {
    (i.is_jmp_short_or_near()
        || i.is_jcc_short_or_near()
        || matches!(
            i.code(),
            Code::Loop_rel8_32_ECX
                | Code::Loope_rel8_32_ECX
                | Code::Loopne_rel8_32_ECX
                | Code::Jecxz_rel8_32
        ))
        && i.op0_kind() == OpKind::NearBranch32
}

impl Abi {}

impl State {
    /// The first push of a nonvolatile register that the function pops again
    /// keeps the caller's value. Later ones pass arguments.
    fn saves(&mut self, i: &Instruction, pops: u8) -> bool {
        let Ok(r) = index(i.op0_register()) else {
            return false;
        };
        let bit = 1u8 << r;
        match i.code() {
            Code::Push_r32 if matches!(r, 3 | 5 | 6 | 7) && pops & bit & !self.saved != 0 => {
                self.saved |= bit;
                true
            }
            Code::Pop_r32 => {
                self.saved &= !bit;
                false
            }
            _ => false,
        }
    }

    fn missing(&self) -> Lost {
        let mut lost = Lost {
            lanes: 0,
            xmm: self.lost,
            call: self.fp_call,
            depth: self.fp.depth(),
        };
        for (n, lane) in self.xmm.iter().flatten().take(32).enumerate() {
            lost.lanes |= u32::from(lane.is_none()) << n;
        }
        lost
    }

    /// An undefined value keeps its origin when it moves to another register.
    fn trace_move(&mut self, i: &Instruction) {
        let (to, from) = (i.op0_register(), i.op1_register());
        if matches!(
            i.mnemonic(),
            M::Movaps | M::Movups | M::Movapd | M::Movdqa | M::Movdqu | M::Movss | M::Movsd
        ) && to.is_xmm()
            && from.is_xmm()
            && to.number() < 8
            && self.xmm[to.number()][0].is_none()
        {
            self.lost[to.number()] = self.lost[from.number()];
        }
    }

    /// An opaque call leaves every lane undefined.
    fn clobber(&mut self, pc: u32) {
        self.xmm = [[None; 4]; VECTORS];
        self.lost = Loss::call(pc);
    }

    fn check_volatile(&mut self, i: &Instruction) -> Result<()> {
        if self.volatile == 0 && self.status_ax.is_none() {
            return Ok(());
        }
        let mut defined = 0;
        let mut info = iced_x86::InstructionInfoFactory::new();
        for used in info.info(i).used_registers() {
            let bit = match used.register().full_register32() {
                Register::EAX => {
                    // AH keeps the projected condition bits until a write.
                    if !matches!(
                        used.access(),
                        iced_x86::OpAccess::Read
                            | iced_x86::OpAccess::CondRead
                            | iced_x86::OpAccess::NoMemAccess
                    ) && used.register() != Register::AL
                    {
                        self.status_ax = None;
                    }
                    continue;
                }
                Register::ECX => 2,
                Register::EDX => 4,
                _ => continue,
            };
            if self.volatile & bit == 0 {
                continue;
            }
            if matches!(i.code(), Code::And_rm32_imm8 | Code::And_rm32_imm32)
                && i.op0_kind() == OpKind::Register
                && i.op0_register() == used.register()
                && i.immediate(1) == 0
            {
                // A zero mask defines the whole word and the defined flags without
                // consuming any of the value an import left behind.
                self.regs[bit as usize >> 1] = 0u32.into();
                defined |= bit;
            } else if used.access() == iced_x86::OpAccess::Write {
                if !used.register().is_gpr32() {
                    // The part that stays is undefined, and says so.
                    self.regs[bit as usize >> 1] = super::methods::CLOBBERED.into();
                }
                defined |= bit;
            } else {
                return Err("unavailable volatile register after external call");
            }
        }
        self.volatile &= !defined;
        Ok(())
    }

    fn block(
        self,
        code: &BTreeMap<u32, Instruction>,
        mut pc: u32,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Block> {
        if depth > cx.profile.analysis.max_branch_depth && !cx.blocks {
            return Err("branch nesting limit");
        }
        cx.enter_level();
        let mut b = Builder {
            state: self,
            ops: vec![],
        };
        // Only count pushes in the same straight-line fragment. A join,
        // call or other stack adjustment ends the argument group.
        let mut pushed = 0u16;
        let mut push_start = 0;
        let mut receiver_at = None;
        let exit = loop {
            cx.pc = pc;
            cx.abi.fp_peak = cx.abi.fp_peak.max(b.state.fp_peak);
            cx.lost = b.state.missing();
            if let Some(sig) = cx.external_entry(pc) {
                break b.external_tail(pc, pc, sig, cx)?;
            }
            if let Some(region) = b.state.region {
                if region.is_header(pc) && path.contains(&pc) {
                    break region.resume(b.state, pc)?;
                }
                if !region.contains(pc, cx) {
                    b.state.region = None;
                }
            }
            if let Some(exit) = cx.block_boundary(&mut b, code, pc, path.contains(&pc))? {
                break exit;
            }
            if !path.insert(pc) {
                return Err("cycle");
            }
            cx.budget = cx
                .budget
                .checked_sub(1)
                .ok_or("expanded instruction limit")?;
            // Switch arms are private basic blocks, not new function seeds.
            let decoded;
            let i = match code.get(&pc) {
                Some(i) => i,
                None if cx.in_case => {
                    decoded = cx
                        .image
                        .and_then(|image| super::calls::switch::decode(image, pc))
                        .ok_or("missing instruction")?;
                    cx.private_code.insert(pc, decoded.next_ip32());
                    &decoded
                }
                None => return Err("missing instruction"),
            };
            if cx.mark {
                b.ops.push(Op::CheckTarget {
                    actual: Value::Literal(Type::U64, 0),
                    expected: pc,
                });
            }
            if i.ip32() != pc || i.code_size() != CodeSize::Code32 || i.is_invalid() {
                return Err("invalid 32-bit instruction");
            }
            let comparison = compare::decode(i);
            if (i.has_lock_prefix() && !processor::lockable(i))
                || (i.has_repne_prefix() && comparison.is_none())
                // Only explicit data operands go through Builder::address.
                // Never reinterpret a segmented import slot as a flat address.
                // Alignment NOPs encode a memory operand but never access it.
                || (i.has_segment_prefix()
                    && i.mnemonic() != M::Nop
                    && (!matches!(i.segment_prefix(), Register::FS | Register::GS)
                        || !i.op_kinds().any(|op| op == OpKind::Memory)
                        || matches!(i.mnemonic(), M::Call | M::Jmp)))
            {
                return Err("unsupported prefix");
            }
            b.state.check_volatile(i)?;
            if b.state.region.is_none()
                && !cx.blocks
                && let Some(&limit) = cx.headers.and_then(|h| h.get(&pc))
            {
                if let Some(region) = loops::discover(code, pc, limit, cx, b.state.direction) {
                    break region.lower(b.state, code, path, depth, cx)?;
                }
                if cx.missing.is_some() {
                    return Err("unavailable callee");
                }
            }
            if !ControlChange::hosted(i.mnemonic())
                && let Some(reason) =
                    ControlChange::detect(i.mnemonic()).and_then(ControlChange::blocker)
            {
                return Err(reason);
            }
            if let Some(op) = comparison {
                if b.state.direction == Direction::Unknown {
                    return Err("unknown string direction");
                }
                if i.has_rep_prefix() || i.has_repne_prefix() {
                    break b.compare_repeat(op, i, code, path, depth, cx)?;
                }
                b.compare_step(op);
                pc = i.next_ip32();
                continue;
            }
            if let Some((copy, ty)) = loops::string_op(i) {
                if b.state.direction == Direction::Unknown {
                    return Err("unknown string direction");
                }
                if i.has_rep_prefix() {
                    break b.repeat((copy, ty), code, i.next_ip32(), path, depth, cx)?;
                }
                b.transfer(copy, ty);
                pc = i.next_ip32();
                continue;
            }
            if i.has_rep_prefix() {
                return Err("unsupported prefix");
            }
            // ReturnWithStack observes ESP immediately before the return.
            if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) {
                let cleanup = if i.code() == Code::Retnd {
                    0
                } else {
                    i.immediate16()
                };
                if cleanup != 0 && cx.profile.target.abi == profile::Abi::Cdecl {
                    return Err("callee cleanup conflicts with cdecl");
                }
                if let Some(helper) = b.state.followed {
                    pc = float_call::leave(&mut b, helper, cleanup, code, &mut path, cx)?;
                    pushed = 0;
                    continue;
                }
                let fp = b.state.fp.results(cx.fp_contract.1)?;
                if b.state.volatile & 4 != 0
                    && cx.profile.target.result == profile::ResultRegisters::EaxEdx
                {
                    return Err("unavailable EDX result after external call");
                }
                break cx.finish(b.state, Some(cleanup), fp)?;
            }
            if i.mnemonic() == M::Call {
                let waiting = std::mem::take(&mut b.state.waiting);
                cx.carried
                    .entry(pc)
                    .and_modify(|n| {
                        if *n != waiting {
                            *n = u16::MAX;
                        }
                    })
                    .or_insert(waiting);
                let earlier = std::mem::take(&mut b.state.called);
                if i.code() == Code::Call_rm32 {
                    b.state.called = pc;
                } else if earlier != 0
                    && let Some(more) = cx
                        .known_cleanup(pc, i.near_branch32())
                        .and_then(|n| n.checked_sub(waiting))
                    && more != 0
                {
                    cx.owed.insert(earlier, more);
                }
                // EAX already holds the complete word. Its known condition
                // bits do not describe whatever the callee returns.
                b.state.status_ax = None;
                let external = match cx.external_call(i, code) {
                    Some(call) => Some(call),
                    None if i.code() == Code::Call_rm32 => b.indirect_external(i, cx)?,
                    None => None,
                };
                if let Some((target, sig)) = external {
                    cx.external_boundary(pc, target, sig)?;
                    let (sp, _) = b.push_continuation(i);
                    let arguments = b.external_arguments(sig, sp, pc)?;
                    if sig.cleanup() != 0 {
                        b.state.regs[4] = b.bin(B::Add, sp, sig.cleanup().into());
                    }
                    let next = b.state.continuation(code, i.next_ip32(), path, depth, cx)?;
                    break Exit::Call {
                        target: target.into(),
                        arguments,
                        next: Box::new(next),
                    };
                }
                if float_call::inline(&mut b, i, code, cx) {
                    pushed = 0;
                    pc = i.next_ip32();
                    continue;
                }
                if let Some(target) = float_call::follow(&mut b, i, code, &path, cx) {
                    pushed = 0;
                    pc = target;
                    continue;
                }
                let native = std::mem::replace(&mut b.state.fp.native, false);
                if let Some(arms) = float_call::branched(&mut b, i, code, cx) {
                    let next = b.state.continuation(code, i.next_ip32(), path, depth, cx)?;
                    break arms.join(next);
                }
                let thunk = if cx.indirect
                    && i.code() == Code::Call_rel32_32
                    && cx
                        .callee(i.near_branch32())
                        .is_none_or(|abi| abi.cleanup.is_none())
                {
                    thunk::forwarder(code, i.near_branch32(), cx)
                } else {
                    None
                };
                let indirect = cx.indirect && (i.code() == Code::Call_rm32 || thunk.is_some());
                if !indirect && i.code() != Code::Call_rel32_32 {
                    return Err("indirect or unsupported call");
                }
                // A register that the import left undefined goes on as a word
                // nobody can mistake for a value. A callee that reads it shows
                // the word in what it computes.
                for (bit, register) in [(2, 1), (4, 2)] {
                    if b.state.volatile & bit != 0 {
                        b.state.regs[register] = super::methods::CLOBBERED.into();
                    }
                }
                b.state.volatile = 0;
                let target = i.near_branch32();
                // Loop analysis requires a fixed call delta at every latch.
                if !indirect
                    && b.state.region.is_none()
                    && cx.profile.analysis.stack_helpers
                    && (probe::inline(&mut b, i, code, cx)?
                        || stack_helper::inline(&mut b, i, code, cx)?)
                {
                    pushed = 0;
                    pc = i.next_ip32();
                    continue;
                }
                let cleanup = if indirect {
                    Some(cx.indirect_cleanup(pc))
                } else {
                    cx.bridge(pc, target)
                };
                if let Some(cleanup) = cleanup {
                    if !indirect {
                        cx.linked.insert(target);
                    }
                    // A known callee fixes the state its host form exchanges.
                    let state = cx.exchange(pc, (!indirect).then_some(target));
                    if !indirect && !cx.settled {
                        cx.sites.insert(pc, state);
                    }
                    cx.can_carry(state)?;
                    // The host gets the actual register file at callee entry,
                    // the continuation and the checked stack delta. It must
                    // reject a different return address, stack or control mode.
                    if b.state.direction != Direction::Forward {
                        return Err("guest bridge requires forward direction");
                    }
                    // Evaluate r/m32 *before* pushing the continuation.
                    // In particular CALL [esp] reads the old top of stack.
                    if b.state.fp.live()?.len() >= 2 {
                        cx.operands.insert(pc);
                    }
                    let by_site = indirect || cx.is_open(target);
                    if by_site {
                        cx.indirect_sites.insert(pc, cleanup);
                        if pushed > 0 {
                            cx.push_starts
                                .entry(pc)
                                .and_modify(|start| {
                                    if *start != Some(push_start) {
                                        *start = None;
                                    }
                                })
                                .or_insert(Some(push_start));
                        }
                        // Zero pushes alone can mean we entered after the
                        // arguments were pushed. Require adjacent receiver
                        // setup on every visit to a memory-indirect call.
                        let pushed = if pushed == 0
                            && !(receiver_at == Some(pc)
                                && i.code() == Code::Call_rm32
                                && i.op0_kind() == OpKind::Memory
                                && i.memory_base().is_gpr32()
                                && i.memory_base() != Register::ESP)
                        {
                            u16::MAX
                        } else {
                            pushed
                        };
                        cx.pushed
                            .entry(pc)
                            .and_modify(|n| {
                                if *n != pushed {
                                    // A conflicting group is never evidence of a zero-argument call.
                                    *n = u16::MAX;
                                }
                            })
                            .or_insert(pushed);
                    }
                    let destination = if indirect {
                        if thunk.is_none() {
                            Some(b.operand(i, 0)?)
                        } else {
                            None
                        }
                    } else {
                        Some(target.into())
                    };
                    let (sp, address) = b.push_continuation(i);
                    // A direct CALL pushes first. Its forwarding stub observes
                    // the callee's ESP, including aliases of the saved PC.
                    let destination = if let Some(stub) = thunk {
                        b.forward_target(stub, address, cx)?
                    } else {
                        destination.unwrap()
                    };
                    let mut arguments = b.state.regs.to_vec();
                    arguments[4] = address;
                    arguments.push(i.next_ip32().into());
                    arguments.push(u32::from(cleanup).into());
                    if cleanup != 0 {
                        b.state.regs[4] = b.bin(B::Add, sp, u32::from(cleanup).into());
                    }
                    // The callee's frame starts at the pushed address.
                    let (results, resume) = b.host_call(
                        &mut arguments,
                        state,
                        by_site.then_some(pc),
                        cx.profile.target.preserve_host_ebp,
                    )?;
                    if !state.xmm {
                        b.state.lost = Loss::call(pc);
                    }
                    b.state.fp_call = pc;
                    let next = b.state.continuation(code, i.next_ip32(), path, depth, cx)?;
                    let next = resume.before(next);
                    break Exit::CallMany {
                        target: destination,
                        arguments,
                        results,
                        next: Box::new(next),
                    };
                }
                let Some(callee) = cx.callee(target) else {
                    cx.missing = Some(target);
                    return Err("unavailable callee");
                };
                cx.linked.insert(target);
                // The callee owns only its declared inputs. Values below them
                // stay put if the physical stack cannot overflow.
                let (incoming, outgoing) = callee.fp_contract;
                let kept = b
                    .state
                    .fp
                    .depth()
                    .checked_sub(incoming)
                    .ok_or("unavailable x87 argument")?;
                if kept + callee.fp_peak.max(outgoing) > 8 {
                    return Err("x87 stack overflow");
                }
                let live = b.state.fp.live()?;
                // The linked callee was compiled under the same entry assumptions.
                let expected = cx.profile.target.direction;
                if expected != Direction::Unknown && b.state.direction != expected {
                    return Err("callee direction assumption differs");
                }
                // A recursive call must establish the same entry direction
                // as any other direct call. Its return direction is checked
                // once the definition has been lowered.
                b.state.direction = callee.direction;
                b.state.volatile = callee.volatile;
                let cleanup = callee.cleanup.ok_or(OPEN_CALLEE)?;
                cx.abi.depth = cx.abi.depth.max(callee.depth + 1);
                if cx.abi.depth > cx.profile.analysis.max_call_depth {
                    cx.depth_boundary = Some((target, cleanup));
                    return Err("call depth limit");
                }

                // CALL pushes the continuation even when the callee never
                // reads it. Failure must stop before any callee effects.
                let (sp, address) = b.push_continuation(i);
                let mut arguments = b.state.regs.to_vec();
                arguments[4] = address;
                callee
                    .append_inputs(&b.state, &mut arguments)
                    .inspect_err(|reason| {
                        if *reason == "unknown XMM input" {
                            cx.missing_lanes = Some(target);
                        }
                    })?;
                arguments.extend(&live[..usize::from(incoming)]);
                // The callee balances its own frame. RET consumes the saved
                // address, then optionally discards arguments on the stack.
                if cleanup != 0 {
                    b.state.regs[4] = b.bin(B::Add, sp, u32::from(cleanup).into());
                }
                b.state.flags = None;
                xmm_input::retain(&mut b.state, callee.xmm_preserved, [pc; 8]);
                let mut results = Vec::new();
                for (n, reg) in RESULTS.into_iter().enumerate() {
                    if callee.outputs[n] {
                        if callee.changed[n] {
                            b.state.regs[reg] = Value::Slot(b.state.next);
                        }
                        b.state.next += 1;
                        results.push(Type::U32);
                    }
                }
                for (n, lane) in b.state.xmm.iter_mut().flatten().take(32).enumerate() {
                    if callee.xmm_outputs & (1 << n) != 0 {
                        *lane = Some(Value::Slot(b.state.next));
                        b.state.next += 1;
                        results.push(Type::U32);
                    }
                }
                let mut stack = Vec::new();
                for _ in 0..outgoing {
                    stack.push(Value::Slot(b.state.next));
                    b.state.next += 1;
                    results.push(Type::F80);
                }
                stack.extend(&live[usize::from(incoming)..]);
                b.state.fp = x87::Stack::holding(&stack)?;
                b.state.fp.native = native && !callee.compared;
                b.state.fp_peak = b.state.fp_peak.max(kept + callee.fp_peak.max(outgoing));
                b.state.fp_call = pc;
                cx.passed_stop |= callee.diverges && !cx.stops;
                let next = Box::new(if callee.diverges && cx.stops {
                    Block::stop()
                } else {
                    b.state.continuation(code, i.next_ip32(), path, depth, cx)?
                });
                let target = target.into();
                break if results.len() == 1 {
                    Exit::Call {
                        target,
                        arguments,
                        next,
                    }
                } else {
                    Exit::CallMany {
                        target,
                        arguments,
                        results,
                        next,
                    }
                };
            }
            if (i.is_jmp_short_or_near() || i.is_jcc_short_or_near())
                && i.op0_kind() != OpKind::NearBranch32
            {
                return Err("unsupported branch width");
            }
            // Code reloads CS with a far jump. The kernel's code segment is flat.
            if i.code() == Code::Jmp_ptr1632 && i.far_branch_selector() == 8 {
                pushed = 0;
                pc = i.far_branch32();
                // The walk that found this code stops at a far jump.
                cx.in_case = true;
                continue;
            }
            if direct_branch(i) {
                pushed = 0;
                pc = i.near_branch32();
                if i.is_jmp_short_or_near() {
                    continue;
                }
                let condition = match i.code() {
                    Code::Jecxz_rel8_32 => b.bin(B::Eq, b.state.regs[1], 0u32.into()),
                    Code::Loop_rel8_32_ECX | Code::Loope_rel8_32_ECX | Code::Loopne_rel8_32_ECX => {
                        b.state.regs[1] = b.bin(B::Sub, b.state.regs[1], 1u32.into());
                        let more = b.bin(B::Ne, b.state.regs[1], 0u32.into());
                        if i.code() == Code::Loop_rel8_32_ECX {
                            more
                        } else {
                            let test = b.condition(i.condition_code())?;
                            b.bin(B::And, more, test)
                        }
                    }
                    _ => b.condition(i.condition_code())?,
                };
                if cx.profile.analysis.branch_joins
                    && jump_destination(code, pc, cx) == jump_destination(code, i.next_ip32(), cx)
                {
                    pc = i.next_ip32();
                    continue;
                }
                if cx.profile.analysis.branch_joins
                    && depth < cx.profile.analysis.max_branch_depth
                    && let Some(join) = b.state.join(code, pc, i.next_ip32(), &path, depth, cx)
                {
                    break join.lower(condition, code, path, depth, cx)?;
                }
                let fallthrough = i.next_ip32();
                let (yes, no) = if cx.profile.analysis.branch_joins && join::returns(code, pc) {
                    (
                        b.state.block(code, pc, path.clone(), depth + 1, cx)?,
                        b.state.continuation(code, fallthrough, path, depth, cx)?,
                    )
                } else if cx.profile.analysis.branch_joins && join::returns(code, fallthrough) {
                    (
                        b.state.continuation(code, pc, path.clone(), depth, cx)?,
                        b.state.block(code, fallthrough, path, depth + 1, cx)?,
                    )
                } else {
                    (
                        b.state.block(code, pc, path.clone(), depth + 1, cx)?,
                        b.state.block(code, fallthrough, path, depth + 1, cx)?,
                    )
                };
                break Exit::Branch {
                    condition,
                    yes: Box::new(yes),
                    no: Box::new(no),
                };
            }
            if i.code() == Code::Jmp_rm32 {
                if let Some((target, sig)) = b.indirect_external(i, cx)? {
                    break b.external_tail(pc, target, sig, cx)?;
                }
                if cx.profile.analysis.jump_tables
                    && let Some(cases) = b.indexed_targets(i, &path, cx)
                {
                    break b.indexed_dispatch(i, &cases, code, path, depth, cx)?;
                }
                let target = b.operand(i, 0)?;
                let transfer = Builder {
                    state: b.state,
                    ops: vec![],
                }
                .tail_transfer(target, pc, cx)?;
                b.ops.extend(transfer.ops);
                break transfer.exit;
            }
            let before = b.state.regs[4];
            cx.mmx |= mmx::uses(i);
            b.discarded_fields(i, code, cx)?;
            let native = b.state.fp.native;
            b.state.fp.native |= discards_conditions(i, code, cx);
            b.instruction(i, &cx.profile.target)?;
            if i.code() == Code::Fnstsw_AX {
                b.state.fp.native = native;
            }
            b.state.trace_move(i);
            // Only a debugger continues past the last decoded instruction.
            // Give the host the next address instead of guessing.
            if i.mnemonic() == M::Int3 && !code.contains_key(&i.next_ip32()) {
                let transfer = Builder {
                    state: b.state,
                    ops: vec![],
                }
                .tail_transfer(i.next_ip32().into(), pc, cx)?;
                b.ops.extend(transfer.ops);
                break transfer.exit;
            }
            receiver_at = (matches!(i.mnemonic(), M::Mov | M::Lea)
                && i.op0_register() == Register::ECX
                && matches!(i.op1_kind(), OpKind::Register | OpKind::Memory))
            .then(|| i.next_ip32());
            if b.state.saves(i, cx.pops) {
                b.state.waiting = 0;
            } else if i.mnemonic() == M::Push {
                b.state.waiting = b.state.waiting.saturating_add(4);
            } else if b.state.regs[4] != before {
                b.state.waiting = 0;
            }
            if cx.blocks && machine::saves_register(i, &b.state) {
                pushed = 0;
            } else if i.mnemonic() == M::Push {
                if pushed == 0 {
                    push_start = pc;
                }
                pushed = pushed.saturating_add(4);
            } else if b.state.regs[4] != before {
                pushed = 0;
            }
            if i.mnemonic() == M::Cmp
                && cx.profile.analysis.jump_tables
                && let Some(image) = cx.image
                && let Some(table) = super::calls::switch::table(image, i, &mut cx.budget)
            {
                break b.dispatch(table, code, path, depth, cx)?;
            }
            pc = i.next_ip32();
            // The kernel resumes after the INT3 that follows INT 2Dh. The walk that
            // found this code stopped there.
            if i.mnemonic() == M::Int
                && i.immediate8() == 0x2d
                && let Some(trap) = cx.fetch(code, pc).filter(|i| i.mnemonic() == M::Int3)
            {
                pc = trap.next_ip32();
                cx.in_case = true;
            }
        };
        cx.leave_level();
        Ok(Block { ops: b.ops, exit })
    }
}

// A direct call can also target a single absolute import jump thunk.
pub(super) fn import_slot(i: &Instruction, code: &BTreeMap<u32, Instruction>) -> Option<u32> {
    let op = match i.code() {
        Code::Call_rm32 => i,
        Code::Call_rel32_32 => {
            let j = code.get(&i.near_branch32())?;
            if j.code() != Code::Jmp_rm32
                || j.has_segment_prefix()
                || j.has_lock_prefix()
                || j.has_rep_prefix()
                || j.has_repne_prefix()
            {
                return None;
            }
            j
        }
        _ => return None,
    };
    (op.op0_kind() == OpKind::Memory
        && op.memory_base() == Register::None
        && op.memory_index() == Register::None
        && op.memory_displ_size() == 4)
        .then(|| op.memory_displacement32())
}

#[derive(Clone, Copy)]
enum Place {
    Reg { index: usize, ty: Type, shift: u32 },
    Mem { address: Value, ty: Type },
}

impl Place {
    fn ty(self) -> Type {
        match self {
            Self::Reg { ty, .. } | Self::Mem { ty, .. } => ty,
        }
    }
}

fn width(bytes: usize) -> Result<Type> {
    match bytes {
        1 => Ok(Type::U8),
        2 => Ok(Type::U16),
        4 => Ok(Type::U32),
        _ => Err("unsupported operand width"),
    }
}

pub(super) fn index(r: Register) -> Result<usize> {
    match r.full_register32() {
        Register::EAX => Ok(0),
        Register::ECX => Ok(1),
        Register::EDX => Ok(2),
        Register::EBX => Ok(3),
        Register::ESP => Ok(4),
        Register::EBP => Ok(5),
        Register::ESI => Ok(6),
        Register::EDI => Ok(7),
        _ => Err("unsupported register"),
    }
}

// Save the operands, not the register names. A later MOV or SETcc can
// overwrite a source without invalidating the comparison.
#[derive(Clone, Copy)]
enum Flags {
    Integer(IntegerFlags),
    Increment(IntegerFlags, Value),
    Float(Value, Value),
    X87Status(Value, Value),
    Computed(carry::Computed),
    Multiply(Value),
    Carry(bool),
    // BSF and BSR define ZF only. BT defines CF only.
    Zero(Value),
    Bit(Value),
    // SAHF from an ordinary AH.
    Low(Value),
    /// CF, PF, ZF, SF and OF as separate values. None is undefined.
    Bits([Option<Value>; 5]),
    /// The whole register, from POPFD.
    Word(Value),
}

/// The arithmetic flags of the flags register, without AF.
const ARITHMETIC: [(C, u32); 5] = [
    (C::b, 0x1),
    (C::p, 0x4),
    (C::e, 0x40),
    (C::s, 0x80),
    (C::o, 0x800),
];

#[derive(Clone, Copy)]
struct IntegerFlags {
    op: B,
    left: Value,
    right: Value,
    result: Value,
    ty: Type,
    preserves_carry: bool,
}

struct Builder {
    state: State,
    ops: Vec<Op>,
}

impl Builder {
    fn external_tail(
        &mut self,
        pc: u32,
        target: u32,
        sig: &super::externals::Signature,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        cx.external_boundary(pc, target, sig)?;
        // A tail transfer keeps the caller's return address in place.
        let sp = self.bin(B::Add, self.state.regs[4], 4u32.into());
        let arguments = self.external_arguments(sig, sp, pc)?;
        if cx.profile.target.result == profile::ResultRegisters::EaxEdx {
            return Err("unavailable EDX result after external call");
        }
        let fp = self.state.fp.results(cx.fp_contract.1)?;
        let exit = cx.finish(self.state, Some(sig.cleanup() as u16), fp)?;
        Ok(Exit::Call {
            target: target.into(),
            arguments,
            next: Box::new(Block { ops: vec![], exit }),
        })
    }

    fn indirect_external<'a>(
        &self,
        i: &Instruction,
        cx: &mut Context<'a>,
    ) -> Result<Option<(u32, &'a super::externals::Signature)>> {
        if cx.slots.is_none_or(BTreeMap::is_empty) {
            return Ok(None);
        }
        let cell = match i.op0_kind() {
            OpKind::Register => {
                match self.state.regs[index(i.op0_register())?] {
                    Value::Literal(Type::U32, target) => {
                        let target = target as u32;
                        return Ok(cx.external_entry(target).map(|sig| (target, sig)));
                    }
                    Value::Slot(slot) => {
                        let defs = self.ops.iter().filter(|op| op.produces_value());
                        match self.state.next.checked_sub(slot + 1).and_then(|n| defs.rev().nth(n)) {
                            Some(Op::Load { address: Value::Literal(Type::U32, address), ty: Type::U32 }) => *address as u32,
                            _ => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                }
            }
            OpKind::Memory if i.memory_base() == Register::None
                && i.memory_index() == Register::None && i.memory_displ_size() == 4 =>
            {
                i.memory_displacement32()
            }
            _ => return Ok(None),
        };
        let overlap = cell.saturating_sub(3)..=cell.saturating_add(3);
        if cx.slots.is_some_and(|slots| {
            slots.range(overlap.clone()).any(|(_, sig)| sig.entry.is_none())
        }) {
            return Ok(None);
        }
        let Some((target, section)) = cx.image.and_then(|image| {
            let section = image.section(cell)?;
            let offset = (cell - section.base) as usize;
            let bytes = section.bytes.get(offset..offset + 4)?.try_into().ok()?;
            Some((u32::from_le_bytes(bytes), section))
        }) else {
            return Ok(None);
        };
        let Some(sig) = cx.external_entry(target) else {
            return Ok(None);
        };
        let fixed = !section.writable && cx.image.is_some_and(|image| {
            image.imports().is_ok_and(|slots| {
                slots.range(overlap).next().is_none()
            })
        });
        if !fixed {
            return cx.refuse_external(target, "cannot prove indirect target of declared external");
        }
        Ok(Some((target, sig)))
    }

    /// Arguments start at `sp`, immediately above the return address.
    fn external_arguments(
        &mut self,
        sig: &super::externals::Signature,
        sp: Value,
        pc: u32,
    ) -> Result<Vec<Value>> {
        self.state.fp.balanced()?;
        if self.state.direction != Direction::Forward {
            return Err("external call requires forward direction");
        }
        let mut arguments = Vec::with_capacity(sig.argc());
        for n in 0..sig.registers() {
            if self.state.volatile & (2 << n) != 0 {
                return Err("unavailable register input after external call");
            }
            arguments.push(self.state.regs[1 + n]);
        }
        for n in 0..sig.argc() - sig.registers() {
            let address = self.bin(B::Add, sp, (4 * n as u32).into());
            arguments.push(self.emit(Op::Load {
                address,
                ty: Type::U32,
            }));
        }
        self.state.flags = None;
        self.state.status_ax = None;
        self.state.clobber(pc);
        self.state.fp.comparison = None;
        self.state.fp.native = false;
        self.state.fp_call = pc;
        self.state.volatile = 6;
        self.state.regs[0] = Value::Slot(self.state.next);
        self.state.next += 1;
        Ok(arguments)
    }

    fn push_continuation(&mut self, i: &Instruction) -> (Value, Value) {
        let sp = self.state.regs[4];
        let address = self.bin(B::Sub, sp, 4u32.into());
        self.ops.push(Op::Store {
            address,
            value: i.next_ip32().into(),
        });
        (sp, address)
    }

    fn emit(&mut self, op: Op) -> Value {
        debug_assert!(op.produces_value());
        let v = Value::Slot(self.state.next);
        self.state.next += 1;
        self.ops.push(op);
        v
    }

    fn bin(&mut self, op: B, a: Value, b: Value) -> Value {
        self.emit(Op::Binary(op, a, b))
    }

    fn address(&mut self, i: &Instruction) -> Result<Value> {
        let base = i.memory_base();
        let idx = i.memory_index();
        if i.memory_displ_size() == 2
            || (base != Register::None && !base.is_gpr32())
            || (idx != Register::None && !idx.is_gpr32())
        {
            return Err("unsupported address size");
        }
        let mut address = if base == Register::None {
            None
        } else {
            Some(self.state.regs[index(base)?])
        };
        if idx != Register::None {
            let mut term = self.state.regs[index(idx)?];
            let scale = i.memory_index_scale();
            if scale != 1 {
                term = self.bin(B::Mul, term, scale.into());
            }
            address = Some(match address {
                Some(base) => self.bin(B::Add, base, term),
                None => term,
            });
        }
        let disp = i.memory_displacement32();
        let offset = match address {
            None => disp.into(),
            Some(a) if disp == 0 => a,
            Some(a) => self.bin(B::Add, a, disp.into()),
        };
        // LEA calculates only the effective offset, even with an override.
        if i.mnemonic() == M::Lea {
            return Ok(offset);
        }
        let base = match i.segment_prefix() {
            Register::FS => self.state.segment_bases[0],
            Register::GS => self.state.segment_bases[1],
            _ => return Ok(offset),
        };
        Ok(self.bin(B::Add, base.ok_or("unknown segment base")?, offset))
    }

    fn place(&mut self, i: &Instruction, n: u32) -> Result<Place> {
        match i.op_kind(n) {
            OpKind::Register => {
                let r = i.op_register(n);
                let high = matches!(r, Register::AH | Register::BH | Register::CH | Register::DH);
                Ok(Place::Reg {
                    index: index(r)?,
                    ty: width(r.size())?,
                    shift: if high { 8 } else { 0 },
                })
            }
            OpKind::Memory => Ok(Place::Mem {
                address: self.address(i)?,
                ty: width(i.memory_size().size())?,
            }),
            _ => Err("expected register or memory"),
        }
    }

    fn read(&mut self, src: Place) -> Value {
        match src {
            Place::Mem { address, ty } => self.emit(Op::Load { address, ty }),
            Place::Reg { index, ty, shift } => {
                let mut value = self.state.regs[index];
                if shift != 0 {
                    value = self.bin(B::Shr, value, shift.into());
                }
                if ty == Type::U32 {
                    value
                } else {
                    self.emit(Op::Cast(Cast::Truncate, value, ty))
                }
            }
        }
    }

    fn operand(&mut self, i: &Instruction, n: u32) -> Result<Value> {
        use OpKind::*;
        Ok(match i.op_kind(n) {
            Immediate8 => Value::Literal(Type::U8, i.immediate8().into()),
            Immediate16 => Value::Literal(Type::U16, i.immediate16().into()),
            Immediate32 => i.immediate32().into(),
            Immediate8to16 => Value::Literal(Type::U16, i.immediate8to16() as u16 as u64),
            Immediate8to32 => (i.immediate8to32() as u32).into(),
            _ => {
                let src = self.place(i, n)?;
                self.read(src)
            }
        })
    }

    fn write(&mut self, dst: Place, value: Value) {
        match dst {
            Place::Mem { address, .. } => self.ops.push(Op::Store { address, value }),
            Place::Reg {
                index,
                ty: Type::U32,
                ..
            } => self.state.regs[index] = value,
            Place::Reg { index, ty, shift } => {
                let mask = ((1u32 << ty.bits()) - 1) << shift;
                let old = self.bin(B::And, self.state.regs[index], (!mask).into());
                let mut part = self.emit(Op::Cast(Cast::ZeroExtend, value, Type::U32));
                if shift != 0 {
                    part = self.bin(B::Shl, part, shift.into());
                }
                self.state.regs[index] = self.bin(B::Or, old, part);
            }
        }
    }

    fn overflow(&mut self, f: IntegerFlags) -> Value {
        // Overflow flips the sign of the left operand, with equal operand
        // signs for ADD or different operand signs for SUB.
        if !matches!(f.op, B::Add | B::Sub) {
            return Value::Literal(Type::Bool, 0);
        }
        let changed = self.bin(B::Xor, f.left, f.result);
        let other = if f.op == B::Add { f.result } else { f.left };
        let signs = self.bin(B::Xor, f.right, other);
        let bits = self.bin(B::And, changed, signs);
        self.bin(B::Slt, bits, Value::Literal(f.ty, 0))
    }

    fn condition(&mut self, cc: C) -> Result<Value> {
        let f = match self.state.flags.ok_or("unknown condition flags")? {
            Flags::Increment(f, carry) if matches!(cc, C::b | C::ae | C::be | C::a) => {
                return Ok(self.increment_condition(f, carry, cc));
            }
            Flags::Integer(f) | Flags::Increment(f, _) => f,
            Flags::Float(a, b) => return self.float_condition(cc, a, b),
            Flags::Computed(f) => return f.condition(self, cc),
            Flags::Bits(f) => return self.bits_condition(f, cc),
            Flags::Word(word) => {
                let bits = ARITHMETIC.map(|(_, mask)| {
                    let bit = self.bin(B::And, word, mask.into());
                    Some(self.bin(B::Ne, bit, 0u32.into()))
                });
                return self.bits_condition(bits, cc);
            }
            Flags::X87Status(a, b) => {
                // SAHF copies C0, C2 and C3 into CF, PF and ZF. SF and
                // the previous OF are outside the status projection.
                return match cc {
                    C::a | C::ae | C::b | C::be | C::e | C::ne | C::p | C::np => {
                        self.float_condition(cc, a, b)
                    }
                    _ => Err("unknown x87 status flags"),
                };
            }
            Flags::Multiply(overflow) => {
                return match cc {
                    C::o | C::b => Ok(overflow),
                    C::no | C::ae => Ok(self.emit(Op::Unary(Unary::Not, overflow))),
                    _ => Err("undefined multiply flags"),
                };
            }
            Flags::Zero(set) | Flags::Bit(set) => {
                let zero = matches!(self.state.flags, Some(Flags::Zero(_)));
                return match (cc, zero) {
                    (C::e, true) | (C::b, false) => Ok(set),
                    (C::ne, true) | (C::ae, false) => Ok(self.emit(Op::Unary(Unary::Not, set))),
                    _ => Err("undefined bit test flags"),
                };
            }
            Flags::Low(bits) => {
                let (mask, set) = match cc {
                    C::b => (1, true),
                    C::ae => (1, false),
                    C::e => (0x40, true),
                    C::ne => (0x40, false),
                    C::be => (0x41, true),
                    C::a => (0x41, false),
                    C::p => (4, true),
                    C::np => (4, false),
                    C::s => (0x80, true),
                    C::ns => (0x80, false),
                    _ => return Err("unknown condition flags"),
                };
                let bits = self.bin(B::And, bits, Value::Literal(Type::U8, mask));
                let op = if set { B::Ne } else { B::Eq };
                return Ok(self.bin(op, bits, Value::Literal(Type::U8, 0)));
            }
            Flags::Carry(carry) => {
                return match cc {
                    C::b | C::ae => {
                        Ok(Value::Literal(Type::Bool, u64::from(carry == (cc == C::b))))
                    }
                    _ => Err("unknown condition flags"),
                };
            }
        };
        let (a, b, result) = (f.left, f.right, f.result);
        let zero = Value::Literal(f.ty, 0);
        // SUB/CMP compare the original operands. Logical ops clear CF and OF
        // and therefore compare their result with zero.
        let (x, y) = if f.op == B::Sub {
            (a, b)
        } else {
            (result, zero)
        };
        let value = match cc {
            C::e => self.bin(B::Eq, x, y),
            C::ne => self.bin(B::Ne, x, y),
            C::s => self.bin(B::Slt, result, zero),
            C::ns => self.bin(B::Sle, zero, result),
            C::o => self.overflow(f),
            C::no => {
                let of = self.overflow(f);
                self.emit(Op::Unary(Unary::Not, of))
            }
            C::p | C::np => {
                let parity = self.emit(Op::Unary(Unary::EvenParity8, result));
                if cc == C::p {
                    parity
                } else {
                    self.emit(Op::Unary(Unary::Not, parity))
                }
            }
            C::b | C::ae | C::be | C::a if f.preserves_carry => {
                return Err("carry inherited from earlier instruction");
            }
            C::b | C::ae | C::be | C::a if f.op == B::Add => {
                // Addition wraps below its first operand iff CF is set.
                let carry = self.bin(B::Ult, result, a);
                let test = if matches!(cc, C::be | C::a) {
                    let z = self.bin(B::Eq, result, zero);
                    self.bin(B::Or, carry, z)
                } else {
                    carry
                };
                if matches!(cc, C::ae | C::a) {
                    self.emit(Op::Unary(Unary::Not, test))
                } else {
                    test
                }
            }
            C::b => self.bin(B::Ult, x, y),
            C::ae => self.bin(B::Ule, y, x),
            C::be => self.bin(B::Ule, x, y),
            C::a => self.bin(B::Ult, y, x),
            C::l | C::ge | C::le | C::g if f.op == B::Add => {
                let sign = self.bin(B::Slt, result, zero);
                let of = self.overflow(f);
                let less = self.bin(B::Xor, sign, of);
                let test = if matches!(cc, C::le | C::g) {
                    let z = self.bin(B::Eq, result, zero);
                    self.bin(B::Or, less, z)
                } else {
                    less
                };
                if matches!(cc, C::ge | C::g) {
                    self.emit(Op::Unary(Unary::Not, test))
                } else {
                    test
                }
            }
            C::l => self.bin(B::Slt, x, y),
            C::ge => self.bin(B::Sle, y, x),
            C::le => self.bin(B::Sle, x, y),
            C::g => self.bin(B::Slt, y, x),
            _ => return Err("unsupported condition"),
        };
        Ok(value)
    }

    fn instruction(&mut self, i: &Instruction, target: &Target) -> Result<()> {
        let m = i.mnemonic();
        if i.has_lock_prefix() || (m == M::Xchg && (0..2).any(|n| i.op_kind(n) == OpKind::Memory)) {
            return self.locked(i);
        }
        match m {
            // PREFETCHh is an ignorable cache hint. A guest memory read would
            // introduce faults and device effects.
            M::Nop | M::Prefetchnta | M::Prefetcht0 | M::Prefetcht1 | M::Prefetcht2 => {}
            M::Xadd | M::Cmpxchg => self.exchange(i)?,
            M::Rdtsc => self.timestamp(),
            M::Int3 => self.effect(crate::ir::Intrinsic::Breakpoint, &[i.ip32().into()]),
            M::In | M::Out => self.port(i)?,
            M::Sti | M::Cli => {
                self.effect(crate::ir::Intrinsic::SetInterrupts(m == M::Sti), &[]);
            }
            M::Wbinvd => self.effect(crate::ir::Intrinsic::FlushCaches, &[]),
            M::Cpuid => self.identify(),
            M::Pushfd => {
                let word = self.flags_register()?;
                self.push_word(word);
            }
            M::Popfd => {
                if self.state.direction != Direction::Forward {
                    return Err("unsupported instruction");
                }
                let word = self.pop(self.state.regs[4]);
                self.effect(crate::ir::Intrinsic::WriteFlags, &[word]);
                self.state.flags = Some(Flags::Word(word));
            }
            M::Xlatb if !i.has_segment_prefix() => {
                let al = Place::Reg {
                    index: 0,
                    ty: Type::U8,
                    shift: 0,
                };
                let offset = self.read(al);
                let offset = self.emit(Op::Cast(Cast::ZeroExtend, offset, Type::U32));
                let address = self.bin(B::Add, self.state.regs[3], offset);
                let ty = Type::U8;
                let value = self.emit(Op::Load { address, ty });
                self.write(al, value);
            }
            M::Sgdt => self.descriptor_table(i)?,
            M::Int => {
                let operands = [0, 1, 2].map(|r| self.state.regs[r]);
                let kind = crate::ir::Intrinsic::Interrupt(i.immediate8());
                self.state.regs[0] = self.intrinsic(kind, &operands);
                self.state.flags = None;
            }
            M::Bsf | M::Bsr => self.bit_scan(i)?,
            M::Bt | M::Bts | M::Btr | M::Btc => self.bit_test(i)?,
            M::Stmxcsr | M::Ldmxcsr => {
                let word = self.place(i, 0)?;
                if m == M::Stmxcsr {
                    let value = self.intrinsic(crate::ir::Intrinsic::ReadMxcsr, &[]);
                    self.write(word, value);
                } else {
                    let value = self.read(word);
                    self.effect(crate::ir::Intrinsic::WriteMxcsr, &[value]);
                }
            }
            M::Lodsb | M::Lodsw | M::Lodsd => self.load_string(i)?,
            M::Div | M::Idiv => self.divide(i)?,
            M::Sfence => self.ops.push(Op::StoreFence),
            M::Lahf => {
                // Floating comparisons clear SF and AF. Bit one is fixed.
                let Some(Flags::Float(a, b)) = self.state.flags else {
                    return Err("unknown LAHF flags");
                };
                let flags = self.comparison_bits(a, b);
                let ah = self.bin(B::Or, flags, Value::Literal(Type::U8, 2));
                self.write(
                    Place::Reg {
                        index: 0,
                        ty: Type::U8,
                        shift: 8,
                    },
                    ah,
                );
            }
            M::Sahf => {
                self.state.flags = Some(if let Some((a, b)) = self.state.status_ax {
                    Flags::X87Status(a, b)
                } else {
                    Flags::Low(self.read(Place::Reg {
                        index: 0,
                        ty: Type::U8,
                        shift: 8,
                    }))
                });
            }
            M::Clc | M::Stc => self.state.flags = Some(Flags::Carry(m == M::Stc)),
            M::Cld => self.state.direction = Direction::Forward,
            M::Std => self.state.direction = Direction::Backward,
            M::Movmskps => self.movmskps(i)?,
            _ if mmx::uses(i) => self.mmx(i, target.sse)?,
            M::Movaps
            | M::Movups
            | M::Movhps
            | M::Movlps
            | M::Movhlps
            | M::Movlhps
            | M::Xorps
            | M::Andps
            | M::Andnps
            | M::Orps
            | M::Shufps
            | M::Unpcklps
            | M::Unpckhps
            | M::Addps
            | M::Subps
            | M::Mulps
            | M::Divps
            | M::Sqrtps
            | M::Rcpps
            | M::Rsqrtps
            | M::Cmpps
            | M::Minps
            | M::Maxps => self.packed(i, target.sse)?,
            M::Movss
            | M::Cvtsi2ss
            | M::Cvttss2si
            | M::Comiss
            | M::Ucomiss
            | M::Cmpss
            | M::Minss
            | M::Maxss
            | M::Addss
            | M::Subss
            | M::Mulss
            | M::Divss
            | M::Rcpss
            | M::Rsqrtss
            | M::Sqrtss => self.scalar(i, target.sse)?,
            M::Pushad => {
                // Snapshot all eight registers before the first decrement.
                // The fifth word is the incoming ESP.
                for value in self.state.regs {
                    self.push_word(value);
                }
            }
            M::Popad => {
                for reg in (0..8).rev() {
                    let address = self.state.regs[4];
                    if reg == 4 {
                        // Skip the saved ESP slot without a memory access.
                        self.state.regs[4] = self.bin(B::Add, address, 4u32.into());
                    } else {
                        self.state.regs[reg] = self.pop(address);
                    }
                }
            }
            M::Push
                if matches!(
                    i.code(),
                    Code::Push_r32 | Code::Push_rm32 | Code::Pushd_imm32 | Code::Pushd_imm8
                ) =>
            {
                let value = self.operand(i, 0)?;
                self.push_word(value);
            }
            M::Pop if matches!(i.code(), Code::Pop_r32 | Code::Pop_rm32) => {
                // POP [esp + n] addresses its destination after advancing
                // ESP. Even an alias of the source must perform the store.
                let value = self.pop(self.state.regs[4]);
                let dst = self.place(i, 0)?;
                self.write(dst, value);
            }
            M::Leave if i.code() == Code::Leaved => {
                self.state.regs[5] = self.pop(self.state.regs[5]);
            }
            M::Mov | M::Movsx | M::Movzx | M::Lea => {
                let dst = self.place(i, 0)?;
                let value = match m {
                    M::Lea if dst.ty() == Type::U32 => self.address(i)?,
                    M::Lea => return Err("unsupported LEA width"),
                    M::Mov => self.operand(i, 1)?,
                    _ => {
                        let src = self.operand(i, 1)?;
                        let cast = if m == M::Movsx {
                            Cast::SignExtend
                        } else {
                            Cast::ZeroExtend
                        };
                        self.emit(Op::Cast(cast, src, dst.ty()))
                    }
                };
                self.write(dst, value);
            }
            M::Seta
            | M::Setae
            | M::Setb
            | M::Setbe
            | M::Sete
            | M::Setg
            | M::Setge
            | M::Setl
            | M::Setle
            | M::Setne
            | M::Setnp
            | M::Setns
            | M::Setp
            | M::Sets
            | M::Seto
            | M::Setno => {
                let dst = self.place(i, 0)?;
                let cond = self.condition(i.condition_code())?;
                let value = self.emit(Op::Cast(Cast::ZeroExtend, cond, Type::U8));
                self.write(dst, value);
            }
            M::Cmova
            | M::Cmovae
            | M::Cmovb
            | M::Cmovbe
            | M::Cmove
            | M::Cmovg
            | M::Cmovge
            | M::Cmovl
            | M::Cmovle
            | M::Cmovne
            | M::Cmovno
            | M::Cmovnp
            | M::Cmovns
            | M::Cmovo
            | M::Cmovp
            | M::Cmovs => {
                // CMOV fetches a memory source even when the condition is false.
                let dst = self.place(i, 0)?;
                let condition = self.condition(i.condition_code())?;
                let yes = self.operand(i, 1)?;
                let no = self.read(dst);
                let value = self.emit(Op::Select { condition, yes, no });
                self.write(dst, value);
            }
            M::Not | M::Bswap => {
                let dst = self.place(i, 0)?;
                if m == M::Bswap && dst.ty() != Type::U32 {
                    return Err("unsupported byte swap");
                }
                let src = self.read(dst);
                let op = if m == M::Not {
                    Unary::Not
                } else {
                    Unary::SwapBytes
                };
                let result = self.emit(Op::Unary(op, src));
                self.write(dst, result);
            }
            M::Cdq => {
                self.state.regs[2] = self.bin(B::Sar, self.state.regs[0], 31u32.into());
            }
            M::Cwde => {
                let ax = self.read(Place::Reg {
                    index: 0,
                    ty: Type::U16,
                    shift: 0,
                });
                self.state.regs[0] = self.emit(Op::Cast(Cast::SignExtend, ax, Type::U32));
            }
            M::Xchg if i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register => {
                let left = self.place(i, 0)?;
                let right = self.place(i, 1)?;
                let a = self.read(left);
                let b = self.read(right);
                self.write(left, b);
                self.write(right, a);
            }
            M::Adc | M::Sbb => self.with_carry(i)?,
            M::Mul | M::Imul => self.multiply(i)?,
            M::Test if self.state.status_ax.is_some() && x87::status_mask(i).is_some() => {
                self.test_status(i)?;
            }
            M::Shl
            | M::Sal
            | M::Shr
            | M::Sar
            | M::Rol
            | M::Ror
            | M::Shld
            | M::Shrd
            | M::Rcl
            | M::Rcr => self.shift(i)?,
            M::Add
            | M::Sub
            | M::And
            | M::Or
            | M::Xor
            | M::Cmp
            | M::Test
            | M::Inc
            | M::Dec
            | M::Neg => {
                let dst = self.place(i, 0)?;
                let ty = dst.ty();
                let src = self.read(dst);
                let (left, right) = match m {
                    M::Inc | M::Dec => (src, Value::Literal(ty, 1)),
                    M::Neg => (Value::Literal(ty, 0), src),
                    _ => (src, self.operand(i, 1)?),
                };
                let op = match m {
                    M::Add | M::Inc => B::Add,
                    M::And | M::Test => B::And,
                    M::Xor => B::Xor,
                    M::Or => B::Or,
                    _ => B::Sub,
                };
                let result = self.bin(op, left, right);
                if matches!(m, M::Inc | M::Dec) {
                    self.step_flags(op, left, right, result, ty);
                } else {
                    self.integer_flags(op, left, right, result, ty);
                }
                if !matches!(m, M::Cmp | M::Test) {
                    self.write(dst, result);
                }
            }
            _ => self.x87(i, target.x87)?,
        }
        Ok(())
    }

    fn multiply(&mut self, i: &Instruction) -> Result<()> {
        let pair = i.op_count() == 1;
        let operand = self.place(i, 0)?;
        let ty = operand.ty();
        let wide = match ty {
            Type::U8 => Type::U16,
            Type::U16 => Type::U32,
            Type::U32 => Type::U64,
            _ => return Err("unsupported multiply width"),
        };
        let reg = |index| Place::Reg {
            index,
            ty,
            shift: 0,
        };
        let dst = if pair { reg(0) } else { operand };
        let left = if pair {
            self.read(dst)
        } else {
            self.operand(i, i.op_count() - 2)?
        };
        let right = if pair {
            self.read(operand)
        } else {
            self.operand(i, i.op_count() - 1)?
        };
        let extend = if i.mnemonic() == M::Imul {
            Cast::SignExtend
        } else {
            Cast::ZeroExtend
        };
        let a = self.emit(Op::Cast(extend, left, wide));
        let b = self.emit(Op::Cast(extend, right, wide));
        let product = self.bin(B::Mul, a, b);
        let low = if pair {
            self.emit(Op::Cast(Cast::Truncate, product, ty))
        } else {
            // Keep the compact multiply when the caller ignores CF and OF.
            self.bin(B::Mul, left, right)
        };
        // CF and OF are both clear iff the low half extends to the full product.
        let restored = self.emit(Op::Cast(extend, low, wide));
        self.state.flags = Some(Flags::Multiply(self.bin(B::Ne, product, restored)));
        if pair && ty == Type::U8 {
            self.write(
                Place::Reg {
                    index: 0,
                    ty: Type::U16,
                    shift: 0,
                },
                product,
            );
        } else {
            self.write(dst, low);
            if pair {
                let shifted = self.bin(B::Shr, product, ty.bits().into());
                let high = self.emit(Op::Cast(Cast::Truncate, shifted, ty));
                self.write(reg(2), high);
            }
        }
        Ok(())
    }

    fn push_word(&mut self, value: Value) {
        let address = self.bin(B::Sub, self.state.regs[4], 4u32.into());
        self.ops.push(Op::Store { address, value });
        self.state.regs[4] = address;
    }

    fn pop(&mut self, address: Value) -> Value {
        let value = self.emit(Op::Load {
            address,
            ty: Type::U32,
        });
        self.state.regs[4] = self.bin(B::Add, address, 4u32.into());
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::StackLayout;
    use Value::{Literal, Slot};
    use iced_x86::{Decoder, DecoderOptions};

    const LAYOUT: StackLayout = StackLayout {
        pointer: 4,
        first_argument: 4,
        argument_stride: 4,
    };

    fn lower(bytes: &[u8]) -> Result<Function> {
        let mut decoder = Decoder::with_ip(32, bytes, 0x1000, DecoderOptions::NONE);
        let mut code = BTreeMap::new();
        while decoder.can_decode() {
            let ins = decoder.decode();
            code.insert(ins.ip32(), ins);
        }
        lift(
            0x1000,
            &code,
            &mut Context::new(&BTreeMap::new(), PRIMARY, &Profile::default()),
        )
    }

    #[test]
    fn indexed_lookup_and_store() {
        let f = lower(&[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x0d, 0x78, 0x56, 0x34, 0x12, // mov ecx,[12345678h]
            0x8b, 0x51, 0x44, // mov edx,[ecx+44h]
            0x25, 0xff, 0xff, 0, 0, // and eax,0ffffh
            0x8d, 0x04, 0x40, // lea eax,[eax+eax*2]
            0x8b, 0x44, 0x82, 8, // mov eax,[edx+eax*4+8]
            0xc7, 0x40, 0x20, 0xff, 0xff, 0xff, 0xff, // mov dword [eax+20h],-1
            0xc3,
        ])
        .unwrap();
        let rust = f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(rust.used_inputs, [4]);
        assert!(rust.reads_memory && rust.writes_memory);
        let ops = &f.body.ops;
        assert_eq!(ops[0], Op::Binary(B::Add, Slot(4), 4u32.into()));
        assert_eq!(
            ops[2],
            Op::Load {
                address: 0x12345678u32.into(),
                ty: Type::U32
            }
        );
        assert_eq!(
            ops.iter()
                .filter(|op| matches!(op, Op::Load { .. }))
                .count(),
            4
        );
        assert!(ops.contains(&Op::Binary(B::Mul, Slot(13), 2u32.into())));
        assert!(ops.contains(&Op::Binary(B::Mul, Slot(15), 4u32.into())));
        assert_eq!(
            ops.last(),
            Some(&Op::Store {
                address: Slot(20),
                value: u32::MAX.into()
            })
        );
        assert!(matches!(
            f.body.exit,
            Exit::ReturnWithStack {
                value: Slot(19),
                pointer: Slot(4)
            }
        ));
    }

    #[test]
    fn branches_compare_the_original_inputs_and_keep_loads_lazy() {
        for (opcode, op) in [(0x7c, B::Slt), (0x72, B::Ult)] {
            let f = lower(&[
                0x39, 0xc8, // cmp eax,ecx
                0x89, 0xd0, // mov eax,edx
                opcode, 3, // jl / jb to last ret
                0x8b, 0x00, 0xc3, 0xc3,
            ])
            .unwrap();
            f.compile_with_stack(LAYOUT).unwrap();
            let Exit::Branch { yes, no, condition } = f.body.exit else {
                panic!()
            };
            assert_eq!(condition, Slot(9));
            assert_eq!(f.body.ops[1], Op::Binary(op, Slot(0), Slot(1)));
            assert!(yes.ops.is_empty());
            assert_eq!(
                no.ops,
                [Op::Load {
                    address: Slot(2),
                    ty: Type::U32
                }]
            );
        }
    }

    #[test]
    fn setcc_updates_only_the_selected_byte() {
        let f = lower(&[
            0x66, 0x83, 0x38, 0xff, // cmp word [eax],-1
            0x0f, 0x94, 0xc4, // sete ah
            0xc3,
        ])
        .unwrap();
        f.compile_with_stack(LAYOUT).unwrap();
        let ops = &f.body.ops;
        assert!(ops.contains(&Op::Binary(B::Eq, Slot(8), Literal(Type::U16, 0xffff))));
        assert!(ops.contains(&Op::Binary(B::And, Slot(0), 0xffff00ffu32.into())));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Binary(B::Shl, _, Literal(Type::U32, 8))))
        );
    }

    #[test]
    fn stores_do_not_allocate_slots_and_stack_must_balance() {
        let f = lower(&[0x55, 0x89, 0xe5, 0x8b, 0x45, 8, 0xc9, 0xc3]).unwrap();
        f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(
            f.body.ops[3],
            Op::Load {
                address: Slot(9),
                ty: Type::U32
            }
        );
        let unbalanced = lower(&[0x55, 0xc3]).unwrap();
        assert!(unbalanced.compile_with_stack(LAYOUT).is_err());
        let cleanup = lower(&[0xc2, 0x10, 0x00]).unwrap();
        cleanup.compile_with_stack(LAYOUT).unwrap();
        assert!(matches!(
            cleanup.body.exit,
            Exit::ReturnWithStack {
                pointer: Slot(4),
                ..
            }
        ));
    }

    #[test]
    fn signed_and_unsigned_comparisons_cover_both_directions() {
        for (opcode, op, left, right) in [
            (0x72, B::Ult, 0, 1),
            (0x73, B::Ule, 1, 0),
            (0x76, B::Ule, 0, 1),
            (0x77, B::Ult, 1, 0),
            (0x7c, B::Slt, 0, 1),
            (0x7d, B::Sle, 1, 0),
            (0x7e, B::Sle, 0, 1),
            (0x7f, B::Slt, 1, 0),
        ] {
            let f = lower(&[0x39, 0xc8, opcode, 1, 0xc3, 0xc3]).unwrap();
            assert_eq!(f.body.ops[1], Op::Binary(op, Slot(left), Slot(right)));
        }
        // INC updates ZF but inherits CF, which is not an input.
        assert!(lower(&[0x40, 0x72, 0, 0xc3]).is_err());
        assert!(lower(&[0x40, 0x74, 0, 0xc3]).is_ok());
    }

    #[test]
    fn conditional_move_reads_its_source_unconditionally() {
        let f = lower(&[0x85, 0xc0, 0x0f, 0x45, 0x01, 0xc3]).unwrap();
        f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(
            f.body.ops[2],
            Op::Load {
                address: Slot(1),
                ty: Type::U32
            }
        );
        assert_eq!(
            f.body.ops[3],
            Op::Select {
                condition: Slot(9),
                yes: Slot(10),
                no: Slot(0)
            }
        );
    }

    #[test]
    fn converged_branches_keep_effects_and_avoid_expansion() {
        let mut bytes = vec![0x85, 0xc0];
        bytes.extend([0x74, 2, 0xeb, 0].repeat(40));
        bytes.extend([0x8b, 0x01, 0xc3]);
        let f = lower(&bytes).unwrap().compile_with_stack(LAYOUT).unwrap();
        assert_eq!(f.source.matches("read(").count(), 1);
        assert!(!f.source.contains("if "));
        // LOOP decrements ECX even when its destination is the next instruction.
        let f = lower(&[0xe2, 0, 0x89, 0xc8, 0xc3])
            .unwrap()
            .compile_with_stack(LAYOUT)
            .unwrap();
        assert!(f.source.contains("wrapping_sub"), "{}", f.source);
    }

    #[test]
    fn test_and_jumps_share_a_return_without_forming_a_cycle() {
        let f = lower(&[
            0x85, 0xc0, // test eax,eax
            0x74, 4, // jz ret
            0x31, 0xc0, // xor eax,eax
            0xeb, 0, // jmp ret
            0xc3,
        ])
        .unwrap();
        f.compile_with_stack(LAYOUT).unwrap();
        assert_eq!(f.body.ops[1], Op::Binary(B::Eq, Slot(8), 0u32.into()));
    }

    #[test]
    fn rejects_incomplete_paths_unknown_effects_and_excess_expansion() {
        for bytes in [
            &[0xeb, 0xfe][..],                  // loop
            &[0xe8, 0, 0, 0, 0, 0xc3],          // direct call
            &[0xff, 0xd0, 0xc3],                // indirect call
            &[0xff, 0xe0],                      // indirect jump
            &[0x74, 0, 0xc3],                   // unknown entry flags
            &[0x85, 0xc0, 0x74, 1, 0xc3],       // missing taken path
            &[0x85, 0xc0, 0x74, 1, 0xf4, 0xc3], // unsupported fallthrough
            &[0x64, 0xa4, 0xc3],                // implicit FS string source
            &[0x67, 0x8b, 0x00, 0xc3],          // 16-bit addressing
            &[0x66, 0xc3],                      // 16-bit return
        ] {
            assert!(lower(bytes).is_err(), "{bytes:x?}");
        }
        let mut long = vec![0x90; Profile::default().analysis.max_expanded_instructions];
        long.push(0xc3);
        assert_eq!(lower(&long).unwrap_err(), "expanded instruction limit");
        let mut nested = vec![0x85, 0xc0];
        // The untaken arm changes EAX, so these branches cannot collapse.
        nested.extend([0x74, 1, 0x40].repeat(Profile::default().analysis.max_branch_depth + 1));
        nested.push(0xc3);
        assert_eq!(lower(&nested).unwrap_err(), "branch nesting limit");
    }
}
