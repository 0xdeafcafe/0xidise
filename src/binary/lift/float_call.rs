//! Internal leaf helpers may pass values via x87, XMM or condition flags.
//! Keep those values in the caller's IR. No public floating point calling
//! convention or host implementation is assumed.
use super::*;

pub(super) fn inline(
    b: &mut Builder,
    call: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> bool {
    if call.code() != Code::Call_rel32_32
        || cx.profile.analysis.max_call_depth == 0
        || b.state.region.is_some()
        || b.state.volatile != 0
        || cx
            .host_sites
            .is_some_and(|sites| sites.contains_key(&call.ip32()))
    {
        return false;
    }
    let live = b.state.fp.balanced().is_err();
    let target = call.near_branch32();
    let linked = cx
        .callees
        .get(&target)
        .is_some_and(|abi| abi.fp_contract == (0, 0));
    let expected = cx.profile.target.direction;
    let recover = !live
        && linked
        && cx.abi.leaf_outputs
        && cx.bridge(call.ip32(), target).is_none()
        && (expected == Direction::Unknown || b.state.direction == expected);
    if !live && linked && !recover {
        return false;
    }
    let mut trial = Builder {
        state: b.state,
        ops: vec![],
    };
    let (sp, saved) = trial.push_continuation(call);
    trial.state.regs[4] = saved;
    let mut pc = call.near_branch32();
    let limit = if recover {
        cx.profile.analysis.max_leaf_instructions
    } else {
        32
    };
    for used in 1..=cx.budget.min(limit) {
        if cx.external_entry(pc).is_some() {
            return false;
        }
        let Some(i) = code.get(&pc) else {
            return false;
        };
        if i.ip32() != pc
            || i.code_size() != CodeSize::Code32
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
            || i.has_segment_prefix()
            || ControlChange::detect(i.mnemonic()).is_some()
        {
            return false;
        }
        if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) {
            if recover {
                trial.restore_stack_slot(saved);
            }
            // A linked helper must return balanced. An unlinked x87
            // producer is useful only when it leaves a value on the stack.
            let balanced = trial.state.fp.balanced().is_ok();
            if trial.state.regs[4] != saved || (!live && balanced != recover) {
                return false;
            }
            let cleanup = if i.code() == Code::Retnd {
                0
            } else {
                i.immediate16()
            };
            if cleanup != 0 && cx.profile.target.abi == profile::Abi::Cdecl {
                return false;
            }
            trial.state.regs[4] = if cleanup == 0 {
                sp
            } else {
                trial.bin(B::Add, sp, u32::from(cleanup).into())
            };
            // No implicit return read, as for a normal linked call.
            b.state = trial.state;
            b.ops.extend(trial.ops);
            cx.budget -= used;
            cx.abi.depth = cx.abi.depth.max(1);
            return true;
        }
        if i.flow_control() != iced_x86::FlowControl::Next
            || trial.state.check_volatile(i).is_err()
            || trial.instruction(i, &cx.profile.target).is_err()
        {
            return false;
        }
        pc = i.next_ip32();
    }
    false
}

pub(super) struct Arms {
    condition: Value,
    yes: Box<Block>,
    no: Box<Block>,
}

impl Arms {
    pub(super) fn join(self, next: Block) -> Exit {
        Exit::Join {
            condition: self.condition,
            yes: self.yes,
            no: self.no,
            next: Box::new(next),
        }
    }
}

// Turn the helper's private branch tree into yields for the caller. Each
// return must restore the exact ESP established by CALL. Internal arms
// have their own slot scopes, so a nested join forwards its own results.
fn yields(block: &mut Block, mut frame: crate::ir::Frame, mut next: usize) -> Option<()> {
    for &op in &block.ops {
        if op.produces_value() {
            frame.push(op);
            next += 1;
        }
    }
    block.exit = match std::mem::replace(&mut block.exit, Exit::Yield(vec![])) {
        Exit::ReturnMany {
            values,
            pointer: Some(esp),
        } if frame.offset(esp) == Some(0) && values.len() == RESULTS.len() => Exit::Yield(values),
        Exit::Branch {
            condition,
            mut yes,
            mut no,
        } => {
            yields(&mut yes, frame.clone(), next)?;
            yields(&mut no, frame, next)?;
            let forward = (next..next + RESULTS.len()).map(Value::Slot).collect();
            Arms { condition, yes, no }.join(Block {
                ops: vec![],
                exit: Exit::Yield(forward),
            })
        }
        _ => return None,
    };
    Some(())
}

pub(super) fn branched(
    b: &mut Builder,
    call: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Option<Arms> {
    if b.state.fp.balanced().is_ok()
        || call.code() != Code::Call_rel32_32
        || b.state.region.is_some()
        || b.state.volatile != 0
        || !cx.profile.analysis.branch_joins
        || cx.profile.analysis.max_call_depth == 0
    {
        return None;
    }
    // Reuse the normal decoder and effects. The trial cannot follow calls,
    // start a loop or infer a new ABI. Bound expansion even on failed trials.
    let mut profile = *cx.profile;
    profile.analysis.max_call_depth = 0;
    profile.analysis.stack_helpers = false;
    profile.analysis.branch_joins = false;
    profile.analysis.jump_tables = false;
    profile.analysis.max_branch_depth = profile.analysis.max_branch_depth.min(6);
    let empty = BTreeMap::new();
    let mut child = Context::new(&empty, [true; 7], &profile);
    child.slots = cx.slots;
    let limit = cx.budget.min(128);
    child.budget = limit;
    let mut trial = Builder {
        state: b.state,
        ops: vec![],
    };
    let (sp, saved) = trial.push_continuation(call);
    trial.state.regs[4] = saved;
    let Value::Slot(pointer) = saved else {
        return None;
    };
    let mut body = trial
        .state
        .block(code, call.near_branch32(), BTreeSet::new(), 0, &mut child)
        .ok()?;
    let cleanup = child.abi.cleanup?;
    let layout = crate::ir::StackLayout {
        pointer,
        ..super::super::STACK
    };
    let frame = crate::ir::Frame::at(layout, trial.state.next);
    yields(&mut body, frame, trial.state.next)?;
    let Exit::Join {
        condition, yes, no, ..
    } = body.exit
    else {
        return None;
    };
    let mut state = b.state;
    state.next = trial.state.next + body.ops.iter().filter(|op| op.produces_value()).count();
    for reg in RESULTS {
        state.regs[reg] = Value::Slot(state.next);
        state.next += 1;
    }
    state.regs[4] = sp;
    state.flags = None;
    state.xmm = [[None; 4]; VECTORS];
    state.fp = x87::Stack::default();
    state.direction = child.abi.direction;
    // Keep stack arithmetic outside the private arms. A nonzero cleanup
    // needs a continuation operation, so leave it to the ordinary ABI.
    if cleanup != 0 {
        return None;
    }
    cx.budget -= limit - child.budget;
    cx.abi.depth = cx.abi.depth.max(1);
    b.ops.extend(trial.ops);
    b.ops.extend(body.ops);
    b.state = state;
    Some(Arms { condition, yes, no })
}

/// A short helper being followed on the caller's own path. Each of its
/// returns goes on after the call, with flags and x87 values as they are.
#[derive(Clone, Copy)]
pub(super) struct Followed {
    target: u32,
    next: u32,
    /// ESP before the call and after it pushed the return address.
    outside: Value,
    inside: Value,
}

/// The whole helper, if it makes no calls and never jumps back.
fn body(code: &BTreeMap<u32, Instruction>, target: u32, cx: &Context<'_>) -> Option<BTreeSet<u32>> {
    let mut seen = BTreeSet::new();
    let mut work = vec![target];
    while let Some(pc) = work.pop() {
        if cx.external_entry(pc).is_some() {
            return None;
        }
        let i = code.get(&pc)?;
        if !seen.insert(pc) {
            continue;
        }
        if seen.len() > 32 {
            return None;
        }
        use iced_x86::FlowControl as F;
        match i.flow_control() {
            F::Return => continue,
            F::Next | F::ConditionalBranch | F::UnconditionalBranch => {}
            _ => return None,
        }
        if direct_branch(i) {
            if i.near_branch32() <= pc {
                return None;
            }
            work.push(i.near_branch32());
        }
        if i.flow_control() != F::UnconditionalBranch {
            work.push(i.next_ip32());
        }
    }
    Some(seen)
}

/// Whether the code after a call reads flags that only the callee can set.
fn wants_flags(code: &BTreeMap<u32, Instruction>, mut pc: u32) -> bool {
    for _ in 0..16 {
        let Some(i) = code.get(&pc) else { return false };
        if reads_flags(i) {
            return true;
        }
        if changes_flags(i) || i.flow_control() != iced_x86::FlowControl::Next {
            return false;
        }
        pc = i.next_ip32();
    }
    false
}

/// Continue inside a helper whose flags the caller tests. Says where.
pub(super) fn follow(
    b: &mut Builder,
    call: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    path: &BTreeSet<u32>,
    cx: &mut Context<'_>,
) -> Option<u32> {
    if cx.blocks
        || call.code() != Code::Call_rel32_32
        || cx.profile.analysis.max_call_depth == 0
        || cx.profile.analysis.max_leaf_instructions == 0
        || b.state.region.is_some()
        || b.state.volatile != 0
        || b.state.followed.is_some()
        || !wants_flags(code, call.next_ip32())
    {
        return None;
    }
    let target = call.near_branch32();
    if !body(code, target, cx)?.is_disjoint(path) {
        return None;
    }
    let (outside, inside) = b.push_continuation(call);
    b.state.regs[4] = inside;
    b.state.followed = Some(Followed {
        target,
        next: call.next_ip32(),
        outside,
        inside,
    });
    cx.abi.depth = cx.abi.depth.max(1);
    Some(target)
}

/// Leave the helper at one of its returns. Says where the caller continues.
pub(super) fn leave(
    b: &mut Builder,
    helper: Followed,
    cleanup: u16,
    code: &BTreeMap<u32, Instruction>,
    path: &mut BTreeSet<u32>,
    cx: &Context<'_>,
) -> Result<u32> {
    b.restore_stack_slot(helper.inside);
    if b.state.regs[4] != helper.inside {
        return Err("unknown condition flags");
    }
    b.state.regs[4] = if cleanup == 0 {
        helper.outside
    } else {
        b.bin(B::Add, helper.outside, u32::from(cleanup).into())
    };
    b.state.followed = None;
    // The caller can call it again.
    for pc in body(code, helper.target, cx).into_iter().flatten() {
        path.remove(&pc);
    }
    Ok(helper.next)
}
