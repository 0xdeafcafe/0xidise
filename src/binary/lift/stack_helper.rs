//! Some compiler prologues and epilogues relocate the caller's return
//! address. Their stack delta depends on the caller, so they cannot use a
//! standalone function ABI. Lower the decoded instructions in caller scope.
use super::*;

/// Follow constant displacements back to the slot written by CALL. The
/// register holding the return address must come from an actual word load.
fn from_continuation(ops: &[Op], saved: Value, value: Value) -> bool {
    let Value::Slot(base) = saved else {
        return false;
    };
    let values: Vec<_> = ops.iter().filter(|op| op.produces_value()).collect();
    let definition = |v| match v {
        Value::Slot(id) if id >= base => values.get(id - base).copied(),
        _ => None,
    };
    let Some(&Op::Load {
        mut address,
        ty: Type::U32,
    }) = definition(value)
    else {
        return false;
    };
    let mut offset = 0u32;
    while address != saved {
        match definition(address) {
            Some(&Op::Binary(op @ (B::Add | B::Sub), a, Value::Literal(Type::U32, n))) => {
                address = a;
                offset = if op == B::Add {
                    offset.wrapping_add(n as u32)
                } else {
                    offset.wrapping_sub(n as u32)
                };
            }
            _ => return false,
        }
    }
    offset == 0
}

pub(super) fn inline(
    b: &mut Builder,
    call: &Instruction,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Result<bool> {
    use Code::*;
    let mut pc = call.near_branch32();
    let mut adjusts = false;
    let mut body = Vec::new();
    loop {
        let Some(i) = code.get(&pc) else {
            return Ok(false);
        };
        if cx.external_entry(pc).is_some()
            || body.len() >= 32
            || i.ip32() != pc
            || i.code_size() != CodeSize::Code32
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
            || (i.has_segment_prefix()
                && (!matches!(i.segment_prefix(), Register::FS | Register::GS)
                    || !i.op_kinds().any(|op| op == OpKind::Memory)))
        {
            return Ok(false);
        }
        match i.code() {
            Retnd if adjusts => break,
            Leaved => adjusts = true,
            Sub_r32_rm32 | Sub_rm32_r32 if i.op0_register() == Register::ESP => adjusts = true,
            Push_r32 | Pushd_imm32 | Pushd_imm8 | Pop_r32 | Mov_EAX_moffs32 | Mov_moffs32_EAX
            | Mov_rm32_r32 | Mov_r32_rm32 | Mov_rm32_imm32 | Lea_r32_m | Nopd => {}
            _ => return Ok(false),
        }
        body.push(i);
        pc = i.next_ip32();
    }

    let mut trial = Builder {
        state: b.state,
        ops: vec![],
    };
    let (_, saved) = trial.push_continuation(call);
    trial.state.regs[4] = saved;
    let mut moved = None;
    for i in &body {
        let before = trial.state.regs[4];
        trial.instruction(i, &cx.profile.target)?;
        if i.code() == Push_r32
            && let Some(&Op::Store { address, value }) = trial.ops.last()
        {
            moved = Some((before, address, value));
        }
    }
    let Some((restored, top, actual)) = moved else {
        return Ok(false);
    };
    if trial.state.regs[4] != top || !from_continuation(&trial.ops, saved, actual) {
        return Ok(false);
    }
    if cx.profile.analysis.max_call_depth == 0 {
        return Err("call depth limit");
    }
    cx.budget = cx
        .budget
        .checked_sub(body.len() + 1)
        .ok_or("expanded instruction limit")?;
    cx.abi.depth = cx.abi.depth.max(1);
    cx.inlined_leave |= body.iter().any(|i| i.code() == Leaved);
    // RET consumes the last PUSH. As for normal calls, instruction fetch
    // and the implicit RET read are outside the data-memory trace.
    trial.ops.push(Op::CheckTarget {
        actual,
        expected: call.next_ip32(),
    });
    trial.state.regs[4] = restored;
    trial.state.flags = None;
    b.state = trial.state;
    b.ops.extend(trial.ops);
    Ok(true)
}
