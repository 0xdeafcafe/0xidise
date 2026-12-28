//! A direct call through a forwarding stub is a checked indirect call.
//! The stub has no return instruction of its own. Its caller supplies the
//! cleanup evidence and the host checks the original continuation.
use super::*;

pub(super) struct Forwarder<'a> {
    load: Option<&'a Instruction>,
    adjust: Option<&'a Instruction>,
    write_back: Option<&'a Instruction>,
    via_jump: bool,
    jump: &'a Instruction,
}

fn plain(i: &Instruction) -> bool {
    !i.has_segment_prefix() && !i.has_lock_prefix() && !i.has_rep_prefix() && !i.has_repne_prefix()
}

pub(super) fn forwarder<'a>(
    code: &'a BTreeMap<u32, Instruction>,
    pc: u32,
    cx: &Context<'_>,
) -> Option<Forwarder<'a>> {
    let fetch = |at| {
        if cx.external_entry(at).is_some() {
            return None;
        }
        code.get(&at)
    };
    let first = fetch(pc)?;
    let mut adjust = None;
    let mut write_back = None;
    let mut via_jump = false;
    let (load, jump) = if first.code() == Code::Mov_r32_rm32
        && first.op1_kind() == OpKind::Memory
        && first.op0_register() != Register::ESP
        && plain(first)
    {
        let mut j = fetch(first.next_ip32())?;
        // A thunk can adjust a receiver in a register or chase one
        // pointer before forwarding it. No change to ESP is allowed.
        let mut reg = first.op0_register();
        if plain(j)
            && j.op0_register() != Register::ESP
            && ((matches!(
                j.code(),
                Code::Add_rm32_imm8
                    | Code::Sub_rm32_imm8
                    | Code::Add_rm32_imm32
                    | Code::Sub_rm32_imm32
            ) && j.op0_register() == reg)
                || (matches!(j.code(), Code::Mov_r32_rm32 | Code::Lea_r32_m)
                    && j.op1_kind() == OpKind::Memory
                    && j.memory_base() == reg
                    && j.memory_index() == Register::None))
        {
            reg = j.op0_register();
            adjust = Some(j);
            j = fetch(j.next_ip32())?;
        }
        // A forwarding wrapper may write its argument back to the same
        // stack slot. Preserve the write (and its fault) even if redundant.
        if j.code() == Code::Mov_rm32_r32
            && plain(j)
            && j.op0_kind() == OpKind::Memory
            && j.op1_register() == reg
            && first.memory_base() == Register::ESP
            && j.memory_base() == Register::ESP
            && first.memory_index() == Register::None
            && j.memory_index() == Register::None
            && first.memory_displacement32() == j.memory_displacement32()
            && (4..=i32::MAX as u32).contains(&j.memory_displacement32())
        {
            write_back = Some(j);
            j = fetch(j.next_ip32())?;
        }
        if j.is_jmp_short_or_near() && plain(j) {
            via_jump = true;
            j = fetch(j.near_branch32())?;
        }
        let absolute = j.op0_kind() == OpKind::Memory
            && j.memory_base() == Register::None
            && j.memory_displ_size() == 4;
        if j.memory_base() != reg && j.op0_register() != reg && !(absolute && write_back.is_some())
        {
            return None;
        }
        (Some(first), j)
    } else {
        (None, first)
    };
    // Indexed jumps can select a local switch block with no call ABI.
    (jump.code() == Code::Jmp_rm32 && plain(jump) && jump.memory_index() == Register::None)
        .then_some(Forwarder {
            load,
            adjust,
            write_back,
            via_jump,
            jump,
        })
}

impl Builder {
    pub(super) fn forward_target(
        &mut self,
        stub: Forwarder<'_>,
        callee_sp: Value,
        cx: &mut Context<'_>,
    ) -> Result<Value> {
        cx.budget = cx
            .budget
            .checked_sub(
                1 + usize::from(stub.load.is_some())
                    + usize::from(stub.write_back.is_some())
                    + usize::from(stub.adjust.is_some())
                    + usize::from(stub.via_jump),
            )
            .ok_or("expanded instruction limit")?;
        let original = std::mem::replace(&mut self.state.regs[4], callee_sp);
        if let Some(load) = stub.load {
            self.instruction(load, &cx.profile.target)?;
        }
        if let Some(adjust) = stub.adjust {
            self.instruction(adjust, &cx.profile.target)?;
        }
        if let Some(store) = stub.write_back {
            self.instruction(store, &cx.profile.target)?;
        }
        let target = self.operand(stub.jump, 0)?;
        self.state.regs[4] = original;
        Ok(target)
    }
}
