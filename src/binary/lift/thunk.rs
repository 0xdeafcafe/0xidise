//! A direct call through a forwarding stub is a checked indirect call.
//! The stub has no return instruction of its own. Its caller supplies the
//! cleanup evidence and the host checks the original continuation.
use super::*;

pub(super) struct Forwarder<'a> {
    load: Option<&'a Instruction>,
    write_back: Option<&'a Instruction>,
    jump: &'a Instruction,
}

fn plain(i: &Instruction) -> bool {
    !i.has_segment_prefix() && !i.has_lock_prefix() && !i.has_rep_prefix() && !i.has_repne_prefix()
}

pub(super) fn forwarder(code: &BTreeMap<u32, Instruction>, pc: u32) -> Option<Forwarder<'_>> {
    let first = code.get(&pc)?;
    let mut write_back = None;
    let (load, jump) = if first.code() == Code::Mov_r32_rm32
        && first.op1_kind() == OpKind::Memory
        && first.op0_register() != Register::ESP
        && plain(first)
    {
        let mut j = code.get(&first.next_ip32())?;
        // A forwarding wrapper may write its argument back to the same
        // stack slot. Preserve the write (and its fault) even if redundant.
        if j.code() == Code::Mov_rm32_r32
            && plain(j)
            && j.op0_kind() == OpKind::Memory
            && j.op1_register() == first.op0_register()
            && first.memory_base() == Register::ESP
            && j.memory_base() == Register::ESP
            && first.memory_index() == Register::None
            && j.memory_index() == Register::None
            && first.memory_displacement32() == j.memory_displacement32()
            && (4..=i32::MAX as u32).contains(&j.memory_displacement32())
        {
            write_back = Some(j);
            j = code.get(&j.next_ip32())?;
        }
        if j.memory_base() != first.op0_register() && j.op0_register() != first.op0_register() {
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
            write_back,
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
                1 + usize::from(stub.load.is_some()) + usize::from(stub.write_back.is_some()),
            )
            .ok_or("expanded instruction limit")?;
        let original = std::mem::replace(&mut self.state.regs[4], callee_sp);
        if let Some(load) = stub.load {
            self.instruction(load, &cx.profile.target)?;
        }
        if let Some(store) = stub.write_back {
            self.instruction(store, &cx.profile.target)?;
        }
        let target = self.operand(stub.jump, 0)?;
        self.state.regs[4] = original;
        Ok(target)
    }
}
