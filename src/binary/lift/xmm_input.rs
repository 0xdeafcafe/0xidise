//! A linked body can prove that some caller lanes pass through unchanged.
//! Inspect decoded instructions before dead output writes disappear from IR.
//! A bit covers one 32-bit lane, low word first, in XMM0 through XMM7.
use super::*;
use iced_x86::{FlowControl, InstructionInfoFactory, OpAccess};

pub(super) fn retain(state: &mut State, preserved: u32) {
    if preserved == u32::MAX {
        return;
    }
    for (n, lane) in state.xmm.iter_mut().flatten().enumerate() {
        if preserved & (1 << n) == 0 {
            *lane = None;
        }
    }
}

fn writes(i: &Instruction, info: &mut InstructionInfoFactory) -> u32 {
    let mut mask = 0;
    for operand in info.info(i).used_registers() {
        let reg = operand.register();
        if !reg.is_xmm()
            || matches!(
                operand.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
            )
        {
            continue;
        }
        if reg.number() >= 8 {
            return u32::MAX;
        }
        let lanes = match i.mnemonic() {
            // MOVSS from memory also clears the upper three words.
            M::Movss if i.op1_kind() == OpKind::Register => 1,
            M::Addss
            | M::Subss
            | M::Mulss
            | M::Divss
            | M::Sqrtss
            | M::Minss
            | M::Maxss
            | M::Cmpss
            | M::Cvtsi2ss => 1,
            M::Movhlps | M::Movlps => 0b0011,
            M::Movlhps | M::Movhps => 0b1100,
            _ => 0b1111,
        };
        mask |= lanes << (4 * reg.number());
    }
    mask
}

pub(super) fn preserved(entry: u32, code: &BTreeMap<u32, Instruction>, cx: &Context<'_>) -> u32 {
    // Compact relifts only change the return slots. Reuse the validated summary.
    if let Some(known) = cx.callees.get(&entry) {
        return known.xmm_preserved;
    }
    if !cx.profile.analysis.xmm_inputs {
        return 0;
    }
    // Visit both sides of branches, including loops. A lane must be
    // untouched on every path. Never infer preservation from a single RET.
    let mut info = InstructionInfoFactory::new();
    let mut mask = u32::MAX;
    let mut work = vec![entry];
    let mut seen = BTreeSet::new();
    while let Some(mut pc) = work.pop() {
        while seen.insert(pc) {
            if seen.len() > cx.profile.analysis.max_expanded_instructions {
                return 0;
            }
            let Some(i) = code.get(&pc) else { return 0 };
            match i.flow_control() {
                FlowControl::Next => mask &= !writes(i, &mut info),
                FlowControl::Call if i.code() == Code::Call_rel32_32 => {
                    let target = i.near_branch32();
                    if cx.bridge(pc, target).is_some()
                        || import_slot(i, code)
                            .is_some_and(|s| cx.slots.is_some_and(|slots| slots.contains_key(&s)))
                    {
                        return 0;
                    }
                    // Unlinked helpers and opaque calls have no summary.
                    let Some(callee) = cx.callees.get(&target) else {
                        return 0;
                    };
                    mask &= callee.xmm_preserved;
                }
                FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
                    if direct_branch(i) =>
                {
                    work.push(i.near_branch32());
                    if i.is_jmp_short_or_near() {
                        break;
                    }
                }
                FlowControl::Return => break,
                // Includes indirect jumps with private switch arms.
                _ => return 0,
            }
            if mask == 0 {
                return 0;
            }
            pc = i.next_ip32();
        }
    }
    mask
}
