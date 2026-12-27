//! A linked body can prove that some caller lanes pass through unchanged.
//! Inspect decoded instructions before dead output writes disappear from IR.
//! A bit covers one 32-bit lane, low word first, in XMM0 through XMM7.
use super::*;
use iced_x86::{FlowControl, InstructionInfoFactory, OpAccess};

pub(super) fn retain(state: &mut State, preserved: u32, sites: [u32; 8]) {
    if preserved == u32::MAX {
        return;
    }
    for (n, lane) in state.xmm.iter_mut().flatten().take(32).enumerate() {
        if preserved & (1 << n) == 0 {
            *lane = None;
            state.lost[n / 4] = Loss {
                pc: sites[n / 4],
                reg: (n / 4) as u8,
            };
        }
    }
}

pub(in crate::binary) fn writes(i: &Instruction, info: &mut InstructionInfoFactory) -> u32 {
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
            | M::Rcpss
            | M::Rsqrtss
            | M::Minss
            | M::Maxss
            | M::Cmpss
            | M::Cvtsi2ss => 1,
            M::Movhlps | M::Movlps | M::Cvtpi2ps => 0b0011,
            M::Movlhps | M::Movhps => 0b1100,
            _ => 0b1111,
        };
        mask |= lanes << (4 * reg.number());
    }
    mask
}

/// Lanes that each function reads before any write or call, including reads by
/// its first direct callees. This only decides what to request from a caller.
/// Every call still reports the lanes that it could not provide.
pub(in crate::binary) fn consumed(
    entries: &BTreeSet<u32>,
    code: &BTreeMap<u32, Instruction>,
) -> BTreeMap<u32, u32> {
    let mut known = BTreeMap::new();
    let mut callers = BTreeMap::<u32, BTreeSet<u32>>::new();
    let mut work: Vec<_> = entries.iter().copied().collect();
    while let Some(entry) = work.pop() {
        let mut mask = 0;
        let mut paths = vec![(entry, 0u32)];
        let mut seen = BTreeMap::<u32, u32>::new();
        while let Some((mut pc, mut written)) = paths.pop() {
            while let Some(i) = code.get(&pc) {
                match seen.get_mut(&pc) {
                    Some(before) if *before & !written == 0 => break,
                    Some(before) => {
                        written &= *before;
                        *before = written;
                    }
                    None => {
                        seen.insert(pc, written);
                    }
                }
                let target = i.near_branch32();
                match i.flow_control() {
                    FlowControl::Next => {
                        if i.op_count() != 0 {
                            let mut info = InstructionInfoFactory::new();
                            mask |= reads(i, &mut info) & !written;
                            written |= writes(i, &mut info);
                        }
                    }
                    FlowControl::Call if i.code() == Code::Call_rel32_32 => {
                        callers.entry(target).or_default().insert(entry);
                        mask |= known.get(&target).copied().unwrap_or(0) & !written;
                        break;
                    }
                    FlowControl::ConditionalBranch => paths.push((target, written)),
                    FlowControl::UnconditionalBranch if target != 0 => {
                        pc = target;
                        continue;
                    }
                    _ => break,
                }
                pc = i.next_ip32();
            }
        }
        if known.insert(entry, mask) != Some(mask) {
            work.extend(callers.get(&entry).into_iter().flatten());
        }
    }
    known.retain(|_, mask| *mask != 0);
    known
}

/// Lanes an instruction may consume. Scalar operations use the low word.
pub(in crate::binary) fn reads(i: &Instruction, info: &mut InstructionInfoFactory) -> u32 {
    let scalar = matches!(
        i.mnemonic(),
        M::Movss
            | M::Addss
            | M::Subss
            | M::Mulss
            | M::Divss
            | M::Sqrtss
            | M::Rcpss
            | M::Rsqrtss
            | M::Minss
            | M::Maxss
            | M::Cmpss
            | M::Comiss
            | M::Ucomiss
            | M::Cvttss2si
            | M::Cvtss2si
    );
    let mut mask = 0;
    // The upper lanes of CVTSI2SS pass through, and its source is not a vector.
    if i.mnemonic() == M::Cvtsi2ss {
        return 0;
    }
    for operand in info.info(i).used_registers() {
        let reg = operand.register();
        if reg.is_xmm()
            && reg.number() < 8
            && !matches!(operand.access(), OpAccess::Write | OpAccess::NoMemAccess)
        {
            mask |= if scalar { 1 } else { 0xf } << (4 * reg.number());
        }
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
    // The original bytes, followed to the end, say more than the walk below.
    if let Some(traffic) = cx.traffic.and_then(|t| t.get(&entry)) {
        return !traffic.writes;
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
