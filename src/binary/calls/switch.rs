//! Recognise a bounded switch on the fallthrough of an unsigned range check.
//! Decode case blocks privately. Table entries do not become function seeds.
use super::super::image::Image;
use iced_x86::{
    Code, Decoder, DecoderOptions, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};

pub(in crate::binary) fn decode(image: &Image<'_>, pc: u32) -> Option<Instruction> {
    let section = image.section(pc)?;
    if !section.code {
        return None;
    }
    let bytes = section.bytes.get((pc - section.base) as usize..)?;
    let i = Decoder::with_ip(32, bytes, pc.into(), DecoderOptions::NONE).decode();
    (!i.is_invalid() && i.next_ip32() > pc).then_some(i)
}

fn entry<'a>(image: &'a Image<'_>, base: u32, offset: u32, size: usize) -> Option<&'a [u8]> {
    let address = base.checked_add(offset)?;
    let s = image.section(address)?;
    let start = (address - s.base) as usize;
    s.bytes.get(start..start.checked_add(size)?)
}

// Treat the compare and fallthrough as one edge. A jump directly into the
// dispatch sequence must still fail unless it independently proves a bound.
pub(in crate::binary) struct Table<C = u32> {
    pub before_guard: Vec<Instruction>,
    pub guard: Instruction,
    pub setup: Vec<Instruction>,
    pub jump: Instruction,
    pub cases: Vec<C>,
}

pub(super) fn plain(i: &Instruction) -> bool {
    !i.has_segment_prefix() && !i.has_rep_prefix() && !i.has_repne_prefix() && !i.has_lock_prefix()
}

// A scheduler can put independent work on either side of JA. Check all
// aliases of the index (including AH etc.) and keep the original order.
fn independent(i: &Instruction, index: Register) -> bool {
    use Mnemonic::*;
    plain(i)
        && (matches!(
            i.mnemonic(),
            Push | Mov
                | Movsx
                | Movzx
                | Lea
                | Nop
                | Xor
                | Xorps
                | Movss
                | Movups
                | Movaps
                | Addss
                | Subss
                | Mulss
                | Divss
                | Sqrtss
        ) || (i.code() == Code::Pop_r32 && i.op0_register() != Register::ESP))
        && !InstructionInfoFactory::new()
            .info(i)
            .used_registers()
            .iter()
            .any(|r| {
                r.register().full_register32() == index
                    && !matches!(
                        r.access(),
                        OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
                    )
            })
}

pub(in crate::binary) fn table(
    image: &Image<'_>,
    cmp: &Instruction,
    budget: &mut usize,
) -> Option<Table> {
    let mut table = table_with_cases(image, cmp, budget, |pc| {
        let pc = pc?;
        image.section(pc)?.code.then_some(pc)
    })?;
    table.cases.sort_unstable();
    table.cases.dedup();
    Some(table)
}

/// Keep every slot in the bounded table for the plain listing, including
/// unreadable slots and addresses that do not name code.
pub(in crate::binary) fn table_slots(
    image: &Image<'_>,
    cmp: &Instruction,
    budget: &mut usize,
) -> Option<Table<Option<u32>>> {
    table_with_cases(image, cmp, budget, Some)
}

fn table_with_cases<C>(
    image: &Image<'_>,
    cmp: &Instruction,
    budget: &mut usize,
    mut case: impl FnMut(Option<u32>) -> Option<C>,
) -> Option<Table<C>> {
    let mut last = match cmp.code() {
        Code::Cmp_rm32_imm8 => cmp.immediate8to32() as u32,
        Code::Cmp_rm32_imm32 | Code::Cmp_EAX_imm32 => cmp.immediate32(),
        _ => return None,
    };
    let mut index = cmp.op0_register();
    if !index.is_gpr32() || index == Register::ESP || !plain(cmp) {
        return None;
    }
    let mut before_guard = Vec::new();
    let mut guard = decode(image, cmp.next_ip32())?;
    while before_guard.len() < 8 && guard.rflags_modified() == 0 && independent(&guard, index) {
        before_guard.push(guard);
        guard = decode(image, guard.next_ip32())?;
    }
    if !plain(&guard) {
        return None;
    }
    match guard.code() {
        Code::Ja_rel8_32 | Code::Ja_rel32_32 => {}
        Code::Jae_rel8_32 | Code::Jae_rel32_32 => last = last.checked_sub(1)?,
        _ => return None,
    }
    let mut setup = Vec::new();
    let mut jump = decode(image, guard.next_ip32())?;
    let mut map = None;
    while setup.len() < 9 {
        if map.is_none()
            && jump.code() == Code::Movzx_r32_rm8
            && jump.op1_kind() == OpKind::Memory
            && jump.memory_base() == index
            && jump.memory_index() == Register::None
            && plain(&jump)
        {
            map = Some(jump.memory_displacement32());
            index = jump.op0_register();
            if !index.is_gpr32() || index == Register::ESP {
                return None;
            }
        } else if !independent(&jump, index) {
            break;
        }
        setup.push(jump);
        jump = decode(image, jump.next_ip32())?;
    }
    let cost = 2 + before_guard.len() + setup.len();
    if jump.code() != Code::Jmp_rm32
        || jump.op0_kind() != OpKind::Memory
        || jump.memory_base() != Register::None
        || jump.memory_index() != index
        || jump.memory_index_scale() != 4
        || !plain(&jump)
    {
        return None;
    }
    let count = last.checked_add(1)? as usize;
    let left = budget.checked_sub(cost)?.checked_sub(count)?;
    let mut cases = Vec::with_capacity(count);
    for n in 0..=last {
        let pc = (|| {
            let slot = match map {
                Some(base) => u32::from(entry(image, base, n, 1)?[0]),
                None => n,
            };
            let raw = entry(image, jump.memory_displacement32(), slot.checked_mul(4)?, 4)?;
            Some(u32::from_le_bytes(raw.try_into().ok()?))
        })();
        cases.push(case(pc)?);
    }
    *budget = left;
    Some(Table {
        before_guard,
        guard,
        setup,
        jump,
        cases,
    })
}

// For a masked index, require every slot. For a narrow selector or a dispatcher
// without a local bound, scan up to 256 slots. The IR still loads the actual
// destination and rejects anything outside the collected set. This partial
// set is never evidence for a callee's return cleanup or for new entries.
/// The cases of a jump table that belongs to the function at `start`. Compilers
/// put the table after the code that uses it, or right before its first case.
/// Entries outside those ranges belong to something else.
pub(super) fn private_cases(
    image: &Image<'_>,
    start: u32,
    base: u32,
    budget: &mut usize,
) -> Option<Vec<u32>> {
    let cases = indexed_cases(image, base, None, budget)?;
    let next = cases.iter().copied().find(|&case| case > base);
    if let Some(next) = next
        && (next - base).is_multiple_of(4)
        && let Some(whole) = indexed_cases(image, base, Some((next - base) / 4 - 1), budget)
        && whole.iter().all(|&case| case >= start)
    {
        return Some(whole);
    }
    let before: Vec<_> = cases
        .into_iter()
        .filter(|case| (start..base).contains(case))
        .collect();
    (!before.is_empty()).then_some(before)
}

pub(in crate::binary) fn indexed_cases(
    image: &Image<'_>,
    base: u32,
    mask: Option<u32>,
    budget: &mut usize,
) -> Option<Vec<u32>> {
    let count = mask.unwrap_or(255).checked_add(1)? as usize;
    let mut cases = Vec::new();
    let mut left = *budget;
    for n in 0..count {
        left = left.checked_sub(1)?;
        let pc = entry(image, base, 4 * n as u32, 4)
            .map(|raw| u32::from_le_bytes(raw.try_into().unwrap()));
        match pc {
            Some(pc) if image.section(pc).is_some_and(|s| s.code) => cases.push(pc),
            // Compilers can leave null holes in a sparse switch. A
            // runtime null still fails the destination check.
            Some(0) if mask.is_none() => continue,
            _ if mask.is_none() => break,
            _ => return None,
        }
    }
    if cases.len() < 2 {
        return None;
    }
    cases.sort_unstable();
    cases.dedup();
    *budget = left;
    Some(cases)
}
