//! Follow a bounded switch only while checking a guest call's return contract.
//! Decode case blocks privately. Table entries do not become function seeds.
use super::super::image::Image;
use iced_x86::{Code, Decoder, DecoderOptions, Instruction, OpKind, Register};

pub(super) fn decode(image: &Image<'_>, pc: u32) -> Option<Instruction> {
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
pub(super) fn targets(
    image: &Image<'_>,
    cmp: &Instruction,
    budget: &mut usize,
) -> Option<Vec<u32>> {
    let last = match cmp.code() {
        Code::Cmp_rm32_imm8 => cmp.immediate8to32() as u32,
        Code::Cmp_rm32_imm32 | Code::Cmp_EAX_imm32 => cmp.immediate32(),
        _ => return None,
    };
    let mut index = cmp.op0_register();
    if !index.is_gpr32() || index == Register::ESP {
        return None;
    }
    let guard = decode(image, cmp.next_ip32())?;
    if !matches!(guard.code(), Code::Ja_rel8_32 | Code::Ja_rel32_32) {
        return None;
    }
    let mut jump = decode(image, guard.next_ip32())?;
    let mut cost = 2;
    while jump.code() == Code::Push_r32 && cost < 10 {
        jump = decode(image, jump.next_ip32())?;
        cost += 1;
    }
    let mut map = None;
    if jump.code() == Code::Movzx_r32_rm8
        && jump.op1_kind() == OpKind::Memory
        && jump.memory_base() == index
        && jump.memory_index() == Register::None
        && !jump.has_segment_prefix()
    {
        map = Some(jump.memory_displacement32());
        index = jump.op0_register();
        jump = decode(image, jump.next_ip32())?;
        cost += 1;
    }
    if jump.code() != Code::Jmp_rm32
        || jump.op0_kind() != OpKind::Memory
        || jump.memory_base() != Register::None
        || jump.memory_index() != index
        || jump.memory_index_scale() != 4
        || jump.has_segment_prefix()
    {
        return None;
    }
    let count = last.checked_add(1)? as usize;
    *budget = budget.checked_sub(cost)?.checked_sub(count)?;
    let mut edges = vec![guard.near_branch32()];
    for n in 0..=last {
        let slot = match map {
            Some(base) => u32::from(entry(image, base, n, 1)?[0]),
            None => n,
        };
        let raw = entry(image, jump.memory_displacement32(), slot.checked_mul(4)?, 4)?;
        edges.push(u32::from_le_bytes(raw.try_into().ok()?));
    }
    Some(edges)
}
