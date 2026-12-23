//! A pushed address is ambiguous. Require a call that could consume it
//! and independent evidence of a boundary before proposing a new start.
use super::{Analysis, Evidence, Image, Instruction};
use iced_x86::{Code, Decoder, DecoderOptions, FlowControl, OpKind, Register};
use std::collections::BTreeMap;

type CodeMap = BTreeMap<u32, Instruction>;

fn passed_to_call(i: &Instruction, code: &CodeMap) -> bool {
    use Code::*;
    let mut pc = i.next_ip32();
    if i.code() == Mov_r32_imm32 {
        let reg = i.op0_register();
        let Some(next) = code.get(&pc) else {
            return false;
        };
        if reg == Register::ESP || next.op0_kind() != OpKind::Register || next.op0_register() != reg
        {
            return false;
        }
        match next.code() {
            Call_rm32 => return true,
            Push_r32 => pc = next.next_ip32(),
            _ => return false,
        }
    }
    // Allow at most seven other pushes. Stop at any branch, pop, store
    // or other instruction which might invalidate the proposed argument.
    for _ in 0..8 {
        let Some(next) = code.get(&pc) else { break };
        if matches!(
            next.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            return true;
        }
        match next.code() {
            Push_r32 | Push_rm32 | Pushd_imm32 | Pushd_imm8 => pc = next.next_ip32(),
            _ => break,
        }
    }
    false
}

// A single pointer in data has weaker provenance than a call operand.
// Require a padding run, or a typical frame setup following a return.
fn plausible_start(image: &Image<'_>, code: &CodeMap, target: u32, isolated: bool) -> bool {
    let Some(s) = image.section(target).filter(|s| s.code) else {
        return false;
    };
    let (before, bytes) = s.bytes.split_at((target - s.base) as usize);
    if matches!(bytes.first(), None | Some(0 | 0xcc | 0x90)) {
        return false;
    }
    if !before.is_empty() {
        let padded = before.ends_with(&[0xcc, 0xcc]) || before.ends_with(&[0x90, 0x90]);
        let frame =
            bytes.starts_with(&[0x55, 0x8b, 0xec]) || bytes.starts_with(&[0x55, 0x89, 0xe5]);
        if !matches!(before.last(), Some(0xcc | 0x90 | 0xc3)) || (isolated && !padded && !frame) {
            return false;
        }
    }
    let ins = Decoder::with_ip(32, bytes, u64::from(target), DecoderOptions::NONE).decode();
    !ins.is_invalid()
        && ins.next_ip32() > target
        && !code
            .range(target.saturating_sub(14)..ins.next_ip32())
            .any(|(_, known)| known.next_ip32() > target)
}

pub(super) fn seeds(
    image: &Image<'_>,
    code: &CodeMap,
    analysis: &Analysis,
) -> Result<BTreeMap<u32, Evidence>, String> {
    let mut seeds = BTreeMap::<u32, Evidence>::new();
    if analysis.callback_immediates {
        for (&site, i) in code {
            if !matches!(i.code(), Code::Pushd_imm32 | Code::Mov_r32_imm32) {
                continue;
            }
            let target = i.immediate32();
            if passed_to_call(i, code) && plausible_start(image, code, target, false) {
                seeds
                    .entry(target)
                    .or_default()
                    .callback_site
                    .get_or_insert(site);
                if seeds.len() > 200_000 {
                    return Err("instruction discovery limit exceeded".into());
                }
            }
        }
    }
    if analysis.isolated_pointers {
        for (base, words) in image.data() {
            for (slot, &target) in words.iter().enumerate() {
                if plausible_start(image, code, target, true) {
                    let seed = seeds.entry(target).or_default();
                    seed.isolated = true;
                    seed.data_slot.get_or_insert(base + 4 * slot as u32);
                    if seeds.len() > 200_000 {
                        return Err("instruction discovery limit exceeded".into());
                    }
                }
            }
        }
    }
    Ok(seeds)
}
