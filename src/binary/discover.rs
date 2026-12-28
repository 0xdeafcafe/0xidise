//! Follow control flow independently of translation. An unsupported caller
//! can still lead us to useful callees and contribute string evidence.
mod boundary;
mod callbacks;
use super::{image::Image, profile::Analysis};
use crate::ir::StringIndex;
pub use boundary::{Boundary, BoundaryKind};
use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory,
    InstructionInfoOptions, Mnemonic, OpAccess, OpKind, Register,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Evidence {
    pub image_seed: bool,
    pub isolated: bool,
    pub callback_site: Option<u32>,
    pub data_slot: Option<u32>,
    pub call_site: Option<u32>,
    pub inside: Vec<u32>,
    pub boundary: Boundary,
}

pub(super) struct Discovery {
    pub evidence: BTreeMap<u32, Evidence>,
    pub entries: BTreeSet<u32>,
    pub code: BTreeMap<u32, Instruction>,
    pub strings: BTreeMap<u32, String>,
    pub index: StringIndex,
}

// Absolute data addresses may point into zero-filled storage outside the
// file. Exclude import/dispatch slots and bit strings with a dynamic offset.
fn global_write(
    ins: &Instruction,
    operand: u32,
    info: &mut InstructionInfoFactory,
) -> Option<bool> {
    if ins.op_kind(operand) != OpKind::Memory
        || ins.memory_base() != Register::None
        || ins.memory_index() != Register::None
        || ins.memory_displ_size() != 4
        || ins.memory_displacement32() == 0
        || ins.has_segment_prefix()
        || ins.flow_control() != FlowControl::Next
        || (matches!(
            ins.mnemonic(),
            Mnemonic::Bt | Mnemonic::Btc | Mnemonic::Btr | Mnemonic::Bts
        ) && ins.op1_kind() == OpKind::Register)
    {
        return None;
    }
    let options =
        InstructionInfoOptions::NO_MEMORY_USAGE | InstructionInfoOptions::NO_REGISTER_USAGE;
    match info.info_options(ins, options).op_access(operand) {
        OpAccess::Read | OpAccess::CondRead => Some(false),
        OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite => {
            Some(true)
        }
        _ => None, // LEA, prefetch and other address-only operands
    }
}

impl Image<'_> {
    fn bytes_at(&self, address: u32, code: bool) -> Option<&[u8]> {
        let s = self.section(address)?;
        (s.code == code).then(|| &s.bytes[(address - s.base) as usize..])
    }

    fn text(&self, address: u32) -> Option<String> {
        let bytes = self.bytes_at(address, false)?;
        let step = if bytes.get(1) == Some(&0) { 2 } else { 1 };
        let mut result = String::new();
        for c in bytes.chunks_exact(step).take(257) {
            if step == 2 && c[1] != 0 {
                return None;
            }
            match c[0] {
                0 => {
                    return (result.len() >= 3 && result.bytes().any(|b| b.is_ascii_alphabetic()))
                        .then_some(result);
                }
                b' '..=b'~' | b'\n' | b'\r' | b'\t' => result.push(c[0] as char),
                _ => return None,
            }
        }
        None
    }

    pub(super) fn data(&self) -> impl Iterator<Item = (u32, Vec<u32>)> + '_ {
        self.sections
            .iter()
            .filter(|s| !s.code && s.bytes.len() >= 4)
            .map(|s| {
                let skip = (s.base.wrapping_neg() & 3) as usize;
                (
                    s.base + skip as u32,
                    s.bytes[skip..]
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|w| u32::from_le_bytes(*w))
                        .collect(),
                )
            })
    }

    pub(super) fn discover(&self, analysis: &Analysis) -> Result<Discovery, String> {
        let mut entries = self.seeds.clone();
        let mut evidence = BTreeMap::<u32, Evidence>::new();
        for &seed in &entries {
            evidence.entry(seed).or_default().image_seed = true;
        }
        let mut strings = BTreeMap::new();
        let mut index = StringIndex::default();
        let structure = analysis.structural_recovery || analysis.learned_islands;
        // An isolated small integer is poor evidence of a function pointer.
        // Look for runs in data. Do not decode every byte as an entry.
        for (base, words) in self.data() {
            // A run describes possible peers, never calls. Do not join
            // neighbouring tables across a non-code word or a section.
            let mut cursor = 0;
            while cursor < words.len() {
                let first = cursor;
                while cursor < words.len() && self.bytes_at(words[cursor], true).is_some() {
                    cursor += 1;
                }
                let run = &words[first..cursor];
                if run.len() >= 2 {
                    let address = base + 4 * first as u32;
                    if analysis.structural_recovery {
                        index.callback_table_at(address, run);
                    } else {
                        index.callback_table(run);
                    }
                    for (i, &word) in run.iter().enumerate() {
                        entries.insert(word);
                        evidence
                            .entry(word)
                            .or_default()
                            .data_slot
                            .get_or_insert(address + 4 * i as u32);
                    }
                }
                if let Some(&word) = words.get(cursor) {
                    if let Some(text) = self.text(word) {
                        strings.insert(word, text);
                    }
                    cursor += 1;
                }
            }
        }
        let mut work: Vec<_> = entries.iter().copied().collect();
        let mut code = BTreeMap::new();
        let mut visited = BTreeSet::new();
        // Finish the original walk first. Speculative callbacks cannot
        // supply further callback seeds, even through their direct callees.
        let expand = analysis.callback_immediates || analysis.isolated_pointers;
        for wave in 0..=u8::from(expand) {
            if wave == 1 {
                for (target, seed) in callbacks::seeds(self, &code, analysis)? {
                    if entries.insert(target) {
                        evidence.insert(target, seed);
                        work.push(target);
                    }
                }
            }
            while let Some(mut pc) = work.pop() {
                while visited.insert(pc) {
                    if visited.len() > 4_000_000 || entries.len() > 200_000 {
                        return Err("instruction discovery limit exceeded".into());
                    }
                    let Some(bytes) = self.bytes_at(pc, true) else {
                        break;
                    };
                    let ins =
                        Decoder::with_ip(32, bytes, u64::from(pc), DecoderOptions::NONE).decode();
                    if ins.is_invalid() || ins.next_ip32() <= pc {
                        break;
                    }
                    code.insert(pc, ins);
                    let next = ins.next_ip32();
                    match ins.flow_control() {
                        FlowControl::Next | FlowControl::IndirectCall => {}
                        FlowControl::Call
                        | FlowControl::ConditionalBranch
                        | FlowControl::UnconditionalBranch => {
                            if !matches!(
                                ins.op0_kind(),
                                OpKind::NearBranch32 | OpKind::NearBranch16
                            ) {
                                break;
                            }
                            let target = ins.near_branch_target() as u32;
                            if self.bytes_at(target, true).is_some() {
                                if ins.flow_control() == FlowControl::Call {
                                    entries.insert(target);
                                    let site = &mut evidence.entry(target).or_default().call_site;
                                    *site = Some(site.map_or(pc, |prev| prev.min(pc)));
                                }
                                work.push(target);
                            }
                            if ins.flow_control() == FlowControl::UnconditionalBranch {
                                break;
                            }
                        }
                        _ => break,
                    }
                    pc = next;
                }
            }
        }
        if entries.is_empty() {
            return Err("no executable entry points found".into());
        }
        drop(visited);
        index.function_order(entries.iter().copied());
        // Attribute references along each entry's own control flow. A shared
        // tail may belong to several callers. Bound overlap on hostile input.
        let mut fuel = code.len().saturating_mul(8);
        let mut info = InstructionInfoFactory::new();
        for &entry in &entries {
            let mut work = vec![entry];
            let mut seen = BTreeSet::new();
            while let Some(pc) = work.pop() {
                if !seen.insert(pc) || seen.len() > 16384 {
                    continue;
                }
                let Some(ins) = code.get(&pc) else { continue };
                fuel = fuel
                    .checked_sub(1)
                    .ok_or("overlapping control flow exceeds analysis budget")?;
                for i in 0..ins.op_count() {
                    let ptr = match ins.op_kind(i) {
                        OpKind::Immediate32 => ins.immediate32(),
                        OpKind::Memory
                            if ins.memory_base() == Register::None
                                && ins.memory_index() == Register::None =>
                        {
                            let address = ins.memory_displacement32();
                            if structure && let Some(write) = global_write(ins, i, &mut info) {
                                index.global_access(entry, address, write);
                            }
                            address
                        }
                        _ => continue,
                    };
                    if let Some(text) = self.text(ptr) {
                        index.reference(entry, &text);
                        strings.insert(ptr, text);
                    }
                }
                match ins.flow_control() {
                    FlowControl::Call => index.call(entry, ins.near_branch_target() as u32),
                    FlowControl::ConditionalBranch => work.push(ins.near_branch_target() as u32),
                    FlowControl::UnconditionalBranch => {
                        let dest = ins.near_branch_target() as u32;
                        if entries.contains(&dest) {
                            index.call(entry, dest);
                        } else {
                            work.push(dest);
                        }
                        continue;
                    }
                    FlowControl::Next | FlowControl::IndirectCall => {}
                    _ => continue,
                }
                work.push(ins.next_ip32());
            }
        }
        // Only a preceding instruction can straddle the candidate. A valid
        // x86 instruction is at most 15 bytes. Record every conflicting
        // decode, including alternatives with a different prefix.
        for (&entry, source) in &mut evidence {
            for (&pc, ins) in code.range(entry.saturating_sub(14)..entry) {
                if ins.next_ip32() > entry {
                    source.inside.push(pc);
                }
            }
        }
        // CALL to the next instruction reads EIP and starts nothing.
        self.record_calls(
            code.values()
                .filter(|i| i.is_call_near() && i.near_branch_target() != i.next_ip())
                .map(|i| i.near_branch_target() as u32)
                .collect(),
        );
        boundary::classify(self, &code, &mut evidence);
        if structure {
            for (&id, source) in &evidence {
                if !source.inside.is_empty() {
                    index.exclude_from_grouping(id);
                }
            }
        }
        Ok(Discovery {
            evidence,
            entries,
            code,
            strings,
            index,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_discovery_keeps_slot_addresses_without_seeding_isolated_words() {
        // Stripped ELF with a deliberately unaligned data section. The middle
        // pointer is isolated. The second slot points inside the first MOV.
        let mut bytes = [0; 0x140];
        bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        let mut put = |at: usize, word: u32| bytes[at..at + 4].copy_from_slice(&word.to_le_bytes());
        for (at, word) in [
            (16, 0x0003_0002),
            (20, 1),
            (24, 0x1000),
            (28, 52),
            (40, 0x0020_0034),
            (44, 2),
        ] {
            put(at, word);
        }
        for (header, offset, base, size, flags) in
            [(52, 0x100, 0x1000, 8, 5), (84, 0x121, 0x4001, 31, 4)]
        {
            for (i, word) in [1, offset, base, base, size, size, flags, 1]
                .into_iter()
                .enumerate()
            {
                put(header + 4 * i, word);
            }
        }
        for (i, word) in [0x1000, 0x1001, 0, 0x1006, 0, 0x1000, 0x1007]
            .into_iter()
            .enumerate()
        {
            put(0x124 + 4 * i, word);
        }
        bytes[0x100..0x108].copy_from_slice(&[0xa1, 4, 0x40, 0, 0, 0xc3, 0xc3, 0xc3]);
        let image = Image::parse(&bytes).unwrap();
        let analysis = Analysis {
            structural_recovery: true,
            learned_islands: false,
            ..Analysis::default()
        };
        let d = image.discover(&analysis).unwrap();
        assert_eq!(
            d.index.callback_slots().collect::<Vec<_>>(),
            [
                (0x4004, 0x1000),
                (0x4008, 0x1001),
                (0x4018, 0x1000),
                (0x401c, 0x1007)
            ]
        );
        assert_eq!(d.index.read_globals(0x1000).collect::<Vec<_>>(), [0x4004]);
        assert!(d.index.is_excluded(0x1001));
        assert!(!d.entries.contains(&0x1006));
        assert_eq!(d.evidence[&0x1000].data_slot, Some(0x4004));
        let plain = image
            .discover(&Analysis {
                structural_recovery: false,
                ..analysis
            })
            .unwrap();
        assert_eq!(plain.entries, d.entries);
        assert_eq!(plain.index.callback_slots().count(), 0);
    }

    #[test]
    fn fixed_data_access_uses_operand_direction_and_rejects_address_only_uses() {
        let mut info = InstructionInfoFactory::new();
        let mut access = |bytes: &[u8]| {
            let ins = Decoder::new(32, bytes, DecoderOptions::NONE).decode();
            assert!(!ins.is_invalid());
            (0..ins.op_count()).find_map(|i| global_write(&ins, i, &mut info))
        };
        assert_eq!(access(&[0xa1, 0, 0x40, 0, 0]), Some(false)); // load
        assert_eq!(access(&[0xa3, 0, 0x40, 0, 0]), Some(true)); // store
        assert_eq!(access(&[0x39, 5, 0, 0x40, 0, 0]), Some(false)); // cmp [addr],eax
        assert_eq!(access(&[0xff, 5, 0, 0x40, 0, 0]), Some(true)); // inc [addr]
        assert_eq!(access(&[0x0f, 0xb1, 5, 0, 0x40, 0, 0]), Some(true)); // cmpxchg
        for bytes in [
            &[0x8d, 5, 0, 0x40, 0, 0][..],   // lea
            &[0x0f, 0x18, 5, 0, 0x40, 0, 0], // prefetch
            &[0x64, 0xa1, 0, 0x40, 0, 0],    // fs
            &[0x67, 0xa1, 0, 0x40],          // 16-bit address
            &[0x8b, 4, 0x85, 0, 0x40, 0, 0], // indexed load
            &[0x0f, 0xa3, 5, 0, 0x40, 0, 0], // bt [addr],eax
            &[0xff, 0x15, 0, 0x40, 0, 0],    // indirect call
            &[0xb8, 0, 0x40, 0, 0],          // immediate
        ] {
            assert_eq!(access(bytes), None, "{bytes:02x?}");
        }
    }
}
