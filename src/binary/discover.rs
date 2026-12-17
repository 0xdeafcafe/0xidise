//! Follow control flow independently of translation. An unsupported caller
//! can still lead us to useful callees and contribute string evidence.
use super::image::Image;
use crate::ir::StringIndex;
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Discovery {
    pub entries: BTreeSet<u32>,
    pub code: BTreeMap<u32, Instruction>,
    pub strings: BTreeMap<u32, String>,
    pub index: StringIndex,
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

    pub(super) fn discover(&self) -> Result<Discovery, String> {
        let mut entries = self.seeds.clone();
        let mut strings = BTreeMap::new();
        let mut index = StringIndex::default();
        // An isolated small integer is poor evidence of a function pointer.
        // Look for runs in data. Do not decode every byte as an entry.
        for (_, words) in self.data() {
            // A run describes possible peers, never calls. Do not join
            // neighbouring tables across a non-code word or a section.
            for run in words.split(|&w| self.bytes_at(w, true).is_none()) {
                if run.len() >= 3 {
                    index.callback_table(run);
                }
            }
            for (i, &word) in words.iter().enumerate() {
                if self.bytes_at(word, true).is_some() {
                    if [i.wrapping_sub(1), i + 1].into_iter().any(|j| {
                        words
                            .get(j)
                            .is_some_and(|&a| self.bytes_at(a, true).is_some())
                    }) {
                        entries.insert(word);
                    }
                } else if let Some(text) = self.text(word) {
                    strings.insert(word, text);
                }
            }
        }
        let mut work: Vec<_> = entries.iter().copied().collect();
        let mut code = BTreeMap::new();
        let mut visited = BTreeSet::new();
        while let Some(mut pc) = work.pop() {
            while visited.insert(pc) {
                if visited.len() > 4_000_000 || entries.len() > 200_000 {
                    return Err("instruction discovery limit exceeded".into());
                }
                let Some(bytes) = self.bytes_at(pc, true) else {
                    break;
                };
                let ins = Decoder::with_ip(32, bytes, u64::from(pc), DecoderOptions::NONE).decode();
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
                        if !matches!(ins.op0_kind(), OpKind::NearBranch32 | OpKind::NearBranch16) {
                            break;
                        }
                        let target = ins.near_branch_target() as u32;
                        if self.bytes_at(target, true).is_some() {
                            if ins.flow_control() == FlowControl::Call {
                                entries.insert(target);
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
        if entries.is_empty() {
            return Err("no executable entry points found".into());
        }
        index.function_order(entries.iter().copied());
        // Attribute references along each entry's own control flow. A shared
        // tail may belong to several callers. Bound overlap on hostile input.
        let mut fuel = code.len().saturating_mul(8);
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
                            ins.memory_displacement32()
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
        Ok(Discovery {
            entries,
            code,
            strings,
            index,
        })
    }
}
