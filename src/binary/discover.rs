//! Follow control flow independently of translation. An unsupported caller
//! can still lead us to useful callees and contribute string evidence.
mod boundary;
mod callbacks;
use super::{image::Image, profile::Analysis};
use crate::ir::StringIndex;
pub use boundary::{Boundary, BoundaryKind};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, OpKind, Register};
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
        // An isolated small integer is poor evidence of a function pointer.
        // Look for runs in data. Do not decode every byte as an entry.
        for (base, words) in self.data() {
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
                        evidence
                            .entry(word)
                            .or_default()
                            .data_slot
                            .get_or_insert(base + 4 * i as u32);
                    }
                } else if let Some(text) = self.text(word) {
                    strings.insert(word, text);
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
        boundary::classify(self, &code, &mut evidence);
        Ok(Discovery {
            evidence,
            entries,
            code,
            strings,
            index,
        })
    }
}
