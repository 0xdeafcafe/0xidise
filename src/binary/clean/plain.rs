//! Decoded guest instructions, before the lifter models or combines them.
//! Calls stay as instructions. Follow local branches and proven switch cases,
//! and stop at transfers to other entries.
//! The lifter's `Builder::block` recognizes loops and string operations, and
//! `Builder::instruction` discards NOPs and prefetches during translation.
use crate::binary::{calls, discover::Discovery, image::Image, lift};
use iced_x86::{FlowControl, Formatter, Instruction, IntelFormatter};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::ops::Bound::{Excluded, Unbounded};

pub(super) fn read(
    image: &Image<'_>,
    discovery: &Discovery,
    entries: &BTreeSet<u32>,
    roots: &BTreeSet<u32>,
) -> BTreeMap<u32, String> {
    let mut formatter = IntelFormatter::new();
    let mut output = BTreeMap::new();
    for &entry in roots {
        let Some(section) = image.section(entry).filter(|section| section.code) else {
            continue;
        };
        let section_end = u64::from(section.base) + section.bytes.len() as u64;
        let end = entries
            .range((Excluded(entry), Unbounded))
            .next()
            .map_or(section_end, |&next| section_end.min(u64::from(next)));
        let inside = |pc: u32| pc >= entry && u64::from(pc) < end;
        let fits = |i: &Instruction| inside(i.ip32()) && i.ip() + i.len() as u64 <= end;
        let mut instructions = BTreeMap::new();
        let mut switches = BTreeMap::new();
        let mut work = vec![entry];
        let mut seen = BTreeSet::new();
        let mut budget = 65536;
        while let Some(pc) = work.pop() {
            if !inside(pc) || !seen.insert(pc) {
                continue;
            }
            let Some(i) = discovery
                .code
                .get(&pc)
                .copied()
                .or_else(|| calls::switch::decode(image, pc))
                .filter(&fits)
            else {
                continue;
            };
            instructions.insert(pc, i);
            let mut left = budget;
            if let Some(table) = calls::switch::table_slots(image, &i, &mut left) {
                let parts = table
                    .before_guard
                    .iter()
                    .chain([&table.guard])
                    .chain(&table.setup)
                    .chain([&table.jump]);
                if parts.clone().all(&fits) {
                    budget = left;
                    instructions.extend(parts.map(|part| (part.ip32(), *part)));
                    work.push(table.guard.near_branch32());
                    work.extend(table.cases.iter().flatten().copied());
                    let cases: Vec<_> = table
                        .cases
                        .into_iter()
                        .enumerate()
                        .map(|(slot, target)| (Some(slot), target))
                        .collect();
                    switches.insert(table.jump.ip32(), cases);
                    continue;
                }
            }
            if lift::direct_branch(&i) {
                work.push(i.near_branch32());
            }
            match i.flow_control() {
                FlowControl::IndirectBranch if calls::bounds::indexed(&i) => {
                    let targets = calls::bounds::slots(image, entry, &i, end, &mut budget)
                        .unwrap_or_default();
                    work.extend(targets.iter().flatten().copied());
                    switches.insert(
                        pc,
                        targets.into_iter().map(|target| (None, target)).collect(),
                    );
                }
                FlowControl::Next
                | FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::ConditionalBranch
                | FlowControl::Interrupt => work.push(i.next_ip32()),
                _ => {}
            }
        }
        if instructions.is_empty() {
            continue;
        }
        let mut text = String::new();
        let mut line = String::new();
        for (&pc, i) in &instructions {
            line.clear();
            formatter.format(i, &mut line);
            write!(text, "{pc:08x}:").unwrap();
            if let Some(section) = image.section(pc) {
                let offset = (pc - section.base) as usize;
                if let Some(bytes) = section.bytes.get(offset..offset + i.len()) {
                    for byte in bytes {
                        write!(text, " {byte:02x}").unwrap();
                    }
                }
            }
            writeln!(text, "  {line}").unwrap();
            if let Some(cases) = switches.get(&pc) {
                if cases.is_empty() {
                    writeln!(text, "{pc:08x}:  ; switch targets unresolved").unwrap();
                }
                for &(slot, target) in cases {
                    if target.is_some_and(|target| instructions.contains_key(&target)) {
                        continue;
                    }
                    write!(text, "{pc:08x}:  ; switch case").unwrap();
                    if let Some(slot) = slot {
                        write!(text, " {slot}").unwrap();
                    }
                    match target {
                        Some(target) => {
                            let why = if inside(target) {
                                "undecodable"
                            } else {
                                "outside function"
                            };
                            writeln!(text, " -> {target:08x} not followed ({why})").unwrap();
                        }
                        None => writeln!(text, " not followed (unreadable slot)").unwrap(),
                    }
                }
            }
        }
        output.insert(entry, text);
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary::{Profile, image::Section};

    #[test]
    fn plain_text_keeps_original_addresses_and_instruction_bytes() {
        let bytes = [0x90, 0xeb, 0x01, 0x90, 0xc3];
        let mut image = Image::new(
            "test",
            vec![Section {
                base: 0x1000,
                bytes: &bytes,
                code: true,
                size: bytes.len() as u32,
                writable: false,
            }],
        )
        .unwrap();
        image.seed(0x1000);
        let discovery = image.discover(&Profile::default().analysis).unwrap();
        let entries = BTreeSet::from([0x1000]);
        let plain = read(&image, &discovery, &entries, &entries);
        let rows: Vec<_> = plain[&0x1000].lines().collect();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0], "00001000: 90  nop");
        assert!(rows[1].starts_with("00001001: eb 01  jmp"));
        assert_eq!(rows[2], "00001004: c3  ret");
    }

    #[test]
    fn fallthrough_stops_at_the_next_entry() {
        let mut image = Image::new(
            "test",
            vec![Section {
                base: 0x1000,
                bytes: &[0x90, 0x90, 0xc3],
                code: true,
                size: 3,
                writable: false,
            }],
        )
        .unwrap();
        let entries = BTreeSet::from([0x1000, 0x1001]);
        for &id in &entries {
            image.seed(id);
        }
        let discovery = image.discover(&Profile::default().analysis).unwrap();
        let plain = read(&image, &discovery, &entries, &entries);
        assert_eq!(plain[&0x1000], "00001000: 90  nop\n");
        assert_eq!(plain[&0x1001], "00001001: 90  nop\n00001002: c3  ret\n");
    }

    #[test]
    fn a_switch_marks_each_case_it_cannot_follow() {
        fn section(base: u32, bytes: &[u8], code: bool) -> Section<'_> {
            Section {
                base,
                bytes,
                code,
                size: bytes.len() as u32,
                writable: false,
            }
        }

        let slots: Vec<_> = [0x100cu32, 0x1020, 0x3000]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        for prefix in [
            &[0x83, 0xf8, 0x03, 0x77, 0x0b][..], // cmp eax, 3; ja 0x1010
            &[0x83, 0xe0, 0x03][..],             // and eax, 3
        ] {
            let mut code = [0xcc; 0x21];
            code[..prefix.len()].copy_from_slice(prefix);
            code[prefix.len()..prefix.len() + 7]
                .copy_from_slice(&[0xff, 0x24, 0x85, 0, 0x20, 0, 0]); // jmp [0x2000 + eax * 4]
            for offset in [0x0c, 0x10, 0x20] {
                code[offset] = 0xc3;
            }
            let mut image = Image::new(
                "test",
                vec![section(0x1000, &code, true), section(0x2000, &slots, false)],
            )
            .unwrap();
            let entries = BTreeSet::from([0x1000, 0x1020]);
            for &id in &entries {
                image.seed(id);
            }
            let discovery = image.discover(&Profile::default().analysis).unwrap();
            let plain = read(&image, &discovery, &entries, &entries);
            let first = &plain[&0x1000];
            assert!(first.contains("0000100c: c3  ret"));
            assert!(first.contains("-> 00001020 not followed (outside function)"));
            assert!(first.contains("-> 00003000 not followed (outside function)"));
            assert!(first.contains("not followed (unreadable slot)"));
            assert_eq!(first.matches("; switch case").count(), 3);
            assert_eq!(plain[&0x1020], "00001020: c3  ret\n");
        }
    }
}
