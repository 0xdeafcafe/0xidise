//! Decoded guest instructions, before the lifter models or combines them.
//! Calls stay as instructions. Follow local branches and proven switch cases,
//! and stop at transfers to other entries.
//! The lifter's `Builder::block` recognizes loops and string operations, and
//! `Builder::instruction` discards NOPs and prefetches during translation.
use crate::binary::{calls, discover::Discovery, image::Image, lift};
use iced_x86::{FlowControl, Formatter, IntelFormatter};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) fn read(
    image: &Image<'_>,
    discovery: &Discovery,
    entries: &BTreeSet<u32>,
    roots: &BTreeSet<u32>,
) -> BTreeMap<u32, String> {
    let mut formatter = IntelFormatter::new();
    let mut output = BTreeMap::new();
    for &entry in roots {
        let mut instructions = BTreeMap::new();
        let mut work = vec![entry];
        let mut seen = BTreeSet::new();
        let mut budget = 65536;
        while let Some(pc) = work.pop() {
            if !seen.insert(pc) {
                continue;
            }
            let Some(i) = discovery
                .code
                .get(&pc)
                .copied()
                .or_else(|| calls::switch::decode(image, pc))
            else {
                continue;
            };
            instructions.insert(pc, i);
            if let Some(table) = calls::switch::table(image, &i, &mut budget) {
                for part in table
                    .before_guard
                    .into_iter()
                    .chain([table.guard])
                    .chain(table.setup)
                    .chain([table.jump])
                {
                    instructions.insert(part.ip32(), part);
                }
                work.push(table.guard.near_branch32());
                work.extend(table.cases);
                continue;
            }
            if lift::direct_branch(&i) {
                let target = i.near_branch32();
                if i.flow_control() != FlowControl::UnconditionalBranch
                    || target == entry
                    || !entries.contains(&target)
                {
                    work.push(target);
                }
            }
            match i.flow_control() {
                FlowControl::IndirectBranch => {
                    if let Some(cases) = calls::bounds::proven(image, entry, &i, &mut budget) {
                        work.extend(cases);
                    }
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
        for (pc, i) in instructions {
            line.clear();
            formatter.format(&i, &mut line);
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
}
