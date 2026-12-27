//! MEASUREMENT ONLY. What code that a target reaches can name each other start.
use super::results;
use crate::binary::{discover::Discovery, image::Image};
use iced_x86::OpKind;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) fn report(d: &Discovery, image: &Image<'_>, reached: &BTreeSet<u32>, wanted: &BTreeSet<u32>, path: &str) {
    // Every address that reached code holds in an instruction, with one site.
    let mut named = BTreeMap::<u32, u32>::new();
    let mut seen = BTreeSet::new();
    let mut note = |i: &iced_x86::Instruction| {
        for n in 0..i.op_count() {
            if i.op_kind(n) == OpKind::Immediate32 {
                named.entry(i.immediate32()).or_insert(i.ip32());
            }
            if i.op_kind(n) == OpKind::Memory {
                named.entry(i.memory_displacement32()).or_insert(i.ip32());
            }
        }
    };
    for &id in reached {
        for i in results::body(d, image, id).0 {
            if seen.insert(i.ip32()) {
                note(&i);
            }
        }
    }
    let code = |word: u32| image.section(word).is_some_and(|s| s.code);
    // Aligned words that hold a wanted start, with the table around each one.
    let mut slots = BTreeMap::<u32, Vec<(u32, u32, bool)>>::new();
    for s in &image.sections {
        let first = s.base.next_multiple_of(4);
        let word = |at: u32| -> Option<u32> {
            let n = (at.checked_sub(s.base)?) as usize;
            Some(u32::from_le_bytes(s.bytes.get(n..n + 4)?.try_into().unwrap()))
        };
        let mut at = first;
        let mut run = first;
        while let Some(w) = word(at) {
            if !code(w) {
                run = at + 4;
            } else if wanted.contains(&w) {
                slots.entry(w).or_default().push((at, run, s.code));
            }
            at += 4;
        }
    }
    let mut rows = String::from("entry\tproduced_by\tcode_site\tslot\ttable_start\tslots_in_data\tslots_in_code\n");
    let mut counts = BTreeMap::<&str, usize>::new();
    for id in wanted {
        let list = slots.get(id).map_or(&[][..], Vec::as_slice);
        let direct = list.iter().find_map(|&(at, run, _)| Some((at, run, *named.get(&at)?)));
        // Code that names any earlier word of an unbroken run of code pointers.
        let table = list.iter().find_map(|&(at, run, _)| {
            let (_, &site) = named.range(run..at).next()?;
            Some((at, run, site))
        });
        let (how, site, slot) = if let Some(&site) = named.get(id) {
            ("immediate", Some(site), list.first().map(|l| (l.0, l.1)))
        } else if let Some((at, run, site)) = direct {
            ("slot", Some(site), Some((at, run)))
        } else if let Some((at, run, site)) = table {
            ("table", Some(site), Some((at, run)))
        } else if list.is_empty() {
            ("no_word", None, None)
        } else {
            ("none", None, list.first().map(|l| (l.0, l.1)))
        };
        *counts.entry(how).or_default() += 1;
        let hex = |v: Option<u32>| v.map_or(String::new(), |v| format!("{v:08x}"));
        writeln!(rows, "{id:08x}\t{how}\t{}\t{}\t{}\t{}\t{}", hex(site), hex(slot.map(|s| s.0)), hex(slot.map(|s| s.1)),
            list.iter().filter(|l| !l.2).count(), list.iter().filter(|l| l.2).count()).unwrap();
    }
    std::fs::write(path, rows).unwrap();
    eprintln!("UNREACHED reached {} instructions {} wanted {} {counts:?}", reached.len(), seen.len(), wanted.len());
}
