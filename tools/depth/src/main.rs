//! depth XBE EXPORT TARGETS: walk each function of the export with its own clean-ups, and
//! check that every saved register is popped from the slot it was pushed to.
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic as M, OpKind, Register as R};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
type S = (i32, Option<i32>, [Option<i32>; 3]); // esp, ebp and the slots of ebx, esi, edi, from the return address
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let d = std::fs::read(&a[1]).unwrap();
    let w = |at: usize| u32::from_le_bytes(d[at..at + 4].try_into().unwrap());
    let base = w(0x104);
    let (n, h) = (w(0x11c), (w(0x120) - base) as usize);
    let s: Vec<_> = (0..n as usize).map(|k| h + k * 0x38).map(|o| (w(o + 4), w(o + 12), w(o + 16))).collect();
    let fetch = |at: u32| -> Option<Instruction> {
        let &(v, r, z) = s.iter().find(|s| at >= s.0 && at < s.0 + s.2)?;
        let from = (r + at - v) as usize;
        let to = (from + 15).min((r + z) as usize);
        let i = Decoder::with_ip(32, &d[from..to], at.into(), DecoderOptions::NONE).decode();
        (!i.is_invalid()).then_some(i)
    };
    let hex = |t: &str| u32::from_str_radix(t, 16).unwrap();
    let read = |f: &str| std::fs::read_to_string(f).unwrap();
    let targets: HashSet<u32> = read(&a[3]).lines().map(hex).collect();
    let (mut own, mut all) = (HashMap::new(), BTreeSet::new());
    for l in read(&format!("{}/results.tsv", a[2])).lines().skip(1) {
        let c: Vec<_> = l.split('\t').collect();
        all.insert(hex(c[0]));
        if c[1] == "esp" && let Some(x) = c.last().and_then(|x| x.parse::<i32>().ok()) {
            own.insert(hex(c[0]), x - 4);
        }
    }
    let mut site = HashMap::new();
    for l in read(&format!("{}/bridges.tsv", a[2])).lines().skip(1) {
        let c: Vec<_> = l.split('\t').collect();
        if let Some(at) = c.get(3).and_then(|r| r.strip_prefix("call at ")) {
            site.insert((hex(c[0]), hex(at)), c[2].parse::<i32>().unwrap());
        }
    }
    let saved = [R::EBX, R::ESI, R::EDI];
    let mut tally = BTreeMap::<_, usize>::new();
    for &e in &all {
        let t = targets.contains(&e);
        let mut work: Vec<(u32, S, bool)> = vec![(e, (0, None, [None; 3]), true)];
        let mut seen = HashMap::<u32, S>::new();
        let (mut bad, mut open, mut calls) = (BTreeSet::new(), false, BTreeMap::new());
        let (mut right, mut blind) = (0, 0);
        while let Some((at, mut st, mut start)) = work.pop() {
            if let Some(old) = seen.get(&at) {
                if old.0 != st.0 { bad.insert(format!("{at:08x} joins {}/{}", old.0, st.0)); }
                continue;
            }
            seen.insert(at, st);
            let Some(i) = fetch(at) else { open = true; continue };
            let next = i.next_ip32();
            let reg = i.op0_register();
            let slot = saved.iter().position(|r| *r == reg);
            match i.mnemonic() {
                M::Push => {
                    st.0 -= 4;
                    if let (true, Some(k)) = (start && i.op0_kind() == OpKind::Register, slot) {
                        st.2[k].get_or_insert(st.0);
                    }
                }
                M::Pop => {
                    // Only pops of an epilogue count: nothing but pops, moves of eax and the end follow.
                    let mut p = next;
                    let end = loop {
                        let Some(j) = fetch(p) else { break false };
                        match j.mnemonic() {
                            M::Pop | M::Leave => p = j.next_ip32(),
                            M::Mov if j.op0_register() == R::ESP => p = j.next_ip32(),
                            M::Ret => break true,
                            _ => break false,
                        }
                    };
                    if let (true, Some(k)) = (end, slot) && st.2[k] == Some(st.0) { right += 1 }
                    if let (true, Some(k)) = (end, slot) && let Some(was) = st.2[k] && was != st.0 {
                        bad.insert(format!("{at:08x} pops {reg:?} at {}, saved at {was}", st.0));
                    }
                    st.0 += 4;
                }
                M::Leave => match st.1 {
                    Some(b) if st.0 != b && !fetch(at - 1).is_some_and(|j| j.mnemonic() == M::Pop) => { blind += 1; st.0 = b + 4; st.1 = None } Some(b) => { st.0 = b + 4; st.1 = None } None => open = true },
                M::Mov if reg == R::EBP && i.op1_register() == R::ESP => st.1 = Some(st.0),
                M::Mov if reg == R::ESP => match (i.op1_register(), st.1) { (R::EBP, Some(b)) => st.0 = b, _ => { open = true; continue } },
                M::Lea if reg == R::ESP => match (i.memory_base(), st.1) {
                    (R::EBP, Some(b)) if i.memory_index() == R::None => st.0 = b + i.memory_displacement32() as i32,
                    (R::ESP, _) if i.memory_index() == R::None => st.0 += i.memory_displacement32() as i32,
                    _ => { open = true; continue }
                },
                M::Sub | M::Add | M::And | M::Xchg if reg == R::ESP => {
                    let v = i.immediate(if i.op1_kind() == OpKind::Register { open = true; continue } else { 1 }) as i32;
                    match i.mnemonic() { M::Sub => st.0 -= v, M::Add => st.0 += v, _ => { open = true; continue } }
                }
                M::Pushfd => st.0 -= 4,
                M::Popfd => st.0 += 4,
                M::Pushad | M::Popad | M::Enter => { open = true; continue }
                _ => {}
            }
            match i.flow_control() {
                FlowControl::Next => {}
                FlowControl::Call | FlowControl::IndirectCall => {
                    start = false;
                    let known = if i.flow_control() == FlowControl::Call { own.get(&i.near_branch32()) } else { None };
                    match known.or(site.get(&(e, at))) {
                        Some(&65535) | None => { open = true; continue }
                        Some(c) => { st.0 += c; calls.insert(at, (*c, i.flow_control() == FlowControl::IndirectCall)); }
                    }
                }
                FlowControl::ConditionalBranch => work.push((i.near_branch32(), st, false)),
                FlowControl::UnconditionalBranch => { work.push((i.near_branch32(), st, start)); continue }
                FlowControl::Return => { if st.0 != 0 { bad.insert(format!("{at:08x} returns at {}", st.0)); } continue }
                _ => { open = true; continue }
            }
            work.push((next, st, start));
        }
        println!("F\t{e:08x}\t{}\t{right}\t{blind}\t{}", if open { "open" } else { "whole" }, bad.iter().filter(|b| !b.contains("returns")).cloned().collect::<Vec<_>>().join("; "));
        let kind = if !bad.is_empty() { "bad" } else if open { "open" } else { "good" };
        *tally.entry((kind, t)).or_default() += 1;
        if !bad.is_empty() {
            let c: Vec<_> = calls.iter().filter(|c| c.1.1).map(|(a, c)| format!("{}@{a:08x}", c.0)).collect();
            let b: Vec<_> = bad.into_iter().take(4).collect();
            println!("{e:08x}\t{}\t{}\t{}\t{}", if t { "target" } else { "-" }, if open { "open" } else { "whole" }, b.join("; "), c.join(" "));
        }
    }
    eprintln!("{tally:?}");
}
