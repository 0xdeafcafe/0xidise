//! Say for each register what a caller finds in it after the call, and why a
//! register that the function does not return can be left out.
use super::{Batch, switch};
use crate::binary::{discover::Discovery, image::Image, lift};
use iced_x86::{Code, FlowControl, Instruction, InstructionInfoFactory, OpAccess};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Report order. ESP has a row of its own.
const ORDER: [&str; 7] = ["eax", "ecx", "edx", "ebx", "esi", "edi", "ebp"];

/// What the last lift of a function showed.
pub(super) struct Body {
    /// Registers that differ from their entry value at some return.
    pub changed: BTreeSet<&'static str>,
    /// Argument bytes that every return removes.
    pub cleanup: Option<u16>,
}

/// Functions that code nobody decoded may call directly.
pub(super) fn called_from_unknown_code(
    d: &Discovery,
    image: &Image<'_>,
    batch: &Batch,
) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    let known = |at: u32| {
        (d.code.range(..=at).rev().take(15)).any(|(_, i)| (i.ip32()..i.next_ip32()).contains(&at))
    };
    for s in image.sections.iter().filter(|s| s.code) {
        for (n, w) in s.bytes.windows(2).enumerate() {
            let at = s.base + n as u32;
            let long = |skip: usize| {
                let word = s.bytes.get(n + skip..n + skip + 4)?;
                let word = u32::from_le_bytes(word.try_into().ok()?);
                Some(at.wrapping_add(skip as u32 + 4).wrapping_add(word))
            };
            let (target, short) = match w {
                [0xe8 | 0xe9, _] => (long(1), false),
                [0x0f, 0x80..=0x8f] => (long(2), false),
                [0xeb | 0x70..=0x7f | 0xe0..=0xe3, by] => (
                    Some(at.wrapping_add(2).wrapping_add(*by as i8 as u32)),
                    true,
                ),
                _ => continue,
            };
            let Some(target) = target.filter(|t| batch.functions.contains_key(t)) else {
                continue;
            };
            let decoded = (d.code.get(&at)).is_some_and(|i| i.near_branch32() == target);
            // A short jump matches too often inside other instructions.
            if !decoded && !(short && known(at)) {
                out.insert(target);
            }
        }
    }
    out
}

/// Number of converted functions that call each one directly.
pub(super) fn callers(batch: &Batch) -> BTreeMap<u32, u32> {
    let mut callers = BTreeMap::<u32, u32>::new();
    for f in batch.functions.values() {
        let mut callees = Vec::new();
        crate::binary::regions::callees(&f.body, &batch.functions, &mut callees);
        for callee in callees.into_iter().collect::<BTreeSet<_>>() {
            *callers.entry(callee).or_default() += 1;
        }
    }
    callers
}

/// Code of a function, with the private arms of its jump tables. The flag says
/// that a jump through a table has cases nobody could list.
pub(super) fn body(d: &Discovery, image: &Image<'_>, id: u32) -> (Vec<Instruction>, bool) {
    let mut seen = BTreeSet::new();
    let mut work = vec![id];
    let mut out = Vec::new();
    let mut unknown = false;
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let known = d.code.get(&pc).copied();
        let Some(i) = known.or_else(|| switch::decode(image, pc)) else {
            unknown = true;
            continue;
        };
        out.push(i);
        let mut budget = 65536;
        if let Some(table) = switch::table(image, &i, &mut budget) {
            work.extend(table.cases);
        } else if i.is_jmp_near_indirect() && i.memory_index_scale() == 4 {
            let base = i.memory_displacement32();
            match switch::private_cases(image, id, base, &mut budget) {
                Some(cases) => work.extend(cases),
                None => unknown = true,
            }
        }
        if lift::direct_branch(&i) {
            work.push(i.near_branch32());
        }
        if !matches!(
            i.flow_control(),
            FlowControl::Return
                | FlowControl::UnconditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::Exception
        ) {
            work.push(i.next_ip32());
        }
    }
    (out, unknown)
}

/// One row per register of every function, in address order.
pub(super) fn report(
    d: &Discovery,
    image: &Image<'_>,
    batch: &Batch,
    bodies: &BTreeMap<u32, Body>,
    restored: &BTreeMap<u32, BTreeSet<&'static str>>,
) -> String {
    let callers = callers(batch);
    let open: BTreeSet<u32> = (batch.indirect_sites.iter())
        .filter(|&(_, &n)| n == lift::transfer::OPEN_CLEANUP)
        .map(|(&(id, _), _)| id)
        .collect();
    let mut rows = String::from("entry\tregister\tstatus\tcaller_count\tesp_delta_bytes\n");
    let mut info = InstructionInfoFactory::new();
    for (&id, body) in bodies {
        let names = (batch.extra_registers.get(&id)).map_or(&[][..], Vec::as_slice);
        let written = written(d, image, bodies, id, &mut info);
        for name in ORDER {
            let same = restored.get(&id).is_some_and(|r| r.contains(name));
            let (status, count) = if name == "eax" || names.contains(&name) {
                ("returned", None)
            } else if !body.changed.contains(name) && !written.contains(name) {
                ("unchanged", None)
            } else if !body.changed.contains(name) || same {
                ("restored", None)
            } else if !batch.outside.contains(&id) {
                let count = callers.get(&id).copied().unwrap_or(0);
                ("dropped_all_callers_known", Some(count))
            } else {
                // Without a proof the register counts as a result.
                ("returned", None)
            };
            let count = count.map_or(String::new(), |n| n.to_string());
            writeln!(rows, "{id:08x}\t{name}\t{status}\t{count}\t").unwrap();
        }
        // A jump to an unknown address leaves the cleanup to the target.
        let delta = body.cleanup.filter(|_| {
            !batch.stack_results.contains(&id)
                && !open.contains(&id)
                && crate::binary::frames::results(&batch.functions[&id].body).is_some()
        });
        match delta {
            Some(n) => writeln!(rows, "{id:08x}\tesp\trestored\t\t{}", 4 + u32::from(n)),
            None if batch.stack_results.contains(&id) => {
                writeln!(rows, "{id:08x}\tesp\treturned\t\t")
            }
            None => writeln!(rows, "{id:08x}\tesp\tunproven\t\t"),
        }
        .unwrap();
    }
    if let Ok(path) = std::env::var("OX_RESULTS") {
        // MEASUREMENT ONLY, never committed.
        let mut own = BTreeMap::new();
        for &id in batch.functions.keys() {
            let mut set = BTreeSet::new();
            for pc in crate::binary::regions::reach(image, &d.code, vec![id]) {
                let i = &d.code[&pc];
                if i.is_call_near() || i.is_call_near_indirect() { continue }
                for used in info.info(i).used_registers() {
                    if matches!(used.access(), OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess) { continue }
                    let full = used.register().full_register32();
                    let named = |r: usize| (lift::index(full) == Ok(r)).then_some(lift::INPUTS[r]);
                    set.extend(lift::RESULTS.into_iter().find_map(named));
                }
            }
            own.insert(id, set);
        }
        loop {
            let mut grew = false;
            for (&id, f) in &batch.functions {
                let mut callees = Vec::new();
                crate::binary::regions::callees(&f.body, &batch.functions, &mut callees);
                for c in callees {
                    let add = own[&c].clone();
                    let to = own.get_mut(&id).unwrap();
                    let n = to.len();
                    to.extend(add);
                    grew |= to.len() != n;
                }
            }
            if !grew { break }
        }
        let list: String = own.iter().map(|(id, s)| format!("{id:08x}\t{}\n", s.iter().copied().collect::<Vec<_>>().join(","))).collect();
        std::fs::write(format!("{path}/writes.tsv"), list).unwrap();
        std::fs::write(format!("{path}/results.tsv"), &rows).unwrap();
    }
    rows
}

/// Registers that the function's own instructions or its callees write.
fn written(
    d: &Discovery,
    image: &Image<'_>,
    bodies: &BTreeMap<u32, Body>,
    id: u32,
    info: &mut InstructionInfoFactory,
) -> BTreeSet<&'static str> {
    let mut out = BTreeSet::new();
    let (code, unknown) = body(d, image, id);
    if unknown {
        return ORDER.into();
    }
    for i in &code {
        if i.is_call_near() || i.is_call_near_indirect() {
            match bodies.get(&i.near_branch32()) {
                Some(b) if i.code() == Code::Call_rel32_32 => out.extend(&b.changed),
                _ => return ORDER.into(),
            }
            continue;
        }
        for used in info.info(i).used_registers() {
            if matches!(
                used.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
            ) {
                continue;
            }
            let full = used.register().full_register32();
            let named = |r: usize| (lift::index(full) == Ok(r)).then_some(lift::INPUTS[r]);
            out.extend(lift::RESULTS.into_iter().find_map(named));
        }
    }
    out
}
