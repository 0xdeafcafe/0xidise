//! Editable endpoints for a workspace. Keys and Rust identifiers are derived
//! from addresses, never from untrusted names in the input image.
use super::{Convention, runtime};
use crate::{binary::Translation, ir::HostTarget};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

const DIR: &str = "crates/runtime/src/stubs";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Import(u32),
    Direct(u32, u16),
    Site(u32, u16),
}

fn callers(t: &Translation) -> BTreeMap<Key, BTreeSet<u32>> {
    let mut keys = BTreeMap::<_, BTreeSet<_>>::new();
    for edge in &t.graph.boundaries {
        let (HostTarget::Explicit(id) | HostTarget::Missing(id)) = edge.target else {
            continue;
        };
        let key = if t.slots.contains_key(&id) {
            Key::Import(id)
        } else if let Some(&n) = t.bridges.get(&id) {
            Key::Direct(id, n)
        } else {
            continue;
        };
        keys.entry(key).or_default().insert(edge.caller);
    }
    for &(caller, pc) in &t.graph.host_sites {
        let n = t.indirect_sites[&(caller, pc)];
        keys.entry(Key::Site(pc, n)).or_default().insert(caller);
    }
    keys
}

pub(in crate::binary) fn workspace(t: &Translation) -> (String, BTreeMap<String, String>) {
    let mut files = BTreeMap::<String, String>::new();
    let mut index = String::from(
        "endpoint\tkind\taddress\tslot\tlabel\tcleanup_bytes\tevidence\tcallers\tfile\n",
    );
    let mut root = String::from("use super::*;\n");
    let mut routes = BTreeMap::<(bool, u32), String>::new();
    let keys = callers(t);
    // Keep import hooks callable even if a declaration has no surviving caller.
    // Only reachable declarations belong in the handoff.
    for (&slot, sig) in &t.slots {
        let args = sig
            .args
            .iter()
            .map(|w| format!("{}, ", w.ty()))
            .collect::<String>();
        let args = args.trim_end();
        let result = sig.result.ty();
        writeln!(root, "\npub(super) fn import_{slot:08x}<M: Memory>(\n    _memory: &mut M,\n    _args: ({args}),\n) -> Result<Option<{result}>, M::Error> {{\n    Ok(None)\n}}").unwrap();
    }
    for (key, owners) in keys {
        let mut slot = None;
        let mut label = String::new();
        let mut evidence = BTreeSet::new();
        let (kind, addr, n) = match key {
            Key::Import(id) => {
                let sig = &t.slots[&id];
                slot = Some(id);
                label = sig.label();
                evidence.insert(match sig.abi {
                    Convention::Cdecl => "declared cdecl",
                    Convention::Stdcall => "declared stdcall",
                    Convention::Fastcall => "declared fastcall",
                });
                ("import", id, sig.cleanup() as u16)
            }
            Key::Direct(id, n) => {
                for &caller in &owners {
                    evidence.insert(
                        t.host_reasons
                            .get(&(caller, id))
                            .or_else(|| t.skipped.get(&id))
                            .copied()
                            .unwrap_or("guest call"),
                    );
                }
                ("direct", id, n)
            }
            Key::Site(pc, n) => {
                slot = t.site_slots.get(&pc).copied();
                if let Some((lib, name)) = slot.and_then(|s| t.import_names.get(&s)) {
                    // Bound expansion for many calls referencing one large PE name.
                    label = lib
                        .chars()
                        .chain(['!'])
                        .chain(name.chars())
                        .take(256)
                        .flat_map(char::escape_default)
                        .collect();
                }
                for &caller in &owners {
                    evidence.insert(
                        t.cleanup_sources
                            .get(&(caller, pc))
                            .copied()
                            .unwrap_or("zero"),
                    );
                }
                ("site", pc, n)
            }
        };
        let mut endpoint = format!("{kind}_{addr:08x}");
        let mut file = format!("{DIR}/mod.rs");
        if !matches!(key, Key::Import(_)) {
            // Different callers can share a tail but infer different cleanup.
            // Never install one implementation for conflicting contracts.
            if matches!(key, Key::Site(..)) {
                write!(endpoint, "_pop{n}").unwrap();
            }
            // Use stable 64 KiB address ranges so nearby endpoints share a file.
            // Adding a call elsewhere won't reshuffle existing implementations.
            let page = addr >> 16;
            let module = format!("{kind}_{page:04x}");
            let arms = routes
                .entry((matches!(key, Key::Site(..)), page))
                .or_insert_with(|| {
                    writeln!(root, "mod {module};").unwrap();
                    String::new()
                });
            file = format!("{DIR}/{module}.rs");
            let body = files
                .entry(file.clone())
                .or_insert_with(|| "use super::*;\n".into());
            writeln!(body, "\nfn {endpoint}<M: Memory>(\n    _memory: &mut M,\n    _call: GuestCall,\n) -> Result<Option<GuestRegisters>, M::Error> {{\n    Ok(None)\n}}").unwrap();
            writeln!(
                arms,
                "        ({addr:#010x}, {n}) => {endpoint}(memory, call),"
            )
            .unwrap();
        }
        let owners = owners
            .iter()
            .map(|id| format!("{id:08x}"))
            .collect::<Vec<_>>()
            .join(",");
        let evidence = evidence.into_iter().collect::<Vec<_>>().join(", ");
        let slot = slot.map(|id| format!("{id:08x}")).unwrap_or_default();
        writeln!(
            index,
            "{endpoint}\t{kind}\t{addr:08x}\t{slot}\t{label}\t{n}\t{evidence}\t{owners}\t{file}"
        )
        .unwrap();
    }
    root.push_str("\npub(super) fn guest_stub<M: Memory>(_memory: &mut M, call: GuestCall) -> Result<Option<GuestRegisters>, M::Error> {\n    let address = call.site.unwrap_or(call.target);\n    match (call.site.is_some(), address >> 16) {\n");
    for ((indirect, page), arms) in routes {
        let kind = if indirect { "site" } else { "direct" };
        let module = format!("{kind}_{page:04x}");
        writeln!(
            root,
            "        ({indirect}, {page:#x}) => {module}::dispatch(_memory, call, address),"
        )
        .unwrap();
        let body = files.get_mut(&format!("{DIR}/{module}.rs")).unwrap();
        writeln!(body, "\npub(super) fn dispatch<M: Memory>(memory: &mut M, call: GuestCall, address: u32) -> Result<Option<GuestRegisters>, M::Error> {{\n    match (address, call.cleanup_bytes) {{\n{arms}        _ => Ok(None),\n    }}\n}}").unwrap();
    }
    root.push_str("        _ => Ok(None),\n    }\n}\n");
    files.insert(format!("{DIR}/mod.rs"), root);
    files.insert("stubs.tsv".into(), index);
    files.insert("STUBS.md".into(), include_str!("STUBS.md").into());
    let source = runtime(
        &t.slots,
        t.graph.functions.values().any(|f| f.divides),
        t.graph.functions.values().any(|f| f.uses_machine),
        true,
    );
    (source, files)
}
