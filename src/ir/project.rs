//! Write a closed link graph as an offline Cargo workspace. Module names
//! are hints. Only observed calls and shared layouts determine dependencies.
mod clusters;
mod domains;
mod families;
mod layout;
mod locals;
mod ownership;
mod typed;
mod view_files;
mod wiring;
use super::{HOST_SOURCE, LinkedGraph, MEMORY_SOURCE, RecoveredStruct, RustFunction, symbols};
pub use locals::Names;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
pub use wiring::{Wiring, check_project};

#[derive(Debug)]
pub struct Project {
    /// Implementation crates, excluding the root library and guest interface.
    pub crates: usize,
    pub functions: usize,
    /// Number of direct call sites across implementation crates.
    pub cross_crate_calls: usize,
    /// Local variables named from evidence, and those left as generated.
    pub names: Names,
}

#[derive(Default)]
struct Unit<'a> {
    functions: BTreeMap<u32, &'a RustFunction>,
    views: Vec<&'a RecoveredStruct>,
    shared_views: BTreeMap<&'a str, &'a RecoveredStruct>,
    // Original page in a fallback crate, or the head of a small island.
    pages: BTreeMap<u32, u32>,
    sections: BTreeMap<u32, String>,
    /// Shared guest types defined here, with the module holding their methods.
    types: BTreeMap<&'a str, &'a str>,
    /// The crate that this one was cut from, and its number from 2.
    part: Option<(String, usize)>,
}

#[derive(Default)]
struct IncomingCalls {
    callers: BTreeSet<u32>,
    sites: usize,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.into())
}

impl LinkedGraph {
    /// Every directly linked definition must be present. Unresolved host
    /// boundaries use the shared guest interface and keep their error paths.
    pub fn write_project(&self, dir: &Path) -> io::Result<Project> {
        self.write_workspace(dir, None, &[], None, None, None)
    }

    /// Use the same grouping evidence as a binary export. Existing symbols,
    /// dependencies and function bodies remain authoritative.
    pub fn write_project_with_index(
        &self,
        dir: &Path,
        index: &super::StringIndex,
    ) -> io::Result<Project> {
        self.write_workspace(dir, None, &[], Some(index), None, None)
    }

    fn packages(
        &self,
        index: Option<&super::StringIndex>,
        report: &mut String,
        dependencies: &mut String,
        clusters: &mut clusters::Clusters,
        chosen: &mut layout::Layout,
    ) -> io::Result<BTreeMap<String, Unit<'_>>> {
        let mut callers = BTreeMap::<u32, BTreeSet<u32>>::new();
        for (&id, f) in &self.functions {
            for &target in &f.linked_targets {
                if !self.functions.contains_key(&target) {
                    return Err(invalid(format!(
                        "missing definition {target:#x} called by {id:#x}"
                    )));
                }
                callers.entry(target).or_default().insert(id);
            }
        }
        let owners: BTreeSet<_> = self
            .structs
            .iter()
            .flat_map(|v| v.functions.iter().copied())
            .collect();
        // Hoist only leaf helpers with multiple independent callers. They
        // cannot depend back on a caller or take a shared record with them.
        let shared: BTreeSet<_> = callers
            .iter()
            .filter_map(|(&id, from)| {
                let f = &self.functions[&id];
                (from.len() > 1
                    && f.linked_targets.is_empty()
                    && !f.calls_host
                    && !owners.contains(&id)
                    && !f.symbol.contains("::"))
                .then_some(id)
            })
            .collect();

        // Bound each catch-all crate to 32 full pages. Roll over between
        // islands so a call or shared record is never split by the limit.
        let mut buckets = BTreeMap::new();
        let mut bucket = |role: &'static str, size: usize, id: u32| {
            let (name, count) = buckets.entry(role).or_insert_with(|| (role.to_owned(), 0));
            if *count + size > 1024 {
                *name = format!("{role}_{id:08x}");
                *count = 0;
            }
            *count += size;
            name.clone()
        };
        let mut units = BTreeMap::<String, Unit>::new();
        let islands = self.partition(Some(&shared));
        let folded = self.folded_destinations();
        // Allocate fallback names and pages before lifting groups out.
        // Otherwise removing one writer can rename thousands of later files.
        let mut fallback = BTreeMap::new();
        let mut layout = BTreeMap::<String, BTreeSet<u32>>::new();
        for island in &islands {
            let (&id, first) = island.functions.first_key_value().unwrap();
            let size = island.functions.len();
            if shared.contains(&id)
                || size >= 8
                || island.functions.values().any(|f| f.symbol.contains("::"))
            {
                continue;
            }
            let role = if size > 1 || !first.linked_targets.is_empty() {
                "linked"
            } else if first.calls_host {
                "external"
            } else if first.writes_memory {
                "writers"
            } else if first.reads_memory {
                "readers"
            } else {
                "pure"
            };
            let name = bucket(role, size, id);
            layout
                .entry(name.clone())
                .or_default()
                .extend(island.functions.keys().copied());
            fallback.insert(id, name);
        }
        let mut pages = BTreeMap::new();
        for ids in layout.values() {
            let (mut page, mut count, mut bytes) = (0, 0, 0);
            for &id in ids {
                if count == 0 || full(count, bytes) {
                    page = id;
                    count = 0;
                    bytes = 0;
                }
                pages.insert(id, page);
                count += 1;
                bytes += self.functions[&id].source.len();
            }
        }
        let grouped = match index {
            Some(index) => super::islands::group::combine(
                islands,
                index,
                &shared,
                |f| {
                    f.symbol
                        .split_once("::")
                        .is_some_and(|(module, _)| self.homes.contains_key(module))
                },
                report,
            ),
            None => islands.into_iter().map(|i| (i, false)).collect(),
        };
        for (island, learned) in grouped {
            let id = *island.functions.first_key_value().unwrap().0;
            let topics: BTreeSet<_> = island
                .functions
                .values()
                .filter_map(|f| f.symbol.split_once("::").map(|p| p.0))
                .collect();
            for name in &topics {
                if name.len() > 96 || !symbols::module_name(name) {
                    return Err(invalid("invalid project module name"));
                }
            }
            let name = if shared.contains(&id) {
                "shared".into()
            } else if let Some(topic) = topics.first() {
                if topics.len() == 1 {
                    format!("topic_{topic}")
                } else if topics.len() <= 3 && topics.iter().map(|s| s.len()).sum::<usize>() <= 60 {
                    format!(
                        "group_{}",
                        topics.iter().copied().collect::<Vec<_>>().join("_")
                    )
                } else {
                    format!("group_{id:08x}")
                }
            } else if learned && island.functions.len() < 4 {
                bucket("related", island.functions.len(), id)
            } else if learned || island.functions.len() >= 8 {
                format!("group_{id:08x}")
            } else {
                fallback
                    .remove(&id)
                    .expect("fallback assigned before grouping")
            };
            let unit = units.entry(name).or_default();
            if learned && topics.is_empty() && island.functions.len() < 4 {
                unit.pages.extend(island.functions.keys().map(|&f| (f, id)));
            } else if !learned && topics.is_empty() {
                for &f in island.functions.keys() {
                    if let Some(&page) = pages.get(&f) {
                        unit.pages.insert(f, page);
                    }
                }
            }
            unit.functions.extend(island.functions);
            unit.views.extend(
                island
                    .structs
                    .into_iter()
                    .filter(|v| !folded.contains(v.name.as_str())),
            );
        }
        if !self.crates.is_empty() {
            let (units, layout) = layout::arrange(self, units, dependencies);
            *chosen = layout;
            return Ok(units);
        }
        let fallback = super::StringIndex::default();
        let index = index.or((!self.homes.is_empty()).then_some(&fallback));
        Ok(match index {
            Some(index) => {
                domains::arrange(self, units, index, &shared, &pages, dependencies, clusters)
            }
            None => units,
        })
    }

    pub(crate) fn write_workspace(
        &self,
        dir: &Path,
        hooks: Option<(&str, &BTreeMap<String, String>)>,
        reports: &[(&str, String)],
        context: Option<&super::StringIndex>,
        matches: Option<&crate::retrieval::Matches>,
        runner: Option<&BTreeMap<String, Vec<u8>>>,
    ) -> io::Result<Project> {
        if self.functions.is_empty() && runner.is_none() {
            return Err(invalid("no supported functions"));
        }
        let mut grouping = String::new();
        let mut dependencies = String::new();
        let mut clusters = clusters::Clusters::default();
        let mut layout = layout::Layout::default();
        let units = self.packages(
            context,
            &mut grouping,
            &mut dependencies,
            &mut clusters,
            &mut layout,
        )?;
        let owners = units
            .iter()
            .flat_map(|(name, unit)| unit.functions.keys().map(move |&id| (id, name.as_str())))
            .collect::<BTreeMap<_, _>>();
        let mut project = Project {
            crates: units.len(),
            functions: self.functions.len(),
            cross_crate_calls: 0,
            names: Names::default(),
        };
        let mut files = Files::default();
        let host = self.functions.values().any(|f| f.calls_host);
        let mut runtime = MEMORY_SOURCE.to_string();
        super::tables::emit(self, &mut runtime);
        if self.functions.values().any(|f| f.divides) {
            runtime.push_str(super::DIVISION_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_handle) {
            runtime.push_str(super::HANDLE_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_float32) {
            runtime.push_str(super::FLOAT32_SOURCE);
        }
        if self.functions.values().any(RustFunction::uses_extended) {
            runtime.push_str(super::EXTENDED_SOURCE);
        }
        if self.functions.values().any(|f| f.uses_machine) {
            runtime.push_str(super::MACHINE_SOURCE);
        }
        if host {
            runtime.push_str(HOST_SOURCE);
            if let Some((source, extra)) = hooks {
                runtime.push_str(source);
                for (path, contents) in extra {
                    files.add(path, contents.clone());
                }
            }
        }
        let type_homes: typed::Homes<'_> = units
            .iter()
            .flat_map(|(name, unit)| unit.types.keys().map(move |&ty| (ty, name.as_str())))
            .collect();
        if !self.types.is_empty() {
            runtime.push_str(super::FRAME_SOURCE);
            runtime.push_str("\npub mod types;\n");
            typed::shared(self, &type_homes, &mut files);
        }
        let shared_views: BTreeMap<_, _> = units
            .values()
            .flat_map(|unit| unit.shared_views.iter().map(|(&key, &view)| (key, view)))
            .collect();
        if !shared_views.is_empty() {
            runtime.push_str("\npub mod shared_views;\n");
            let mut source = String::new();
            if shared_views
                .values()
                .any(|v| v.source.contains("impl Memory"))
            {
                source.push_str("use super::Memory;\n");
            }
            if shared_views
                .values()
                .any(|v| v.source.contains("table: GuestTable"))
            {
                source.push_str("use super::GuestTable;\n");
            }
            let named: BTreeSet<_> = shared_views
                .values()
                .flat_map(|v| v.fields.iter().filter_map(|f| f.pointee.as_deref()))
                .filter(|name| self.types.contains_key(*name))
                .collect();
            for name in named {
                writeln!(source, "use super::types::{name};").unwrap();
            }
            for view in shared_views.values() {
                writeln!(source, "\n{}", view_source(view, "pub")).unwrap();
            }
            files.add("crates/runtime/src/shared_views.rs", source);
        }
        files.add("crates/runtime/src/lib.rs", runtime);
        files.add("crates/runtime/Cargo.toml", manifest("ox_runtime"));
        let mut root = manifest("oxidised");
        root.push_str("\n[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n\n[dependencies]\nox_runtime = { path = \"crates/runtime\" }\n");
        let mut exports = String::from("pub use ::ox_runtime::*;\n");
        let mut readme = String::from(
            "# Recovered Rust\n\nRun `oxidise check .` to audit direct calls and `cargo check --workspace --offline` to type-check the crates. The root library re-exports every recovered function. [Index](index.tsv) maps guest addresses to source files and calls.\n\n[Guest interfaces](crates/runtime/src/lib.rs) define memory and external calls. Isolated crates can still access the same guest memory.\n\n",
        );
        if let Some((_, rows)) = reports.iter().find(|(name, _)| *name == "frame_blocks.tsv")
            && rows.lines().nth(1).is_some()
        {
            readme.push_str("[Frame blocks](frame_blocks.tsv) resume inside an existing function. Pass the owner's return slot address and the live machine state at the block. Do not call them as fresh functions.\n\n");
        }
        if !shared_views.is_empty() {
            readme.push_str("[Shared records](crates/runtime/src/shared_views.rs) provides common guest layouts for independent crates.\n\n");
        }
        if hooks.is_some() {
            readme.push_str("[Stub endpoints](stubs.tsv) lists unresolved calls and their Rust files. [Implementation guide](STUBS.md) covers dispatch, evidence and tests.\n\n");
        }
        let machine = self.functions.values().filter(|f| f.uses_machine).count();
        if machine != 0 {
            writeln!(
                readme,
                "**{machine} functions need a `Machine`** for processor state such as the timestamp counter or `fsin`.\n"
            ).unwrap();
        }
        let bridged = self
            .functions
            .values()
            .filter(|f| f.calls_word_host)
            .count();
        if bridged != 0 {
            writeln!(
                readme,
                "**{bridged} functions need a `WordHost`**, directly or through another function. The workspace builds without a host. To call these functions, supply the missing implementations or return an error."
            ).unwrap();
            if reports
                .iter()
                .any(|(file, _)| *file == "bridge_targets.tsv")
            {
                writeln!(readme, "\n[Guest targets](bridge_targets.tsv) ranks missing functions by how many entries have no other host dependency. [Call sites](bridges.tsv) lists callers and return cleanup.").unwrap();
            }
            if hooks.is_some() {
                readme.push_str(
                    r#"
With `Hooks`, bind an implementation by the **actual guest destination**.
Pass the callee's cleanup in bytes. Use the same host for typed imports.

```rust
let mut host = Hooks::new(memory);
host.bind_guest(target, 4, |mem, call| {
    let output = call.argument(mem, 0)?;
    mem.write(output, 4, 42)?;
    Ok(call.returning(0))
});
```

This example assumes one stack argument and a four-byte callee cleanup.
Missing targets log the register words and stop with `HookError::MissingGuest`.
`host.fallback_guest(target, 4, error_code)` opts one address into a logged
EAX result. It leaves output buffers untouched. Use `unbind_guest` to remove it.
"#,
                );
            }
            readme.push('\n');
        }
        let mut incoming = BTreeMap::<&str, BTreeMap<u32, IncomingCalls>>::new();
        let mut spread = BTreeMap::<&str, BTreeSet<&str>>::new();
        let mut crates = String::new();
        crates.push_str("| Crate | Functions | Views | Direct imports |\n|---|---:|---:|---:|\n");
        for (name, unit) in &units {
            writeln!(root, "ox_{name} = {{ path = \"crates/{name}\" }}").unwrap();
            writeln!(exports, "pub use ::ox_{name}::*;").unwrap();
            let mut imports = BTreeMap::new();
            for (&caller, f) in &unit.functions {
                if let Some((topic, _)) = f.symbol.split_once("::") {
                    spread.entry(topic).or_default().insert(name);
                }
                for &target in &f.linked_targets {
                    if !unit.functions.contains_key(&target) {
                        let owner = owners[&target];
                        imports.insert(target, (owner, self.functions[&target].symbol.as_str()));
                        let uses = incoming
                            .entry(owner)
                            .or_default()
                            .entry(target)
                            .or_default();
                        uses.sites += 1;
                        uses.callers.insert(caller);
                        project.cross_crate_calls += 1;
                    }
                }
            }
            writeln!(
                crates,
                "| [{name}](crates/{name}/README.md) | {} | {} | {} |",
                unit.functions.len(),
                unit.views.len(),
                imports.len()
            )
            .unwrap();
            unit.write(name, imports, self, &type_homes, &layout, &mut files);
        }
        // Two crates can hold parts of one topic. Name both here, or the
        // exports above would leave the topic ambiguous.
        for (topic, owners) in spread.iter().filter(|(_, owners)| owners.len() > 1) {
            writeln!(exports, "pub mod {topic} {{").unwrap();
            for owner in owners {
                writeln!(exports, "    pub use ::ox_{owner}::{topic}::*;").unwrap();
            }
            exports.push_str("}\n");
        }
        if let Some(shared_uses) = incoming.get("shared") {
            let mut ranked: Vec<_> = shared_uses.iter().collect();
            ranked.sort_by_key(|(_, uses)| std::cmp::Reverse(uses.sites));
            readme.push_str("## Most used shared functions\n\n| Function | Direct callers | Call sites |\n|---|---:|---:|\n");
            for (id, uses) in ranked.into_iter().take(5) {
                let (_, file, line) = &files.index[id];
                let symbol = &self.functions[id].symbol;
                writeln!(
                    readme,
                    "| [`{symbol}`]({file}#L{line}) | {} | {} |",
                    uses.callers.len(),
                    uses.sites
                )
                .unwrap();
            }
            readme.push_str("\n## Crates\n\n");
        }
        readme.push_str(&crates);
        if runner.is_some() {
            root.push_str("\n[profile.dev]\ndebug = 0\n");
        }
        files.add("Cargo.toml", root);
        files.add("src/lib.rs", exports);
        let mut index = String::from("entry\tsymbol\tcrate\tfile\tline\tcallees\n");
        for (&id, (name, file, line)) in &files.index {
            let f = &self.functions[&id];
            let calls = f
                .linked_targets
                .iter()
                .map(|t| format!("{t:08x}"))
                .collect::<Vec<_>>()
                .join(",");
            writeln!(
                index,
                "{id:08x}\t{}\t{name}\t{file}\t{line}\t{calls}",
                f.symbol
            )
            .unwrap();
        }
        files.add("index.tsv", index);
        ownership::write_fields(self, &mut files, &mut readme);
        if !self.types.is_empty() {
            let named = self.contracts.len();
            writeln!(readme, "\n{} of {named} functions with a confirmed C++ signature have a typed entry point: methods on the class handle, or functions in a module ending in `_api`. Each one lays out the guest call from a `Frame` and runs the lifted body. [Shared types](types.tsv) lists every handle and enumeration. [Conflicts](conflicts.tsv) lists signatures the code contradicts.", files.typed.len()).unwrap();
            if !self.crates.is_empty() {
                let functions = self.placements.values();
                let unplaced = units.get(super::homes::UNPLACED);
                let unplaced = unplaced.map_or(0, |unit| unit.functions.len());
                writeln!(readme, "\n**This workspace does not build as a whole.** {} calls and type uses point the wrong way between the chosen crates. Cargo cannot link them, so they are left out of the manifests and listed in [layout conflicts](layout-conflicts.tsv). Export without `--layout` to type-check the same bodies. {unplaced} of {} functions are [unplaced](unplaced.tsv).", layout.rows, functions.len()).unwrap();
                files.add("layout-conflicts.tsv", layout.conflicts.clone());
                files.add("unplaced.tsv", self.unplaced.clone());
            }
            if let Some(owners) = &self.owners {
                files.add("owner_accesses.tsv", owners.accesses_tsv());
                files.add("owner_conflicts.tsv", owners.conflicts_tsv());
            }
            files.add("placement.tsv", super::homes::report(self));
            files.add("types.tsv", typed::report(self, &type_homes));
            let rows = files
                .typed
                .iter()
                .fold(String::from("entry\n"), |mut out, id| {
                    writeln!(out, "{id:08x}").unwrap();
                    out
                });
            files.add("typed_entries.tsv", rows);
        }
        if let Some(matches) = matches {
            let mut rows =
                String::from("reference\tpriority\ttarget\tscore\tsymbol\tcrate\tfile\tline\n");
            let mut linked = 0;
            for (addr, choice) in matches.decisions() {
                let Some((id, score)) = choice else {
                    writeln!(rows, "{addr:08x}\tabstain\t-\t-\t\t\t\t").unwrap();
                    continue;
                };
                write!(rows, "{addr:08x}\treview\t{id:08x}\t{score:.6}\t").unwrap();
                if let Some((name, file, line)) = files.index.get(&id) {
                    linked += 1;
                    writeln!(
                        rows,
                        "{}\t{name}\t{file}\t{line}",
                        self.functions[&id].symbol
                    )
                    .unwrap();
                } else {
                    rows.push_str("\t\t\t\n")
                }
            }
            files.add("matches.tsv", rows);
            writeln!(readme,"\n[Reference matches](matches.tsv) has {} suggestions, {linked} with generated source locations. Empty locations mean the target was not emitted. Scores are for review only. No names or code were transferred.",matches.suggestions()).unwrap();
        }
        if let Some(index) = context {
            clusters.write(self, &mut files, &mut readme);
            ownership::write(index, &mut files, &mut readme);
        }
        for (name, unit) in &units {
            let mut list = format!(
                "# ox_{name}\n\n[Workspace](../../README.md) · [Manifest](Cargo.toml) · [Library](src/lib.rs)"
            );
            if files
                .source
                .contains_key(&format!("crates/{name}/state.md"))
            {
                list.push_str(" · [Global state](state.md)");
            }
            if !unit.views.is_empty() {
                list.push_str(" · [Memory map](memory.md)");
            }
            list.push_str("\n\n| Entry | Function | Calls |\n|---|---|---|\n");
            let link = |id: &u32| {
                let (owner, file, line) = &files.index[id];
                let symbol = &self.functions[id].symbol;
                let prefix = if owner == name {
                    String::new()
                } else {
                    format!("ox_{owner}::")
                };
                format!("[`{prefix}{symbol}`](../../{file}#L{line})")
            };
            for (id, f) in &unit.functions {
                let mut counts = BTreeMap::new();
                for target in &f.linked_targets {
                    *counts.entry(target).or_insert(0) += 1;
                }
                let calls = counts
                    .into_iter()
                    .map(|(target, n)| {
                        if n == 1 {
                            link(target)
                        } else {
                            format!("{} ×{n}", link(target))
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(list, "| `{id:08x}` | {} | {calls} |", link(id)).unwrap();
            }
            if let Some(callers) = incoming.get(name.as_str()) {
                list.push_str("\n## Called from\n\n| Function | Direct callers |\n|---|---|\n");
                for (id, uses) in callers {
                    let callers = uses.callers.iter().map(link).collect::<Vec<_>>().join(", ");
                    writeln!(list, "| {} | {callers} |", link(id)).unwrap();
                }
            }
            if !unit.views.is_empty() {
                let mut map = format!(
                    "# ox_{name} memory map\n\n[Functions](README.md) · Offsets are bytes from the guest address. Views can alias.\n"
                );
                for (page, views) in view_files::pages(unit) {
                    writeln!(map, "\n## [{page}](src/views/{page}.rs)\n").unwrap();
                    for view in views {
                        let users = view
                            .functions
                            .iter()
                            .filter(|id| unit.functions.contains_key(id))
                            .map(link)
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(map,"### `{}`\n\n{users}\n\n| Offset | Field | Type | Readers | Writers |\n|---|---|---|---|---|",view.name).unwrap();
                        for field in &view.fields {
                            let links = |ids: &BTreeSet<u32>| {
                                ids.iter().map(link).collect::<Vec<_>>().join(", ")
                            };
                            let mut ty = field.ty.rust().to_owned();
                            if let Some(target) = &field.pointee {
                                write!(ty, " → {target}").unwrap();
                            }
                            writeln!(
                                map,
                                "| `{:#x}` | `{}` | `{ty}` | {} | {} |",
                                field.offset,
                                field.name,
                                links(&field.readers),
                                links(&field.writers)
                            )
                            .unwrap();
                        }
                        map.push('\n');
                    }
                }
                files.add(&format!("crates/{name}/memory.md"), map);
            }
            files.add(&format!("crates/{name}/README.md"), list);
        }
        for (file, text) in reports {
            writeln!(readme, "\n[{file}]({file})").unwrap();
            files.add(file, text.clone());
        }
        if context.is_some() {
            readme.push_str("\n[Island evidence](islands.tsv) lists grouping hints accepted by the workspace writer.\n");
            files.add("islands.tsv", grouping);
            readme.push_str("\n[Crate dependencies](dependencies.tsv) shows which proposed crates had to stay together. Shared private types require both directions.\n");
            files.add("dependencies.tsv", dependencies);
            let mut rows = String::from("crate\tparent\tpart\n");
            for (name, unit) in &units {
                if let Some((parent, n)) = &unit.part {
                    writeln!(rows, "{name}\t{parent}\t{n}").unwrap();
                }
            }
            readme.push_str("\n[Crate parts](crate-parts.tsv) lists the crates cut from one that was too long to compile. The first part keeps the name, and later ones add `_part_2`, `_part_3` and so on.\n");
            files.add("crate-parts.tsv", rows);
        }
        if !self.relations.is_empty() {
            readme.push_str("\n[Shared views](relations.tsv) lists layout and callback evidence. A view is a guest address and grants no exclusive access.\n");
            files.add("relations.tsv", super::relations::report(&self.relations));
        }
        if runner.is_some() {
            readme.push_str("\n## Linux entry\n\nRun `cargo run --offline -- ARGS...`. The binary uses separately lowered [machine blocks](src/blocks) with a limited Linux host. Set `OX_CHECK=1` to replay eligible leaf calls through the structured library and compare the results and ordered accesses. Set `OX_BLOCKS=1` to log visited blocks. Unsupported paths stop with diagnostics and status 125. [Traps](runner_traps.tsv) lists unsupported instructions in generated blocks. The load files contain private input image data.\n");
        }
        files.add("README.md", readme);
        let ignore = if runner.is_some() {
            "/target/\n/src/load_*.bin\n"
        } else {
            "/target/\n"
        };
        files.add(".gitignore", ignore.into());
        project.names = files.name_locals();
        let wiring = wiring::verify(
            &files.source["index.tsv"],
            files.source.get("entries.tsv").map(String::as_str),
            |path| {
                files
                    .source
                    .get(path)
                    .map(|s| std::borrow::Cow::Borrowed(s.as_str()))
                    .ok_or_else(|| invalid(format!("missing {path}")))
            },
        )?;
        if wiring.functions != self.functions.len()
            || wiring.cross_crate != project.cross_crate_calls
        {
            return Err(invalid("workspace wiring disagrees with linked graph"));
        }
        files.save(dir, runner)?;
        Ok(project)
    }
}

fn full(functions: usize, bytes: usize) -> bool {
    functions >= 32 || bytes >= 48 * 1024
}

fn manifest(name: &str) -> String {
    format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n"
    )
}

#[derive(Default)]
struct Files {
    source: BTreeMap<String, String>,
    index: BTreeMap<u32, (String, String, usize)>,
    /// Functions with a typed entry point.
    typed: BTreeSet<u32>,
}

impl Files {
    fn add(&mut self, path: &str, content: String) {
        assert!(self.source.insert(path.to_owned(), content).is_none());
    }
    /// Name the locals of every recovered function. Interfaces come first, so a
    /// call can name its arguments whichever file defines the callee.
    fn name_locals(&mut self) -> Names {
        let mut files: Vec<_> = (self.source.iter_mut())
            .filter(|(path, _)| {
                path.starts_with("crates/")
                    && !path.starts_with("crates/runtime/")
                    && path.ends_with(".rs")
            })
            .map(|(_, text)| text)
            .collect();
        let mut interfaces = locals::Interfaces::default();
        for text in &files {
            interfaces.read(text);
        }
        let workers = std::thread::available_parallelism().map_or(1, usize::from);
        let size = files.len().div_ceil(workers).max(1);
        let mut names = Names::default();
        std::thread::scope(|scope| {
            let running: Vec<_> = (files.chunks_mut(size))
                .map(|part| {
                    scope.spawn(|| {
                        let mut names = Names::default();
                        for text in part {
                            let (renamed, found) = locals::apply(text, &interfaces);
                            **text = renamed;
                            names.add(found);
                        }
                        names
                    })
                })
                .collect();
            for part in running {
                names.add(part.join().expect("naming worker"));
            }
        });
        names
    }
    fn save(self, dir: &Path, runner: Option<&BTreeMap<String, Vec<u8>>>) -> io::Result<()> {
        // Never merge with a user's edited export or follow a pre-existing
        // destination. Write the root manifest last.
        if let Some(parent) = dir.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::create_dir(dir)?;
        let write = |path: &str, text: &[u8]| -> io::Result<()> {
            let file = dir.join(path);
            fs::create_dir_all(file.parent().unwrap())?;
            fs::File::create_new(&file)?.write_all(text)
        };
        for (path, text) in &self.source {
            if path != "Cargo.toml" {
                write(path, text.as_bytes())?;
            }
        }
        for (path, data) in runner.into_iter().flatten() {
            write(path, data)?;
        }
        write("Cargo.toml", self.source["Cargo.toml"].as_bytes())
    }
}

fn view_source(view: &RecoveredStruct, visibility: &str) -> String {
    view.source
        .replace(
            &format!("struct {}(u32);", view.name),
            &format!("{visibility} struct {}({visibility} u32);", view.name),
        )
        .replace("\n    fn ", &format!("\n    {visibility} fn "))
}

impl Unit<'_> {
    fn write(
        &self,
        name: &str,
        imports: BTreeMap<u32, (&str, &str)>,
        graph: &LinkedGraph,
        type_homes: &typed::Homes<'_>,
        layout: &layout::Layout,
        files: &mut Files,
    ) {
        let linked = |to: &str| !layout.omitted.iter().any(|(a, b)| a == name && b == to);
        let dir = format!("crates/{name}");
        let mut manifest = manifest(&format!("ox_{name}"));
        let mut lib = String::new();
        let types = typed::dependencies(self, graph, name, type_homes);
        let runtime = !self.shared_views.is_empty()
            || !graph.types.is_empty()
            || self.functions.values().any(|f| {
                f.divides
                    || f.writes_memory
                    || f.uses_wide_memory
                    || f.calls_host
                    || !f.tables.is_empty()
                    || f.uses_handle()
                    || f.uses_float32()
                    || f.uses_extended()
            });
        if runtime || !imports.is_empty() || !types.is_empty() {
            manifest.push_str("\n[dependencies]\n");
        }
        if runtime {
            manifest.push_str("ox_runtime = { path = \"../runtime\" }\n");
        }
        let mut deps = types;
        let mut paths = BTreeSet::new();
        let mut sources = BTreeMap::<&str, BTreeSet<&str>>::new();
        let local = self.functions.values().map(|f| (name, f.symbol.as_str()));
        for (owner, symbol) in local.chain(imports.values().copied()) {
            if let Some((topic, _)) = symbol.split_once("::") {
                sources.entry(topic).or_default().insert(owner);
            }
        }
        // A topic spread over crates needs one module that joins its parts.
        let mut joined = BTreeMap::<&str, BTreeSet<String>>::new();
        for &(owner, symbol) in imports.values() {
            deps.insert(owner);
            let item = symbol.split("::").next().unwrap();
            if sources.get(item).is_some_and(|owners| owners.len() > 1) {
                let uses = joined.entry(item).or_default();
                if linked(owner) {
                    uses.insert(format!("    pub(crate) use ::ox_{owner}::{symbol};\n"));
                }
            } else {
                paths.insert((owner, item));
            }
        }
        for dep in deps.into_iter().filter(|dep| linked(dep)) {
            writeln!(manifest, "ox_{dep} = {{ path = \"../{dep}\" }}").unwrap();
        }
        for (dep, item) in paths.into_iter().filter(|(dep, _)| linked(dep)) {
            writeln!(lib, "use ::ox_{dep}::{item};").unwrap();
        }
        files.add(&format!("{dir}/Cargo.toml"), manifest);
        let mut owners = BTreeMap::<u32, Vec<&str>>::new();
        for view in self.shared_views.values() {
            for id in &view.functions {
                owners.entry(*id).or_default().push(&view.name);
            }
        }
        if !self.views.is_empty() {
            lib.push_str("#[path = \"views/mod.rs\"]\nmod __views;\n");
            let mut views = String::new();
            for (page, chunk) in view_files::pages(self) {
                writeln!(views, "mod {page};\npub(crate) use {page}::*;").unwrap();
                let mut source = String::new();
                if chunk.iter().any(|v| v.source.contains("impl Memory")) {
                    source.push_str("use ::ox_runtime::Memory;\n");
                }
                if chunk.iter().any(|v| v.source.contains("table: GuestTable")) {
                    source.push_str("use ::ox_runtime::GuestTable;\n");
                }
                let children = chunk
                    .iter()
                    .flat_map(|v| v.fields.iter().filter_map(|f| f.pointee.as_deref()))
                    .collect::<BTreeSet<_>>();
                for child in children {
                    if graph.types.contains_key(child) {
                        writeln!(source, "use {};", typed::import(child, name, type_homes))
                            .unwrap();
                    } else if self.shared_views.contains_key(child) {
                        writeln!(source, "use ::ox_runtime::shared_views::{child};").unwrap();
                    } else if !chunk.iter().any(|v| v.name == child) {
                        writeln!(source, "use super::{child};").unwrap();
                    }
                }
                for v in chunk {
                    for &id in &v.functions {
                        owners.entry(id).or_default().push(&v.name);
                    }
                    writeln!(source, "\n{}", view_source(v, "pub(crate)")).unwrap();
                }
                files.add(&format!("{dir}/src/views/{page}.rs"), source);
            }
            files.add(&format!("{dir}/src/views/mod.rs"), views);
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (&id, &f) in &self.functions {
            let topic = f.symbol.split_once("::").map(|p| p.0);
            groups
                .entry((topic, self.sections.get(&id), self.pages.get(&id).copied()))
                .or_default()
                .push((id, f));
        }
        for ((topic, section, reserved), functions) in groups {
            let mut start = 0;
            let mut pages = Vec::new();
            while start < functions.len() {
                let mut end = start;
                let mut size = 0;
                while end < functions.len() {
                    let bytes = functions[end].1.source.len();
                    if end > start && full(end - start, size + bytes) {
                        break;
                    }
                    size += bytes;
                    end += 1;
                }
                let part = &functions[start..end];
                let head = if start == 0 {
                    reserved.unwrap_or(part[0].0)
                } else {
                    part[0].0
                };
                let placed = topic.filter(|t| graph.homes.contains_key(*t));
                let page = if let Some(topic) = placed {
                    format!("{topic}_part_{}", pages.len() + 1)
                } else if section.is_some() {
                    format!("__section_{:08x}", part[0].0)
                } else {
                    format!("part_{head:08x}")
                };
                let file = if let Some(topic) = topic {
                    let area = graph.homes.get(topic).map_or("modules", String::as_str);
                    let area = if area.is_empty() {
                        String::new()
                    } else {
                        format!("{area}/")
                    };
                    if start == 0 && end == functions.len() && !joined.contains_key(topic) {
                        let file = format!("{area}{topic}.rs");
                        if !area.is_empty() {
                            writeln!(lib, "#[path = {file:?}]").unwrap();
                        }
                        writeln!(lib, "pub mod {topic};").unwrap();
                        file
                    } else {
                        let file = format!("{area}{topic}/{page}.rs");
                        writeln!(lib, "#[path = {file:?}]\nmod {page};").unwrap();
                        pages.push(page);
                        file
                    }
                } else {
                    let file = if let Some(section) = section {
                        let path = if reserved.is_some() {
                            format!("sections/{section}/{head:08x}.rs")
                        } else if start == 0 && end == functions.len() {
                            format!("sections/{section}.rs")
                        } else {
                            format!("sections/{section}/{}.rs", pages.len() + 1)
                        };
                        writeln!(lib, "#[path = {path:?}]").unwrap();
                        path
                    } else {
                        format!("{page}.rs")
                    };
                    writeln!(lib, "mod {page};").unwrap();
                    pages.push(page.clone());
                    file
                };
                let path = format!("{dir}/src/{file}");
                let mut uses = BTreeSet::new();
                for &(id, f) in part {
                    uses.extend(f.tables.keys().map(|name| format!("::ox_runtime::{name}")));
                    if f.checks_target {
                        uses.insert("::ox_runtime::TargetError".to_owned());
                    }
                    if f.checks_frame {
                        uses.insert("::ox_runtime::FrameError".to_owned());
                    }
                    if f.divides {
                        uses.insert("::ox_runtime::DivideError".to_owned());
                    }
                    if f.uses_machine {
                        uses.insert("::ox_runtime::Machine".to_owned());
                    }
                    for name in f.support_types() {
                        uses.insert(format!("::ox_runtime::{name}"));
                    }
                    if f.uses_wide_memory {
                        uses.insert("::ox_runtime::WideMemory".to_owned());
                    }
                    if f.uses_handle() {
                        uses.insert("::ox_runtime::GuestHandle".to_owned());
                    }
                    if f.uses_float32() {
                        uses.insert("::ox_runtime::Float32".to_owned());
                    }
                    if f.uses_extended() {
                        uses.insert("::ox_runtime::Extended".to_owned());
                    }
                    if f.calls_host {
                        uses.insert(
                            if f.calls_word_host {
                                "::ox_runtime::WordHost"
                            } else {
                                "::ox_runtime::Host"
                            }
                            .to_owned(),
                        );
                        if f.source.contains("Transfer::") {
                            uses.insert("::ox_runtime::Transfer".to_owned());
                        }
                    } else if f.writes_memory && !f.uses_wide_memory {
                        uses.insert("::ox_runtime::Memory".to_owned());
                    }
                    for ty in super::contracts::mentioned(&f.source, &graph.types) {
                        uses.insert(typed::import(ty, name, type_homes));
                    }
                    for v in owners.get(&id).into_iter().flatten() {
                        if f.uses_view(v) {
                            let path = if self.shared_views.contains_key(v) {
                                "::ox_runtime::shared_views"
                            } else {
                                "crate::__views"
                            };
                            uses.insert(format!("{path}::{v}"));
                        }
                    }
                    if topic.is_none() {
                        for target in &f.linked_targets {
                            if !part.iter().any(|(id, _)| id == target) {
                                let callee = self.functions.get(target).map_or_else(
                                    || imports[target].1.to_owned(),
                                    |f| f.symbol.clone(),
                                );
                                uses.insert(format!(
                                    "super::{}",
                                    callee.split("::").next().unwrap()
                                ));
                            }
                        }
                    }
                }
                let mut text = String::new();
                for import in uses {
                    writeln!(text, "use {import};").unwrap();
                }
                let mut line = text.lines().count() + 1;
                for &(id, f) in part {
                    if !text.is_empty() {
                        text.push('\n');
                        line += 1;
                    }
                    files
                        .index
                        .insert(id, (name.to_owned(), path.clone(), line));
                    writeln!(text, "{}", f.source.trim_end()).unwrap();
                    line += f.source.trim_end().lines().count();
                }
                files.add(&path, text);
                start = end;
            }
            if pages.is_empty() {
                continue;
            }
            if let Some(topic) = topic {
                writeln!(lib, "pub mod {topic} {{").unwrap();
                for page in pages {
                    writeln!(lib, "    pub use super::{page}::*;").unwrap();
                }
                lib.extend(joined.remove(topic).into_iter().flatten());
                lib.push_str("}\n");
            } else {
                for page in pages {
                    writeln!(lib, "pub use {page}::*;").unwrap();
                }
            }
        }
        for (topic, uses) in joined {
            writeln!(lib, "mod {topic} {{").unwrap();
            lib.extend(uses);
            lib.push_str("}\n");
        }
        typed::write(self, name, graph, type_homes, &mut lib, files);
        files.add(&format!("{dir}/src/lib.rs"), lib);
    }
}
