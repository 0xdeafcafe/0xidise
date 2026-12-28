//! Offline 32-bit x86 analysis. No execution, project symbols or plugins.
//! Functions project EAX and ordered data memory accesses. See [Translation].
// before-save
mod cache_strings; // before-save module
mod calls; // before-save module
pub mod clean; // before-save module
mod coverage; // before-save module
pub use coverage::BoundaryTier;
mod discover; // before-save module
pub use discover::{Boundary, BoundaryKind};
mod externals; // before-save module
pub use externals::Externals;
mod frames; // before-save module
mod image; // before-save module
mod lift; // before-save module
pub mod methods; // before-save module
pub mod oracle;
mod original; // before-save module
mod peel; // before-save module
pub mod profile; // before-save module
mod proposals; // before-save module
mod regions; // before-save module
mod shape; // before-save module
pub mod spoken;
pub use regions::Regions;
mod runner;
#[cfg(feature = "proposal-study")]
pub mod teacher;
mod workers; // before-save module
use profile::ControlChange;
pub use profile::Profile;

use crate::facts::{Facts, Kind};
use crate::ir::{LinkedGraph, MEMORY_SOURCE, StackLayout, Symbols};
use image::Image;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const STACK: StackLayout = StackLayout {
    pointer: 4,
    first_argument: 4,
    argument_stride: 4,
};

/// First failed dependency encountered while lifting a direct caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct BlockedCall {
    pub target: u32,
    /// First entry that failed for a reason other than a failed callee.
    pub root: u32,
    /// Direct call edges from the caller to that entry.
    pub depth: usize,
}

/// One network decision, including rejected hypotheses and abstentions.
#[derive(Clone, Copy, Debug, serde::Serialize)]
pub struct Proposal {
    pub contract: Option<(u8, u8)>,
    pub verdict: &'static str,
}

impl<'de> serde::Deserialize<'de> for Proposal {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        #[derive(serde::Deserialize)]
        struct Saved {
            contract: Option<(u8, u8)>,
            verdict: String,
        }
        let Saved { contract, verdict } = serde::Deserialize::deserialize(de)?;
        Ok(Self {
            contract,
            verdict: cache_strings::intern(verdict),
        })
    }
}

// end before-save
pub struct Translation {
    runner: Option<runner::Runner>,
    context: crate::ir::StringIndex,
    evidence: BTreeMap<u32, discover::Evidence>,
    slots: externals::Slots,
    // Absolute pointer operands are evidence, never assumed destinations.
    site_slots: BTreeMap<u32, u32>,
    import_names: BTreeMap<u32, (String, String)>,
    pub profile: Profile,
    /// Guest implementations required by surviving word calls and their RET cleanup in bytes.
    pub bridges: BTreeMap<u32, u16>,
    /// Register and memory calls keyed by (caller, instruction address).
    pub indirect_sites: BTreeMap<(u32, u32), u16>,
    cleanup_sources: BTreeMap<(u32, u32), &'static str>,
    host_reasons: BTreeMap<(u32, u32), &'static str>,
    /// Address, instruction and effect of decoded execution-mode writes.
    pub controls: BTreeMap<u32, (String, ControlChange)>,
    entries: BTreeSet<u32>,
    /// Guest memory accesses by region, and references to each image global.
    pub regions: Regions,
    pub format: &'static str,
    pub entry: u32,
    pub instructions: usize,
    pub graph: LinkedGraph,
    /// Per-entry predictions and the outcome of checking each hypothesis.
    pub proposals: BTreeMap<u32, Proposal>,
    /// Continuations only. Entry maps to (owner, bytes below its return slot).
    pub frame_blocks: BTreeMap<u32, (u32, u32)>,
    /// Address and decoded instruction where lifting stopped.
    pub blocked_at: BTreeMap<u32, (u32, String)>,
    pub blocked_by: BTreeMap<u32, BlockedCall>,
    /// When a caller consumes a changed register, its callee returns a
    /// tuple. The first field is EAX, followed by these registers in order.
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
    /// Declared names of words at fixed addresses.
    words: BTreeMap<u32, String>,
    /// Entries whose last result is ESP after RET. They run inside a live frame.
    pub stack_results: BTreeSet<u32>,
    /// Every discovered entry that was not translated, with its first blocker.
    pub skipped: BTreeMap<u32, &'static str>,
    /// Symbol table used for names, interface types and file placement.
    pub signatures: Option<std::sync::Arc<crate::signatures::Table>>,
    pub facts: Facts,
    /// Functions that already exist in handwritten Rust.
    pub native: crate::native::Native,
    /// Refused addresses inside exported functions, and which ones.
    pub covered: BTreeMap<u32, Vec<u32>>,
    /// Table of what each register holds after a call. Only with host calls.
    pub results: String,
    /// The same for each vector lane, as written to `results-xmm.tsv`.
    pub lanes: String,
    /// Input to the linker, if the profile asked to keep it.
    lifted: calls::replay::World,
}

impl Translation {
    /// Entries named by the caller rather than discovered.
    pub fn requested(&self) -> &BTreeSet<u32> {
        &self.entries
    }

    /// Interpret the project written to `dir` and compare every function with
    /// its lifted form. The profile has to set `analysis.replay_text`.
    pub fn replay_text(
        &self,
        bytes: &[u8],
        dir: &std::path::Path,
        choice: &spoken::Choice,
    ) -> Result<spoken::Report, String> {
        spoken::replay(bytes, dir, &self.graph, &self.lifted, choice)
    }

    /// Write editable Rust crates, a source index and translation diagnostics.
    pub fn write_project(
        &self,
        dir: &std::path::Path,
        hooks: bool,
    ) -> std::io::Result<crate::ir::Project> {
        self.write_project_with_matches(dir, hooks, None)
    }

    /// Attach review decisions for this image without changing the translated graph.
    pub fn write_project_with_matches(
        &self,
        dir: &std::path::Path,
        hooks: bool,
        matches: Option<&crate::retrieval::Matches>,
    ) -> std::io::Result<crate::ir::Project> {
        let runtime =
            (hooks && !self.graph.boundaries.is_empty()).then(|| externals::workspace(self));
        let mut reports = vec![
            ("entries.tsv", self.report()),
            ("candidates.tsv", self.candidate_report()),
            ("boundaries.tsv", self.boundary_report()),
            ("coverage.tsv", self.coverage_report()),
            ("coverage_blockers.tsv", self.coverage_blocker_report()),
            ("blockers.tsv", self.blocker_report()),
            ("controls.tsv", self.control_report()),
            ("regions.tsv", self.regions.function_report(&self.graph)),
            ("globals.tsv", self.regions.global_report()),
            ("profile.txt", format!("{:#?}\n", self.profile)),
        ];
        if !self.results.is_empty() {
            reports.push(("results.tsv", self.results.clone()));
            reports.push(("results-xmm.tsv", self.lanes.clone()));
        }
        if !self.covered.is_empty() {
            let mut rows = String::from("entry\treason\tfunctions\n");
            for (id, functions) in &self.covered {
                let list: Vec<_> = functions.iter().map(|f| format!("{f:08x}")).collect();
                writeln!(rows, "{id:08x}\t{}\t{}", self.skipped[id], list.join(",")).unwrap();
            }
            reports.push(("covered.tsv", rows));
        }
        if self.profile.analysis.access_sites {
            let rows = self.regions.site_report(&self.graph, &self.entries);
            reports.push(("region_sites.tsv", rows));
        }
        if self.profile.analysis.learned_reconstruction {
            let mut rows = String::from("entry\tx87_in\tx87_out\tverdict\n");
            for (&id, proposal) in &self.proposals {
                let counts = proposal
                    .contract
                    .map_or_else(|| "\t".into(), |(a, b)| format!("{a}\t{b}"));
                writeln!(rows, "{id:08x}\t{counts}\t{}", proposal.verdict).unwrap();
            }
            reports.push(("proposals.tsv", rows));
        }
        if !self.facts.names.is_empty() {
            let signed = |id: &u32| {
                let table = self.signatures.as_ref();
                table.is_some_and(|t| t.contracts.contains_key(id))
            };
            let emitted = self.graph.functions.keys().filter(|id| !signed(id));
            let used = emitted.copied().collect();
            reports.push(("facts.tsv", self.facts.report(&used)));
        }
        if !self.facts.layouts.is_empty() {
            // Without any reference in the image, only the listed Rust calls it.
            let extension = |id| {
                self.facts.endpoints.contains(&id)
                    && self.evidence.get(&id).is_some_and(|e| {
                        let referred = [e.callback_site, e.data_slot, e.call_site];
                        !e.image_seed && referred.iter().all(Option::is_none)
                    })
            };
            let rows = self.regions.widen_report(&self.graph, extension);
            reports.push(("widen-sites.tsv", rows));
            let rows = Regions::generic_report(&self.graph);
            reports.push(("generic-functions.tsv", rows));
            reports.push(("generic-records.rs", self.facts.layouts.generic_source()));
        }
        if !self.native.entries.is_empty() {
            let functions = &self.graph.functions;
            let rows = self.native.report(|id| functions.contains_key(&id));
            reports.push(("aliases.tsv", rows));
        }
        if let Some(table) = &self.signatures {
            reports.push(("conflicts.tsv", self.graph.conflict_report(table)));
            reports.push(("signatures.tsv", self.signature_report(table)));
            reports.push(("renames.tsv", self.graph.rename_report(table)));
        }
        if self.profile.analysis.frame_blocks {
            let mut rows = String::from("entry\towner\tdepth_bytes\thost\tsymbol\n");
            for (&id, &(owner, depth)) in &self.frame_blocks {
                let f = &self.graph.functions[&id];
                let host = if f.calls_word_host {
                    "WordHost"
                } else if f.calls_host {
                    "Host"
                } else {
                    "none"
                };
                writeln!(rows, "{id:08x}\t{owner:08x}\t{depth}\t{host}\t{}", f.symbol).unwrap();
            }
            reports.push(("frame_blocks.tsv", rows));
        }
        if self.profile.analysis.bridge_calls {
            reports.push(("bridges.tsv", self.bridge_report()));
            reports.push(("cleanup.tsv", self.cleanup_report()));
            reports.push(("bridge_targets.tsv", self.bridge_target_report()));
        }
        self.graph.write_workspace(
            dir,
            runtime
                .as_ref()
                .map(|(source, files)| (source.as_str(), files)),
            &reports,
            self.profile
                .analysis
                .learned_islands
                .then_some(&self.context),
            matches,
            self.runner.as_ref().map(|r| &r.files),
            self.profile.analysis.name_by_rule.then(|| self.world()),
        )
    }

    /// What the naming rules need to know from outside the emitted text.
    fn world(&self) -> crate::ir::World {
        let mut world = crate::ir::World::default();
        for (id, f) in &self.graph.functions {
            let name = f.symbol.rsplit("::").next().unwrap();
            let extra = self.extra_registers.get(id).into_iter().flatten();
            let results = std::iter::once(&"eax").chain(extra);
            world
                .results
                .insert(name.to_owned(), results.map(|r| (*r).to_owned()).collect());
        }
        world.globals.clone_from(&self.words);
        let mut shared = BTreeSet::new();
        for (id, f) in &self.graph.functions {
            let name = f.symbol.rsplit("::").next().unwrap();
            let words =
                (self.graph.contracts.get(id)).map_or_else(BTreeMap::new, |c| c.typed_words());
            if world.arguments.insert(name.to_owned(), words).is_some() {
                shared.insert(name.to_owned());
            }
        }
        world
            .arguments
            .retain(|name, words| !words.is_empty() && !shared.contains(name));
        world
    }

    /// Outcome of applying the symbol table to every entry it names.
    fn signature_report(&self, table: &crate::signatures::Table) -> String {
        let mut out = String::from("entry\tstatus\tsymbol\n");
        for (id, c) in &table.contracts {
            let status = match (
                self.graph.contracts.contains_key(id),
                self.graph.conflicts.contains_key(id),
            ) {
                (true, false) => "applied",
                (true, true) => "relocated",
                (false, true) => "conflict",
                _ if self.skipped.contains_key(id) => "skipped",
                _ => "not_discovered",
            };
            writeln!(out, "{id:08x}\t{status}\t{}::{}", c.module, c.name).unwrap();
        }
        for (id, reason) in &table.rejected {
            writeln!(out, "{id:08x}\tunparsed\t{reason}").unwrap();
        }
        out
    }

    /// List linked direct host edges and lifted indirect sites before branch folding.
    pub fn bridge_report(&self) -> String {
        let mut report = String::from("caller\ttarget\tcleanup_bytes\treason\n");
        for edge in &self.graph.boundaries {
            if let crate::ir::HostTarget::Missing(id) | crate::ir::HostTarget::Explicit(id) =
                edge.target
                && let Some(n) = self.bridges.get(&id)
            {
                writeln!(
                    report,
                    "{:08x}\t{id:08x}\t{n}\t{}",
                    edge.caller,
                    self.host_reasons
                        .get(&(edge.caller, id))
                        .or_else(|| self.skipped.get(&id))
                        .copied()
                        .unwrap_or("host call")
                )
                .unwrap();
            }
        }
        for (&(caller, pc), cleanup) in &self.indirect_sites {
            writeln!(
                report,
                "{caller:08x}\tindirect\t{cleanup}\tcall at {pc:08x}"
            )
            .unwrap();
        }
        report
    }

    /// One row per indirect site in a lifted body, before branch folding.
    pub fn cleanup_report(&self) -> String {
        let mut report = String::from("caller\tsite\tcleanup_bytes\tevidence\n");
        for (&(caller, pc), bytes) in &self.indirect_sites {
            let source = self
                .cleanup_sources
                .get(&(caller, pc))
                .copied()
                .unwrap_or("zero");
            writeln!(report, "{caller:08x}\t{pc:08x}\t{bytes}\t{source}").unwrap();
        }
        report
    }

    /// Rank targets by entries for which this is the only host dependency.
    /// Repeated sites and diamond-shaped paths count once per entry.
    pub fn bridge_target_report(&self) -> String {
        // Absent means no host call, Some(id) means exactly one guest
        // target, None means multiple targets or another kind of host call.
        let mut sole = BTreeMap::<u32, Option<u32>>::new();
        let mut direct = BTreeMap::<u32, BTreeSet<u32>>::new();
        let mut counts = BTreeMap::<u32, usize>::new();
        for edge in &self.graph.boundaries {
            let target = match edge.target {
                crate::ir::HostTarget::Missing(id) | crate::ir::HostTarget::Explicit(id)
                    if self.bridges.contains_key(&id) =>
                {
                    direct.entry(id).or_default().insert(edge.caller);
                    counts.entry(id).or_default();
                    Some(id)
                }
                _ => None,
            };
            let current = sole.entry(edge.caller).or_insert(target);
            if *current != target {
                *current = None;
            }
        }
        let mut order: Vec<_> = self.graph.functions.iter().collect();
        order.sort_unstable_by_key(|(_, f)| f.link_depth);
        for (&id, f) in order {
            for callee in &f.linked_targets {
                if let Some(&target) = sole.get(callee) {
                    let current = sole.entry(id).or_insert(target);
                    if *current != target {
                        *current = None;
                    }
                }
            }
            if let Some(&Some(target)) = sole.get(&id) {
                *counts.get_mut(&target).unwrap() += 1;
            }
        }
        let mut ranked: Vec<_> = counts.into_iter().collect();
        ranked.sort_unstable_by_key(|&(id, n)| (std::cmp::Reverse(n), id));
        let mut out = String::from("target\tsole_dependency_for\tdirect_callers\treason\n");
        for (id, count) in ranked {
            writeln!(
                out,
                "{id:08x}\t{count}\t{}\t{}",
                direct[&id].len(),
                self.skipped.get(&id).copied().unwrap_or("see call sites")
            )
            .unwrap();
        }
        out
    }

    pub fn source(&self) -> String {
        self.render(false)
    }

    /// Include replaceable typed handlers alongside the Host interface.
    pub fn source_with_hooks(&self) -> String {
        self.render(true)
    }

    fn render(&self, hooks: bool) -> String {
        let mut out =
            String::from("// 32-bit x86. Results project EAX and ordered data memory effects.\n");
        if self.profile.target != profile::Target::default() {
            writeln!(out, "// Entry assumptions: {:?}", self.profile.target).unwrap();
        }
        let host = self.graph.functions.values().any(|f| f.calls_host);
        if host
            || self
                .graph
                .functions
                .values()
                .any(|f| f.writes_memory || f.uses_wide_memory || f.uses_machine)
        {
            out.push_str(MEMORY_SOURCE);
            out.push('\n');
        }
        if self.graph.functions.values().any(|f| f.uses_machine) {
            out.push_str(crate::ir::MACHINE_SOURCE);
        }
        if host {
            out.push_str(crate::ir::HOST_SOURCE);
            if hooks {
                out.push_str(&externals::runtime(
                    &self.slots,
                    self.graph.functions.values().any(|f| f.divides),
                    self.graph.functions.values().any(|f| f.uses_machine),
                    false,
                ));
            }
        }
        out.push_str(&self.graph.source());
        out
    }

    /// One row per proposed function start. None of the evidence is proof
    /// that an address is a function boundary, even if its Rust builds.
    pub fn candidate_report(&self) -> String {
        let mut report = String::from(
            "entry\timage_seed\tdata_slot\tcall_site\tinside_instructions\tcallback_site\n",
        );
        for (entry, source) in &self.evidence {
            write!(report, "{entry:08x}\t{}", source.image_seed).unwrap();
            for addr in [source.data_slot, source.call_site] {
                report.push('\t');
                if let Some(addr) = addr {
                    write!(report, "{addr:08x}").unwrap();
                }
            }
            report.push('\t');
            for (i, pc) in source.inside.iter().enumerate() {
                if i > 0 {
                    report.push(',');
                }
                write!(report, "{pc:08x}").unwrap();
            }
            report.push('\t');
            if let Some(pc) = source.callback_site {
                write!(report, "{pc:08x}").unwrap();
            }
            report.push('\n');
        }
        report
    }

    /// Function start evidence from image entry points and disconnected calls.
    pub fn boundary(&self, entry: u32) -> Option<Boundary> {
        self.evidence.get(&entry).map(|source| source.boundary)
    }

    /// Include competing interpretations, even for successfully lifted entries.
    pub fn boundary_report(&self) -> String {
        let mut report = String::from(
            "entry\tkind\timage_kind\tcall_site\tinside_instruction\tswitch_site\tbranch_site\tfallthrough_site\n",
        );
        for (entry, source) in &self.evidence {
            let b = source.boundary;
            write!(
                report,
                "{entry:08x}\t{}\t{}",
                b.kind.as_str(),
                b.image_kind.as_str()
            )
            .unwrap();
            for addr in [
                b.call_site,
                b.inside,
                b.switch_site,
                b.branch_site,
                b.fallthrough_site,
            ] {
                report.push('\t');
                if let Some(addr) = addr {
                    write!(report, "{addr:08x}").unwrap();
                }
            }
            report.push('\n');
        }
        report
    }

    pub fn control_report(&self) -> String {
        let mut report = String::from("address\tinstruction\teffect\n");
        for (address, (instruction, change)) in &self.controls {
            let effect = match change {
                ControlChange::Direction(d) => format!("direction {d:?}"),
                other => other.blocker().unwrap().to_string(),
            };
            writeln!(report, "{address:08x}\t{instruction}\t{effect}").unwrap();
        }
        report
    }

    /// Keep diagnostic detail separate from the Rust.
    pub fn report(&self) -> String {
        let mut out = String::from(
            "entry\tstatus\tname_or_reason\tviews\tevidence\tdepth\tcallees\textra_registers\taddress\tinstruction\tblocked_by\troot_blocker\tblocked_depth\tchecks_frame\tchecks_target\n",
        );
        let mut views = BTreeMap::<u32, Vec<_>>::new();
        for v in &self.graph.structs {
            for id in &v.functions {
                views.entry(*id).or_default().push(v);
            }
        }
        let entries: BTreeSet<_> = self
            .graph
            .functions
            .keys()
            .chain(self.skipped.keys())
            .collect();
        for id in entries {
            if let Some(f) = self.graph.functions.get(id) {
                let vs = views.get(id).map_or(&[][..], Vec::as_slice);
                let names = vs
                    .iter()
                    .map(|v| v.name.as_str())
                    .collect::<Vec<_>>()
                    .join(",");
                let evidence = vs
                    .iter()
                    .filter_map(|v| v.inference.as_ref())
                    .map(|e| {
                        format!(
                            "{:#x} score={:.3} {}",
                            e.address,
                            e.score,
                            e.fields.join(",")
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" | ");
                let targets = f
                    .linked_targets
                    .iter()
                    .map(|t| format!("{t:08x}"))
                    .collect::<Vec<_>>()
                    .join(",");
                let extra = self
                    .extra_registers
                    .get(id)
                    .map(|r| r.join(","))
                    .unwrap_or_default();
                writeln!(
                    out,
                    "{id:08x}\t{}\t{}\t{names}\t{evidence}\t{}\t{targets}\t{extra}\t\t\t\t\t\t{}\t{}",
                    if self.frame_blocks.contains_key(id) {
                        "frame_block"
                    } else if f.calls_word_host {
                        "bridged"
                    } else if f.calls_host {
                        "external"
                    } else {
                        "emitted"
                    },
                    f.symbol,
                    f.link_depth,
                    f.checks_frame,
                    f.checks_target
                )
                .unwrap();
            } else {
                let (address, instruction) = self
                    .blocked_at
                    .get(id)
                    .map(|(pc, i)| (format!("{pc:08x}"), i.as_str()))
                    .unwrap_or_default();
                let chain = self.blocked_by.get(id).map_or_else(
                    || "\t\t".to_owned(),
                    |c| format!("{:08x}\t{:08x}\t{}", c.target, c.root, c.depth),
                );
                writeln!(
                    out,
                    "{id:08x}\tskipped\t{}\t\t\t\t\t\t{address}\t{instruction}\t{chain}\t\t",
                    self.skipped[id]
                )
                .unwrap();
            }
        }
        out
    }

    /// Rank first blockers by affected callers, excluding the root itself.
    /// Resolving one blocker may expose another in the same function.
    pub fn blocker_report(&self) -> String {
        let mut totals = BTreeMap::<u32, (usize, usize, usize)>::new();
        for cause in self.blocked_by.values() {
            let (total, direct, longest) = totals.entry(cause.root).or_default();
            *total += 1;
            *direct += usize::from(cause.depth == 1);
            *longest = (*longest).max(cause.depth);
        }
        let mut ranked: Vec<_> = totals.into_iter().collect();
        ranked.sort_unstable_by_key(|&(id, (n, _, _))| (std::cmp::Reverse(n), id));
        let mut out =
            String::from("root\tcallers\tdirect\tmax_depth\treason\taddress\tinstruction\n");
        for (root, (n, direct, depth)) in ranked {
            let (pc, instruction) = self
                .blocked_at
                .get(&root)
                .map(|(pc, i)| (format!("{pc:08x}"), i.as_str()))
                .unwrap_or_default();
            let reason = self.skipped[&root];
            writeln!(
                out,
                "{root:08x}\t{n}\t{direct}\t{depth}\t{reason}\t{pc}\t{instruction}"
            )
            .unwrap();
        }
        out
    }
}

/// Translate supported candidates from a file image. Detection is heuristic.
/// A successful translation may still contain skipped functions.
pub fn translate(bytes: &[u8]) -> Result<Translation, String> {
    translate_with_profile(bytes, &Profile::default())
}

/// Translate using explicit target assumptions. The image must still be x86.
pub fn translate_with_profile(bytes: &[u8], profile: &Profile) -> Result<Translation, String> {
    translate_with_externals(bytes, profile, &Externals::default())
}

/// Export both the structured library and a separate process entry for the same image.
/// Runtime host bindings for the library do not change the process's Linux host.
pub fn translate_linux(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
) -> Result<Translation, String> {
    let mut runner = runner::generate(bytes)?;
    let mut eligible = BTreeSet::new();
    let mut result = translate_impl(
        bytes,
        profile,
        external,
        Some(&mut eligible),
        None,
        None,
        Facts::default(),
    )?;
    runner.add_checks(&result, &eligible);
    result.runner = Some(runner);
    Ok(result)
}

/// Resolve declared external calls. Rejected guest functions require the
/// separate opt-in bridge contract in the analysis profile.
pub fn translate_with_externals(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
) -> Result<Translation, String> {
    translate_impl(bytes, profile, external, None, None, None, Facts::default())
}

/// Name and type the interfaces using static symbols. The lifted behaviour is
/// the same with or without the table. Contradictions go to `conflicts.tsv`.
pub fn translate_with_signatures(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
    signatures: crate::signatures::Table,
) -> Result<Translation, String> {
    let (signatures, facts) = (Some(signatures), Facts::default());
    translate_with_knowledge(bytes, profile, external, signatures, None, facts)
}

/// Like [translate_with_signatures], with names from any other source. Accesses
/// to declared [owners](crate::owners) become methods on their types. See the
/// graph's `owners` report for those it refused.
pub fn translate_with_knowledge(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
    mut signatures: Option<crate::signatures::Table>,
    mut owners: Option<crate::owners::Table>,
    facts: Facts,
) -> Result<Translation, String> {
    if let Some(signatures) = &signatures
        && !facts.layouts.is_empty()
    {
        let owners = owners.get_or_insert_default();
        owners.learn(&facts.layouts, signatures);
    }
    if let Some(owners) = &mut owners {
        let signatures = signatures.as_mut().ok_or("owners need signatures")?;
        owners.register(signatures)?;
    }
    let (signatures, owners) = (signatures.map(Into::into), owners.map(Into::into));
    translate_impl(bytes, profile, external, None, signatures, owners, facts)
}

/// Discovery and lowering without linking or naming.
#[cfg(test)]
fn lower_only(bytes: &[u8], profile: &Profile) -> Result<(), String> {
    let image = Image::parse(bytes)?;
    let discovery = image.discover(&profile.analysis)?;
    let slots = Externals::default().resolve(&image, profile, &discovery)?;
    calls::lower(&discovery, profile, &slots, &image).map(drop)
}

fn translate_impl(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
    replay: Option<&mut BTreeSet<u32>>,
    signatures: Option<std::sync::Arc<crate::signatures::Table>>,
    owners: Option<std::sync::Arc<crate::owners::Table>>,
    facts: Facts,
) -> Result<Translation, String> {
    profile.validate()?;
    let mut image = Image::parse(bytes)?;
    if profile.analysis.unwind_entries {
        for addr in
            crate::retrieval::unwind_entries(bytes).map_err(|e| format!("unwind entries: {e}"))?
        {
            image.seed(addr);
        }
    }
    external.seed(&mut image)?;
    let discovery = image.discover(&profile.analysis)?;
    let mut slots = external.resolve(&image, profile, &discovery)?;
    externals::check(&mut slots, &discovery, &image, profile)?;
    let calls::Batch {
        instructions,
        mut functions,
        frame_blocks,
        proposals,
        mut bridges,
        indirect_sites,
        cleanup_sources,
        host_reasons,
        blocked_at,
        blocked_by,
        skipped,
        extra_registers,
        stack_results,
        results,
        lanes,
        ..
    } = calls::lower(&discovery, profile, &slots, &image)?;
    let covered = regions::covered(&image, &discovery, &functions, &skipped);
    let regions = regions::measure(
        &image,
        &functions,
        &skipped,
        &discovery.code,
        profile.analysis.access_sites.then_some(instructions),
    );
    let controls = discovery
        .code
        .iter()
        .filter_map(|(&pc, i)| {
            let change = ControlChange::detect(i.mnemonic())?;
            Some((pc, (format!("{:?}", i.code()), change)))
        })
        .collect();
    let cleanups = signatures
        .iter()
        .flat_map(|table| {
            functions
                .keys()
                .filter(|id| table.contracts.contains_key(id))
        })
        .filter_map(|&id| {
            Some((
                id,
                calls::return_cleanup(&discovery, id, profile, &image, &slots)?,
            ))
        })
        .collect();
    let words = owners
        .as_ref()
        .map_or_else(BTreeMap::new, |o| o.words.clone());
    let mut symbols = Symbols {
        strings: discovery.strings,
        ..Symbols::default()
    };
    for (id, h) in discovery.index.suggest_modules() {
        symbols.modules.insert(id, h.module);
    }
    let calibration = discovery.index.calibrate();
    for (id, ranked) in discovery.index.neighbour_scores() {
        if let Some(h) = calibration.preferred(&ranked) {
            symbols.modules.insert(id, h.module.clone());
        }
    }
    if let Some(table) = &signatures {
        symbols.cleanups = cleanups;
        symbols.signatures = Some(table.clone());
        symbols.owners = owners;
    }
    symbols.names = facts.all(Kind::Function);
    symbols.units = facts.all(Kind::Module);
    for (base, words) in image.data() {
        symbols
            .layouts
            .scan(base, &words, &discovery.entries, &symbols.strings);
    }
    for &id in frame_blocks.keys() {
        symbols
            .functions
            .insert(id, ("frame_blocks".into(), format!("resume_{id:08x}")));
    }
    if let Some(eligible) = replay {
        eligible.extend(
            functions
                .iter()
                .filter_map(|(&pc, f)| runner::bounded_leaf(&f.body, false).then_some(pc)),
        );
    }
    let roots = functions.keys().copied().collect::<Vec<_>>();
    let lifted = if profile.analysis.replay_text {
        calls::replay::World {
            functions: functions.clone(),
            extra: extra_registers.clone(),
        }
    } else {
        calls::replay::World::default()
    };
    let mut linker = calls::linker(profile, &host_reasons, &stack_results);
    if profile.analysis.access_sites {
        linker.trace_views();
    }
    if profile.analysis.structural_recovery {
        linker = linker.with_structural_recovery(&discovery.index);
    }
    let graph = linker
        .with_symbols(symbols)
        .link_named(roots, |id| {
            let layout = (!stack_results.contains(&id)).then_some(STACK);
            Ok(functions.remove(&id).map(|f| (f, layout)))
        })
        .map_err(|(id, e)| format!("link at {id:#x}: {e}"))?;
    let reached: BTreeSet<_> = graph
        .boundaries
        .iter()
        .filter_map(|b| match b.target {
            crate::ir::HostTarget::Missing(id) | crate::ir::HostTarget::Explicit(id) => Some(id),
            _ => None,
        })
        .collect();
    bridges.retain(|id, _| reached.contains(id));
    let site_slots: BTreeMap<_, _> = graph
        .host_sites
        .iter()
        .filter_map(|&(_, pc)| {
            let slot = lift::import_slot(discovery.code.get(&pc)?, &discovery.code)?;
            Some((pc, slot))
        })
        .collect();
    // Metadata is optional for undeclared calls. Failure to parse it must
    // neither prevent a lift nor promote a raw site to a typed import.
    let import_names = if site_slots.is_empty() {
        BTreeMap::new()
    } else {
        image.imports().unwrap_or_default()
    };
    Ok(Translation {
        site_slots,
        import_names,
        runner: None,
        context: discovery.index,
        indirect_sites,
        cleanup_sources,
        evidence: discovery.evidence,
        bridges,
        host_reasons,
        slots,
        profile: *profile,
        entries: external.entries.clone(),
        regions,
        controls,
        format: image.format,
        entry: image.entry,
        instructions: discovery.code.len(),
        graph: LinkedGraph {
            function_lines: Some(profile.analysis.max_function_lines),
            ..graph
        },
        frame_blocks,
        proposals,
        blocked_at,
        blocked_by,
        words,
        extra_registers,
        stack_results,
        skipped,
        signatures,
        facts,
        native: Default::default(),
        covered,
        results,
        lanes,
        lifted,
    })
}
