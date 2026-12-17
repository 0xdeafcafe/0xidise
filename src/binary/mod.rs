//! Offline 32-bit x86 analysis. No execution, project symbols or plugins.
//! Functions project EAX and ordered data memory accesses. See [Translation].
mod calls;
mod discover;
mod externals;
pub use externals::Externals;
mod image;
mod lift;
pub mod profile;
use profile::ControlChange;
pub use profile::Profile;

use crate::ir::{LinkedGraph, Linker, MEMORY_SOURCE, StackLayout, Symbols};
use image::Image;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const STACK: StackLayout = StackLayout {
    pointer: 4,
    first_argument: 4,
    argument_stride: 4,
};

/// First failed dependency encountered while lifting a direct caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockedCall {
    pub target: u32,
    /// First entry that failed for a reason other than a failed callee.
    pub root: u32,
    /// Direct call edges from the caller to that entry.
    pub depth: usize,
}

pub struct Translation {
    slots: externals::Slots,
    pub profile: Profile,
    /// Address, instruction and effect of decoded execution-mode writes.
    pub controls: BTreeMap<u32, (String, ControlChange)>,
    pub format: &'static str,
    pub entry: u32,
    pub instructions: usize,
    pub graph: LinkedGraph,
    /// Address and decoded instruction where lifting stopped.
    pub blocked_at: BTreeMap<u32, (u32, String)>,
    pub blocked_by: BTreeMap<u32, BlockedCall>,
    /// When a caller consumes a changed register, its callee returns a
    /// tuple. The first field is EAX, followed by these registers in order.
    pub extra_registers: BTreeMap<u32, Vec<&'static str>>,
    /// Every discovered entry that was not translated, with its first blocker.
    pub skipped: BTreeMap<u32, &'static str>,
}

impl Translation {
    /// Write editable Rust crates, a source index and translation diagnostics.
    pub fn write_project(
        &self,
        dir: &std::path::Path,
        hooks: bool,
    ) -> std::io::Result<crate::ir::Project> {
        let runtime =
            (hooks && !self.graph.boundaries.is_empty()).then(|| externals::runtime(&self.slots));
        self.graph.write_workspace(
            dir,
            runtime.as_deref(),
            &[
                ("entries.tsv", self.report()),
                ("blockers.tsv", self.blocker_report()),
                ("controls.tsv", self.control_report()),
                ("profile.txt", format!("{:#?}\n", self.profile)),
            ],
        )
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
        if host || self.graph.functions.values().any(|f| f.writes_memory) {
            out.push_str(MEMORY_SOURCE);
            out.push('\n');
        }
        if host {
            out.push_str(crate::ir::HOST_SOURCE);
            if hooks {
                out.push_str(&externals::runtime(&self.slots));
            }
        }
        out.push_str(&self.graph.source());
        out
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
            "entry\tstatus\tname_or_reason\tviews\tevidence\tdepth\tcallees\textra_registers\taddress\tinstruction\tblocked_by\troot_blocker\tblocked_depth\n",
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
                    "{id:08x}\temitted\t{}\t{names}\t{evidence}\t{}\t{targets}\t{extra}\t\t\t\t\t",
                    f.symbol, f.link_depth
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
                    "{id:08x}\tskipped\t{}\t\t\t\t\t\t{address}\t{instruction}\t{chain}",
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

/// Only declared, statically addressed external calls can cross this boundary.
pub fn translate_with_externals(
    bytes: &[u8],
    profile: &Profile,
    external: &Externals,
) -> Result<Translation, String> {
    profile.validate()?;
    let image = Image::parse(bytes)?;
    let slots = external.resolve(&image, profile)?;
    let discovery = image.discover()?;
    let calls::Batch {
        mut functions,
        blocked_at,
        blocked_by,
        skipped,
        extra_registers,
    } = calls::lower(&discovery, profile, &slots)?;
    let controls = discovery
        .code
        .iter()
        .filter_map(|(&pc, i)| {
            let change = ControlChange::detect(i.mnemonic())?;
            Some((pc, (format!("{:?}", i.code()), change)))
        })
        .collect();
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
    for (base, words) in image.data() {
        symbols
            .layouts
            .scan(base, &words, &discovery.entries, &symbols.strings);
    }
    let roots = functions.keys().copied().collect::<Vec<_>>();
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named(roots, |id| {
            Ok(functions.remove(&id).map(|f| (f, Some(STACK))))
        })
        .map_err(|(id, e)| format!("link at {id:#x}: {e}"))?;
    Ok(Translation {
        slots,
        profile: *profile,
        controls,
        format: image.format,
        entry: image.entry,
        instructions: discovery.code.len(),
        graph,
        blocked_at,
        blocked_by,
        extra_registers,
        skipped,
    })
}
