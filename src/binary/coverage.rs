//! Count each candidate once, including rejected decodes. Keep the start
//! evidence attached to the caller when a dependency blocks translation.
use super::{Boundary, BoundaryKind, Translation};
use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Evidence underlying the proposed start, independent of lift success.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoundaryTier {
    /// An image-provided start or a direct call reached from one.
    Image,
    /// A direct call reached only by adding disconnected call targets.
    Disconnected,
    /// The call site itself is outside both walks.
    UnanchoredCall,
    /// Branch, switch or fallthrough evidence for a basic block.
    ControlFlow,
    /// A reached instruction spans this address.
    InstructionInterior,
    /// Only a speculative decode spans this data pointer's destination.
    DataOverlap,
    /// No additional evidence beyond the pointer.
    DataOnly,
}

impl BoundaryTier {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Image => "image",
            Self::Disconnected => "disconnected",
            Self::UnanchoredCall => "unanchored_call",
            Self::ControlFlow => "control_flow",
            Self::InstructionInterior => "instruction_interior",
            Self::DataOverlap => "data_overlap",
            Self::DataOnly => "data_only",
        }
    }
}

impl Boundary {
    /// Preserve affirmative image evidence, including a conflicting decode,
    /// before considering direct calls in disconnected code.
    pub fn tier(self) -> BoundaryTier {
        use BoundaryKind::*;
        let kind = match self.image_kind {
            ImageSeed | DirectCall => return BoundaryTier::Image,
            UnanchoredCall | DataOverlap | DataOnly => self.kind,
            reached => reached,
        };
        match kind {
            ImageSeed => BoundaryTier::Image,
            DirectCall => BoundaryTier::Disconnected,
            UnanchoredCall => BoundaryTier::UnanchoredCall,
            SwitchCase | BranchTarget | Fallthrough => BoundaryTier::ControlFlow,
            InstructionInterior => BoundaryTier::InstructionInterior,
            DataOverlap => BoundaryTier::DataOverlap,
            DataOnly => BoundaryTier::DataOnly,
        }
    }
}

#[derive(Default)]
struct Counts {
    emitted: usize,
    bridged: usize,
    skipped: usize,
}

impl Translation {
    /// One row per observed tier. Status has the same meaning as in entries.tsv.
    pub fn coverage_report(&self) -> String {
        let mut tiers = BTreeMap::<BoundaryTier, Counts>::new();
        for (id, source) in &self.evidence {
            let counts = tiers.entry(source.boundary.tier()).or_default();
            match self.graph.functions.get(id) {
                Some(f) if f.calls_word_host => counts.bridged += 1,
                Some(_) => counts.emitted += 1,
                None => counts.skipped += 1,
            }
        }
        let mut out = String::from("tier\tcandidates\temitted\tbridged\tskipped\n");
        for (tier, counts) in tiers {
            let Counts {
                emitted,
                bridged,
                skipped,
            } = counts;
            let candidates = emitted + bridged + skipped;
            writeln!(
                out,
                "{}\t{candidates}\t{emitted}\t{bridged}\t{skipped}",
                tier.as_str()
            )
            .unwrap();
        }
        out
    }

    /// Group skipped entries by their first failure and the underlying
    /// callee's reason. A leaf has the same reason in both columns.
    pub fn coverage_blocker_report(&self) -> String {
        let mut groups = BTreeMap::new();
        for (&id, &reason) in &self.skipped {
            let tier = self.evidence[&id].boundary.tier();
            let root = self.blocked_by.get(&id).map_or(id, |c| c.root);
            let key = (tier, reason, self.skipped[&root]);
            *groups.entry(key).or_insert(0usize) += 1;
        }
        let mut ranked: Vec<_> = groups.into_iter().collect();
        ranked.sort_unstable_by_key(|&((tier, reason, root), n)| (tier, Reverse(n), reason, root));
        let mut out = String::from("tier\treason\troot_reason\tskipped\n");
        for ((tier, reason, root), n) in ranked {
            writeln!(out, "{}\t{reason}\t{root}\t{n}", tier.as_str()).unwrap();
        }
        out
    }
}
