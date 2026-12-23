//! Start at image-provided addresses, then extend the walk to disconnected
//! call targets. Keep the two classifications separate. Raw pointer-only
//! decodes never rule out a competing start.
use super::{Evidence, Image};
use crate::binary::{calls::switch, profile::Analysis};
use iced_x86::{FlowControl, Instruction, OpKind};
use std::collections::{BTreeMap, BTreeSet};

/// Strongest observation about a proposed function start. A direct call
/// can enter overlapping code, and a branch can be a tail call. Keep the
/// individual witnesses even when a stronger classification takes priority.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BoundaryKind {
    ImageSeed,
    DirectCall,
    SwitchCase,
    BranchTarget,
    Fallthrough,
    InstructionInterior,
    UnanchoredCall,
    DataOverlap,
    Callback,
    IsolatedPointer,
    #[default]
    DataOnly,
}

impl BoundaryKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ImageSeed => "image_seed",
            Self::DirectCall => "direct_call",
            Self::SwitchCase => "switch_case",
            Self::BranchTarget => "branch_target",
            Self::Fallthrough => "fallthrough",
            Self::InstructionInterior => "instruction_interior",
            Self::UnanchoredCall => "unanchored_call",
            Self::DataOverlap => "data_overlap",
            Self::Callback => "callback",
            Self::IsolatedPointer => "isolated_pointer",
            Self::DataOnly => "data_only",
        }
    }
}

/// Each optional address is the lowest witness in the combined traversal.
/// The image classification is recorded before adding disconnected calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Boundary {
    pub kind: BoundaryKind,
    pub image_kind: BoundaryKind,
    pub call_site: Option<u32>,
    pub inside: Option<u32>,
    pub switch_site: Option<u32>,
    pub branch_site: Option<u32>,
    pub fallthrough_site: Option<u32>,
}

fn record(site: &mut Option<u32>, pc: u32) {
    *site = Some(site.map_or(pc, |prev| prev.min(pc)));
}

pub(super) fn classify(
    image: &Image<'_>,
    code: &BTreeMap<u32, Instruction>,
    evidence: &mut BTreeMap<u32, Evidence>,
) {
    let mut reached = BTreeSet::new();
    walk(
        image,
        code,
        evidence,
        &mut reached,
        image.seeds.iter().copied().collect(),
    );
    for e in evidence.values_mut() {
        e.boundary.image_kind = e.boundary.kind;
    }
    // A loader or callback can enter a disconnected component. An explicit
    // CALL is evidence for its destination, but CALL $+5 can just read EIP.
    let roots = code
        .values()
        .filter(|i| i.is_call_near() && i.near_branch_target() != i.next_ip())
        .map(|i| i.near_branch_target() as u32)
        .collect();
    walk(image, code, evidence, &mut reached, roots);
}

fn walk(
    image: &Image<'_>,
    code: &BTreeMap<u32, Instruction>,
    evidence: &mut BTreeMap<u32, Evidence>,
    reached: &mut BTreeSet<u32>,
    mut work: Vec<u32>,
) {
    // Discovery is independent of the selected lifting profile. Bound the
    // cost of repeated switches that reuse the same table in the image.
    let per_table = Analysis::default().max_expanded_instructions;
    let mut table_fuel = code.len().saturating_mul(4).max(per_table);
    while let Some(mut pc) = work.pop() {
        while let Some(i) = code.get(&pc) {
            if !reached.insert(pc) {
                break;
            }
            let next = i.next_ip32();
            match i.flow_control() {
                FlowControl::Next => {
                    let mut budget = per_table.min(table_fuel);
                    if let Some(table) = switch::table(image, i, &mut budget) {
                        table_fuel -= per_table.min(table_fuel) - budget;
                        for target in table.cases {
                            if let Some(e) = evidence.get_mut(&target) {
                                record(&mut e.boundary.switch_site, table.jump.ip32());
                            }
                            // Table-only destinations stay private. Follow
                            // existing decodes without seeding new ones.
                            work.push(target);
                        }
                    }
                }
                FlowControl::IndirectCall => {}
                flow @ (FlowControl::Call
                | FlowControl::ConditionalBranch
                | FlowControl::UnconditionalBranch) => {
                    if !matches!(i.op0_kind(), OpKind::NearBranch32 | OpKind::NearBranch16) {
                        break;
                    }
                    let target = i.near_branch_target() as u32;
                    if let Some(e) = evidence.get_mut(&target) {
                        if flow != FlowControl::Call {
                            record(&mut e.boundary.branch_site, pc);
                        } else if target != next {
                            // CALL to the next instruction can capture EIP.
                            record(&mut e.boundary.call_site, pc);
                        }
                    }
                    work.push(target);
                    if flow == FlowControl::UnconditionalBranch {
                        break;
                    }
                }
                _ => break,
            }
            if let Some(e) = evidence.get_mut(&next) {
                record(&mut e.boundary.fallthrough_site, pc);
            }
            pc = next;
        }
    }
    for e in evidence.values_mut() {
        let b = &mut e.boundary;
        b.inside = e.inside.iter().copied().find(|pc| reached.contains(pc));
        b.kind = if e.image_seed {
            BoundaryKind::ImageSeed
        } else if b.call_site.is_some() {
            BoundaryKind::DirectCall
        } else if b.switch_site.is_some() {
            BoundaryKind::SwitchCase
        } else if b.branch_site.is_some() {
            BoundaryKind::BranchTarget
        } else if b.fallthrough_site.is_some() {
            BoundaryKind::Fallthrough
        } else if b.inside.is_some() {
            BoundaryKind::InstructionInterior
        } else if e.call_site.is_some() {
            BoundaryKind::UnanchoredCall
        } else if e.callback_site.is_some() {
            BoundaryKind::Callback
        } else if e.isolated {
            BoundaryKind::IsolatedPointer
        } else if !e.inside.is_empty() {
            BoundaryKind::DataOverlap
        } else {
            BoundaryKind::DataOnly
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary::discover::Discovery;
    use BoundaryKind::*;

    // Stripped ELF32 with one code segment and a pointer table at 0x4000.
    fn discover(blocks: &[(usize, &[u8])], pointers: &[u32]) -> Discovery {
        let mut bytes = vec![0; 0x300];
        bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        let mut put = |at: usize, n: u32| bytes[at..at + 4].copy_from_slice(&n.to_le_bytes());
        for (at, n) in [
            (16, 0x0003_0002),
            (20, 1),
            (24, 0x1000),
            (28, 52),
            (40, 0x0020_0034),
            (44, 2),
        ] {
            put(at, n);
        }
        for (at, offset, base, flags) in [(52, 0x100, 0x1000, 5), (84, 0x200, 0x4000, 4)] {
            for (i, n) in [1, offset, base, base, 0x100, 0x100, flags, 4]
                .into_iter()
                .enumerate()
            {
                put(at + 4 * i, n);
            }
        }
        for (i, &pc) in pointers.iter().enumerate() {
            put(0x200 + 4 * i, pc);
        }
        bytes[0x100..0x200].fill(0xc3);
        for &(offset, block) in blocks {
            bytes[0x100 + offset..0x100 + offset + block.len()].copy_from_slice(block);
        }
        Image::parse(&bytes)
            .unwrap()
            .discover(&Analysis::default())
            .unwrap()
    }

    #[test]
    fn separate_conflicting_decodes_from_calls_and_block_entries() {
        let text = [
            0xb8, 0xc3, 0xc3, 0xc3, 0xc3, // mov eax,imm32
            0xe8, 0xf8, 0xff, 0xff, 0xff, // call into the immediate at 1002
            0x74, 3, // je 100f
            0xc3,
        ];
        let pointers = [0x1000, 0x1001, 0x1002, 0x1005, 0x100a, 0x100c, 0x100f];
        let d = discover(&[(0, &text)], &pointers);
        assert!(d.entries.iter().copied().eq(pointers));
        let at = |pc| d.evidence[&pc].boundary;
        assert_eq!(at(0x1000).kind, ImageSeed);
        assert_eq!(at(0x1001).kind, InstructionInterior);
        assert_eq!(at(0x1001).inside, Some(0x1000));
        assert_eq!(at(0x1002).kind, DirectCall);
        assert_eq!(at(0x1002).inside, Some(0x1000));
        assert_eq!(at(0x1002).call_site, Some(0x1005));
        assert_eq!(at(0x1005).kind, Fallthrough);
        assert_eq!(at(0x100a).fallthrough_site, Some(0x1005));
        assert_eq!(at(0x100c).fallthrough_site, Some(0x100a));
        assert_eq!(at(0x100f).kind, BranchTarget);
        assert_eq!(at(0x100f).branch_site, Some(0x100a));
    }

    #[test]
    fn pointer_only_paths_cannot_certify_calls_or_disqualify_other_starts() {
        let d = discover(
            &[
                (0, &[0xeb, 0x3e]),                                  // jmp 1040
                (0x10, &[0xe8, 0x4b, 0, 0, 0, 0xe8, 0x16, 0, 0, 0]), // call 1060, call 1030
                (0x1a, &[0xb8, 0xc3, 0xc3, 0xc3, 0xc3]),
                (0x40, &[0xe8, 0x1b, 0, 0, 0]), // call 1060
            ],
            &[0x1010, 0x101b],
        );
        let at = |pc| &d.evidence[&pc];
        assert_eq!(at(0x1010).boundary.kind, DataOnly);
        assert_eq!(at(0x101b).inside, [0x101a]);
        assert_eq!(at(0x101b).boundary.inside, None);
        assert_eq!(at(0x1030).boundary.kind, UnanchoredCall);
        assert_eq!(at(0x1060).call_site, Some(0x1010));
        assert_eq!(at(0x1060).boundary.call_site, Some(0x1040));
    }

    #[test]
    fn only_a_complete_guarded_table_anchors_its_cases() {
        let blocks: &[(usize, &[u8])] = &[
            (
                0,
                &[0x83, 0xf9, 1, 0x77, 0x1b, 0xff, 0x24, 0x8d, 4, 0x40, 0, 0],
            ),
            (0x10, &[0xe8, 0x1b, 0, 0, 0]), // call 1030
        ];
        let d = discover(blocks, &[0x1020, 0x1010, 0x1018]);
        assert_eq!(d.evidence[&0x1010].boundary.kind, SwitchCase);
        assert_eq!(d.evidence[&0x1018].boundary.switch_site, Some(0x1005));
        assert_eq!(d.evidence[&0x1020].boundary.kind, BranchTarget);
        assert_eq!(d.evidence[&0x1030].boundary.kind, DirectCall);

        let bad = discover(blocks, &[0x1020, 0x1010, 0x6000]);
        assert_eq!(bad.evidence[&0x1010].boundary.kind, DataOnly);
        assert_eq!(bad.evidence[&0x1030].boundary.kind, UnanchoredCall);
    }

    #[test]
    fn disconnected_calls_have_their_own_evidence() {
        let d = discover(
            &[
                (0x10, &[0xe8, 0x0b, 0, 0, 0, 0xc3]), // data-referenced caller
                (
                    0x20,
                    &[0xb8, 0xc3, 0xc3, 0xc3, 0xc3, 0xe8, 6, 0, 0, 0, 0xc3],
                ),
            ],
            &[0x1010, 0x1021, 0x1025],
        );
        let at = |pc| d.evidence[&pc].boundary;
        assert_eq!(at(0x1020).kind, UnanchoredCall);
        assert_eq!(at(0x1021).image_kind, DataOverlap);
        assert_eq!(at(0x1021).kind, InstructionInterior);
        assert_eq!(at(0x1025).kind, Fallthrough);
        assert_eq!(at(0x1030).kind, DirectCall);
        assert_eq!(at(0x1030).image_kind, UnanchoredCall);
    }

    #[test]
    fn calling_the_next_instruction_is_fallthrough_evidence() {
        let d = discover(&[(0, &[0xe8, 0, 0, 0, 0, 0x58, 0xc3])], &[]);
        let next = &d.evidence[&0x1005];
        assert_eq!(next.call_site, Some(0x1000));
        assert_eq!(next.boundary.kind, Fallthrough);
        assert_eq!(next.boundary.call_site, None);
    }
}
