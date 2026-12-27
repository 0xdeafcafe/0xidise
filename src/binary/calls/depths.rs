//! Incoming frame evidence for code also entered from inside a function.
//! A depth counts bytes below the owner's return slot, before the instruction.
use super::{Abi, Discovery, lift};
use crate::binary::BoundaryKind;
use iced_x86::{Code, FlowControl, Instruction, InstructionInfoFactory, OpAccess, Register};
use std::collections::{BTreeMap, HashMap, hash_map::Entry};

type Fact = Option<(u32, i32)>;

// Missing is unvisited. None is a permanent conflict, including an unknown
// adjustment on a reachable edge. Propagate it through previously seen joins
// so a late back edge can invalidate the whole suffix.
fn merge(seen: &mut HashMap<u32, Fact>, work: &mut Vec<u32>, pc: u32, fact: Fact) {
    match seen.entry(pc) {
        Entry::Vacant(slot) => {
            slot.insert(fact);
        }
        Entry::Occupied(mut slot) if slot.get().is_some() && *slot.get() != fact => {
            slot.insert(None);
        }
        _ => return,
    }
    work.push(pc);
}

// Change in ESP, excluding calls. Reject implicit writes and partial writes
// (including SP), even when ESP isn't the instruction's first operand.
pub(super) fn adjustment(i: &Instruction, info: &mut InstructionInfoFactory) -> Option<i32> {
    use Code::*;
    use Register::ESP;
    match i.code() {
        Pushad => Some(-32),
        Popad => Some(32),
        Push_r32 | Push_rm32 | Pushd_imm32 | Pushd_imm8 => Some(-4),
        Pop_r32 | Pop_rm32 if i.op0_register() != ESP => Some(4),
        Add_rm32_imm8 | Add_rm32_imm32 if i.op0_register() == ESP => Some(i.immediate(1) as i32),
        Sub_rm32_imm8 | Sub_rm32_imm32 if i.op0_register() == ESP => {
            (i.immediate(1) as i32).checked_neg()
        }
        Lea_r32_m
            if i.op0_register() == ESP
                && i.memory_base() == ESP
                && i.memory_index() == Register::None =>
        {
            Some(i.memory_displacement32() as i32)
        }
        _ => {
            let writes = info.info(i).used_registers().iter().any(|r| {
                r.register().full_register32() == ESP
                    && !matches!(r.access(), OpAccess::Read | OpAccess::CondRead)
            });
            (!writes).then_some(0)
        }
    }
}

pub(super) fn incoming(
    d: &Discovery,
    abis: &BTreeMap<u32, Abi>,
    bridges: &BTreeMap<u32, u16>,
    indirect: &BTreeMap<(u32, u32), u16>,
) -> BTreeMap<u32, (u32, u32)> {
    let mut seen = HashMap::new();
    let mut work = Vec::new();
    for (&entry, evidence) in &d.evidence {
        if matches!(
            evidence.boundary.kind,
            BoundaryKind::ImageSeed | BoundaryKind::DirectCall
        ) {
            merge(&mut seen, &mut work, entry, Some((entry, 0)));
        }
    }

    let mut info = InstructionInfoFactory::new();
    while let Some(pc) = work.pop() {
        let Some(i) = d.code.get(&pc) else { continue };
        let fact = seen[&pc];
        if lift::direct_branch(i) {
            merge(&mut seen, &mut work, i.near_branch32(), fact);
            if !i.is_jmp_short_or_near() {
                merge(&mut seen, &mut work, i.next_ip32(), fact);
            }
            continue;
        }
        if !matches!(
            i.flow_control(),
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            continue;
        }
        let next = fact.and_then(|(owner, depth)| {
            let delta = match i.code() {
                // CALL $+5 materialises EIP. There is no matching RET.
                Code::Call_rel32_32 if i.near_branch32() == i.next_ip32() => -4,
                Code::Call_rel32_32 | Code::Call_rm32 => {
                    // Forwarding thunks have a site contract, like indirect calls.
                    let cleanup = if let Some(&bytes) = indirect.get(&(owner, pc)) {
                        bytes
                    } else if i.code() == Code::Call_rel32_32 {
                        let target = i.near_branch32();
                        match abis.get(&target) {
                            Some(abi) => abi.cleanup()?,
                            None => *bridges.get(&target)?,
                        }
                    } else {
                        return None;
                    };
                    i32::from(cleanup)
                }
                _ if i.flow_control() == FlowControl::Next => adjustment(i, &mut info)?,
                _ => return None,
            };
            let after = depth.checked_sub(delta)?;
            (after >= 0).then_some((owner, after))
        });
        merge(&mut seen, &mut work, i.next_ip32(), next);
    }

    // Only candidates are queried after convergence. Avoid a second
    // image-sized allocation for every instruction in a live frame.
    d.entries
        .iter()
        .filter_map(|&pc| {
            let (owner, depth) = seen.get(&pc).copied().flatten()?;
            (depth > 0).then_some((pc, (owner, depth as u32)))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use iced_x86::{Decoder, DecoderOptions};

    fn code(bytes: &[u8]) -> Discovery {
        let mut d = Discovery {
            evidence: BTreeMap::new(),
            entries: [0].into(),
            code: Decoder::new(32, bytes, DecoderOptions::NONE)
                .into_iter()
                .map(|i| (i.ip32(), i))
                .collect(),
            strings: BTreeMap::new(),
            index: Default::default(),
        };
        d.entries.extend(d.code.keys().copied());
        d.evidence.entry(0).or_default().boundary.kind = BoundaryKind::ImageSeed;
        d
    }

    fn depths(bytes: &[u8]) -> BTreeMap<u32, (u32, u32)> {
        incoming(
            &code(bytes),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
        )
    }

    #[test]
    fn loop_requires_identical_incoming_frames() {
        // push eax; loop: push ebx; pop ebx; jnz loop; pop eax; ret
        let balanced = depths(&[0x50, 0x53, 0x5b, 0x75, 0xfc, 0x58, 0xc3]);
        assert_eq!(balanced[&5], (0, 4));
        assert!(!balanced.contains_key(&6));
        let drifting = depths(&[0x50, 0x53, 0x90, 0x75, 0xfc, 0x58, 0xc3]);
        assert!(drifting.is_empty());
    }

    #[test]
    fn conflicting_or_unknown_arm_invalidates_the_join_and_suffix() {
        // push eax; jz join; <one instruction>; join: nop; pop eax; ret
        for op in [0x53, 0x5c, 0x94] {
            // push ebx, pop esp, xchg eax,esp
            let map = depths(&[0x50, 0x74, 1, op, 0x90, 0x58, 0xc3]);
            assert_eq!(map[&1], (0, 4));
            assert!(!map.contains_key(&4));
            assert!(!map.contains_key(&5));
        }
    }

    #[test]
    fn equal_depths_from_distinct_owners_are_ambiguous() {
        // push eax; jmp shared; second: push ebx; shared: nop; pop eax; ret
        let mut d = code(&[0x50, 0xeb, 1, 0x53, 0x90, 0x58, 0xc3]);
        d.entries.insert(3);
        d.evidence.entry(3).or_default().boundary.kind = BoundaryKind::DataOnly;
        let run = |d: &Discovery| incoming(d, &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new());
        assert_eq!(run(&d)[&5], (0, 4));
        d.evidence.get_mut(&3).unwrap().boundary.kind = BoundaryKind::DirectCall;
        let map = run(&d);
        assert!(!map.contains_key(&4));
        assert!(!map.contains_key(&5));
    }

    #[test]
    fn calls_require_cleanup_for_the_exact_target_or_site() {
        // sub esp,12; call 0x20; call eax; pop ebx; ret
        let d = code(&[0x83, 0xec, 12, 0xe8, 24, 0, 0, 0, 0xff, 0xd0, 0x5b, 0xc3]);
        let run = |site| {
            incoming(
                &d,
                &BTreeMap::new(),
                &[(0x20, 4)].into(),
                &[(site, 4)].into(),
            )
        };
        let exact = run((0, 8));
        assert_eq!(exact[&8], (0, 8));
        assert_eq!(exact[&10], (0, 4));
        assert!(!exact.contains_key(&11));
        assert!(!run((1, 8)).contains_key(&10));
    }
}
