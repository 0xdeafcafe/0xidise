//! The registers that cross a declared call boundary.
use super::walk::{Graph, Root, Source, What};
use super::{Contract, Function, INPUTS, Place, Shape, Table, lifted_names};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Follow only dependencies of effects and results. A join or loop can carry
/// an entire register file even when its continuation reads just one slot.
/// Unknown calls (including host calls) consume every argument.
fn live(graph: &Graph, mut needed: impl FnMut(Root) -> bool) -> Vec<bool> {
    let mut work: Vec<_> = graph
        .roots
        .iter()
        .filter_map(|&(source, root)| needed(root).then_some(source))
        .collect();
    let mut seen = vec![false; graph.nodes.len()];
    while let Some(source) = work.pop() {
        if let Source::Node(n) = source
            && !std::mem::replace(&mut seen[n], true)
        {
            work.extend(&graph.nodes[n].from);
        }
    }
    seen
}

/// The named linker has already checked cleanup, dereferences and the unique
/// placement of the symbol's types. Carry that placement into the declaration
/// only if the final lift still consumes each moved register and the callers
/// independently set it up. A register simply saved and restored is no proof.
pub(super) fn placements(
    table: &mut Table,
    checked: &BTreeMap<u32, Arc<Contract>>,
    functions: &BTreeMap<u32, Function>,
    owners: &BTreeMap<(u32, String), String>,
    skip: impl Fn(u32) -> bool,
) -> BTreeSet<u32> {
    let mut candidates = BTreeMap::new();
    for (&id, contract) in checked {
        let (Some(old), Some(f)) = (table.contracts.get(&id), functions.get(&id)) else {
            continue;
        };
        if skip(id) || old.variadic || old.parameters.len() != contract.parameters.len() {
            continue;
        }
        let moved: Vec<_> = contract
            .parameters
            .iter()
            .zip(&old.parameters)
            .filter_map(|(p, prior)| match p.place {
                Place::Register(i) if p.place != prior.place => Some((i, &p.shape)),
                _ => None,
            })
            .collect();
        if moved.is_empty() {
            continue;
        }
        let graph = Graph::new(f);
        let used = live(&graph, |r| !matches!(r, Root::Returned(_)));
        let mut slots = Vec::new();
        for (i, shape) in &moved {
            let Some(name) = INPUTS.get(*i) else { break };
            let Some(slot) = f.inputs.iter().position(|(n, _)| n == name) else {
                break;
            };
            if !used[slot] {
                break;
            }
            let owner = owners.get(&(id, name.to_string()));
            let pointer = match shape {
                Shape::Handle(ty) if owner == Some(ty) => true,
                Shape::Bool
                | Shape::Integer {
                    bits: 8 | 16 | 32, ..
                } if owner.is_none() => false,
                _ => break,
            };
            slots.push((slot, pointer));
        }
        if slots.len() == moved.len()
            && lifted_names(contract)
                .iter()
                .flatten()
                .all(|word| f.inputs.iter().any(|(n, _)| n == word))
        {
            candidates.insert(id, (slots, 0usize, 0usize));
        }
    }
    // Every direct site must set up every moved register. For a pointer,
    // require a move from a different, independently typed caller input.
    // A computed word alone does not establish a pointer's owner.
    for (&caller, f) in functions {
        let graph = Graph::new(f);
        for &(source, root) in &graph.roots {
            let Root::Argument(id, n) = root else {
                continue;
            };
            let Some((slots, sites, supplied)) = candidates.get_mut(&id) else {
                continue;
            };
            if n == 0 {
                *sites += 1;
            }
            let Some(&(_, pointer)) = slots.iter().find(|(slot, _)| *slot == n) else {
                continue;
            };
            let set = match source {
                Source::Node(at) if pointer => {
                    at != n
                        && at < f.inputs.len()
                        && owners.get(&(caller, f.inputs[at].0.clone()))
                            == owners.get(&(id, functions[&id].inputs[n].0.clone()))
                }
                Source::Node(at) => matches!(graph.nodes[at].what, What::Op(_)),
                Source::Literal(_, value) => {
                    !pointer && value != 0 && value != u64::from(super::methods::CLOBBERED)
                }
            };
            if set {
                *supplied += 1;
            } else {
                candidates.remove(&id);
            }
        }
    }
    let mut placed = BTreeSet::new();
    for (id, (slots, sites, supplied)) in candidates {
        if sites > 0 && supplied == sites * slots.len() {
            table.contracts.insert(id, (*checked[&id]).clone());
            placed.insert(id);
        }
    }
    placed
}

fn supplies(flags: &[bool], index: usize) -> bool {
    flags.get(index).copied().unwrap_or(false)
}

/// A recovered body can replace its declaration only when it still gives
/// back every word required by its callers, in the same register positions.
pub(super) fn covers(kept: &[bool], required: &[bool]) -> bool {
    required
        .iter()
        .enumerate()
        .all(|(i, &need)| !need || supplies(kept, i))
}

/// A declaration can still replace a provisional callee. If it supplies a
/// missing result, defer the caller until relinking. Binding too early can
/// pin a caller to a type error against an input that changes at relink.
pub(super) fn refusal(
    f: &Function,
    keep: &BTreeMap<u32, Vec<bool>>,
    reads: &BTreeMap<u32, Vec<u64>>,
    can_recover: impl FnOnce() -> bool,
    pending: impl Fn(u32, usize) -> bool,
) -> Option<u32> {
    let mut lost = None;
    let mut defer = false;
    super::calls_read(f, &mut |id, n| {
        if keep.get(&id).is_some_and(|k| !supplies(k, n)) {
            lost = Some(id);
            defer |= pending(id, n);
        }
    });
    if lost.is_some() && !defer && can_recover() {
        missing(f, keep, reads)
    } else {
        lost
    }
}

/// Check the actual consumers of a missing result after shortening returns.
/// A forwarded register matters if either the destination's lifted body or
/// its typed boundary reads that slot. Unresolved edges remain conservative.
fn missing(
    f: &Function,
    keep: &BTreeMap<u32, Vec<bool>>,
    reads: &BTreeMap<u32, Vec<u64>>,
) -> Option<u32> {
    let graph = Graph::new(f);
    let used = live(&graph, |root| match root {
        Root::Argument(id, n) => reads.get(&id).and_then(|r| r.get(n)) != Some(&0),
        Root::Effect | Root::Returned(_) => true,
    });
    graph
        .nodes
        .iter()
        .zip(used)
        .filter_map(|(node, live)| {
            let What::Result(Some(id), n) = node.what else {
                return None;
            };
            (live && !supplies(keep.get(&id)?, n)).then_some(id)
        })
        .max()
}

/// A declared body models only the signature. Do not infer dead arguments
/// from it alone: an optimised callee may also consume undeclared inputs.
/// Include all real effects and the registers the bridge actually returns.
pub(super) fn bridge_reads(
    body: &Function,
    declaration: &Function,
    kept: &[bool],
    preserved: &super::preserved::Preserved,
    known: &BTreeMap<u32, Vec<u64>>,
) -> Vec<u64> {
    let mut actual = body.clone();
    preserved.apply(&mut actual);
    super::frames::shorten_returns(&mut actual.body, kept);
    let mut inputs = super::machine::inputs(&actual, known);
    for (bits, declared) in inputs
        .iter_mut()
        .zip(super::machine::inputs(declaration, known))
    {
        *bits |= declared;
    }
    inputs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Binary, Block, Exit, Op, Type, Value};
    use crate::signatures::Evidence;
    use Value::Slot;

    #[test]
    fn dropping_a_needed_output_would_break_the_next_caller() {
        assert!(covers(&[true, true, false], &[true, false, false]));
        assert!(!covers(&[true, true, false], &[true, false, true]));
        assert!(!covers(&[true], &[true, true]));
    }

    #[test]
    fn a_provisional_result_waits_for_the_declared_callee() {
        // The second result reaches a join but the continuation uses only
        // the first. Binding before the declaration is final can reject
        // the third register argument of the provisional call.
        let arm = |v| {
            Box::new(Block {
                ops: vec![],
                exit: Exit::Yield(vec![v]),
            })
        };
        let f = body(
            vec![],
            Exit::CallMany {
                target: 10u32.into(),
                arguments: vec![Slot(0), Slot(1), Slot(2)],
                results: vec![Type::U32; 2],
                next: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Join {
                        condition: Slot(1),
                        yes: arm(Slot(9)),
                        no: arm(Slot(2)),
                        next: Box::new(Block::returning(Slot(8))),
                    },
                }),
            },
        );
        let check = |kept, declared: &[bool]| {
            refusal(
                &f,
                &[(10, kept)].into(),
                &BTreeMap::new(),
                || true,
                |callee, n| callee == 10 && supplies(declared, n),
            )
        };
        assert_eq!(check(vec![true, false], &[true, true]), Some(10));
        assert_eq!(check(vec![true, true], &[true, true]), None);
        assert_eq!(check(vec![true, false], &[true, false]), None);
    }

    fn body(ops: Vec<Op>, exit: Exit) -> Function {
        Function {
            inputs: INPUTS[..8]
                .iter()
                .map(|n| (n.to_string(), Type::U32))
                .collect(),
            body: Block { ops, exit },
        }
    }

    fn call(arg: Value, slot: usize) -> Function {
        let mut arguments = vec![0u32.into(); 8];
        arguments[slot] = arg;
        body(
            vec![Op::Load {
                address: Slot(0),
                ty: Type::U32,
            }],
            Exit::Call {
                target: 20u32.into(),
                arguments,
                next: Box::new(Block::returning(Slot(9))),
            },
        )
    }

    #[test]
    fn relocated_receiver_requires_a_matching_owner_and_caller_setup() {
        let table = Table::from_tsv(
            "00000014\ttest\t?step@Door@@QAEXXZ\tpublic: void __thiscall Door::step(void)\n",
        )
        .unwrap();
        let mut c = table.contracts[&20].clone();
        c.relocate(&Evidence {
            cleanup: Some(0),
            used_registers: [6].into(),
            registers: [6].into(),
            ..Evidence::default()
        })
        .unwrap();
        let checked = [(20, Arc::new(c))].into();
        let callee = body(
            vec![Op::Store {
                address: Slot(6),
                value: 1u32.into(),
            }],
            Exit::Return(0u32.into()),
        );
        for (setup, owner, expect) in [
            (Slot(0), "Door", true),
            (Slot(6), "Door", false),
            (Slot(0), "Lock", false),
            (Slot(8), "Door", false),
        ] {
            let mut t = table.clone();
            let functions = [
                (10, call(Slot(0), 6)),
                (11, call(setup, 6)),
                (20, callee.clone()),
            ]
            .into();
            let owners = [
                ((20, "esi".into()), "Door".into()),
                ((10, "eax".into()), "Door".into()),
                ((11, "eax".into()), owner.into()),
            ]
            .into();
            let moved = placements(&mut t, &checked, &functions, &owners, |_| false);
            assert_eq!(moved.contains(&20), expect);
            assert_eq!(
                t.contracts[&20].parameters[0].place,
                Place::Register(if expect { 6 } else { 1 })
            );
        }
    }

    #[test]
    fn moved_integer_keeps_its_type_but_a_save_alone_is_not_an_input() {
        let mut table =
            Table::from_tsv("00000014\ttest\t?step@@YGXF@Z\tvoid __stdcall step(short)\n").unwrap();
        let mut c = table.contracts[&20].clone();
        c.relocate(&Evidence {
            cleanup: Some(0),
            used_registers: [3].into(),
            ..Evidence::default()
        })
        .unwrap();
        let checked = [(20, Arc::new(c))].into();
        let mut functions: BTreeMap<_, _> = [
            (10, call(7u32.into(), 3)),
            (
                20,
                body(
                    vec![],
                    Exit::ReturnMany {
                        values: vec![0u32.into(), Slot(3)],
                        pointer: None,
                    },
                ),
            ),
        ]
        .into();
        assert!(
            placements(&mut table, &checked, &functions, &BTreeMap::new(), |_| {
                false
            })
            .is_empty()
        );
        functions.get_mut(&20).unwrap().body.ops.push(Op::Store {
            address: 100u32.into(),
            value: Slot(3),
        });
        assert!(
            placements(&mut table, &checked, &functions, &BTreeMap::new(), |_| {
                false
            })
            .contains(&20)
        );
        assert_eq!(
            table.contracts[&20].register(3).unwrap().shape.rust(),
            "i16"
        );
    }

    #[test]
    fn only_a_proven_unused_forward_is_dead() {
        let keep = [(10, vec![true, false])].into();
        let reads = [(20, vec![0, 1])].into();
        for (target, args, expected) in [
            (20u32, vec![Slot(9), Slot(8)], None),
            (20, vec![Slot(8), Slot(9)], Some(10)),
            (21, vec![Slot(9)], Some(10)),
        ] {
            let f = body(
                vec![],
                Exit::CallMany {
                    target: 10u32.into(),
                    arguments: vec![],
                    results: vec![Type::U32; 2],
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Call {
                            target: target.into(),
                            arguments: args,
                            next: Box::new(Block::returning(Slot(10))),
                        },
                    }),
                },
            );
            assert_eq!(missing(&f, &keep, &reads), expected);
        }
    }

    #[test]
    fn merged_results_are_live_when_the_continuation_observes_them() {
        let keep = [(10, vec![true, false])].into();
        let arm = |v| {
            Box::new(Block {
                ops: vec![],
                exit: Exit::Yield(vec![v]),
            })
        };
        for (v, expected) in [(Slot(10), Some(10)), (Slot(8), None)] {
            let f = body(
                vec![],
                Exit::CallMany {
                    target: 10u32.into(),
                    arguments: vec![],
                    results: vec![Type::U32; 2],
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Join {
                            condition: Slot(1),
                            yes: arm(Slot(9)),
                            no: arm(Slot(8)),
                            next: Box::new(Block::returning(v)),
                        },
                    }),
                },
            );
            assert_eq!(missing(&f, &keep, &BTreeMap::new()), expected);
        }
    }

    #[test]
    fn undeclared_read_and_declared_parameter_both_survive() {
        let f = body(
            vec![Op::Binary(Binary::Add, Slot(2), 1u32.into())],
            Exit::ReturnMany {
                values: vec![Slot(8), Slot(3)],
                pointer: None,
            },
        );
        let kept = [true, false];
        let declaration = super::super::by_inputs(&f, &["ecx".into()].into(), &kept);
        let bits = bridge_reads(
            &f,
            &declaration,
            &kept,
            &Default::default(),
            &BTreeMap::new(),
        );
        assert_ne!(bits[1], 0);
        assert_ne!(bits[2], 0);
        assert_eq!(bits[3], 0);
    }
}
