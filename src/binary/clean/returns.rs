//! Evidence at the final, frame-recovered call boundary. Never ask the
//! lifter to widen a linked result on behalf of an opaque host call.
use super::walk::{Graph, Root, Source, What};
use super::{
    Binary, Block, Exit, Function, Image, Op, Type, Value, calls, frames, ir, methods, singles,
};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit_mut::{self, VisitMut};

/// Translate only the typed side. The reference keeps Memory::timestamp.
pub(super) fn clock(f: &mut syn::ItemFn) {
    struct Clock;
    impl VisitMut for Clock {
        fn visit_expr_mut(&mut self, e: &mut syn::Expr) {
            if let syn::Expr::Try(t) = e
                && let syn::Expr::MethodCall(m) = &*t.expr
                && m.method == "timestamp"
                && m.args.is_empty()
                && super::surface::path_name(&m.receiver).as_deref() == Some("memory")
            {
                *e = syn::parse_quote!(Unfinished::read_ticks());
            } else {
                visit_mut::visit_expr_mut(self, e);
            }
        }
    }
    Clock.visit_block_mut(&mut f.block);
}

/// A C decoration alone gives no return type. Check that the local code
/// never writes an XMM lane, including on branches. An indirect jump or
/// incomplete decode leaves the result unknown.
fn integer_code(image: &Image, id: u32) -> bool {
    use iced_x86::{FlowControl as Flow, InstructionInfoFactory};
    let mut work = vec![id];
    let mut seen = BTreeSet::new();
    let mut info = InstructionInfoFactory::new();
    let mut returned = false;
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let Some(i) = calls::switch::decode(image, pc) else {
            return false;
        };
        if seen.len() > 65536 || super::super::lift::xmm_input::writes(&i, &mut info) != 0 {
            return false;
        }
        match i.flow_control() {
            Flow::Return => {
                returned = true;
                continue;
            }
            Flow::UnconditionalBranch => {
                work.push(i.near_branch32());
                continue;
            }
            Flow::ConditionalBranch => work.push(i.near_branch32()),
            Flow::Next | Flow::Call | Flow::IndirectCall => {}
            _ => return false,
        }
        work.push(i.next_ip32());
    }
    returned
}

pub(super) fn speculative(batch: &calls::Batch, image: &Image, id: u32) -> bool {
    // All 32 missing at once is the conservative unknown-call mask. A
    // narrower loss, an observed demand or a failing reader stays refused.
    batch.unproven_lanes.get(&id) == Some(&u32::MAX)
        && !batch
            .host_reasons
            .iter()
            .any(|(&(_, to), &why)| to == id && why == "unavailable XMM result")
        && !batch.unproven_lanes(id).any(|name| {
            batch.result_readers.contains_key(&(id, name))
                || batch.external_readers.contains_key(&(id, name))
        })
        && integer_code(image, id)
}

/// A caller using both words can keep the pair even when the target's
/// address escapes. A C function with a possible high half must likewise
/// keep both words, never discard EDX based on a decoration.
pub(super) fn pair(batch: &calls::Batch, id: u32, decorated: bool) -> bool {
    let Some(names) = batch.extra_registers.get(&id) else {
        return false;
    };
    let Some(at) = names.iter().position(|&n| n == "edx") else {
        return false;
    };
    if !batch.unproven_integer_pairs.contains(&id)
        || names
            .iter()
            .any(|n| n.starts_with("st") || n.starts_with("xmm"))
        || !decorated && !batch.result_readers.contains_key(&(id, "edx"))
    {
        return false;
    }
    let f = &batch.functions[&id];
    let g = Graph::new(f);
    // Every exit must have a concrete definition of both words. In
    // particular an untouched incoming EDX on one branch is insufficient.
    [(0, "eax"), (at + 1, "edx")]
        .into_iter()
        .all(|(index, reg)| {
            let mut work: Vec<_> = g
                .roots
                .iter()
                .filter_map(|&(s, r)| (r == Root::Returned(index)).then_some(s))
                .collect();
            let mut seen = BTreeSet::new();
            let mut defined = false;
            while let Some(s) = work.pop() {
                match s {
                    Source::Literal(Type::U32, n) if n != u64::from(methods::CLOBBERED) => {
                        defined = true
                    }
                    Source::Node(n) if !seen.insert(n) => {}
                    Source::Node(n) => {
                        let node = &g.nodes[n];
                        match node.what {
                            What::Input if f.inputs[n].0 == reg => return false,
                            What::Phi => work.extend(&node.from),
                            What::Op(Op::Select { .. }) => work.extend(&node.from[1..]),
                            What::Result(None, _) => return false,
                            _ => defined = true,
                        }
                    }
                    _ => return false,
                }
            }
            defined
        })
}

/// A closed, undeclared helper whose only observed result is xmm0.low.
/// Require a real binary32 operation, not a MOV or a vector spill. EAX
/// must be dead at every linked call before singles swaps its slot.
pub(super) fn observed(batch: &calls::Batch, id: u32) -> bool {
    if batch.outside.contains(&id)
        || batch.address_taken.contains(&id)
        || batch.external_readers.contains_key(&(id, "xmm0_0"))
        || batch.extra_registers.get(&id).map(Vec::as_slice) != Some(&["xmm0_0"][..])
        || batch.unproven_lanes(id).next().is_some()
    {
        return false;
    }
    let Some(readers) = batch.result_readers.get(&(id, "xmm0_0")) else {
        return false;
    };
    let mut float = false;
    for reader in readers {
        let Some(f) = batch.functions.get(reader) else {
            return false;
        };
        let g = Graph::new(f);
        let result = |s| match s {
            Source::Node(n) => match g.nodes[n].what {
                What::Result(Some(to), at) if to == id => Some(at),
                _ => None,
            },
            _ => None,
        };
        if g.roots.iter().any(|&(s, _)| result(s) == Some(0)) {
            return false;
        }
        for node in &g.nodes {
            for at in node.from.iter().copied().filter_map(result) {
                if at == 0 {
                    return false;
                }
                use Binary::*;
                use ir::Unary::*;
                float |= matches!(
                    node.what,
                    What::Op(
                        Op::Unary(
                            F32Sqrt | F32QuietSqrt | F32TruncToI32 | F32RoundToI32 | F32ToF80,
                            _
                        ) | Op::Binary(
                            F32Add
                                | F32Sub
                                | F32Mul
                                | F32Div
                                | F32QuietAdd
                                | F32QuietSub
                                | F32QuietMul
                                | F32QuietDiv
                                | F32Lt
                                | F32Eq
                                | F32Unordered
                                | F32ProductToI32,
                            ..
                        )
                    )
                );
            }
        }
    }
    float
}

/// Resolve a literal XMM host exchange against the final ABI. No state
/// from a call to a different target is evidence for this one.
pub(super) fn relink(
    caller: u32,
    f: &mut Function,
    batch: &calls::Batch,
    done: &BTreeMap<u32, Function>,
    singles: &singles::Singles,
    known: impl Fn(u32, bool) -> bool,
) -> BTreeSet<u32> {
    let mut reads = BTreeSet::new();
    super::call_reads(f, true, &mut |to, n| {
        reads.insert((to, n));
    });
    let mut linked = BTreeSet::new();
    let mut work = vec![(&mut f.body, f.inputs.len())];
    while let Some((b, start)) = work.pop() {
        let mut end = start + b.ops.iter().filter(|o| o.produces_value()).count();
        if let Exit::CallMany {
            target: Value::Literal(Type::U32, to),
            arguments,
            results,
            next,
        } = &mut b.exit
            && let id = *to as u32
            && arguments.len() == 47
            && results.len() == 39
            && arguments[12] == Value::from(1u32 << 16)
            && batch.host_reasons.get(&(caller, id)) == Some(&"unavailable XMM result")
            && known(id, reads.contains(&(id, 0)))
            && let Some(callee) = done.get(&id)
            && let Ok(uses) = ir::checked_inputs(callee, None)
        {
            // The host passes seven general registers followed by 32
            // lanes, with no x87 stack. Retain the callee's *original*
            // result indices here. The ordinary keep pass checks each
            // read and renumbers it once, together with all other calls.
            let extra = batch
                .extra_registers
                .get(&id)
                .map_or(&[][..], Vec::as_slice);
            let single = singles.get(&id);
            let position = |n: usize| {
                if n == 0 {
                    return single.is_none().then_some(0);
                }
                if n == 7 && single.is_some_and(|s| !s.x87) {
                    return Some(0);
                }
                let name = match n {
                    1..=6 => ["ecx", "edx", "ebx", "ebp", "esi", "edi"][n - 1].to_owned(),
                    _ => format!("xmm{}_{}", (n - 7) / 4, (n - 7) % 4),
                };
                extra.iter().position(|&s| s == name).map(|i| i + 1)
            };
            let mut args = Vec::new();
            let mut ops = Vec::new();
            let mut slot = end;
            let input = |name: &str| super::INPUTS.iter().position(|&r| r == name);
            for ((name, ty), count) in callee.inputs.iter().zip(uses) {
                if *ty != Type::U32 {
                    break;
                }
                let value = if count == 0 {
                    0u32.into()
                } else if let Some(reg) = input(name) {
                    arguments[reg]
                } else if let Some(word) = name
                    .strip_prefix("arg_")
                    .and_then(|s| s.parse::<u32>().ok())
                {
                    ops.push(Op::Binary(Binary::Add, arguments[4], (4 * word).into()));
                    ops.push(Op::Load {
                        address: Value::Slot(slot),
                        ty: Type::U32,
                    });
                    slot += 2;
                    Value::Slot(slot - 1)
                } else if let Some(n) = (0..32).find(|n| name == &format!("xmm{}_{}", n / 4, n % 4))
                    && matches!(arguments[14], Value::Literal(_,mask) if mask & (1<<n) != 0)
                {
                    arguments[15 + n]
                } else {
                    break;
                };
                args.push(value);
            }
            if args.len() == callee.inputs.len()
                && !ir::reserved_arity(args.len())
                && !extra
                    .iter()
                    .any(|r| r.starts_with("st") || r.starts_with("out_"))
                && (0..39).all(|n| {
                    !reads.contains(&(id, n)) || matches!(n, 3..=6) || position(n).is_some()
                })
            {
                let mut env: Vec<_> = (0..end).map(Value::Slot).collect();
                env.extend((0..39).map(|n| {
                    match n {
                        3..=6 => arguments[[3, 5, 6, 7][n - 3]],
                        _ => position(n)
                            .map_or_else(|| methods::CLOBBERED.into(), |at| Value::Slot(slot + at)),
                    }
                }));
                end = slot;
                b.ops.extend(ops);
                let mut after = std::mem::replace(next, Box::new(Block::returning(0u32.into())));
                frames::renumber(&mut after, env, end + 1 + extra.len(), &BTreeMap::new());
                b.exit = if extra.is_empty() {
                    Exit::Call {
                        target: id.into(),
                        arguments: args,
                        next: after,
                    }
                } else {
                    Exit::CallMany {
                        target: id.into(),
                        arguments: args,
                        results: vec![Type::U32; 1 + extra.len()],
                        next: after,
                    }
                };
                linked.insert(id);
            }
        }
        let after = end + b.exit.child_slots();
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => {
                work.extend([(&mut **yes, end), (&mut **no, end), (&mut **next, after)])
            }
            Exit::Branch { yes, no, .. } => work.extend([(&mut **yes, end), (&mut **no, end)]),
            Exit::Loop { body: next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. } => work.push((next, after)),
            _ => {}
        }
    }
    linked
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_speculative_full_mask_without_xmm_writes_can_go() {
        let section = crate::binary::image::Section {
            base: 0x1000,
            // call eax; ret. The second entry can also write XMM0.
            bytes: &[0xff, 0xd0, 0xc3, 0x74, 3, 0x0f, 0x57, 0xc0, 0xc3],
            size: 9,
            code: true,
            writable: false,
        };
        let image = Image::new("test", vec![section]).unwrap();
        let mut batch = calls::Batch::default();
        for entry in [0x1000, 0x1003] {
            batch.unproven_lanes.insert(entry, u32::MAX);
        }
        assert!(speculative(&batch, &image, 0x1000));
        assert!(!speculative(&batch, &image, 0x1003));
        batch.external_readers.insert((0x1000, "xmm0_0"), 1);
        assert!(!speculative(&batch, &image, 0x1000));
        batch.external_readers.clear();
        batch.unproven_lanes.insert(0x1000, 1);
        assert!(!speculative(&batch, &image, 0x1000));
    }

    #[test]
    fn relink_needs_both_the_input_lane_and_the_return_lane() {
        let mut batch = calls::Batch::default();
        batch.host_reasons.insert((1, 2), "unavailable XMM result");
        let done = [(
            2,
            Function {
                inputs: vec![("xmm1_0".into(), Type::U32)],
                body: Block::returning(Value::Slot(0)),
            },
        )]
        .into();
        let singles = [(2, singles::Single { at: 1, x87: false })].into();
        let link = |mask: u32, read| {
            let mut arguments = vec![0u32.into(); 47];
            arguments[12] = (1u32 << 16).into();
            arguments[14] = mask.into();
            arguments[19] = 123u32.into();
            let mut f = Function {
                inputs: vec![],
                body: Block {
                    ops: vec![],
                    exit: Exit::CallMany {
                        target: 2u32.into(),
                        arguments,
                        results: vec![Type::U32; 39],
                        next: Box::new(Block::returning(Value::Slot(read))),
                    },
                },
            };
            let linked = relink(1, &mut f, &batch, &done, &singles, |_, _| true);
            if linked.is_empty() {
                return false;
            }
            let Exit::Call {
                arguments, next, ..
            } = f.body.exit
            else {
                panic!()
            };
            assert_eq!(arguments, [Value::from(123u32)]);
            assert!(matches!(next.exit, Exit::Return(Value::Slot(0))));
            true
        };
        assert!(link(1 << 4, 7));
        assert!(!link(0, 7));
        assert!(!link(1 << 4, 8));
        assert!(!link(1 << 4, 0));
    }
}
