//! Hoist a projection of a loop parameter if every back edge preserves it.
use super::{fits_loop_probe, *};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Mask {
    parameter: usize,
    bits: u32,
}

impl Mask {
    fn from_op(op: Op) -> Option<Self> {
        let Op::Binary(Binary::And, a, b) = op else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(word, mask)| {
            let (Slot(parameter), Literal(Type::U32, bits)) = (word, mask) else {
                return None;
            };
            Some(Self {
                parameter,
                bits: bits as u32,
            })
        })
    }

    fn preserved(self, updated: Value, defs: &[Option<Op>]) -> bool {
        let retains = |word| {
            word == Slot(self.parameter)
                || definition(defs, word)
                    .and_then(Self::from_op)
                    .is_some_and(|mask| {
                        mask.parameter == self.parameter && mask.bits & self.bits == self.bits
                    })
        };
        if retains(updated) {
            return true;
        }
        let Some(Op::Binary(Binary::Or, a, b)) = definition(defs, updated) else {
            return false;
        };
        (retains(a) && possible_bits(defs, b) & self.bits == 0)
            || (retains(b) && possible_bits(defs, a) & self.bits == 0)
    }
}

fn definition(defs: &[Option<Op>], value: Value) -> Option<Op> {
    match value {
        Slot(i) => defs[i],
        Literal(..) => None,
    }
}

fn possible_bits(defs: &[Option<Op>], word: Value) -> u32 {
    let source = match definition(defs, word) {
        Some(Op::Cast(Cast::ZeroExtend, source, _)) => source,
        _ => word,
    };
    match (source, definition(defs, source)) {
        (Literal(_, n), _) => n as u32,
        (_, Some(Op::Load { ty, .. } | Op::Cast(_, _, ty))) => ty.mask() as u32,
        (
            _,
            Some(
                Op::Binary(Binary::And, _, Literal(_, mask))
                | Op::Binary(Binary::And, Literal(_, mask), _),
            ),
        ) => mask as u32,
        _ => u32::MAX,
    }
}

fn inspect(
    block: &Block,
    defs: &mut Vec<Option<Op>>,
    check: &mut impl FnMut(&Block, &[Option<Op>]) -> bool,
) -> bool {
    let start = defs.len();
    defs.extend(
        block
            .ops
            .iter()
            .copied()
            .filter(|op| op.produces_value())
            .map(Some),
    );
    let accepted = check(block, defs)
        && match &block.exit {
            Exit::Branch {
                yes,
                no,
                condition: Literal(Type::Bool, flag),
            } => inspect(if *flag == 0 { no } else { yes }, defs, check),
            Exit::Branch { yes, no, .. } => inspect(yes, defs, check) && inspect(no, defs, check),
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                defs.resize(defs.len() + block.exit.child_slots(), None);
                inspect(next, defs, check)
            }
            // A nested loop's back edges update different parameters.
            _ => true,
        };
    defs.truncate(start);
    accepted
}

fn substitute(block: &mut Block, start: usize, mask: Mask, invariant: Value) {
    let mut end = start;
    let mut replacements = Vec::new();
    for &op in &block.ops {
        if op.produces_value() {
            if Mask::from_op(op) == Some(mask) {
                replacements.push(end);
            }
            end += 1;
        }
    }
    if !replacements.is_empty() {
        suffix::renumber(
            block,
            &|v| match v {
                Slot(i) if replacements.contains(&i) => invariant,
                _ => v,
            },
            true,
        )
        .expect("all dominated uses can be substituted");
    }
    let continuation = end + block.exit.child_slots();
    match &mut block.exit {
        Exit::Branch { yes, no, .. } => {
            substitute(yes, end, mask, invariant);
            substitute(no, end, mask, invariant);
        }
        Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            substitute(next, continuation, mask, invariant);
        }
        _ => {}
    }
}

pub(super) fn hoist(
    start: usize,
    initial: &[Value],
    body: &mut Block,
    available: &HashMap<Op, Value>,
    outer_ops: &mut Vec<Op>,
) -> Option<()> {
    if !fits_loop_probe(body, &mut 256) {
        return None;
    }
    let outer = start + initial.len();
    let mut defs = vec![None; outer];
    let mut candidates = std::collections::BTreeSet::new();
    inspect(body, &mut defs, &mut |block, _| {
        candidates.extend(
            block
                .ops
                .iter()
                .copied()
                .filter_map(Mask::from_op)
                .filter(|mask| {
                    (start..outer).contains(&mask.parameter) && !matches!(mask.bits, 0 | u32::MAX)
                }),
        );
        true
    });
    let selected = candidates.into_iter().take(4).find(|mask| {
        inspect(body, &mut defs, &mut |block, defs| match &block.exit {
            Exit::Continue(values) => mask.preserved(values[mask.parameter - start], defs),
            _ => true,
        })
    })?;
    let initial = initial[selected.parameter - start];
    let mask = selected.bits.into();
    let op = Op::Binary(Binary::And, initial, mask);
    let known = match initial {
        Literal(Type::U32, n) => Some((n as u32 & selected.bits).into()),
        _ => available
            .get(&op)
            .or_else(|| available.get(&Op::Binary(Binary::And, mask, initial)))
            .copied(),
    };
    if let Some(value) = known {
        substitute(body, outer, selected, value);
        return Some(());
    }

    // Insert the projection in the enclosing block. Renumber the loop
    // parameters and temporaries, then redirect only dominated uses.
    suffix::renumber(
        body,
        &|v| match v {
            Slot(i) if i >= start => Slot(i + 1),
            _ => v,
        },
        true,
    )
    .expect("all loop slots can be shifted");
    let shifted = Mask {
        parameter: selected.parameter + 1,
        ..selected
    };
    substitute(body, outer + 1, shifted, Slot(start));
    outer_ops.push(op);
    Some(())
}
