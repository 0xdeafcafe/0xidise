//! Merge a diamond when a single pure value accounts for the difference
//! between the arms. Compare the entire suffix, including every effect,
//! branch, loop update and returned word, in the same slot numbering.
use super::{validate::Plan, *};
use Value::Slot;

pub(super) fn join(condition: Value, yes: &Block, no: &Block, plan: &Plan) -> Option<Block> {
    let [a, b] = plan.children.as_slice() else {
        return None;
    };
    let reverse = yes.ops.len() < no.ops.len();
    let (left, right, a, b) = if reverse {
        (no, yes, b, a)
    } else {
        (yes, no, a, b)
    };
    let difference = left.ops.len() - right.ops.len();
    if difference > 1 || std::mem::discriminant(&left.exit) != std::mem::discriminant(&right.exit) {
        return None;
    }
    let common = left
        .ops
        .iter()
        .zip(&right.ops)
        .take_while(|(x, y)| x == y)
        .count();
    let &first = left.ops.get(common)?;
    if left.ops[..=common].iter().any(|op| op.has_effect()) {
        return None;
    }
    // Leave simple returns to the predicate and range recognisers.
    let suffix = &left.ops[common + 1..];
    if !matches!(left.exit, Exit::Branch { .. }) && !suffix.iter().any(|op| op.has_effect()) {
        return None;
    }
    let slot = plan.types.len() + common;
    let ty = *a.types.get(slot)?;
    let (second, other) = if difference == 0 {
        // Both arms compute a value in the same slot. All uses after it
        // must agree exactly, even in the children of subsequent branches.
        let op = right.ops[common];
        if op.has_effect()
            || *b.types.get(slot)? != ty
            || suffix != &right.ops[common + 1..]
            || left.exit != right.exit
        {
            return None;
        }
        (Some(op), Slot(slot + 1))
    } else {
        // One arm updates a value that the other keeps. Prove this by
        // erasing the update, substituting its input, and comparing trees.
        let candidates = match first {
            Op::Unary(_, x) | Op::Cast(_, x, _) => [x, x],
            Op::Binary(_, x, y) | Op::Select { yes: x, no: y, .. } => [x, y],
            _ => return None,
        };
        let old = candidates.into_iter().find(|&old| {
            let old_ty = match old {
                Slot(i) => a.types[i],
                Value::Literal(t, _) => t,
            };
            if old_ty != ty {
                return false;
            }
            let mut probe = left.clone();
            probe.ops.remove(common);
            remap(&mut probe, &|v| match v {
                Slot(i) if i == slot => old,
                Slot(i) if i > slot => Slot(i - 1),
                _ => v,
            })
            .is_some()
                && probe == *right
        })?;
        (None, old)
    };

    // Both alternatives are pure and depend only on the common prefix.
    // The select replaces the first result for all users in the suffix.
    let mut joined = left.clone();
    let added = 1 + usize::from(second.is_some());
    remap(&mut joined, &|v| match v {
        Slot(i) if i >= slot => Slot(i + added),
        _ => v,
    })?;
    if let Some(op) = second {
        joined.ops.insert(common + 1, op);
    }
    let (yes, no) = if reverse {
        (other, Slot(slot))
    } else {
        (Slot(slot), other)
    };
    joined
        .ops
        .insert(common + added, Op::Select { condition, yes, no });
    Some(joined)
}

// A while body can leave through the same cleanup as the header. Shift the
// cleanup's own temporaries past the body's private slots, never the other
// way around: a value produced in the body must not alias a loop parameter.
pub(super) fn same_cleanup(after: &Block, start: usize, arm: &Block, scope: usize) -> bool {
    if scope < start
        || after.ops.len() != arm.ops.len()
        || !matches!(
            after.exit,
            Exit::Return(_) | Exit::ReturnWithStack { .. } | Exit::ReturnMany { .. }
        )
        || std::mem::discriminant(&after.exit) != std::mem::discriminant(&arm.exit)
    {
        return false;
    }
    let mut shifted = after.clone();
    remap(&mut shifted, &|v| match v {
        Slot(i) if i >= start => Slot(i + (scope - start)),
        _ => v,
    })
    .is_some()
        && shifted == *arm
}

// The two arms have independent slots after the split. Renumber every
// reference, including those in deeper scopes. Leave calls and nested
// loops alone, as they introduce their own parameters and linking rules.
fn remap(block: &mut Block, map: &impl Fn(Value) -> Value) -> Option<()> {
    renumber(block, map, false)
}

// Only a nested arm can push the continuation deeper than it was in
// the validated input. Check before changing any of its slot references.
fn fits(block: &Block, depth: usize) -> bool {
    if depth > validate::MAX_DEPTH {
        return false;
    }
    let child = |b: &Block| fits(b, depth + 1);
    match &block.exit {
        Exit::Join { yes, no, next, .. } => child(yes) && child(no) && child(next),
        Exit::Branch { yes, no, .. } => child(yes) && child(no),
        Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Loop { body: next, .. } => {
            child(next)
        }
        Exit::TailCall { .. }
        | Exit::Return(_)
        | Exit::ReturnMany { .. }
        | Exit::ReturnWithStack { .. }
        | Exit::Yield(_)
        | Exit::Continue(_) => true,
    }
}

// After choosing a constant join, its arm temporaries replace the yield
// slots. Everything defined by the continuation shifts by the same delta,
// including nested loop parameters and call results.
pub(super) fn splice_yield(start: usize, arm: &mut Block, next: &mut Block, depth: usize) -> bool {
    // Nested joins introduce slots on their continuation only. Follow
    // that chain to the single yield shared by every selected path.
    let mut tail = arm;
    let mut end = start;
    let mut nested = 0;
    loop {
        end += tail.ops.iter().filter(|op| op.produces_value()).count();
        if !matches!(tail.exit, Exit::Join { .. }) {
            break;
        }
        nested += 1;
        end += tail.exit.child_slots();
        let Exit::Join { next, .. } = &mut tail.exit else {
            unreachable!()
        };
        tail = next;
    }
    if nested > 1 && !fits(next, depth + nested) {
        return false;
    }
    let Exit::Yield(values) = &tail.exit else {
        return false;
    };
    let map = |v| match v {
        Slot(i) if i >= start => {
            let n = i - start;
            if n < values.len() {
                values[n]
            } else {
                Slot(end + (n - values.len()))
            }
        }
        _ => v,
    };
    renumber(next, &map, true).expect("all continuation slots can be shifted");
    tail.ops.append(&mut next.ops);
    std::mem::swap(&mut tail.exit, &mut next.exit);
    true
}

pub(super) fn renumber(
    block: &mut Block,
    map: &impl Fn(Value) -> Value,
    continuation: bool,
) -> Option<()> {
    let replace = |v: &mut Value| *v = map(*v);
    for op in &mut block.ops {
        match op {
            Op::Wide { address, store, .. } => {
                replace(address);
                if let Some(v) = store {
                    replace(v);
                }
            }
            Op::Divide {
                high, low, divisor, ..
            } => {
                replace(high);
                replace(low);
                replace(divisor);
            }
            Op::StoreFence => {}
            Op::Intrinsic(_, operands) => operands.iter_mut().for_each(replace),
            Op::Unary(_, x)
            | Op::Cast(_, x, _)
            | Op::Load { address: x, .. }
            | Op::CheckTarget { actual: x, .. } => replace(x),
            Op::Binary(_, x, y)
            | Op::CheckFrame {
                actual: x,
                expected: y,
            }
            | Op::Store {
                address: x,
                value: y,
            } => {
                replace(x);
                replace(y);
            }
            Op::Select { condition, yes, no } => {
                replace(condition);
                replace(yes);
                replace(no);
            }
        }
    }
    match &mut block.exit {
        Exit::Return(value) => replace(value),
        Exit::ReturnWithStack { value, pointer } => {
            replace(value);
            replace(pointer);
        }
        Exit::ReturnMany { values, pointer } => {
            values.iter_mut().for_each(replace);
            if let Some(v) = pointer {
                replace(v);
            }
        }
        Exit::Continue(values) | Exit::Yield(values) => values.iter_mut().for_each(replace),
        Exit::Join {
            condition,
            yes,
            no,
            next,
        } => {
            replace(condition);
            renumber(yes, map, continuation)?;
            renumber(no, map, continuation)?;
            renumber(next, map, continuation)?;
        }
        Exit::Branch { condition, yes, no } => {
            replace(condition);
            renumber(yes, map, continuation)?;
            renumber(no, map, continuation)?;
        }
        Exit::Call {
            target,
            arguments,
            next,
        }
        | Exit::CallMany {
            target,
            arguments,
            next,
            ..
        } if continuation => {
            replace(target);
            arguments.iter_mut().for_each(replace);
            renumber(next, map, continuation)?;
        }
        Exit::TailCall {
            target,
            arguments,
            pointer,
        } if continuation => {
            replace(target);
            arguments.iter_mut().for_each(replace);
            if let Some(ptr) = pointer {
                replace(ptr);
            }
        }
        Exit::Loop { initial, body } if continuation => {
            initial.iter_mut().for_each(replace);
            renumber(body, map, continuation)?;
        }
        Exit::Call { .. } | Exit::CallMany { .. } | Exit::TailCall { .. } | Exit::Loop { .. } => {
            return None;
        }
    }
    Some(())
}
