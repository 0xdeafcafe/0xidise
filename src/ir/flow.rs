//! Recognise control flow in the validated block tree. Keep slot numbers
//! intact so each arm uses its original scope, types and memory operations.
use super::{validate::Plan, *};
use std::collections::BTreeSet;

type Destination<'a> = (&'a Block, &'a Plan, usize);
pub(super) struct Cases<'a> {
    pub key: Value,
    pub arms: Vec<(Type, u64, &'a Block, &'a Plan, usize)>,
    pub defaults: Vec<(u64, u64, Destination<'a>)>,
    pub default: Destination<'a>,
}

// Large switch tables are lowered as unsigned splits with short equality
// chains at the leaves. Collect exact labels first, then retain each region's
// original fallback (including its check for a changed jump-table target).
type Region<'a> = (u64, u64, &'a Block, &'a Plan);
fn partitions<'a>(
    block: &'a Block,
    plan: &'a Plan,
    root: bool,
    key: &mut Option<Value>,
    range: std::ops::Range<u64>,
    regions: &mut Vec<Region<'a>>,
) -> Option<()> {
    let Exit::Branch {
        condition: Value::Slot(test),
        yes,
        no,
    } = &block.exit
    else {
        return None;
    };
    let start = plan.types.len() - block.ops.iter().filter(|op| op.produces_value()).count();
    if *test < start
        || plan.uses[*test] != 1
        || (!root
            && (block.ops.iter().any(|op| op.has_effect())
                || (start..plan.types.len()).any(|i| i != *test && plan.uses[i] != 0)))
    {
        return None;
    }
    let op = block
        .ops
        .iter()
        .filter(|op| op.produces_value())
        .nth(*test - start)?;
    if let Op::Binary(Binary::Ult, subject @ Value::Slot(_), Value::Literal(Type::U32, pivot)) = *op
    {
        if pivot <= range.start || pivot >= range.end || *key.get_or_insert(subject) != subject {
            return None;
        }
        partitions(
            yes,
            &plan.children[0],
            false,
            key,
            range.start..pivot,
            regions,
        )?;
        partitions(no, &plan.children[1], false, key, pivot..range.end, regions)?;
    } else {
        regions.push((range.start, range.end, block, plan));
    }
    Some(())
}

pub(super) fn cases<'a>(block: &'a Block, plan: &'a Plan) -> Option<Cases<'a>> {
    let mut key = None;
    let mut regions = Vec::new();
    partitions(block, plan, true, &mut key, 0..1u64 << 32, &mut regions)?;
    if regions.len() == 1 {
        return ladder(block, plan, 3);
    }
    let mut arms = Vec::new();
    let mut defaults = Vec::new();
    for (lo, hi, b, p) in regions {
        let cases = ladder(b, p, 1)?;
        if Some(cases.key) != key || cases.arms.iter().any(|(_, n, ..)| !(lo..hi).contains(n)) {
            return None;
        }
        arms.extend(cases.arms);
        defaults.push((lo, hi - 1, cases.default));
    }
    let default = defaults.pop()?.2;
    Some(Cases {
        key: key?,
        arms,
        defaults,
        default,
    })
}

// A chain of literal comparisons can share one match if every intervening
// block does nothing else. The first block's operations still run normally.
fn ladder<'a>(mut block: &'a Block, mut plan: &'a Plan, minimum: usize) -> Option<Cases<'a>> {
    let mut arms = Vec::new();
    let mut labels = BTreeSet::new();
    let mut key = None;
    let mut scope = plan.types.len();
    while let Exit::Branch {
        condition: Value::Slot(test),
        yes,
        no,
    } = &block.exit
    {
        let start = plan.types.len() - block.ops.iter().filter(|op| op.produces_value()).count();
        if *test < start || plan.uses[*test] != 1 {
            break;
        }
        if !arms.is_empty()
            && (block.ops.iter().any(|op| op.has_effect())
                || (start..plan.types.len()).any(|i| i != *test && plan.uses[i] != 0))
        {
            break;
        }
        let Some(&Op::Binary(cmp @ (Binary::Eq | Binary::Ne), x, y)) = block
            .ops
            .iter()
            .filter(|op| op.produces_value())
            .nth(*test - start)
        else {
            break;
        };
        let (subject, t, n) = match (x, y) {
            (v @ Value::Slot(_), Value::Literal(t, n))
            | (Value::Literal(t, n), v @ Value::Slot(_)) => (v, t, n),
            _ => break,
        };
        if *key.get_or_insert(subject) != subject || !labels.insert(n) {
            break;
        }
        let hit = usize::from(cmp == Binary::Ne);
        let children = [yes.as_ref(), no.as_ref()];
        scope = plan.types.len();
        arms.push((t, n, children[hit], &plan.children[hit], scope));
        block = children[1 - hit];
        plan = &plan.children[1 - hit];
    }
    if arms.len() < minimum {
        return None;
    }
    Some(Cases {
        key: key?,
        arms,
        defaults: Vec::new(),
        default: (block, plan, scope),
    })
}

/// Only continues bound to this loop matter. Inner loops have their own
/// parameters and their continues stay inside them.
fn repeats(block: &Block) -> bool {
    match &block.exit {
        Exit::Continue(_) => true,
        Exit::Branch { yes, no, .. } => repeats(yes) || repeats(no),
        Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Join { next, .. } => {
            repeats(next)
        }
        _ => false,
    }
}

pub(super) struct While<'a> {
    pub condition: Value,
    pub inverted: bool,
    pub body: (&'a Block, &'a Plan),
    pub after: (&'a Block, &'a Plan),
}

/// Hoist a header into a Rust while condition only if the expression can
/// absorb every effect exactly once. No header temporary may escape to
/// either arm, including the final test on the zero-trip path.
pub(super) fn while_loop<'a>(header: &'a Block, plan: &'a Plan) -> Option<While<'a>> {
    let Exit::Branch { condition, yes, no } = &header.exit else {
        return None;
    };
    let inverted = match (repeats(yes), repeats(no)) {
        (true, false) => false,
        (false, true) => true,
        _ => return None,
    };
    inline_test(header, plan, *condition)?;
    let arms = [
        (yes.as_ref(), &plan.children[0]),
        (no.as_ref(), &plan.children[1]),
    ];
    Some(While {
        condition: *condition,
        inverted,
        body: arms[usize::from(inverted)],
        after: arms[usize::from(!inverted)],
    })
}

// Shared by while headers and the right-hand side of a short circuit.
// Every live intermediate needs exactly one use in the test itself.
fn inline_test(header: &Block, plan: &Plan, condition: Value) -> Option<()> {
    if !plan.fields.is_empty() || !plan.steps.is_empty() {
        return None;
    }
    let end = plan.types.len();
    let start = end - header.ops.iter().filter(|op| op.produces_value()).count();
    if plan
        .children
        .iter()
        .any(|child| child.uses[start..end].iter().any(|&n| n != 0))
    {
        return None;
    }
    let test = match condition {
        Value::Slot(i) if i >= start => header
            .ops
            .iter()
            .filter(|op| op.produces_value())
            .nth(i - start),
        _ => None,
    };
    let mut read = false;
    for (&op, i) in header.ops.iter().zip(start..) {
        match op {
            Op::Divide { .. }
            | Op::Wide { .. }
            | Op::Store { .. }
            | Op::CheckFrame { .. }
            | Op::CheckTarget { .. }
            | Op::Intrinsic(..)
            | Op::StoreFence => return None,
            Op::Load { .. } if read || plan.uses[i] != 1 => return None,
            Op::Load { .. } => {
                // Inlining is safe for a direct operand of a comparison.
                // Other operations can discard operands (e.g. overshifts).
                let Some(&Op::Binary(
                    Binary::Eq | Binary::Ne | Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle,
                    x,
                    y,
                )) = test
                else {
                    return None;
                };
                if x != Value::Slot(i) && y != Value::Slot(i) {
                    return None;
                }
                read = true;
            }
            // A select could turn an unconditional load into a lazy read.
            Op::Select { .. } if plan.uses[i] != 0 => return None,
            _ if plan.uses[i] > 1 => return None,
            _ => {}
        }
    }
    Some(())
}

// A shared return can use any value from before the split. Slot numbers
// allocated inside two sibling arms can be equal yet denote different values.
fn plain_return(block: &Block, shared: usize) -> Option<Value> {
    let (Exit::Return(value) | Exit::ReturnWithStack { value, .. }) = block.exit else {
        return None;
    };
    if matches!(value, Value::Slot(i) if i >= shared) || block.ops.iter().any(|op| op.has_effect())
    {
        return None;
    }
    Some(value)
}

pub(super) struct Guards<'a> {
    pub stop_on_true: bool,
    pub value: Value,
    pub tests: Vec<(&'a Block, &'a Plan, Value, bool)>,
    pub rest: (&'a Block, &'a Plan),
    pub predicate: Option<Type>,
}

// A sequence of guards returning the same value can share a single exit.
// The tests remain ordered and each is evaluated only if its predecessor
// fell through. Keep literal switches and whole-domain interval idioms.
pub(super) fn guards<'a>(block: &'a Block, plan: &'a Plan) -> Option<Guards<'a>> {
    let Exit::Branch { yes, no, .. } = &block.exit else {
        return None;
    };
    let shared = plan.types.len();
    let (value, stop_on_true, mut rest) = if let Some(v) = plain_return(yes, shared) {
        (v, true, (no.as_ref(), &plan.children[1]))
    } else {
        (
            plain_return(no, shared)?,
            false,
            (yes.as_ref(), &plan.children[0]),
        )
    };
    let mut tests = vec![];
    while let Exit::Branch { condition, yes, no } = &rest.0.exit {
        let (header, p) = rest;
        let hit = if plain_return(yes, shared) == Some(value) {
            true
        } else if plain_return(no, shared) == Some(value) {
            false
        } else {
            break;
        };
        if inline_test(header, p, *condition).is_none()
            || cases(header, p).is_some()
            || interval::recognise(header, p).is_some()
        {
            break;
        }
        tests.push((header, p, *condition, hit));
        rest = if hit {
            (no, &p.children[1])
        } else {
            (yes, &p.children[0])
        };
    }
    if tests.is_empty() {
        return None;
    }
    let predicate = match (value, plain_return(rest.0, shared)) {
        (Value::Literal(t, 0), Some(Value::Literal(_, 1)))
        | (Value::Literal(t, 1), Some(Value::Literal(_, 0))) => Some(t),
        _ => None,
    };
    Some(Guards {
        stop_on_true,
        value,
        tests,
        rest,
        predicate,
    })
}

pub(super) fn has_branch(plan: &Plan) -> bool {
    plan.children.len() >= 2 || plan.children.iter().any(has_branch)
}

pub(super) fn loops(plan: &Plan) -> bool {
    plan.restart || plan.children.iter().any(loops)
}

// The adapter opts in to treating a same-address tail transfer as re-entry.
// Host-dispatched calls (including mutual recursion) retain their effects.
pub(super) fn tail_loops(
    body: &Block,
    plan: &mut Plan,
    id: u32,
    arity: usize,
) -> Result<(), Error> {
    fn visit(body: &Block, p: &mut Plan, id: u32, arity: usize) -> bool {
        let mut valid = true;
        views::children(body, p, |child, c| valid &= visit(child, c, id, arity));
        if let Exit::TailCall {
            target: Value::Literal(Type::U32, n),
            arguments,
            ..
        } = &body.exit
            && *n == u64::from(id)
        {
            p.restart = true;
            valid &= arguments.len() == arity;
        }
        let transfer = matches!(
            body.exit,
            Exit::Call { .. } | Exit::CallMany { .. } | Exit::TailCall { .. }
        );
        p.calls = p.children.iter().any(|c| c.calls)
            || (transfer && !p.restart && p.link.as_ref().is_none_or(|s| s.calls));
        if valid {
            p.count_uses(body);
        }
        valid
    }
    if !visit(body, plan, id, arity) {
        return Err(Error {
            path: vec![],
            operation: None,
            message: "self tail call argument count differs from function inputs",
        });
    }
    Ok(())
}
