//! Recognise control flow in the validated block tree. Keep slot numbers
//! intact so each arm uses its original scope, types and memory operations.
use super::{validate::Plan, *};
use std::collections::BTreeSet;

pub(super) struct Cases<'a> {
    pub key: Value,
    pub arms: Vec<(Type, u64, &'a Block, &'a Plan, usize)>,
    pub default: (&'a Block, &'a Plan, usize),
}

// A chain of literal comparisons can share one match if every intervening
// block does nothing else. The first block's operations still run normally.
pub(super) fn cases<'a>(mut block: &'a Block, mut plan: &'a Plan) -> Option<Cases<'a>> {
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
            && (block.ops.iter().any(|op| op.touches_memory())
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
    if arms.len() < 3 {
        return None;
    }
    Some(Cases {
        key: key?,
        arms,
        default: (block, plan, scope),
    })
}

pub(super) fn has_branch(plan: &Plan) -> bool {
    plan.children.len() == 2 || plan.children.iter().any(has_branch)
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
