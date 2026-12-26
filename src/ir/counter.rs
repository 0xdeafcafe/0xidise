//! A proposed counter name only narrows the search. Recover the operation
//! from the exact load, arithmetic and write-back in the validated block.
use super::{validate::Plan, *};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Action {
    Increment,
    Decrement,
    Next,
    Reduced,
}

impl Action {
    pub fn writes(self) -> bool {
        matches!(self, Self::Increment | Self::Decrement)
    }

    pub fn arithmetic(self) -> &'static str {
        match self {
            Self::Increment | Self::Next => "wrapping_add",
            Self::Decrement | Self::Reduced => "wrapping_sub",
        }
    }

    pub fn method(self, field: &str) -> String {
        match self {
            Self::Increment => format!("increment_{field}"),
            Self::Decrement => format!("decrement_{field}"),
            Self::Next => field.replacen("counter", "next_count", 1),
            Self::Reduced => field.replacen("counter", "reduced_count", 1),
        }
    }
}

#[derive(Clone)]
pub(super) struct Step {
    pub load: usize,
    pub result: usize,
    pub store: usize,
    pub action: Action,
}

// The role alone is insufficient. A reset or an assignment to a counter
// must not look like a step. Only follow the exact same-block data flow.
// The caller must still keep all intervening memory accesses in order.
fn step(body: &Block, plan: &Plan, store: usize) -> Option<Step> {
    use Binary::{Add, Sub};
    use Value::{Literal, Slot};

    let dest = plan.fields.get(&store)?;
    if plan.labels.get(&store).is_some_and(|l| l.field.is_some())
        || dest.record.is_some()
        || dest.role != Some("counter")
    {
        return None;
    }
    let Op::Store {
        value: Slot(result),
        ..
    } = *body.ops.get(store)?
    else {
        return None;
    };
    let start = plan.types.len() - body.ops.iter().filter(|op| op.produces_value()).count();
    let definition = |slot: usize| {
        body.ops[..store]
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, op)| op.produces_value())
            .nth(slot.checked_sub(start)?)
    };
    let (slot, increment) = match definition(result)?.1 {
        Op::Binary(op @ (Add | Sub), Slot(i), Literal(t, n))
        | Op::Binary(op @ Add, Literal(t, n), Slot(i))
            if n == 1 || n == t.mask() =>
        {
            (i, (op == Add) == (n == 1))
        }
        _ => return None,
    };
    let (index, Op::Load { ty, .. }) = definition(slot)? else {
        return None;
    };
    let src = plan.fields.get(&index)?;
    if src.base != dest.base
        || src.slot != dest.slot
        || src.offset != dest.offset
        || ty != plan.types[result]
    {
        return None;
    }
    let adjacent = !body.ops[index + 1..store].iter().any(|op| op.has_effect());
    let action = match (adjacent, increment) {
        (true, true) => Action::Increment,
        (true, false) => Action::Decrement,
        (false, true) => Action::Next,
        (false, false) => Action::Reduced,
    };
    Some(Step {
        load: slot,
        result,
        store,
        action,
    })
}

pub(super) fn recover(body: &Block, plan: &mut Plan) {
    for &store in plan.fields.keys() {
        let Some(update) = step(body, plan, store) else {
            continue;
        };
        // If a second use needs the old value, leave the original load in
        // place. Repeated stores must share the same arithmetic result.
        if plan.uses[update.load] == 1 && !plan.steps.iter().any(|s| s.load == update.load) {
            plan.steps.push(update);
        }
    }
}

#[test]
fn counter_steps_require_the_original_load_and_destination() {
    use Binary::{Add, Sub};
    use Value::Slot;

    let load = |i| Op::Load {
        address: Slot(i),
        ty: Type::U32,
    };
    let store = |i, value| Op::Store {
        address: Slot(i),
        value,
    };
    let f = Function {
        inputs: vec![("base".into(), Type::U32)],
        body: Block {
            ops: vec![
                load(0),
                Op::Binary(Add, 1u32.into(), Slot(1)),
                store(0, Slot(2)),
                Op::Binary(Add, Slot(0), 4u32.into()),
                load(3),
                Op::Binary(Sub, Slot(4), 1u32.into()),
                store(3, Slot(5)),
                store(0, Slot(5)),     // other field's value
                store(0, 0u32.into()), // reset
                Op::Binary(Add, Slot(2), 1u32.into()),
                store(0, Slot(6)), // two steps
                Op::Binary(Add, Slot(1), u32::MAX.into()),
                store(0, Slot(7)),
            ],
            exit: Exit::Return(Slot(7)),
        },
    };
    let p = validate::analyse(&f, None, &Linker::default(), true).unwrap();
    let mut bodies = [(1, f, p)];
    views::recover(&mut bodies, Some(&Symbols::default()), &mut None);
    let [(_, f, plan)] = &bodies;
    let step = |i| step(&f.body, plan, i).map(|s| (s.load, s.action));
    assert_eq!(step(2), Some((1, Action::Increment)));
    assert_eq!(step(6), Some((4, Action::Decrement)));
    assert_eq!(step(7), None);
    assert_eq!(step(8), None);
    assert_eq!(step(10), None);
    assert_eq!(step(12), Some((1, Action::Reduced)));
}
