//! Code that runs once before a loop, out of the loop.
//!
//! Where a function jumps into the middle of its own exit code, its body
//! becomes one loop with a number that says which part runs next. The part
//! the loop starts with is often the code before the real loop: it saves
//! registers, and no round comes back to it. Left inside, every round seems
//! to start at another depth of the stack, and the frame cannot be told
//! apart from memory. Here that part moves in front of the loop.
use crate::ir::{Binary, Block, Exit, Function, Op, Type, Value};

/// Returns how many loops lost their first part.
pub(super) fn settle(f: &mut Function) -> usize {
    let env = f.inputs.len();
    walk(&mut f.body, env)
}

fn produced(b: &Block) -> usize {
    b.ops.iter().filter(|op| op.produces_value()).count()
}

fn walk(b: &mut Block, env: usize) -> usize {
    let mut found = 0;
    while peel(b, env) {
        found += 1;
    }
    let here = env + produced(b);
    let extra = b.exit.child_slots();
    match &mut b.exit {
        Exit::Join { yes, no, next, .. } => {
            found += walk(yes, here) + walk(no, here) + walk(next, here + extra);
        }
        Exit::Branch { yes, no, .. } => found += walk(yes, here) + walk(no, here),
        Exit::Loop { body: next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            found += walk(next, here + extra);
        }
        _ => {}
    }
    found
}

/// Every value in a block and all inside it.
fn remap(b: &mut Block, map: &dyn Fn(Value) -> Value) {
    for op in &mut b.ops {
        op.map_values(&mut |v| map(v));
    }
    let all = |v: &mut Vec<Value>| v.iter_mut().for_each(|v| *v = map(*v));
    match &mut b.exit {
        Exit::Join { condition, yes, no, next } => {
            *condition = map(*condition);
            remap(yes, map);
            remap(no, map);
            remap(next, map);
        }
        Exit::Branch { condition, yes, no } => {
            *condition = map(*condition);
            remap(yes, map);
            remap(no, map);
        }
        Exit::Loop { initial, body } => {
            all(initial);
            remap(body, map);
        }
        Exit::Call { target, arguments, next } | Exit::CallMany { target, arguments, next, .. } => {
            *target = map(*target);
            all(arguments);
            remap(next, map);
        }
        Exit::Yield(v) | Exit::Continue(v) => all(v),
        Exit::Return(v) => *v = map(*v),
        Exit::ReturnMany { values, pointer } => {
            all(values);
            *pointer = pointer.map(map);
        }
        Exit::TailCall { target, arguments, pointer } => {
            *target = map(*target);
            all(arguments);
            *pointer = pointer.map(map);
        }
        Exit::ReturnWithStack { value, pointer } => {
            *value = map(*value);
            *pointer = map(*pointer);
        }
    }
}

/// The values of each repeat of the loop a block is the body of.
fn repeats<'a>(b: &'a Block, out: &mut Vec<&'a Vec<Value>>) {
    match &b.exit {
        Exit::Continue(v) => out.push(v),
        Exit::Join { yes, no, next, .. } => {
            repeats(yes, out);
            repeats(no, out);
            repeats(next, out);
        }
        Exit::Branch { yes, no, .. } => {
            repeats(yes, out);
            repeats(no, out);
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } => repeats(next, out),
        // A loop inside has repeats of its own.
        _ => {}
    }
}

/// Puts the loop where the one repeat of the first part is. `env` counts the
/// slots before the block.
fn enter(b: &mut Block, env: usize, outer: usize, body: &Block) -> bool {
    let here = env + produced(b);
    let extra = b.exit.child_slots();
    match &mut b.exit {
        Exit::Continue(values) => {
            let mut body = body.clone();
            // The loop now lies after what the first part made.
            let by = here - outer;
            remap(&mut body, &|v| match v {
                Value::Slot(i) if i >= outer => Value::Slot(i + by),
                v => v,
            });
            b.exit = Exit::Loop {
                initial: std::mem::take(values),
                body: Box::new(body),
            };
            true
        }
        Exit::Branch { yes, no, .. } => enter(yes, here, outer, body) || enter(no, here, outer, body),
        Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            enter(next, here + extra, outer, body)
        }
        _ => false,
    }
}

fn peel(b: &mut Block, env: usize) -> bool {
    let outer = env + produced(b);
    let Exit::Loop { initial, body } = &b.exit else {
        return false;
    };
    let count = initial.len();
    let Exit::Branch { condition, yes, no } = &body.exit else {
        return false;
    };
    // Tests of the number that picks the part, the last one for this part.
    let tests = body.ops.len();
    let test = |op: &Op| match *op {
        Op::Binary(Binary::Eq, Value::Slot(s), Value::Literal(_, k)) => Some((s, k)),
        _ => None,
    };
    let Some(&last) = body.ops.last() else {
        return false;
    };
    let Some((state, first)) = test(&last) else {
        return false;
    };
    let picked = *condition == Value::Slot(outer + count + tests - 1);
    let ours = (outer..outer + count).contains(&state);
    if !picked || !ours || !body.ops.iter().all(|op| test(op).is_some_and(|(s, _)| s == state)) {
        return false;
    }
    let at = state - outer;
    if !matches!(initial[at], Value::Literal(_, k) if k == first) {
        return false;
    }
    // No round comes back to the first part, and it goes on in one place.
    let (mut inside, mut after) = (Vec::new(), Vec::new());
    repeats(yes, &mut inside);
    repeats(no, &mut after);
    let leaves = |v: &&Vec<Value>| matches!(v[at], Value::Literal(_, k) if k != first);
    if inside.len() != 1 || !inside.iter().chain(&after).all(leaves) {
        return false;
    }
    let rest = Block {
        ops: [&body.ops[..], &no.ops[..]].concat(),
        exit: no.exit.clone(),
    };
    let mut part = (**yes).clone();
    let (initial, picks) = (initial.clone(), body.ops.clone());
    remap(&mut part, &|v| match v {
        Value::Slot(i) if i < outer => v,
        Value::Slot(i) if i < outer + count => initial[i - outer],
        Value::Slot(i) if i < outer + count + tests => {
            let (_, k) = test(&picks[i - outer - count]).unwrap();
            Value::Literal(Type::U32, u64::from(k == first))
        }
        Value::Slot(i) => Value::Slot(i - count - tests),
        v => v,
    });
    if !enter(&mut part, outer, outer, &rest) {
        return false;
    }
    b.ops.extend(part.ops);
    b.exit = part.exit;
    true
}
