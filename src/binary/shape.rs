//! Loops that the lifter drives with a state number, turned back into
//! ordinary control flow.
use crate::ir::{Binary, Block, Exit, Function, Op, Value};

/// Copies of the body one loop may expand to.
const COPIES: usize = 2048;

struct Thread<'a> {
    body: &'a Block,
    /// Slots visible where the loop starts, and the state among its parameters.
    outer: Vec<Value>,
    state: usize,
    first: u64,
    copies: usize,
}

fn literal(v: Value) -> Option<u64> {
    match v {
        Value::Literal(_, n) => Some(n),
        Value::Slot(_) => None,
    }
}

/// Every place the innermost loop repeats from.
fn repeats<'a>(b: &'a Block, out: &mut Vec<&'a [Value]>) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Continue(v) => out.push(v),
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            // An inner loop repeats itself.
            _ => {}
        }
    }
}

fn compare(op: &Op) -> Option<bool> {
    let Op::Binary(kind, Value::Literal(ty, a), Value::Literal(_, b)) = *op else {
        return None;
    };
    let sign = |v: u64| ((v << (64 - ty.bits())) as i64) >> (64 - ty.bits());
    Some(match kind {
        Binary::Eq => a == b,
        Binary::Ne => a != b,
        Binary::Ult => a < b,
        Binary::Ule => a <= b,
        Binary::Slt => sign(a) < sign(b),
        Binary::Sle => sign(a) <= sign(b),
        _ => return None,
    })
}

/// Copy a block with new slot numbers. `known` holds conditions decided by a
/// literal state. `None` if the loop cannot be expanded.
fn copy(
    b: &Block,
    mut env: Vec<Value>,
    mut next: usize,
    mut thread: Option<(&mut Thread<'_>, Vec<u64>)>,
) -> Option<Block> {
    let mut ops = Vec::new();
    let get = |env: &[Value], v: Value| match v {
        Value::Slot(i) => env[i],
        v => v,
    };
    for op in &b.ops {
        let mut op = *op;
        op.map_values(&mut |v| get(&env, v));
        if let Some(known) = compare(&op) {
            env.push(Value::Literal(crate::ir::Type::Bool, known.into()));
            continue;
        }
        if op.produces_value() {
            env.push(Value::Slot(next));
            next += 1;
        }
        ops.push(op);
    }
    let one = |v: Value| get(&env, v);
    let all = |v: &[Value]| v.iter().map(|&v| one(v)).collect::<Vec<_>>();
    // The same thread goes on in every part that can repeat this loop.
    macro_rules! part {
        ($b:expr, $extra:expr, $inside:expr) => {{
            let mut inner = env.clone();
            inner.extend((next..next + $extra).map(Value::Slot));
            let state = match &mut thread {
                Some((t, path)) if $inside => Some((&mut **t, path.clone())),
                _ => None,
            };
            Box::new(copy($b, inner, next + $extra, state)?)
        }};
    }
    let exit = match &b.exit {
        Exit::Branch { condition, yes, no } => {
            let condition = one(*condition);
            if let Some(known) = literal(condition) {
                let arm = if known != 0 { yes } else { no };
                let rest = copy(arm, env, next, thread)?;
                ops.extend(rest.ops);
                return Some(Block {
                    ops,
                    exit: rest.exit,
                });
            }
            Exit::Branch {
                condition,
                yes: part!(yes, 0, true),
                no: part!(no, 0, true),
            }
        }
        Exit::Join {
            condition,
            yes,
            no,
            next: after,
        } => Exit::Join {
            condition: one(*condition),
            yes: part!(yes, 0, false),
            no: part!(no, 0, false),
            next: part!(after, b.exit.child_slots(), true),
        },
        Exit::Loop { initial, body } => {
            let initial = all(initial);
            match expand(body, &env, &initial, next) {
                Some(done) => done.exit,
                None => Exit::Loop {
                    body: part!(body, initial.len(), false),
                    initial,
                },
            }
        }
        Exit::Call {
            target,
            arguments,
            next: after,
        } => Exit::Call {
            target: one(*target),
            arguments: all(arguments),
            next: part!(after, 1, true),
        },
        Exit::CallMany {
            target,
            arguments,
            results,
            next: after,
        } => Exit::CallMany {
            target: one(*target),
            arguments: all(arguments),
            results: results.clone(),
            next: part!(after, results.len(), true),
        },
        Exit::Continue(v) => {
            let v = all(v);
            let Some((t, mut path)) = thread else {
                return Some(Block {
                    ops,
                    exit: Exit::Continue(v),
                });
            };
            let to = literal(v[t.state])?;
            if to == t.first {
                Exit::Continue(v)
            } else {
                t.copies += 1;
                if path.contains(&to) || t.copies > COPIES {
                    return None;
                }
                path.push(to);
                let mut inner = t.outer.clone();
                inner.extend(v);
                let body = t.body;
                let rest = copy(body, inner, next, Some((t, path)))?;
                ops.extend(rest.ops);
                rest.exit
            }
        }
        Exit::Yield(v) => Exit::Yield(all(v)),
        Exit::Return(v) => Exit::Return(one(*v)),
        Exit::ReturnMany { values, pointer } => Exit::ReturnMany {
            values: all(values),
            pointer: pointer.map(one),
        },
        Exit::TailCall {
            target,
            arguments,
            pointer,
        } => Exit::TailCall {
            target: one(*target),
            arguments: all(arguments),
            pointer: pointer.map(one),
        },
        Exit::ReturnWithStack { value, pointer } => Exit::ReturnWithStack {
            value: one(*value),
            pointer: one(*pointer),
        },
    };
    Some(Block { ops, exit })
}

/// Only the first state may come round again. All others then have one place
/// in the body.
fn expand(body: &Block, outer: &[Value], initial: &[Value], next: usize) -> Option<Block> {
    let mut sites = Vec::new();
    repeats(body, &mut sites);
    let state = (0..initial.len()).find(|&p| {
        let distinct: Vec<_> = sites.iter().filter_map(|v| literal(v[p])).collect();
        literal(initial[p]).is_some()
            && distinct.len() == sites.len()
            && distinct.iter().any(|v| Some(*v) != literal(initial[p]))
    })?;
    let first = literal(initial[state])?;
    // Inside the loop its parameters are slots, except the state.
    let mut params: Vec<_> = (next..next + initial.len()).map(Value::Slot).collect();
    params[state] = initial[state];
    let mut env = outer.to_vec();
    env.extend(params);
    let mut thread = Thread {
        body,
        outer: outer.to_vec(),
        state,
        first,
        copies: 0,
    };
    let done = copy(
        body,
        env,
        next + initial.len(),
        Some((&mut thread, vec![first])),
    )?;
    Some(Block {
        ops: Vec::new(),
        exit: Exit::Loop {
            initial: initial.to_vec(),
            body: Box::new(done),
        },
    })
}

pub(super) fn unroll(f: &mut Function) {
    let count = f.inputs.len();
    let env = (0..count).map(Value::Slot).collect();
    if let Some(body) = copy(&f.body, env, count, None) {
        f.body = body;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Type;

    /// 0 -> (n < 10 ? 1 : return n), 1 -> n += 3, 0
    #[test]
    fn a_state_loop_becomes_a_plain_loop() {
        let slot = Value::Slot;
        let word = |n: u32| Value::from(n);
        let ret = |v| Box::new(Block::returning(v));
        let go = |n: Value, s: u32| {
            Box::new(Block {
                ops: vec![],
                exit: Exit::Continue(vec![n, word(s)]),
            })
        };
        let body = Block {
            ops: vec![Op::Binary(Binary::Eq, slot(2), word(0))],
            exit: Exit::Branch {
                condition: slot(3),
                yes: Box::new(Block {
                    ops: vec![Op::Binary(Binary::Ult, slot(1), word(10))],
                    exit: Exit::Branch {
                        condition: slot(4),
                        yes: go(slot(1), 1),
                        no: ret(slot(1)),
                    },
                }),
                no: Box::new(Block {
                    ops: vec![Op::Binary(Binary::Add, slot(1), word(3))],
                    exit: Exit::Continue(vec![slot(4), word(0)]),
                }),
            },
        };
        let mut f = Function {
            inputs: vec![("n".into(), Type::U32)],
            body: Block {
                ops: vec![],
                exit: Exit::Loop {
                    initial: vec![slot(0), word(0)],
                    body: Box::new(body),
                },
            },
        };
        unroll(&mut f);
        let Exit::Loop { body, .. } = &f.body.exit else {
            panic!()
        };
        let Exit::Branch { yes, no, .. } = &body.exit else {
            panic!()
        };
        // The addition now follows the test directly.
        assert_eq!(yes.ops, [Op::Binary(Binary::Add, slot(1), word(3))]);
        assert_eq!(yes.exit, Exit::Continue(vec![slot(4), word(0)]));
        assert_eq!(no.exit, Exit::Return(slot(1)));
        f.compile().unwrap();
    }
}
