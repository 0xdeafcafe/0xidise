//! Settle which of its own incoming vector lanes a function gives to a host
//! call. The answer replaces every lane, so a lane that is used afterwards has
//! to go along, or the host could not hand it back. That makes it an input. A
//! lane whose answer nobody uses stays out of the mask, and out of the
//! signature.
use super::RESULTS;
use crate::ir::{Block, Exit, Function, Value};

/// The host form lists its lanes after two words, the live x87 values and a
/// mask of the lanes that hold a value.
const FLAGS: usize = 12;
const LANES: usize = 32;
const XMM_FLAG: u64 = 1 << 16;

/// Position of the mask among the arguments of a call with vector lanes.
fn mask(arguments: &[Value], results: usize) -> Option<usize> {
    let &Value::Literal(_, flags) = arguments.get(FLAGS)? else {
        return None;
    };
    let count = |shift: u32| (flags >> shift & 0xff) as usize;
    let at = FLAGS + 2 + 3 * count(0);
    (flags & XMM_FLAG != 0
        && arguments.len() == at + 1 + LANES
        && results == RESULTS.len() + 3 * count(8) + LANES)
        .then_some(at)
}

/// Lanes that are listed but not yet in the mask.
fn open(arguments: &[Value], at: usize) -> impl Iterator<Item = usize> + '_ {
    let Value::Literal(_, present) = arguments[at] else {
        unreachable!("the mask is a constant")
    };
    (0..LANES)
        .filter(move |&n| present >> n & 1 == 0 && matches!(arguments[at + 1 + n], Value::Slot(_)))
}

#[derive(Default)]
struct Uses {
    nodes: usize,
    /// A used value, and one that it is made from.
    from: Vec<(usize, usize)>,
    used: Vec<usize>,
    /// Results of each open lane, in the order that the walk meets them.
    open: Vec<usize>,
}

impl Uses {
    fn add(&mut self, env: &mut Vec<usize>, count: usize) -> usize {
        let first = self.nodes;
        self.nodes += count;
        env.extend(first..self.nodes);
        first
    }

    fn all(&mut self, env: &[usize], values: &[Value]) {
        for v in values {
            if let Value::Slot(n) = v {
                self.used.push(env[*n]);
            }
        }
    }

    fn each(&mut self, env: &[usize], first: usize, values: &[Value]) {
        for (n, v) in values.iter().enumerate() {
            if let Value::Slot(slot) = v {
                self.from.push((first + n, env[*slot]));
            }
        }
    }

    /// `yields` and `params` are the first nodes that the innermost join and
    /// loop bind.
    fn block(&mut self, mut b: &Block, env: &mut Vec<usize>, yields: usize, params: usize) {
        let outer = env.len();
        loop {
            for &op in &b.ops {
                let mut reads = Vec::new();
                let mut copy = op;
                copy.map_values(&mut |v| {
                    reads.push(v);
                    v
                });
                if op.has_effect() {
                    self.all(env, &reads);
                }
                if op.produces_value() {
                    let own = self.nodes;
                    for v in reads {
                        self.each(env, own, &[v]);
                    }
                    self.add(env, 1);
                }
            }
            match &b.exit {
                Exit::Join {
                    condition,
                    yes,
                    no,
                    next,
                } => {
                    self.all(env, &[*condition]);
                    let first = self.nodes;
                    let count = yielded(yes);
                    self.nodes += count;
                    self.block(yes, env, first, params);
                    self.block(no, env, first, params);
                    env.extend(first..first + count);
                    b = next;
                }
                Exit::Branch { condition, yes, no } => {
                    self.all(env, &[*condition]);
                    self.block(yes, env, yields, params);
                    b = no;
                }
                Exit::Loop { initial, body } => {
                    let first = self.nodes;
                    self.each(env, first, initial);
                    self.add(env, initial.len());
                    self.block(body, env, yields, first);
                    break;
                }
                Exit::Yield(values) => {
                    self.each(env, yields, values);
                    break;
                }
                Exit::Continue(values) => {
                    self.each(env, params, values);
                    break;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                } => {
                    self.all(env, &[*target]);
                    self.all(env, arguments);
                    self.add(env, 1);
                    b = next;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    self.all(env, &[*target]);
                    let answer = self.nodes + results.len() - LANES.min(results.len());
                    match mask(arguments, results.len()) {
                        Some(at) => {
                            self.all(env, &arguments[..at]);
                            let open: Vec<_> = open(arguments, at).collect();
                            for n in 0..LANES {
                                let lane = arguments[at + 1 + n];
                                if open.contains(&n) {
                                    self.open.push(answer + n);
                                    self.each(env, answer + n, &[lane]);
                                } else {
                                    self.all(env, &[lane]);
                                }
                            }
                        }
                        None => self.all(env, arguments),
                    }
                    self.add(env, results.len());
                    b = next;
                }
                Exit::Return(value) => {
                    self.all(env, &[*value]);
                    break;
                }
                Exit::ReturnWithStack { value, pointer } => {
                    self.all(env, &[*value, *pointer]);
                    break;
                }
                Exit::ReturnMany { values, pointer } => {
                    self.all(env, values);
                    self.all(env, pointer.as_slice());
                    break;
                }
                Exit::TailCall {
                    target,
                    arguments,
                    pointer,
                } => {
                    self.all(env, &[*target]);
                    self.all(env, arguments);
                    self.all(env, pointer.as_slice());
                    break;
                }
            }
        }
        env.truncate(outer);
    }

    /// Whether each open lane is used, in the order of the walk.
    fn answers(self) -> impl Iterator<Item = bool> {
        let mut from = self.from;
        from.sort_unstable();
        let mut used = vec![false; self.nodes];
        let mut work = self.used;
        while let Some(n) = work.pop() {
            if !std::mem::replace(&mut used[n], true) {
                let first = from.partition_point(|&(to, _)| to < n);
                work.extend(from[first..].iter().take_while(|f| f.0 == n).map(|f| f.1));
            }
        }
        self.open.into_iter().map(move |n| used[n])
    }
}

/// Number of values at the end of a join arm.
fn yielded(mut b: &Block) -> usize {
    loop {
        match &b.exit {
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                b = next;
            }
            Exit::Yield(values) => return values.len(),
            _ => return 0,
        }
    }
}

/// Visit the calls in the order of [Uses::block].
fn close(mut b: &mut Block, used: &mut impl Iterator<Item = bool>) {
    loop {
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => {
                close(yes, used);
                close(no, used);
                b = next;
            }
            Exit::Branch { yes, no, .. } => {
                close(yes, used);
                b = no;
            }
            Exit::Loop { body, .. } => b = body,
            Exit::Call { next, .. } => b = next,
            Exit::CallMany {
                arguments,
                results,
                next,
                ..
            } => {
                if let Some(at) = mask(arguments, results.len()) {
                    let open: Vec<_> = open(arguments, at).collect();
                    let mut present = match arguments[at] {
                        Value::Literal(_, n) => n as u32,
                        Value::Slot(_) => unreachable!("the mask is a constant"),
                    };
                    for n in open {
                        if used.next().unwrap() {
                            present |= 1 << n;
                        } else {
                            arguments[at + 1 + n] = 0u32.into();
                        }
                    }
                    arguments[at] = present.into();
                }
                b = next;
            }
            _ => return,
        }
    }
}

pub(super) fn settle(f: &mut Function) {
    let mut uses = Uses::default();
    let mut env = Vec::new();
    uses.add(&mut env, f.inputs.len());
    uses.block(&f.body, &mut env, usize::MAX, usize::MAX);
    if !uses.open.is_empty() {
        close(&mut f.body, &mut uses.answers());
    }
}
