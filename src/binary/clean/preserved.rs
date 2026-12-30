//! Registers a caller keeps across a call.
//!
//! After a call the lifted caller reads each register from the callee's
//! results. Where that result is the caller's own word, the read is no read
//! of the callee: the caller keeps the word it handed over. Two things say so
//! (registers lane, 30 December):
//!
//! - the callee's lifted code returns the input unchanged on every return
//!   (any register: exact), or
//! - the callee's calling convention is known (a declared signature or a
//!   decorated name: stdcall, cdecl, fastcall, thiscall), which keeps EBX,
//!   EBP, ESI and EDI. ECX and EDX are free to change; a caller that reads
//!   them needs what the callee really leaves there.
//!
//! Either way the callee must take the register as an input, so the caller
//! has the word to keep.

use crate::ir::{self, Block, Exit, Function, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The registers that a call with a known convention leaves as they were.
const CALLEE_SAVED: [&str; 4] = ["ebx", "ebp", "esi", "edi"];

/// For each callee, which of its results is which of its inputs.
#[derive(Default)]
pub(super) struct Preserved {
    /// Callee -> (its input count, (result index, input index) pairs).
    calls: BTreeMap<u32, (usize, Vec<(usize, usize)>)>,
    names: BTreeSet<(u32, &'static str)>,
    /// How many registers the lifted code proves unchanged, and how many the
    /// convention alone keeps.
    pub proven: usize,
    pub convention: usize,
}

impl Preserved {
    /// `extra` names the results after EAX of each function; `known` tells a
    /// function whose calling convention is known.
    pub fn new(
        functions: &BTreeMap<u32, Function>,
        extra: &BTreeMap<u32, Vec<&'static str>>,
        known: impl Fn(u32) -> bool,
    ) -> Self {
        let mut out = Self::default();
        for (&id, names) in extra {
            let Some(f) = functions.get(&id) else {
                continue;
            };
            let unchanged = unchanged_results(&f.body, 1 + names.len(), f.inputs.len());
            let mut pairs = Vec::new();
            for (n, &name) in names.iter().enumerate() {
                let Some(input) = f.inputs.iter().position(|(i, _)| i == name) else {
                    continue;
                };
                let proven = unchanged.get(n + 1) == Some(&Some(input));
                // OXIDISE_CONVENTION=no keeps only what the callee proves: the
                // owner's check of the convention rule against the replay (30 Dec).
                let by_convention = !std::env::var("OXIDISE_CONVENTION").is_ok_and(|v| v == "no");
                let kept = by_convention && !proven && CALLEE_SAVED.contains(&name) && known(id);
                if proven {
                    out.proven += 1;
                } else if kept {
                    out.convention += 1;
                } else {
                    continue;
                }
                pairs.push((n + 1, input));
                out.names.insert((id, name));
            }
            if !pairs.is_empty() {
                out.calls.insert(id, (f.inputs.len(), pairs));
            }
        }
        out
    }

    /// Whether every caller keeps its own word for this result of `id`.
    pub fn contains(&self, id: u32, name: &'static str) -> bool {
        self.names.contains(&(id, name))
    }

    /// Read the word handed over in place of each result that is the
    /// caller's own. Slots stay numbered as they were; the results are no
    /// longer read.
    pub fn apply(&self, f: &mut Function) {
        if self.calls.is_empty() {
            return;
        }
        let env = (0..f.inputs.len()).map(Value::Slot).collect();
        self.block(&mut f.body, env, f.inputs.len());
    }

    fn block(&self, mut b: &mut Block, mut env: Vec<Value>, mut next: usize) {
        let push = |env: &mut Vec<Value>, next: &mut usize| {
            env.push(Value::Slot(*next));
            *next += 1;
        };
        loop {
            for op in &mut b.ops {
                op.map_values(&mut |v| match v {
                    Value::Slot(i) => env[i],
                    v => v,
                });
                if op.produces_value() {
                    push(&mut env, &mut next);
                }
            }
            let map = |v: &mut Value, env: &[Value]| {
                if let Value::Slot(i) = *v {
                    *v = env[i];
                }
            };
            let added = b.exit.child_slots();
            match &mut b.exit {
                Exit::Return(v) => map(v, &env),
                Exit::ReturnWithStack { value, pointer } => {
                    map(value, &env);
                    map(pointer, &env);
                }
                Exit::ReturnMany { values, pointer } => {
                    values.iter_mut().for_each(|v| map(v, &env));
                    pointer.iter_mut().for_each(|v| map(v, &env));
                }
                Exit::Continue(values) | Exit::Yield(values) => {
                    values.iter_mut().for_each(|v| map(v, &env));
                }
                Exit::TailCall {
                    target,
                    arguments,
                    pointer,
                } => {
                    map(target, &env);
                    arguments.iter_mut().for_each(|v| map(v, &env));
                    pointer.iter_mut().for_each(|v| map(v, &env));
                }
                Exit::Branch { condition, yes, no } => {
                    map(condition, &env);
                    self.block(yes, env.clone(), next);
                    b = no;
                    continue;
                }
                Exit::Join {
                    condition,
                    yes,
                    no,
                    next: after,
                } => {
                    map(condition, &env);
                    self.block(yes, env.clone(), next);
                    self.block(no, env.clone(), next);
                    (0..added).for_each(|_| push(&mut env, &mut next));
                    b = after;
                    continue;
                }
                Exit::Loop { initial, body } => {
                    initial.iter_mut().for_each(|v| map(v, &env));
                    (0..added).for_each(|_| push(&mut env, &mut next));
                    b = body;
                    continue;
                }
                Exit::Call {
                    target,
                    arguments,
                    next: after,
                } => {
                    map(target, &env);
                    arguments.iter_mut().for_each(|v| map(v, &env));
                    push(&mut env, &mut next);
                    b = after;
                    continue;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    next: after,
                    ..
                } => {
                    map(target, &env);
                    arguments.iter_mut().for_each(|v| map(v, &env));
                    let kept = match *target {
                        Value::Literal(_, id) if !ir::reserved_arity(arguments.len()) => {
                            self.calls.get(&(id as u32))
                        }
                        _ => None,
                    };
                    let kept = kept.filter(|(count, _)| *count == arguments.len());
                    for r in 0..added {
                        let own = kept.and_then(|(_, pairs)| pairs.iter().find(|p| p.0 == r));
                        match own {
                            Some(&(_, input)) => {
                                env.push(arguments[input]);
                                next += 1;
                            }
                            None => push(&mut env, &mut next),
                        }
                    }
                    b = after;
                    continue;
                }
            }
            return;
        }
    }
}

/// The input that each of `count` results equals at every return, if any.
/// A tail call returns what its callee leaves, so it proves nothing.
fn unchanged_results(b: &Block, count: usize, inputs: usize) -> Vec<Option<usize>> {
    let mut out: Option<Vec<Option<usize>>> = None;
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::ReturnMany { values, .. } if values.len() == count => {
                let found = values.iter().map(|v| match *v {
                    Value::Slot(n) if n < inputs => Some(n),
                    _ => None,
                });
                out = Some(match out {
                    None => found.collect(),
                    Some(old) => (old.into_iter().zip(found))
                        .map(|(a, b)| a.filter(|_| a == b))
                        .collect(),
                });
            }
            Exit::ReturnMany { .. }
            | Exit::Return(_)
            | Exit::ReturnWithStack { .. }
            | Exit::TailCall { .. } => return Vec::new(),
            Exit::Yield(_) | Exit::Continue(_) => {}
        }
    }
    out.unwrap_or_default()
}
