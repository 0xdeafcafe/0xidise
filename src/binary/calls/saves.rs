//! Prove that a function hands a register back as it got it, and let its
//! callers keep their own copy.
//!
//! This follows entry values through the stack without moving any slot, so an
//! exposed frame does not stop it. It rests on the assumptions of
//! [crate::binary::frames]: a pointer from elsewhere never points at a saved
//! register, and a callee leaves the saved registers of its callers alone. A
//! call by address also keeps EBX, EBP, ESI and EDI.
use crate::binary::lift::{INPUTS, RESULTS};
use crate::binary::regions;
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The entry register that each result always equals.
pub(super) type Same = BTreeMap<u32, Vec<Option<usize>>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// The entry value of this register.
    Entry(usize),
    /// Distance from the entry stack pointer.
    At(i32),
    /// Somewhere in the frame.
    Near,
    Number(u32),
    Other,
}
use Known::*;

impl Known {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (At(_) | Near, _) | (_, At(_) | Near) => Near,
            _ => Other,
        }
    }
}

/// Stack words with a known value, by offset. They never overlap.
type Words = BTreeMap<i32, Known>;

/// Loops inside each other that are followed exactly.
const NESTED: usize = 4;
const STACK: usize = 4;

fn saved(register: usize) -> bool {
    matches!(INPUTS[register], "ebx" | "ebp" | "esi" | "edi")
}

struct Walk<'a> {
    functions: &'a BTreeMap<u32, Function>,
    done: &'a Same,
    types: Vec<Type>,
    known: Vec<Known>,
    returns: Option<Vec<Option<usize>>>,
    /// State at each way back to the start of the innermost loop.
    back: Option<(Vec<Known>, Words)>,
    depth: usize,
}

fn join(a: &Words, b: &Words) -> Words {
    let same = |(at, v): (&i32, &Known)| (b.get(at) == Some(v)).then_some((*at, *v));
    a.iter().filter_map(same).collect()
}

fn list(a: &[Known], b: &[Known]) -> Vec<Known> {
    a.iter().zip(b).map(|(a, b)| a.merge(*b)).collect()
}

fn clear(words: &mut Words, at: i32, bytes: i32) {
    let hit: Vec<_> = (words.range(at.saturating_sub(3)..at.saturating_add(bytes)))
        .map(|(&at, _)| at)
        .collect();
    for at in hit {
        words.remove(&at);
    }
}

impl Walk<'_> {
    fn get(&self, v: Value) -> Known {
        match v {
            Value::Slot(n) => self.known[n],
            Value::Literal(_, n) => Number(n as u32),
        }
    }

    fn bytes(&self, v: Value) -> i32 {
        match v {
            Value::Slot(n) => self.types[n].bits() as i32 / 8,
            Value::Literal(ty, _) => ty.bits() as i32 / 8,
        }
    }

    fn all(&self, values: &[Value]) -> Vec<Known> {
        values.iter().map(|&v| self.get(v)).collect()
    }

    fn push(&mut self, ty: Type, known: Known) {
        self.types.push(ty);
        self.known.push(known);
    }

    fn truncate(&mut self, len: usize) {
        self.types.truncate(len);
        self.known.truncate(len);
    }

    fn write(&mut self, address: Value, bytes: i32, words: &mut Words) {
        match self.get(address) {
            At(at) => clear(words, at, bytes),
            // An array in the frame, at an index nobody knows.
            Near => words.clear(),
            _ => {}
        }
    }

    fn op(&mut self, op: Op, words: &mut Words) {
        let known = match op {
            Op::Store { address, value } => {
                let bytes = self.bytes(value);
                self.write(address, bytes, words);
                if let At(at) = self.get(address)
                    && bytes == 4
                {
                    words.insert(at, self.get(value));
                }
                Other
            }
            Op::Load { address, ty } => match self.get(address) {
                At(at) if ty == Type::U32 => words.get(&at).copied().unwrap_or(Other),
                _ => Other,
            },
            Op::Wide {
                address,
                width,
                store: Some(_),
                ..
            } => {
                self.write(address, 4 * width.words() as i32, words);
                Other
            }
            Op::Wide { .. } => Other,
            Op::Binary(op @ (Binary::Add | Binary::Sub), a, b) => {
                let sub = op == Binary::Sub;
                match (self.get(a), self.get(b)) {
                    (At(at), Number(n)) => {
                        let n = if sub { n.wrapping_neg() } else { n };
                        At(at.wrapping_add(n as i32))
                    }
                    (Number(n), At(at)) if !sub => At(at.wrapping_add(n as i32)),
                    (Number(a), Number(b)) if sub => Number(a.wrapping_sub(b)),
                    (Number(a), Number(b)) => Number(a.wrapping_add(b)),
                    // A distance between two places in the frame.
                    (At(_) | Near, At(_) | Near) if sub => Other,
                    (At(_) | Near, _) | (_, At(_) | Near) => Near,
                    _ => Other,
                }
            }
            Op::Binary(
                Binary::Eq | Binary::Ne | Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle,
                ..,
            ) => Other,
            Op::Select { yes, no, .. } => self.get(yes).merge(self.get(no)),
            mut op => {
                let mut near = false;
                op.map_values(&mut |v| {
                    near |= matches!(self.get(v), At(_) | Near);
                    v
                });
                if near && matches!(op, Op::Intrinsic(..)) {
                    // It may write there, and more than a word.
                    words.clear();
                }
                if near { Near } else { Other }
            }
        };
        if op.produces_value() {
            let ty = ir::infer(op, &self.types).ok().flatten();
            self.push(ty.unwrap_or(Type::U32), known);
        }
    }

    fn call(&mut self, target: Value, arguments: &[Value], results: &[Type], words: &mut Words) {
        let given = self.all(arguments);
        let id = match target {
            Value::Literal(_, id) => Some(id as u32),
            Value::Slot(_) => None,
        };
        let linked = id.filter(|id| {
            (self.functions.get(id)).is_some_and(|f| f.inputs.len() == arguments.len())
        });
        match given.get(STACK) {
            // The callee owns everything up to its return address. Above it,
            // it can change its arguments and whatever it has a pointer to.
            Some(&At(sp)) => {
                words.retain(|&at, v| at > sp && matches!(*v, Entry(register) if saved(register)))
            }
            _ => words.clear(),
        }
        for (n, &ty) in results.iter().enumerate() {
            let from = match linked {
                Some(id) => (self.done.get(&id)).and_then(|same| *same.get(n)?),
                None if results.len() >= RESULTS.len() => {
                    RESULTS.get(n).copied().filter(|&register| saved(register))
                }
                None => None,
            };
            let known = from.and_then(|n| given.get(n)).copied().unwrap_or(Other);
            self.push(ty, known);
        }
    }

    fn leave(&mut self, values: &[Value]) {
        let new = self.all(values).into_iter().map(|v| match v {
            Entry(register) => Some(register),
            _ => None,
        });
        self.returns = Some(match self.returns.take() {
            None => new.collect(),
            Some(old) if old.len() == values.len() => (old.into_iter().zip(new))
                .map(|(a, b)| a.filter(|_| a == b))
                .collect(),
            Some(_) => Vec::new(),
        });
    }

    /// Follow one block to its end. Returns what a join arm yields.
    fn block(&mut self, mut b: &Block, mut words: Words) -> Option<(Vec<Type>, Vec<Known>, Words)> {
        let outer = self.known.len();
        let yielded = loop {
            for &op in &b.ops {
                self.op(op, &mut words);
            }
            match &b.exit {
                Exit::Join { yes, no, next, .. } => {
                    let (types, a, left) = self.block(yes, words.clone())?;
                    let (_, b_known, right) = self.block(no, words)?;
                    for (ty, known) in types.into_iter().zip(list(&a, &b_known)) {
                        self.push(ty, known);
                    }
                    words = join(&left, &right);
                    b = next;
                }
                Exit::Branch { yes, no, .. } => {
                    self.block(yes, words.clone());
                    b = no;
                }
                Exit::Loop { initial, body } => {
                    self.repeat(initial, body, words);
                    break None;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                } => {
                    self.call(*target, arguments, &[Type::U32], &mut words);
                    b = next;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    self.call(*target, arguments, results, &mut words);
                    b = next;
                }
                Exit::Yield(values) => {
                    let types = (values.iter())
                        .map(|v| match v {
                            Value::Slot(n) => self.types[*n],
                            Value::Literal(ty, _) => *ty,
                        })
                        .collect();
                    break Some((types, self.all(values), words));
                }
                Exit::Continue(values) => {
                    let values = self.all(values);
                    self.back = Some(match self.back.take() {
                        None => (values, words),
                        Some((old, kept)) => (list(&old, &values), join(&kept, &words)),
                    });
                    break None;
                }
                Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                    self.leave(&[*value]);
                    break None;
                }
                Exit::ReturnMany { values, .. } => {
                    self.leave(values);
                    break None;
                }
                Exit::TailCall { .. } => {
                    self.returns = Some(Vec::new());
                    break None;
                }
            }
        };
        self.truncate(outer);
        yielded
    }

    /// The code after a loop is inside its body, so only the ways back count
    /// for the state that the next pass starts with.
    fn repeat(&mut self, initial: &[Value], body: &Block, mut words: Words) {
        let types: Vec<_> = (initial.iter())
            .map(|v| match v {
                Value::Slot(n) => self.types[*n],
                Value::Literal(ty, _) => *ty,
            })
            .collect();
        let mut held = self.all(initial);
        if self.depth >= NESTED {
            held.fill(Near);
            words.clear();
        }
        let outer = self.known.len();
        let around = self.back.take();
        let before = self.returns.clone();
        self.depth += 1;
        loop {
            self.returns.clone_from(&before);
            for (&ty, &known) in types.iter().zip(&held) {
                self.push(ty, known);
            }
            self.block(body, words.clone());
            self.truncate(outer);
            let Some((values, left)) = self.back.take() else {
                break;
            };
            // Each round loses at least one value, or is the last.
            let next = (list(&held, &values), join(&words, &left));
            if (&next.0, &next.1) == (&held, &words) {
                break;
            }
            (held, words) = next;
        }
        self.depth -= 1;
        self.back = around;
    }
}

/// Find the results of every function that always equal an entry register.
/// The `fixed` ones run inside another function's frame and are left out.
pub(super) fn find(functions: &BTreeMap<u32, Function>, fixed: &BTreeSet<u32>) -> Same {
    let mut done = Same::new();
    for id in regions::callee_first(functions) {
        if fixed.contains(&id) {
            continue;
        }
        let f = &functions[&id];
        let mut known: Vec<_> = (0..f.inputs.len())
            .map(|n| if n < INPUTS.len() { Entry(n) } else { Other })
            .collect();
        known[STACK] = At(0);
        let mut walk = Walk {
            functions,
            done: &done,
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            known,
            returns: None,
            back: None,
            depth: 0,
        };
        walk.block(&f.body, Words::new());
        let same = walk.returns.unwrap_or_default();
        if same.iter().any(Option::is_some) {
            done.insert(id, same);
        }
    }
    done
}

/// Use the caller's own value instead of a result that always equals it.
pub(super) fn reuse(functions: &mut BTreeMap<u32, Function>, same: &Same) {
    let arity: BTreeMap<u32, usize> = (functions.iter())
        .map(|(&id, f)| (id, f.inputs.len()))
        .collect();
    for f in functions.values_mut() {
        let env = (0..f.inputs.len()).map(Value::Slot).collect();
        replace(&mut f.body, env, &arity, same);
    }
}

fn replace(mut b: &mut Block, mut env: Vec<Value>, arity: &BTreeMap<u32, usize>, same: &Same) {
    loop {
        let map = |v: &mut Value, env: &[Value]| {
            if let Value::Slot(n) = *v {
                *v = env[n];
            }
        };
        for op in &mut b.ops {
            op.map_values(&mut |mut v| {
                map(&mut v, &env);
                v
            });
            if op.produces_value() {
                env.push(Value::Slot(env.len()));
            }
        }
        let added = b.exit.child_slots();
        let all = |values: &mut Vec<Value>, env: &[Value]| {
            values.iter_mut().for_each(|v| map(v, env));
        };
        match &mut b.exit {
            Exit::Return(v) => return map(v, &env),
            Exit::ReturnWithStack { value, pointer } => {
                map(value, &env);
                return map(pointer, &env);
            }
            Exit::ReturnMany { values, pointer } => {
                all(values, &env);
                return pointer.iter_mut().for_each(|v| map(v, &env));
            }
            Exit::Continue(values) | Exit::Yield(values) => return all(values, &env),
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                map(target, &env);
                all(arguments, &env);
                return pointer.iter_mut().for_each(|v| map(v, &env));
            }
            Exit::Branch { condition, yes, no } => {
                map(condition, &env);
                replace(yes, env.clone(), arity, same);
                b = no;
            }
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                map(condition, &env);
                replace(yes, env.clone(), arity, same);
                replace(no, env.clone(), arity, same);
                (0..added).for_each(|_| env.push(Value::Slot(env.len())));
                b = next;
            }
            Exit::Loop { initial, body } => {
                all(initial, &env);
                (0..added).for_each(|_| env.push(Value::Slot(env.len())));
                b = body;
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
            } => {
                map(target, &env);
                all(arguments, &env);
                let known = match *target {
                    Value::Literal(_, id) if arity.get(&(id as u32)) == Some(&arguments.len()) => {
                        same.get(&(id as u32))
                    }
                    _ => None,
                };
                for n in 0..added {
                    let own = known.and_then(|same| *same.get(n)?).map(|n| arguments[n]);
                    env.push(own.unwrap_or(Value::Slot(env.len())));
                }
                b = next;
            }
        }
    }
}
