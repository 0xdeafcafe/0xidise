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
use crate::ir::{self, Binary, Block, Exit, Function, Intrinsic, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The entry register that each result always equals.
pub(super) type Same = BTreeMap<u32, Vec<Option<usize>>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// The entry value of this register.
    Entry(usize),
    /// Distance from the entry stack pointer.
    At(i32),
    /// Distance from the stack pointer after it was aligned.
    Aligned(i32),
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
            (a, b) if a.frame() || b.frame() => Near,
            _ => Other,
        }
    }

    fn frame(self) -> bool {
        matches!(self, At(_) | Aligned(_) | Near)
    }

    fn add(self, by: u32) -> Self {
        match self {
            At(at) => At(at.wrapping_add(by as i32)),
            Aligned(at) => Aligned(at.wrapping_add(by as i32)),
            v => v,
        }
    }
}

/// Where aligning the stack pointer put it: at most `mask` bytes below `from`.
/// The distance is fixed for one call, but not known.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Anchor {
    from: i32,
    mask: u32,
}

/// Stack words with a known value, by offset. They never overlap. The second
/// map counts from the aligned stack pointer.
#[derive(Clone, Default, PartialEq, Eq)]
struct Words {
    entry: BTreeMap<i32, Known>,
    aligned: BTreeMap<i32, Known>,
}

impl Words {
    fn clear(&mut self) {
        *self = Self::default();
    }

    fn get(&self, at: Known) -> Option<Known> {
        match at {
            At(at) => self.entry.get(&at).copied(),
            Aligned(at) => self.aligned.get(&at).copied(),
            _ => None,
        }
    }

    /// Forget every word that a write of this size at this place can touch.
    fn overwrite(&mut self, at: Known, bytes: i32, anchor: Option<Anchor>) {
        let (from, mask) = anchor.map_or((0, 0), |a| (a.from, a.mask as i32));
        match at {
            At(at) => {
                clear(&mut self.entry, at, bytes);
                let low = at.saturating_sub(from);
                clear(&mut self.aligned, low, bytes.saturating_add(mask));
            }
            Aligned(at) => {
                clear(&mut self.aligned, at, bytes);
                let low = at.saturating_add(from).saturating_sub(mask);
                clear(&mut self.entry, low, bytes.saturating_add(mask));
            }
            // An array in the frame, at an index nobody knows.
            Near => self.clear(),
            _ => {}
        }
    }

    /// Keep the saved registers above the return address of a call.
    fn keep(&mut self, stack: Known, anchor: Option<Anchor>) {
        let (from, mask) = anchor.map_or((0, 0), |a| (a.from, a.mask as i32));
        let (entry, aligned) = match stack {
            At(at) => (at, at.saturating_sub(from).saturating_add(mask)),
            Aligned(at) => (at.saturating_add(from), at),
            _ => return self.clear(),
        };
        let save = |v: &Known| matches!(*v, Entry(register) if saved(register));
        self.entry.retain(|&at, v| at > entry && save(v));
        self.aligned.retain(|&at, v| at > aligned && save(v));
    }
}

/// What a loop starts a pass with.
type Pass = (Vec<Known>, Words);

/// Loops inside each other that are followed exactly.
const NESTED: usize = 4;
const STACK: usize = 4;
/// Passes in one function that are followed with their exact values.
const PASSES: usize = 4096;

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
    back: Vec<Pass>,
    depth: usize,
    /// Whether a branch since the start of this pass can go both ways.
    open: bool,
    passes: usize,
    anchor: Option<Anchor>,
}

fn join(a: &Words, b: &Words) -> Words {
    let both = |a: &BTreeMap<i32, Known>, b: &BTreeMap<i32, Known>| {
        let same = |(at, v): (&i32, &Known)| (b.get(at) == Some(v)).then_some((*at, *v));
        a.iter().filter_map(same).collect()
    };
    Words {
        entry: both(&a.entry, &b.entry),
        aligned: both(&a.aligned, &b.aligned),
    }
}

fn list(a: &[Known], b: &[Known]) -> Vec<Known> {
    a.iter().zip(b).map(|(a, b)| a.merge(*b)).collect()
}

fn clear(words: &mut BTreeMap<i32, Known>, at: i32, bytes: i32) {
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
            Value::Literal(Type::U32 | Type::Bool, n) => Number(n as u32),
            Value::Literal(..) => Other,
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

    fn op(&mut self, op: Op, words: &mut Words) {
        let known = match op {
            Op::Store { address, value } => {
                let bytes = self.bytes(value);
                let at = self.get(address);
                words.overwrite(at, bytes, self.anchor);
                match at {
                    At(at) if bytes == 4 => {
                        words.entry.insert(at, self.get(value));
                    }
                    Aligned(at) if bytes == 4 => {
                        words.aligned.insert(at, self.get(value));
                    }
                    _ => {}
                }
                Other
            }
            Op::Load { address, ty } => (words.get(self.get(address)))
                .filter(|_| ty == Type::U32)
                .unwrap_or(Other),
            Op::Wide {
                address,
                width,
                store: Some(_),
                ..
            } => {
                let bytes = 4 * width.words() as i32;
                words.overwrite(self.get(address), bytes, self.anchor);
                Other
            }
            Op::Wide { .. } => Other,
            Op::Binary(op @ (Binary::Add | Binary::Sub), a, b) => {
                let sub = op == Binary::Sub;
                match (self.get(a), self.get(b)) {
                    (Number(a), Number(b)) if sub => Number(a.wrapping_sub(b)),
                    (Number(a), Number(b)) => Number(a.wrapping_add(b)),
                    (at, Number(n)) if at.frame() => at.add(if sub { n.wrapping_neg() } else { n }),
                    (Number(n), at) if !sub && at.frame() => at.add(n),
                    // A distance between two places in the frame.
                    (a, b) if sub && a.frame() && b.frame() => Other,
                    (a, b) if a.frame() || b.frame() => Near,
                    _ => Other,
                }
            }
            Op::Binary(Binary::And, a, b)
                if let (at, Number(keep)) | (Number(keep), at) = (self.get(a), self.get(b))
                    && at.frame() =>
            {
                self.align(at, !keep)
            }
            Op::Binary(op @ (Binary::Eq | Binary::Ne | Binary::Ult), a, b)
                if let (Number(a), Number(b)) = (self.get(a), self.get(b)) =>
            {
                Number(u32::from(match op {
                    Binary::Eq => a == b,
                    Binary::Ne => a != b,
                    _ => a < b,
                }))
            }
            Op::Binary(
                Binary::Eq | Binary::Ne | Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle,
                ..,
            ) => Other,
            Op::Select { yes, no, .. } => self.get(yes).merge(self.get(no)),
            mut op => {
                let mut near = false;
                op.map_values(&mut |v| {
                    near |= self.get(v).frame();
                    v
                });
                if let Op::Intrinsic(Intrinsic::Interrupt(_), _) = op {
                    // The kernel is a callee like any other.
                    let save = |v: &Known| matches!(*v, Entry(n) if saved(n));
                    words.entry.retain(|_, v| save(v));
                    words.aligned.retain(|_, v| save(v));
                } else if near && matches!(op, Op::Intrinsic(..)) {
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

    /// Clear the low bits of a frame address. One function aligns its stack
    /// once. Another start or alignment has no place of its own.
    fn align(&mut self, at: Known, mask: u32) -> Known {
        if !mask.wrapping_add(1).is_power_of_two() || mask > 0xfff {
            return Near;
        }
        match at {
            At(from) => {
                let anchor = Anchor { from, mask };
                if *self.anchor.get_or_insert(anchor) == anchor {
                    Aligned(0)
                } else {
                    Near
                }
            }
            Aligned(at) if self.anchor.is_some_and(|a| mask <= a.mask) => {
                Aligned(at & !(mask as i32))
            }
            _ => Near,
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
        // The callee owns everything up to its return address. Above it, it can
        // change its arguments and whatever it has a pointer to.
        words.keep(given.get(STACK).copied().unwrap_or(Other), self.anchor);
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
                    self.open = true;
                    let (types, a, left) = self.block(yes, words.clone())?;
                    let (_, b_known, right) = self.block(no, words)?;
                    for (ty, known) in types.into_iter().zip(list(&a, &b_known)) {
                        self.push(ty, known);
                    }
                    words = join(&left, &right);
                    b = next;
                }
                Exit::Branch { condition, yes, no } => match self.get(*condition) {
                    Number(0) => b = no,
                    Number(_) => b = yes,
                    _ => {
                        self.open = true;
                        self.block(yes, words.clone());
                        b = no;
                    }
                },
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
                    self.back.push((self.all(values), words));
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
    /// for the state that the next pass starts with. A loop over basic blocks
    /// keeps one state for each block. A pass that can only go one way is
    /// followed with its exact values, so a count that is known, as in most
    /// `rep stosd`, says which words the loop writes.
    fn repeat(&mut self, initial: &[Value], body: &Block, words: Words) {
        let types: Vec<_> = (initial.iter())
            .map(|v| match v {
                Value::Slot(n) => self.types[*n],
                Value::Literal(ty, _) => *ty,
            })
            .collect();
        let mut start = (self.all(initial), words);
        let limit = self.depth >= NESTED;
        if limit {
            start.0.fill(Near);
            start.1.clear();
        }
        let outer = self.known.len();
        let selector =
            (initial.len().checked_sub(1)).filter(|n| !limit && selects(body, outer + n));
        let block = |held: &[Known]| match selector.map(|n| held[n]) {
            Some(Number(n)) => Some(n),
            _ => None,
        };
        let around = std::mem::take(&mut self.back);
        let open = self.open;
        self.depth += 1;
        let mut states = BTreeMap::from([(block(&start.0), start.clone())]);
        let mut work: BTreeSet<_> = states.keys().copied().collect();
        while let Some(key) = work.pop_first() {
            let (mut held, mut words) = states[&key].clone();
            let back = loop {
                for (&ty, &known) in types.iter().zip(&held) {
                    self.push(ty, known);
                }
                self.open = false;
                self.block(body, words);
                self.truncate(outer);
                let mut back = std::mem::take(&mut self.back);
                if self.open || back.len() != 1 || self.passes == 0 {
                    break back;
                }
                self.passes -= 1;
                (held, words) = back.remove(0);
            };
            for (values, words) in back {
                let key = block(&values);
                // Each round loses at least one value, or is the last.
                let next = match states.get(&key) {
                    None => (values, words),
                    Some(old) => {
                        let next = (list(&old.0, &values), join(&old.1, &words));
                        if next == *old {
                            continue;
                        }
                        next
                    }
                };
                states.insert(key, next);
                work.insert(key);
            }
        }
        self.depth -= 1;
        // The caller of this may go on in more than one way from here.
        self.open = open || self.open;
        self.back = around;
    }
}

/// Whether a loop starts by choosing its code from this slot.
fn selects(body: &Block, slot: usize) -> bool {
    matches!(body.exit, Exit::Branch { .. })
        && matches!(
            body.ops[..],
            [Op::Binary(Binary::Eq | Binary::Ult, Value::Slot(n), Value::Literal(..))]
                if n == slot
        )
        && numbered(body)
}

/// Whether every way back names the next block with a literal. A counter does
/// not, and would give a state to each value it takes.
fn numbered(body: &Block) -> bool {
    let mut work = vec![body];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Continue(values) => {
                if !matches!(values.last(), Some(Value::Literal(..))) {
                    return false;
                }
            }
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                work.push(next);
            }
            // The ways back in there belong to that loop.
            _ => {}
        }
    }
    true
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
            back: Vec::new(),
            depth: 0,
            open: false,
            passes: PASSES,
            anchor: None,
        };
        walk.block(&f.body, Words::default());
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
