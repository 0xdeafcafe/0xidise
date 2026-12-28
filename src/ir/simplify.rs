//! Fold validated, fixed-width values before computing final liveness.
//! Keep accesses in order. Only pure values participate in expression reuse.
use super::{validate::Plan, *};
use Value::{Literal, Slot};
use std::collections::HashMap;

mod loop_masks;

pub(super) fn run(input: &Function, plan: &Plan) -> Function {
    let (output, recovered) = simplify(input, plan, plan.structure);
    // Source recovery must preserve the transfer sites and host contracts
    // of the ordinary simplifier. This guard keeps proof-driven readability
    // rewrites from changing wiring through the linker.
    if recovered {
        let calls = link::transfer_shape(&output.body);
        if calls != link::transfer_shape(&input.body) {
            let (baseline, _) = simplify(input, plan, false);
            if calls != link::transfer_shape(&baseline.body) {
                return baseline;
            }
        }
    }
    output
}

/// A loop can run until something faults. Then there is no return to keep.
fn can_return(body: &Block) -> bool {
    let mut work = vec![body];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                work.push(next);
            }
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Continue(_) | Exit::Yield(_) => {}
            _ => return true,
        }
    }
    false
}

fn simplify(input: &Function, plan: &Plan, structure: bool) -> (Function, bool) {
    let count = input.inputs.len();
    let mut scope = Scope {
        structure,
        recovered: false,
        proving_loop: false,
        aliases: (0..count).map(Slot).collect(),
        definitions: vec![None; count],
        available: HashMap::new(),
        guards: HashMap::new(),
    };
    let mut output = input.clone();
    scope.block(&mut output.body, plan, can_return(&input.body), 0);
    (output, scope.recovered)
}

// Retain slot numbers so that the original type table remains valid. An
// aliased operation becomes dead and disappears during final liveness.
struct Scope {
    structure: bool,
    recovered: bool,
    proving_loop: bool,
    aliases: Vec<Value>,
    definitions: Vec<Option<Op>>,
    available: HashMap<Op, Value>,
    guards: HashMap<usize, bool>,
}

enum Fold {
    Alias(Value),
    Keep(Op),
}

fn literal_binary(kind: Binary, operand: Type, x: u64, y: u64, result: Type) -> Option<u64> {
    use Binary::*;
    let signed = |n| n ^ (1u64 << (operand.bits() - 1));
    let bits = match kind {
        And => x & y,
        Or => x | y,
        Xor => x ^ y,
        Add => x.wrapping_add(y),
        Sub => x.wrapping_sub(y),
        Mul => x.wrapping_mul(y),
        Eq => u64::from(x == y),
        Ne => u64::from(x != y),
        Ult => u64::from(x < y),
        Ule => u64::from(x <= y),
        Slt => u64::from(signed(x) < signed(y)),
        Sle => u64::from(signed(x) <= signed(y)),
        _ => return None,
    };
    Some(bits & result.mask())
}

impl Scope {
    fn resolve(&self, v: Value) -> Value {
        match v {
            Slot(i) => self.aliases[i],
            Literal(..) => v,
        }
    }

    fn def(&self, v: Value) -> Option<Op> {
        match v {
            Slot(i) => self.definitions[i],
            Literal(..) => None,
        }
    }

    // Every loop needs a syntactic return path to establish its output
    // types. Report whether one survived, so a sibling can freely reduce
    // to a continue once another arm supplies the return.
    fn block(&mut self, block: &mut Block, plan: &Plan, need_return: bool, depth: usize) -> bool {
        let mut returns = !plan.outputs.is_empty();
        let start = self.aliases.len();
        for op in &mut block.ops {
            let i = self.aliases.len();
            let mapped = match *op {
                Op::Wide {
                    address,
                    width,
                    lane,
                    store,
                } => {
                    *op = Op::Wide {
                        address: self.resolve(address),
                        width,
                        lane,
                        store: store.map(|v| self.resolve(v)),
                    };
                    if store.is_none() {
                        self.aliases.push(Slot(i));
                        self.definitions.push(None);
                    }
                    continue;
                }
                Op::Divide {
                    high,
                    low,
                    divisor,
                    signed,
                } => Op::Divide {
                    high: self.resolve(high),
                    low: self.resolve(low),
                    divisor: self.resolve(divisor),
                    signed,
                },
                Op::CheckFrame { actual, expected } => {
                    *op = Op::CheckFrame {
                        actual: self.resolve(actual),
                        expected: self.resolve(expected),
                    };
                    continue;
                }
                Op::CheckTarget { actual, expected } => {
                    *op = Op::CheckTarget {
                        actual: self.resolve(actual),
                        expected,
                    };
                    continue;
                }
                Op::StoreFence => continue,
                Op::Intrinsic(kind, operands) => {
                    let mapped = Op::Intrinsic(kind, operands.map(|v| self.resolve(v)));
                    *op = mapped;
                    if mapped.produces_value() {
                        self.aliases.push(Slot(i));
                        self.definitions.push(None);
                    }
                    continue;
                }
                Op::Store { address, value } => {
                    *op = Op::Store {
                        address: self.resolve(address),
                        value: self.resolve(value),
                    };
                    continue;
                }
                Op::Unary(k, a) => Op::Unary(k, self.resolve(a)),
                Op::Binary(k, a, b) => Op::Binary(k, self.resolve(a), self.resolve(b)),
                Op::Cast(k, a, t) => Op::Cast(k, self.resolve(a), t),
                Op::FrameOffset { base, bias, index } => Op::FrameOffset {
                    base,
                    bias,
                    index: self.resolve(index),
                },
                Op::Select { condition, yes, no } => Op::Select {
                    condition: self.resolve(condition),
                    yes: self.resolve(yes),
                    no: self.resolve(no),
                },
                Op::Load { address, ty } => Op::Load {
                    address: self.resolve(address),
                    ty,
                },
            };
            let mapped = plan
                .frame
                .as_ref()
                .and_then(|frame| frame.canonical(i))
                .unwrap_or(mapped);
            let folded = if self.structure
                && let Some(fold) = self.boolean_arithmetic(mapped, plan.types[i], &plan.types)
            {
                self.recovered = true;
                fold
            } else {
                self.fold(mapped, plan.types[i], &plan.types)
            };
            let mut def = None;
            let value = match folded {
                Fold::Alias(v) => v,
                Fold::Keep(new) => {
                    *op = new;
                    if new.has_effect() {
                        Slot(i)
                    } else if let Some(&v) = self.available.get(&new) {
                        v
                    } else {
                        self.available.insert(new, Slot(i));
                        def = Some(new);
                        Slot(i)
                    }
                }
            };
            self.aliases.push(value);
            self.definitions.push(def);
        }
        let result_count = block.exit.child_slots();
        match &mut block.exit {
            Exit::Loop { initial, body } => {
                for v in initial.iter_mut() {
                    *v = self.resolve(*v);
                    self.aliases.push(Slot(self.aliases.len()));
                    self.definitions.push(None);
                }
                let nested = &plan.children[0];
                let optimise = self.structure && !self.proving_loop;
                if optimise {
                    self.keep_loop_constants(body, nested, initial, depth + 1);
                }
                self.block(body, nested, can_return(body), depth + 1);
                if optimise {
                    let mut start = plan.types.len();
                    if let Some(setup) = peel_loop_setup(start, initial, body) {
                        self.recovered = true;
                        start += setup.iter().filter(|op| op.produces_value()).count();
                        block.ops.extend(setup);
                    }
                    self.recovered |=
                        loop_masks::hoist(start, initial, body, &self.available, &mut block.ops)
                            .is_some();
                }
            }
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                *condition = self.resolve(*condition);
                // Each arm owns its temporary slots. Only yielded values
                // become visible after the join, in fresh slots.
                self.block(yes, &plan.children[0], false, depth + 1);
                self.block(no, &plan.children[1], false, depth + 1);
                for _ in 0..result_count {
                    self.aliases.push(Slot(self.aliases.len()));
                    self.definitions.push(None);
                }
                returns = self.block(next, &plan.children[2], need_return, depth + 1);
                // Fold only after simplifying each scope with its original
                // slot numbering. Keep every effect in the selected arm.
                if yes == no || matches!(*condition, Literal(Type::Bool, _)) {
                    let arm = if matches!(*condition, Literal(Type::Bool, 0)) {
                        no
                    } else {
                        yes
                    };
                    let start = self.aliases.len() - result_count;
                    if suffix::splice_yield(start, arm, next, depth) {
                        block.ops.append(&mut arm.ops);
                        block.exit = std::mem::replace(&mut arm.exit, Exit::Return(*condition));
                    }
                }
            }
            Exit::Continue(values) | Exit::Yield(values) => {
                for v in values {
                    *v = self.resolve(*v);
                }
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
                *target = self.resolve(*target);
                for v in arguments {
                    *v = self.resolve(*v);
                }
                for _ in 0..result_count {
                    self.aliases.push(Slot(self.aliases.len()));
                    self.definitions.push(None);
                }
                returns = self.block(next, &plan.children[0], need_return, depth + 1);
            }
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                *target = self.resolve(*target);
                for v in arguments {
                    *v = self.resolve(*v);
                }
                if let Some(v) = pointer {
                    *v = self.resolve(*v);
                }
            }
            Exit::Return(v) => *v = self.resolve(*v),
            Exit::ReturnMany { values, pointer } => {
                for v in values {
                    *v = self.resolve(*v);
                }
                if let Some(v) = pointer {
                    *v = self.resolve(*v);
                }
            }
            Exit::ReturnWithStack { value, pointer } => {
                *value = self.resolve(*value);
                *pointer = self.resolve(*pointer);
            }
            Exit::Branch { condition, yes, no } => {
                *condition = self.resolve(*condition);
                let [a, b] = plan.children.as_slice() else {
                    unreachable!()
                };
                let known = match *condition {
                    Literal(Type::Bool, flag) => Some(flag != 0),
                    Slot(i) => self.guards.get(&i).copied(),
                    _ => unreachable!("validated branch condition"),
                };
                let prune = known.filter(|&flag| {
                    let selected = if flag { a } else { b };
                    !need_return || !selected.outputs.is_empty()
                });
                if let Some(flag) = prune {
                    // A child starts at the same slot as the next parent op.
                    let (child, path) = if flag { (yes, a) } else { (no, b) };
                    returns = self.block(child, path, need_return, depth + 1);
                    block.ops.append(&mut child.ops);
                    block.exit = std::mem::replace(&mut child.exit, Exit::Return(*condition));
                } else {
                    // A slot is immutable on this path. A fresh read, even
                    // from the same address, always gets a different slot.
                    // A known guard retained for its exit already has a
                    // fact in an enclosing scope. Leave that fact intact.
                    let guard = match *condition {
                        Slot(i) if known.is_none() => Some(i),
                        _ => None,
                    };
                    if let Some(i) = guard {
                        self.guards.insert(i, true);
                    }
                    let left = self.block(yes, a, need_return && b.outputs.is_empty(), depth + 1);
                    if let Some(i) = guard {
                        self.guards.insert(i, false);
                    }
                    let right = self.block(no, b, need_return && !left, depth + 1);
                    if let Some(i) = guard {
                        self.guards.remove(&i);
                    }
                    returns = left || right;
                    if yes == no {
                        // The parent has already evaluated all effects of the
                        // test. Either arm uses the same slots and continuation.
                        block.ops.append(&mut yes.ops);
                        block.exit = std::mem::replace(&mut yes.exit, Exit::Return(*condition));
                    } else if let Some(mut joined) = suffix::join(*condition, yes, no, plan) {
                        block.ops.append(&mut joined.ops);
                        block.exit = joined.exit;
                    }
                }
            }
        }
        self.aliases.truncate(start);
        for op in self.definitions.drain(start..).flatten() {
            self.available.remove(&op);
        }
        // A loop that never returned has no path to keep.
        debug_assert!(!need_return || returns || plan.outputs.is_empty());
        returns
    }

    // Prove each initial constant independently. Under the assumption it
    // remains constant on entry, every reachable back edge must preserve it.
    fn keep_loop_constants(&mut self, body: &Block, plan: &Plan, initial: &[Value], depth: usize) {
        if initial.len() > 16 || !initial.iter().any(|v| matches!(v, Literal(..))) {
            return;
        }
        let mut budget = 256;
        if !fits_loop_probe(body, &mut budget) {
            return;
        }
        let start = self.aliases.len() - initial.len();
        let mut proved = Vec::new();
        self.proving_loop = true;
        for (i, &value) in initial.iter().enumerate() {
            if !matches!(value, Literal(..)) {
                continue;
            }
            let slot = start + i;
            let preserve = |updated| updated == value || updated == Slot(slot);
            if preserves_latches(body, i, preserve) {
                proved.push((slot, value));
                continue;
            }
            let mut probe = body.clone();
            self.aliases[slot] = value;
            self.block(&mut probe, plan, can_return(body), depth);
            self.aliases[slot] = Slot(slot);
            if preserves_latches(&probe, i, preserve) {
                proved.push((slot, value));
            }
        }
        self.proving_loop = false;
        self.recovered |= !proved.is_empty();
        for (slot, value) in proved {
            self.aliases[slot] = value;
        }
    }

    // For d = x - y, signed overflow is the sign bit of (x ^ y) & (x ^ d).
    // Only the exact same subtraction and operands justify replacing sign XOR
    // overflow with a signed comparison. A sign test alone is insufficient.
    fn signed_less(&self, sign: Value, overflow: Value) -> Option<Op> {
        use Binary::*;
        let negative = |v| match self.def(v)? {
            Op::Binary(Slt, x, Literal(_, 0)) => Some(x),
            _ => None,
        };
        let diff = negative(sign)?;
        let Op::Binary(Sub, x, y) = self.def(diff)? else {
            return None;
        };
        let Op::Binary(And, a, b) = self.def(negative(overflow)?)? else {
            return None;
        };
        (self.def(a) == Some(Op::Binary(Xor, x, y))
            && self.def(b) == Some(Op::Binary(Xor, x, diff)))
        .then_some(Op::Binary(Slt, x, y))
    }

    // Evaluate both values of a shared predicate. Normalize one operation
    // at a time so long arithmetic chains need only look up their inputs.
    // Two different predicates cannot establish the same correlation.
    fn boolean_arithmetic(&self, op: Op, ty: Type, types: &[Type]) -> Option<Fold> {
        let Op::Binary(
            kind @ (Binary::Add
            | Binary::Sub
            | Binary::Mul
            | Binary::And
            | Binary::Or
            | Binary::Xor
            | Binary::Eq
            | Binary::Ne
            | Binary::Ult
            | Binary::Ule
            | Binary::Slt
            | Binary::Sle),
            a,
            b,
        ) = op
        else {
            return None;
        };
        let operands = |value| {
            if let Literal(t, n) = value {
                return Some((t, None, [n, n]));
            }
            let Slot(slot) = value else { unreachable!() };
            match self.def(value)? {
                Op::Cast(Cast::ZeroExtend, Slot(i), t) if types[i] == Type::Bool => {
                    Some((t, Some(Slot(i)), [1, 0]))
                }
                Op::Select {
                    condition,
                    yes: Literal(_, yes),
                    no: Literal(_, no),
                } => Some((types[slot], Some(condition), [yes, no])),
                _ => None,
            }
        };
        let (operand, left, [x, x0]) = operands(a)?;
        let (_, right, [y, y0]) = operands(b)?;
        if left.is_some() && right.is_some() && left != right {
            return None;
        }
        let condition = left.or(right)?;
        let yes = literal_binary(kind, operand, x, y, ty)?;
        let no = literal_binary(kind, operand, x0, y0, ty)?;
        Some(if yes == no {
            Fold::Alias(Literal(ty, yes))
        } else if ty == Type::Bool {
            if yes == 1 {
                Fold::Alias(condition)
            } else {
                self.fold(Op::Unary(Unary::Not, condition), ty, types)
            }
        } else if yes == 1 && no == 0 {
            Fold::Keep(Op::Cast(Cast::ZeroExtend, condition, ty))
        } else {
            Fold::Keep(Op::Select {
                condition,
                yes: Literal(ty, yes),
                no: Literal(ty, no),
            })
        })
    }

    fn fold(&self, op: Op, ty: Type, types: &[Type]) -> Fold {
        use Binary::*;
        use Cast::*;
        use Fold::*;
        let kind = |v| match v {
            Slot(i) => types[i],
            Literal(t, _) => t,
        };
        let zero = Literal(ty, 0);
        let one = Literal(ty, 1);
        let all = Literal(ty, ty.mask());
        // An upper bound on the bits that can be set. Inspect only the
        // immediate definition so the cost stays linear on long chains.
        let possible = |v| match (v, self.def(v)) {
            (Literal(_, n), _) => n,
            (_, Some(Op::Cast(ZeroExtend, x, _))) => kind(x).mask(),
            (
                _,
                Some(Op::Binary(And, _, Literal(_, mask)) | Op::Binary(And, Literal(_, mask), _)),
            ) => mask,
            (_, Some(Op::Binary(Shr, _, Literal(_, n)))) if n < 64 => kind(v).mask() >> n,
            (_, Some(Op::Binary(Shl, _, Literal(_, n)))) if n < 64 => {
                kind(v).mask() & (u64::MAX << n)
            }
            _ => kind(v).mask(),
        };
        match op {
            Op::Unary(Unary::Not, Literal(_, n)) => Alias(Literal(ty, !n & ty.mask())),
            Op::Unary(Unary::Not, x) => match self.def(x) {
                Some(Op::Unary(Unary::Not, a)) => Alias(a),
                Some(Op::Binary(Eq, a, b)) => Keep(Op::Binary(Ne, a, b)),
                Some(Op::Binary(Ne, a, b)) => Keep(Op::Binary(Eq, a, b)),
                Some(Op::Binary(Slt, a, b)) => Keep(Op::Binary(Sle, b, a)),
                Some(Op::Binary(Sle, a, b)) => Keep(Op::Binary(Slt, b, a)),
                _ => Keep(op),
            },
            Op::Binary(k @ (And | Or | Xor | Add | Sub | Mul), Literal(_, x), Literal(_, y)) => {
                Alias(Literal(ty, literal_binary(k, ty, x, y, ty).unwrap()))
            }
            Op::Binary(k, a, b) if a == b => match k {
                Sub | Xor | Ne | Ult | Slt => Alias(zero),
                Eq | Ule | Sle => Alias(one),
                And | Or => Alias(a),
                _ => Keep(op),
            },
            // The sign bit by itself is the smallest signed value.
            // Compare at the operand width, not the boolean result width.
            Op::Binary(Slt, _, Literal(t, n)) if n == 1u64 << (t.bits() - 1) => Alias(zero),
            Op::Binary(Sle, Literal(t, n), _) if n == 1u64 << (t.bits() - 1) => Alias(one),
            Op::Binary(Slt, Literal(t, n), _) if n == t.mask() >> 1 => Alias(zero),
            Op::Binary(Sle, _, Literal(t, n)) if n == t.mask() >> 1 => Alias(one),
            // Unsigned operands lie in [0, possible]. This includes the
            // carry tests against zero emitted by common flag lowerings.
            Op::Binary(Ult, _, Literal(_, 0)) => Alias(zero),
            Op::Binary(Ule, Literal(_, 0), _) => Alias(one),
            Op::Binary(Ult, Literal(_, n), x) if n >= possible(x) => Alias(zero),
            Op::Binary(Ule, x, Literal(_, n)) if n >= possible(x) => Alias(one),
            Op::Binary(Ult, x, Literal(_, n)) if possible(x) < n => Alias(one),
            Op::Binary(Ule, Literal(_, n), x) if possible(x) < n => Alias(zero),
            Op::Binary(And, x, Literal(_, mask)) | Op::Binary(And, Literal(_, mask), x) => {
                if possible(x) & mask == 0 {
                    return Alias(zero);
                }
                if possible(x) & !mask == 0 {
                    return Alias(x);
                }
                // Discard a previous partial-register write only if the
                // requested mask excludes all bits it could have changed.
                if let Some(Op::Binary(Or | Xor, a, b)) = self.def(x) {
                    for (keep, discard) in [(a, b), (b, a)] {
                        if possible(discard) & mask == 0 && possible(keep) & !mask == 0 {
                            return Alias(keep);
                        }
                    }
                }
                Keep(op)
            }
            Op::Binary(Or, a, b) if a == all || b == all => Alias(all),
            Op::Binary(Add | Or | Xor | Sub, a, b) if b == zero => Alias(a),
            Op::Binary(Add | Or | Xor, a, b) if a == zero => Alias(b),
            // Combine successive constant steps in the original integer
            // width. Keep the first operation if other users still need it.
            Op::Binary(Add, Literal(_, n), x)
            | Op::Binary(Add, x, Literal(_, n))
            | Op::Binary(Sub, x, Literal(_, n)) => {
                let (base, prior) = match self.def(x) {
                    Some(
                        Op::Binary(Add, base, Literal(_, m)) | Op::Binary(Add, Literal(_, m), base),
                    ) => (base, m),
                    Some(Op::Binary(Sub, base, Literal(_, m))) => (base, m.wrapping_neg()),
                    _ => return Keep(op),
                };
                let delta = if matches!(op, Op::Binary(Sub, ..)) {
                    prior.wrapping_sub(n)
                } else {
                    prior.wrapping_add(n)
                } & ty.mask();
                if delta == 0 {
                    Alias(base)
                } else if delta > ty.mask() / 2 {
                    Keep(Op::Binary(
                        Sub,
                        base,
                        Literal(ty, delta.wrapping_neg() & ty.mask()),
                    ))
                } else {
                    Keep(Op::Binary(Add, base, Literal(ty, delta)))
                }
            }
            Op::Binary(Xor, a, b)
                if ty == Type::Bool
                    && let Some(cmp) = self.signed_less(a, b) =>
            {
                Keep(cmp)
            }
            Op::Binary(Or, a, b) if ty == Type::Bool => match (self.def(a), self.def(b)) {
                (Some(Op::Binary(Eq, x, y)), Some(Op::Binary(Slt, u, v)))
                | (Some(Op::Binary(Slt, u, v)), Some(Op::Binary(Eq, x, y)))
                    if (x, y) == (u, v) || (x, y) == (v, u) =>
                {
                    Keep(Op::Binary(Sle, u, v))
                }
                _ => Keep(op),
            },
            Op::Binary(And, a, b) if matches!(self.def(a),Some(Op::Binary(And,_,mask)) if mask==b) => {
                Alias(a)
            }
            Op::Binary(Shl | Shr | Sar | RotateLeft | RotateRight, a, Literal(_, 0)) => Alias(a),
            // A comparison mask often feeds a sign-bit extraction and
            // then a lane shift. Move constant shifts into the two literals.
            Op::Binary(k @ (Shr | Shl), a, Literal(_, n))
                if n < u64::from(ty.bits())
                    && let Some(Op::Select {
                        condition,
                        yes: Literal(_, yes),
                        no: Literal(_, no),
                    }) = self.def(a) =>
            {
                let shift = |v: u64| {
                    let bits = if k == Shr {
                        v >> n
                    } else {
                        (v << n) & ty.mask()
                    };
                    Literal(ty, bits)
                };
                if shift(yes) == shift(no) {
                    Alias(shift(yes))
                } else {
                    Keep(Op::Select {
                        condition,
                        yes: shift(yes),
                        no: shift(no),
                    })
                }
            }
            Op::Binary(k @ (Eq | Ne), a, Literal(_, 0))
            | Op::Binary(k @ (Eq | Ne), Literal(_, 0), a) => match self.def(a) {
                Some(Op::Cast(ZeroExtend | SignExtend, x, _)) if kind(x) == Type::Bool => {
                    if k == Ne {
                        Alias(x)
                    } else {
                        self.fold(Op::Unary(Unary::Not, x), ty, types)
                    }
                }
                Some(Op::Binary(Sub | Xor, x, y)) => Keep(Op::Binary(k, x, y)),
                Some(Op::Binary(Or, _, Literal(_, n))) if n != 0 => {
                    Alias(if k == Ne { one } else { zero })
                }
                _ => Keep(op),
            },
            Op::Select { condition, yes, no } => match condition {
                Literal(_, n) => Alias(if n == 0 { no } else { yes }),
                _ if yes == no => Alias(yes),
                _ if yes == one && no == zero && ty == Type::Bool => Alias(condition),
                _ if yes == one && no == zero => Keep(Op::Cast(ZeroExtend, condition, ty)),
                _ => Keep(op),
            },
            Op::Cast(_, a, _) if kind(a) == ty => Alias(a),
            Op::Cast(k, Literal(from, n), _) => {
                let sign = k == SignExtend && n & (1 << (from.bits() - 1)) != 0;
                let bits = if sign { n | !from.mask() } else { n };
                Alias(Literal(ty, bits & ty.mask()))
            }
            Op::Cast(ZeroExtend, a, _) => match self.def(a) {
                Some(Op::Cast(ZeroExtend, x, _)) => Keep(Op::Cast(ZeroExtend, x, ty)),
                _ => Keep(op),
            },
            Op::Cast(Truncate, a, _) => {
                // Reading the low lane of a merged value cannot observe
                // the other lane. Keep any reads that produced either.
                let a = match self.def(a) {
                    Some(Op::Binary(Or | Xor, x, y)) if possible(x) & ty.mask() == 0 => y,
                    Some(Op::Binary(Or | Xor, x, y)) if possible(y) & ty.mask() == 0 => x,
                    _ => a,
                };
                // Truncation commutes with modular arithmetic and bitwise
                // operations when both narrower operands are already available.
                let narrow = |v| match (v, self.def(v)) {
                    (Literal(_, n), _) => Some(Literal(ty, n & ty.mask())),
                    (_, Some(Op::Cast(ZeroExtend | SignExtend, x, _))) if kind(x) == ty => Some(x),
                    _ if possible(v) & ty.mask() == 0 => Some(zero),
                    _ => None,
                };
                if let Some(x) = narrow(a) {
                    return Alias(x);
                }
                match self.def(a) {
                    Some(Op::Cast(k @ (ZeroExtend | SignExtend), x, _)) => {
                        let cast = if kind(x).bits() < ty.bits() {
                            k
                        } else {
                            Truncate
                        };
                        Keep(Op::Cast(cast, x, ty))
                    }
                    Some(Op::Binary(Shr | Sar, x, Literal(_, n)))
                        if ty == Type::Bool && n == u64::from(kind(x).bits() - 1) =>
                    {
                        Keep(Op::Binary(Slt, x, Literal(kind(x), 0)))
                    }
                    Some(Op::Binary(k @ (Add | Sub | Mul | And | Or | Xor), x, y))
                        if ty != Type::Bool =>
                    {
                        if let (Some(x), Some(y)) = (narrow(x), narrow(y)) {
                            self.fold(Op::Binary(k, x, y), ty, types)
                        } else {
                            Keep(Op::Cast(Truncate, a, ty))
                        }
                    }
                    Some(Op::Cast(Truncate, x, _)) => Keep(Op::Cast(Truncate, x, ty)),
                    _ => Keep(Op::Cast(Truncate, a, ty)),
                }
            }
            _ => Keep(op),
        }
    }
}

// A speculative pass visits the same declarations as the regular pass,
// including nested bodies. Limit its work before cloning any part of the IR.
fn fits_loop_probe(block: &Block, budget: &mut usize) -> bool {
    let Some(left) = budget.checked_sub(block.ops.len() + 1) else {
        return false;
    };
    *budget = left;
    match &block.exit {
        Exit::Branch { yes, no, .. } => fits_loop_probe(yes, budget) && fits_loop_probe(no, budget),
        Exit::Join { yes, no, next, .. } => {
            fits_loop_probe(yes, budget)
                && fits_loop_probe(no, budget)
                && fits_loop_probe(next, budget)
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Loop { body: next, .. } => {
            fits_loop_probe(next, budget)
        }
        _ => true,
    }
}

fn preserves_latches(
    block: &Block,
    index: usize,
    preserves: impl Fn(Value) -> bool + Copy,
) -> bool {
    match &block.exit {
        Exit::Continue(values) => preserves(values[index]),
        Exit::Branch {
            condition: Literal(Type::Bool, flag),
            yes,
            no,
        } => preserves_latches(if *flag == 0 { no } else { yes }, index, preserves),
        Exit::Branch { yes, no, .. } => {
            preserves_latches(yes, index, preserves) && preserves_latches(no, index, preserves)
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Join { next, .. } => {
            preserves_latches(next, index, preserves)
        }
        // A nested loop's back edges update its own parameters. Any
        // return in that loop exits the function as a whole.
        _ => true,
    }
}

// A first-iteration guard can be removed when its setup runs once and
// every reachable back edge leaves the flag in the other state. Splice
// setup into the preheader and substitute the values it passes to the loop.
fn peel_loop_setup(start: usize, initial: &mut Vec<Value>, body: &mut Block) -> Option<Vec<Op>> {
    let Exit::Branch {
        condition: Slot(flag),
        yes,
        no,
    } = &mut body.exit
    else {
        return None;
    };
    if !body.ops.is_empty() {
        return None;
    }
    let i = flag.checked_sub(start)?;
    let &Literal(Type::Bool, active) = initial.get(i)? else {
        return None;
    };
    let flag = *flag;
    let inactive = Literal(Type::Bool, active ^ 1);
    let (setup, repeat) = if active == 0 { (no, yes) } else { (yes, no) };
    let Exit::Continue(values) = &setup.exit else {
        return None;
    };
    if values[i] != inactive
        || !preserves_latches(repeat, i, |next| next == inactive || next == Slot(flag))
    {
        return None;
    }

    let parameters = initial.len();
    let setup_value = |value| match value {
        Slot(n) if (start..start + parameters).contains(&n) => initial[n - start],
        Slot(n) if n >= start + parameters => Slot(n - parameters),
        _ => value,
    };
    suffix::renumber(setup, &setup_value, true).expect("loop setup has no nested exits");
    let Exit::Continue(values) = &mut setup.exit else {
        unreachable!()
    };
    *initial = std::mem::take(values);
    let shift = setup.ops.iter().filter(|op| op.produces_value()).count();
    suffix::renumber(
        repeat,
        &|value| match value {
            Slot(n) if n == flag => inactive,
            Slot(n) if n >= start => Slot(n + shift),
            _ => value,
        },
        true,
    )
    .expect("all loop slots can be shifted");
    let ops = std::mem::take(&mut setup.ops);
    *body = std::mem::replace(repeat.as_mut(), Block::returning(inactive));
    Some(ops)
}
