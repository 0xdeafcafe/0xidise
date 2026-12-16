//! Fold validated, fixed-width values before computing final liveness.
//! Keep accesses in order. Only pure values participate in expression reuse.
use super::{validate::Plan, *};
use Value::{Literal, Slot};
use std::collections::HashMap;

pub(super) fn run(input: &Function, plan: &Plan) -> Function {
    let count = input.inputs.len();
    let mut scope = Scope {
        aliases: (0..count).map(Slot).collect(),
        definitions: vec![None; count],
        available: HashMap::new(),
        guards: HashMap::new(),
    };
    let mut output = input.clone();
    scope.block(&mut output.body, plan);
    output
}

// Retain slot numbers so that the original type table remains valid. An
// aliased operation becomes dead and disappears during final liveness.
struct Scope {
    aliases: Vec<Value>,
    definitions: Vec<Option<Op>>,
    available: HashMap<Op, Value>,
    guards: HashMap<usize, bool>,
}

enum Fold {
    Alias(Value),
    Keep(Op),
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

    fn block(&mut self, block: &mut Block, plan: &Plan) {
        let start = self.aliases.len();
        for op in &mut block.ops {
            let i = self.aliases.len();
            let mapped = match *op {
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
            let mut def = None;
            let value = match self.fold(mapped, plan.types[i], &plan.types) {
                Fold::Alias(v) => v,
                Fold::Keep(new) => {
                    *op = new;
                    if new.touches_memory() {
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
        let result_count = block.exit.call_results().len();
        match &mut block.exit {
            Exit::Loop { initial, body } => {
                for v in initial {
                    *v = self.resolve(*v);
                    self.aliases.push(Slot(self.aliases.len()));
                    self.definitions.push(None);
                }
                self.block(body, &plan.children[0]);
            }
            Exit::Continue(values) => {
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
                self.block(next, &plan.children[0]);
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
                if let Some(flag) = known
                    && plan.loop_slots.is_none()
                {
                    // A child starts at the same slot as the next parent op.
                    let (child, path) = if flag { (yes, a) } else { (no, b) };
                    self.block(child, path);
                    block.ops.append(&mut child.ops);
                    block.exit = std::mem::replace(&mut child.exit, Exit::Return(*condition));
                } else if let Slot(i) = *condition {
                    // A slot is immutable on this path. A fresh read, even
                    // from the same address, always gets a different slot.
                    self.guards.insert(i, true);
                    self.block(yes, a);
                    self.guards.insert(i, false);
                    self.block(no, b);
                    self.guards.remove(&i);
                }
            }
        }
        self.aliases.truncate(start);
        for op in self.definitions.drain(start..).flatten() {
            self.available.remove(&op);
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
                let n = match k {
                    And => x & y,
                    Or => x | y,
                    Xor => x ^ y,
                    Add => x.wrapping_add(y),
                    Sub => x.wrapping_sub(y),
                    Mul => x.wrapping_mul(y),
                    _ => unreachable!(),
                };
                Alias(Literal(ty, n & ty.mask()))
            }
            Op::Binary(k, a, b) if a == b => match k {
                Sub | Xor | Ne | Ult | Slt => Alias(zero),
                Eq | Ule | Sle => Alias(one),
                And | Or => Alias(a),
                _ => Keep(op),
            },
            Op::Binary(And, a, b) if a == zero || b == zero => Alias(zero),
            Op::Binary(Or, a, b) if a == all || b == all => Alias(all),
            Op::Binary(And, a, b) if b == all => Alias(a),
            Op::Binary(And, a, b) if a == all => Alias(b),
            Op::Binary(Add | Or | Xor | Sub, a, b) if b == zero => Alias(a),
            Op::Binary(Add | Or | Xor, a, b) if a == zero => Alias(b),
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
            Op::Binary(k @ (Eq | Ne), a, Literal(_, 0))
            | Op::Binary(k @ (Eq | Ne), Literal(_, 0), a) => match self.def(a) {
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
                // Truncation commutes with modular arithmetic and bitwise
                // operations when both narrower operands are already available.
                let narrow = |v| match (v, self.def(v)) {
                    (Literal(_, n), _) => Some(Literal(ty, n & ty.mask())),
                    (_, Some(Op::Cast(ZeroExtend | SignExtend, x, _))) if kind(x) == ty => Some(x),
                    (_, Some(Op::Binary(And, _, Literal(_, mask)))) if mask & ty.mask() == 0 => {
                        Some(zero)
                    }
                    _ => None,
                };
                if let Some(x) = narrow(a) {
                    return Alias(x);
                }
                match self.def(a) {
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
                            Keep(op)
                        }
                    }
                    Some(Op::Cast(Truncate, x, _)) => Keep(Op::Cast(Truncate, x, ty)),
                    _ => Keep(op),
                }
            }
            _ => Keep(op),
        }
    }
}
