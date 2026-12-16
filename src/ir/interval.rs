//! Recover a word function by its behaviour over an ordered domain.
//! Inside each interval between literals, every live value is either a
//! constant or the original input. Thus branch decisions cannot change
//! inside the interval and equality at its two ends proves equality there.
//! Unsupported operations, other live inputs and path-local effects bail out.
use super::{validate::Plan, *};
use std::collections::BTreeSet;

pub(super) enum Operation {
    Contains(i64, i64),
    Min(i64),
    Max(i64),
    MinOf(usize),
    MaxOf(usize),
    Clamp(i64, i64),
}

pub(super) struct Summary {
    pub start: usize,
    pub slot: usize,
    pub signed: bool,
    pub op: Operation,
}

fn allowed(op: Op, ty: Type) -> bool {
    use Binary::*;
    match op {
        Op::Binary(Slt | Sle | Ult | Ule | Eq | Ne, ..) | Op::Select { .. } => true,
        Op::Unary(Unary::Not, _) | Op::Binary(And | Or | Xor, ..) => ty == Type::Bool,
        Op::Cast(Cast::ZeroExtend, _, Type::U32) => true,
        _ => false,
    }
}

#[derive(Default)]
struct Domain {
    variables: BTreeSet<usize>,
    signed: Option<bool>,
    cuts: BTreeSet<u32>,
    cost: usize,
}

impl Domain {
    fn scan(&mut self, body: &Block, plan: &Plan, start: usize, first: usize) -> Option<()> {
        use Binary::*;
        let value = |d: &mut Self, v: Value| -> Option<()> {
            match v {
                Value::Slot(i) if i < first => {
                    d.variables.insert(i);
                    if plan.types[i] != Type::U32 || d.variables.len() > 2 {
                        return None;
                    }
                }
                Value::Literal(Type::U32, n) => {
                    d.cuts.insert(n as u32);
                }
                Value::Literal(Type::Bool, _) | Value::Slot(_) => {}
                _ => return None,
            }
            Some(())
        };
        let suffix = &body.ops[start..];
        if suffix.iter().any(|op| op.touches_memory()) {
            return None;
        }
        let base = plan.types.len() - suffix.len();
        for (slot, &op) in (base..).zip(suffix) {
            if plan.uses[slot] == 0 {
                continue;
            }
            if !allowed(op, plan.types[slot]) {
                return None;
            }
            match op {
                Op::Binary(k, a, b) => {
                    if matches!(k, Slt | Sle | Ult | Ule) {
                        let sign = matches!(k, Slt | Sle);
                        if *self.signed.get_or_insert(sign) != sign {
                            return None;
                        }
                    }
                    value(self, a)?;
                    value(self, b)?;
                }
                Op::Select { condition, yes, no } => {
                    value(self, condition)?;
                    value(self, yes)?;
                    value(self, no)?;
                }
                Op::Unary(_, a) => value(self, a)?,
                Op::Cast(_, a, _) => {
                    self.cuts.extend([0, 1]);
                    value(self, a)?;
                }
                _ => return None,
            }
        }
        // Keep the optional analysis bounded on large dispatch trees.
        self.cost += body.ops.len() - start + 1;
        if self.cost > 256 || self.cuts.len() > 32 {
            return None;
        }
        match &body.exit {
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => value(self, *v),
            Exit::Branch { condition, yes, no } => {
                value(self, *condition)?;
                self.scan(yes, &plan.children[0], 0, first)?;
                self.scan(no, &plan.children[1], 0, first)
            }
            _ => None,
        }
    }
}

fn evaluate(
    mut b: &Block,
    mut plan: &Plan,
    mut start: usize,
    first: usize,
    input: impl Fn(usize) -> u32,
) -> u32 {
    use Binary::*;
    let mut vars = Vec::new();
    let get = |v: Value, vars: &[u32]| match v {
        Value::Literal(_, n) => n as u32,
        Value::Slot(i) if i < first => input(i),
        Value::Slot(i) => vars[i - first],
    };
    loop {
        for &op in &b.ops[start..] {
            if plan.uses[first + vars.len()] == 0 {
                vars.push(0);
                continue;
            }
            let read = |v| get(v, &vars);
            let result = match op {
                Op::Binary(k, a, b) => {
                    let (a, b) = (read(a), read(b));
                    match k {
                        Slt => u32::from((a as i32) < b as i32),
                        Sle => u32::from((a as i32) <= b as i32),
                        Ult => u32::from(a < b),
                        Ule => u32::from(a <= b),
                        Eq => u32::from(a == b),
                        Ne => u32::from(a != b),
                        And => a & b,
                        Or => a | b,
                        Xor => a ^ b,
                        _ => unreachable!(),
                    }
                }
                Op::Select { condition, yes, no } => {
                    read(if read(condition) != 0 { yes } else { no })
                }
                Op::Unary(Unary::Not, a) => read(a) ^ 1,
                Op::Cast(_, a, _) => read(a),
                _ => unreachable!(),
            };
            vars.push(result);
        }
        match &b.exit {
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => return get(*v, &vars),
            Exit::Branch { condition, yes, no } => {
                let taken = get(*condition, &vars) != 0;
                b = if taken { yes } else { no };
                plan = &plan.children[usize::from(!taken)];
                start = 0;
            }
            _ => unreachable!(),
        }
    }
}

pub(super) fn recognise(body: &Block, plan: &Plan) -> Option<Summary> {
    if plan.outputs != [Type::U32]
        || !plan.steps.is_empty()
        || !matches!(
            body.exit,
            Exit::Return(_) | Exit::ReturnWithStack { .. } | Exit::Branch { .. }
        )
    {
        return None;
    }
    // Treat everything before the pure suffix as opaque, including loads.
    let mut first = plan.types.len();
    let mut start = body.ops.len();
    for (i, &op) in body.ops.iter().enumerate().rev() {
        if op.touches_memory() || (plan.uses[first - 1] != 0 && !allowed(op, plan.types[first - 1]))
        {
            break;
        }
        first -= 1;
        start = i;
    }
    let mut domain = Domain::default();
    domain.scan(body, plan, start, first)?;
    let signed = domain.signed?;
    let slot = *domain.variables.first()?;
    if domain.variables.len() == 2 {
        // Without numeric constants or boolean-to-word casts, a word
        // result can only select one operand. There are three orderings,
        // and equality gives the same answer for either selection.
        if !domain.cuts.is_empty() {
            return None;
        }
        let other = *domain.variables.last()?;
        let choose = |x, y| evaluate(body, plan, start, first, |i| if i == slot { x } else { y });
        let op = match (choose(1, 2), choose(2, 1)) {
            (1, 1) => Operation::MinOf(other),
            (2, 2) => Operation::MaxOf(other),
            _ => return None,
        };
        return Some(Summary {
            start,
            slot,
            signed,
            op,
        });
    }
    let cast = |n: u32| {
        if signed {
            i64::from(n as i32)
        } else {
            i64::from(n)
        }
    };
    let (min, max) = if signed {
        (i64::from(i32::MIN), i64::from(i32::MAX))
    } else {
        (0, i64::from(u32::MAX))
    };
    let mut points = BTreeSet::from([min, max]);
    for p in domain.cuts.into_iter().chain([0, 1]) {
        let n = cast(p);
        points.extend([(n - 1).max(min), n, (n + 1).min(max)]);
    }
    let pairs: Vec<_> = points
        .into_iter()
        .map(|x| (x, cast(evaluate(body, plan, start, first, |_| x as u32))))
        .collect();
    let low = pairs.first()?.1;
    let high = pairs.last()?.1;
    let op = if low < high
        && (low > min || high < max)
        && pairs.iter().all(|&(x, y)| x.clamp(low, high) == y)
    {
        if low == min {
            Operation::Min(high)
        } else if high == max {
            Operation::Max(low)
        } else {
            Operation::Clamp(low, high)
        }
    } else {
        let lo = pairs.iter().find(|p| p.1 == 1)?.0;
        let hi = pairs.iter().rfind(|p| p.1 == 1)?.0;
        if lo == min
            || hi == max
            || lo == hi
            || !pairs
                .iter()
                .all(|&(x, y)| y == i64::from((lo..=hi).contains(&x)))
        {
            return None;
        }
        Operation::Contains(lo, hi)
    };
    Some(Summary {
        start,
        slot,
        signed,
        op,
    })
}
