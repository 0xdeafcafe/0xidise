use crate::ir::{Binary, Block, Cast, Exit, Op, Type, Unary, Value};
use std::collections::BTreeMap;

/// Unsigned bounds on SSA values, with tighter limits in a guarded arm.
pub(in crate::binary) struct Bounds {
    pub defs: Vec<Option<Op>>,
    limits: BTreeMap<usize, u32>,
}

impl Bounds {
    pub fn new(inputs: usize) -> Self {
        Self {
            defs: vec![None; inputs],
            limits: BTreeMap::new(),
        }
    }

    /// A signed upper bound is also an unsigned bound only when the sign
    /// bit cannot be set. A separate lower guard can establish that fact.
    pub fn limit(&self, condition: Value, yes: bool, types: &[Type]) -> Option<(usize, u32)> {
        let (i, max, signed) = self.guard(condition, yes)?;
        let bits = types[i].bits();
        if signed && (bits > 32 || self.maximum(Value::Slot(i), types, 12) >= 1 << (bits - 1)) {
            return None;
        }
        Some((i, max))
    }

    fn guard(&self, condition: Value, mut yes: bool) -> Option<(usize, u32, bool)> {
        let mut condition = condition;
        loop {
            let Value::Slot(slot) = condition else {
                return None;
            };
            match self.defs[slot]? {
                Op::Unary(Unary::Not, v) => {
                    yes = !yes;
                    condition = v;
                }
                Op::Binary(
                    which @ (Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle),
                    a,
                    b,
                ) => {
                    let signed = matches!(which, Binary::Slt | Binary::Sle);
                    let strict = matches!(which, Binary::Ult | Binary::Slt);
                    let (i, ty, n, upper) = match (a, b) {
                        (Value::Slot(i), Value::Literal(ty, n)) => (i, ty, n, yes),
                        (Value::Literal(ty, n), Value::Slot(i)) => (i, ty, n, !yes),
                        _ => return None,
                    };
                    let n = u32::try_from(n).ok()?;
                    if ty.bits() > 32 {
                        return None;
                    }
                    let sign = 1u32 << (ty.bits() - 1);
                    if signed && n >= sign {
                        return None;
                    }
                    if !upper {
                        return signed.then_some((i, sign - 1, false));
                    }
                    return Some((i, n.checked_sub(u32::from(yes == strict))?, signed));
                }
                _ => return None,
            }
        }
    }

    pub fn tighten(&mut self, slot: usize, max: u32) -> Option<u32> {
        let max = self
            .limits
            .get(&slot)
            .copied()
            .map_or(max, |old| old.min(max));
        self.limits.insert(slot, max)
    }

    pub fn restore(&mut self, slot: usize, old: Option<u32>) {
        match old {
            Some(max) => _ = self.limits.insert(slot, max),
            None => _ = self.limits.remove(&slot),
        }
    }

    pub fn upper(&self, value: Value, types: &[Type]) -> Option<u32> {
        let max = self.maximum(value, types, 12);
        (max < super::LONGEST as u32).then_some(max)
    }

    pub fn truncate(&mut self, slots: usize) {
        self.defs.truncate(slots);
        while self
            .limits
            .last_key_value()
            .is_some_and(|(&i, _)| i >= slots)
        {
            self.limits.pop_last();
        }
    }

    /// Prove a small nonnegative range for each word counter by induction.
    /// Every back edge must retain it, replace it with a small constant, or
    /// add a small constant under an upper guard on the old or new value.
    pub fn counters(&mut self, initial: &[Value], body: &Block, types: &[Type]) {
        let first = self.defs.len() - initial.len();
        let mut maxima: Vec<_> = initial
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                (types[first + i] == Type::U32)
                    .then(|| self.upper(v, types))
                    .flatten()
            })
            .collect();
        if maxima.iter().all(Option::is_none) {
            return;
        }
        self.back_edges(body, first, &mut maxima);
        for (i, max) in maxima.into_iter().enumerate() {
            if let Some(max) = max {
                self.tighten(first + i, max);
            }
        }
    }

    fn back_edges(&mut self, mut b: &Block, first: usize, maxima: &mut [Option<u32>]) {
        let outer = self.defs.len();
        loop {
            self.defs.extend(
                b.ops
                    .iter()
                    .filter(|op| op.produces_value())
                    .copied()
                    .map(Some),
            );
            match &b.exit {
                Exit::Branch { condition, yes, no } => {
                    for (arm, taken) in [(yes, true), (no, false)] {
                        // The induction hypothesis and small step below
                        // guarantee that even a signed comparison is valid.
                        let old = self
                            .guard(*condition, taken)
                            .map(|(i, max, _)| (i, self.tighten(i, max)));
                        self.back_edges(arm, first, maxima);
                        if let Some((i, old)) = old {
                            self.restore(i, old);
                        }
                    }
                    break;
                }
                Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Join { next, .. } => {
                    self.defs
                        .resize(self.defs.len() + b.exit.child_slots(), None);
                    b = next;
                }
                Exit::Continue(values) => {
                    for (n, (max, &v)) in maxima.iter_mut().zip(values).enumerate() {
                        let slot = first + n;
                        if v != Value::Slot(slot) {
                            *max = max.and_then(|m| Some(m.max(self.step(slot, v)?)));
                        }
                    }
                    break;
                }
                // A nested loop's continues refer to its own parameters.
                _ => break,
            }
        }
        self.defs.truncate(outer);
    }

    fn step(&self, slot: usize, v: Value) -> Option<u32> {
        let small = |n: u64| (n < super::LONGEST as u64).then_some(n as u32);
        let next = match v {
            Value::Literal(_, n) => return small(n),
            Value::Slot(i) => i,
        };
        let delta = match self.defs[next]? {
            Op::Binary(Binary::Add, Value::Slot(i), Value::Literal(_, n))
            | Op::Binary(Binary::Add, Value::Literal(_, n), Value::Slot(i))
                if i == slot =>
            {
                small(n)?
            }
            _ => return None,
        };
        let before = self.limits.get(&slot).and_then(|n| n.checked_add(delta));
        let after = self.limits.get(&next).copied();
        small(u64::from(before.into_iter().chain(after).min()?))
    }

    fn maximum(&self, value: Value, types: &[Type], depth: usize) -> u32 {
        let slot = match value {
            Value::Slot(slot) => slot,
            Value::Literal(_, n) => return u32::try_from(n).unwrap_or(u32::MAX),
        };
        let bits = types[slot].bits().min(32);
        let width = u32::MAX >> (32 - bits);
        let limit = self.limits.get(&slot).copied().unwrap_or(width).min(width);
        if depth == 0 {
            return limit;
        }
        let max = |v| self.maximum(v, types, depth - 1);
        let scaled = match self.defs[slot] {
            Some(Op::Binary(Binary::Add, a, b)) => max(a).checked_add(max(b)).unwrap_or(width),
            Some(
                Op::Binary(Binary::And, v, Value::Literal(_, n))
                | Op::Binary(Binary::And, Value::Literal(_, n), v),
            ) => u32::try_from(n).unwrap_or(u32::MAX).min(max(v)),
            Some(Op::Binary(Binary::Shl, v, Value::Literal(_, n))) if n < u64::from(bits) => {
                max(v).checked_mul(1 << n).unwrap_or(width)
            }
            Some(
                Op::Binary(Binary::Mul, v, Value::Literal(_, n))
                | Op::Binary(Binary::Mul, Value::Literal(_, n), v),
            ) => u32::try_from(n)
                .ok()
                .and_then(|n| max(v).checked_mul(n))
                .unwrap_or(width),
            Some(Op::Cast(Cast::ZeroExtend, v, _)) if types[slot].bits() <= 32 => max(v),
            _ => width,
        };
        limit.min(scaled)
    }
}
