use crate::ir::{Binary, Cast, Op, Type, Unary, Value};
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

    pub fn limit(&self, condition: Value, mut yes: bool) -> Option<(usize, u32)> {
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
                Op::Binary(which @ (Binary::Ult | Binary::Ule), a, b) => {
                    return match (yes, a, b) {
                        (true, Value::Slot(i), Value::Literal(_, n)) => {
                            let max = n.checked_sub(u64::from(which == Binary::Ult))?;
                            Some((i, u32::try_from(max).ok()?))
                        }
                        (false, Value::Literal(_, n), Value::Slot(i)) => {
                            let max = n.checked_sub(u64::from(which == Binary::Ule))?;
                            Some((i, u32::try_from(max).ok()?))
                        }
                        _ => None,
                    };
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
