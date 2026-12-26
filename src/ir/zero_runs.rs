//! Compact consecutive word clears without combining guest accesses. A repeated
//! clear starts a fresh run, even if it writes the same addresses again.
use super::{Binary, Block, Op, Type, Value, validate::Plan};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Run {
    pub base: Value,
    pub stores: Vec<usize>,
}

impl Run {
    fn follows(&self, address: Value, defs: &[&Op], outer: usize) -> bool {
        let Some(bytes) = u32::try_from(self.stores.len())
            .ok()
            .and_then(|n| n.checked_mul(4))
        else {
            return false;
        };
        match address {
            Value::Literal(Type::U32, n) => matches!(self.base, Value::Literal(Type::U32, start)
                if (start as u32).wrapping_add(bytes) == n as u32),
            Value::Slot(i) if i >= outer => {
                let Some(&&Op::Binary(Binary::Add, a, b)) = defs.get(i - outer) else {
                    return false;
                };
                (a == self.base && b == bytes.into()) || (b == self.base && a == bytes.into())
            }
            _ => false,
        }
    }
}

pub(super) fn runs(body: &Block, plan: &Plan, outer: usize) -> Vec<Run> {
    let mut groups = Vec::new();
    if !plan.writes || body.ops.len() < 3 {
        return groups;
    }
    let mut defs = Vec::new();
    let mut pending: Option<Run> = None;
    for (index, op) in body.ops.iter().enumerate() {
        if op.produces_value() {
            defs.push(op);
        }
        if !op.has_effect() {
            continue;
        }
        // Keep the first address itself. No arithmetic performed after this
        // store may be hoisted to compute the base of the loop.
        let candidate = match *op {
            Op::Store {
                address,
                value: Value::Literal(Type::U32, 0),
            } if !plan.fields.contains_key(&index)
                && !matches!(address, Value::Slot(i) if i >= outer + defs.len()) =>
            {
                Some(address)
            }
            _ => None,
        };
        if let Some(run) = &mut pending
            && let Some(address) = candidate
            && run.follows(address, &defs, outer)
        {
            run.stores.push(index);
            continue;
        }
        if let Some(run) = pending.take().filter(|r| r.stores.len() >= 3) {
            groups.push(run);
        }
        pending = candidate.map(|base| Run {
            base,
            stores: vec![index],
        });
    }
    if let Some(run) = pending.filter(|r| r.stores.len() >= 3) {
        groups.push(run);
    }
    groups
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Exit, Function, Linker, Value::Slot, validate, views};

    fn zero(address: Value) -> Op {
        Op::Store {
            address,
            value: 0u32.into(),
        }
    }

    fn analyse(ops: Vec<Op>) -> (Function, Plan) {
        let f = Function {
            inputs: vec![("base".into(), Type::U32), ("other".into(), Type::U32)],
            body: Block {
                ops,
                exit: Exit::Return(0u32.into()),
            },
        };
        let p = validate::analyse(&f, None, &Linker::default(), true).unwrap();
        (f, p)
    }

    #[test]
    fn local_load_starts_two_runs_with_the_same_addresses() {
        let (f, p) = analyse(vec![
            Op::Load {
                address: Slot(0),
                ty: Type::U32,
            },
            zero(Slot(2)),
            Op::Binary(Binary::Add, Slot(2), 4u32.into()),
            zero(Slot(3)),
            Op::Binary(Binary::Add, 8u32.into(), Slot(2)),
            zero(Slot(4)),
            zero(Slot(2)),
            zero(Slot(3)),
            zero(Slot(4)),
        ]);
        assert_eq!(
            runs(&f.body, &p, 2),
            [
                Run {
                    base: Slot(2),
                    stores: vec![1, 3, 5]
                },
                Run {
                    base: Slot(2),
                    stores: vec![6, 7, 8]
                },
            ]
        );
    }

    #[test]
    fn break_on_effects_partial_writes_or_different_addresses() {
        for barrier in [
            Op::StoreFence,
            Op::Load {
                address: Slot(0),
                ty: Type::U32,
            },
            Op::CheckFrame {
                actual: Slot(0),
                expected: Slot(1),
            },
            Op::CheckTarget {
                actual: Slot(0),
                expected: 0,
            },
            Op::Divide {
                high: Slot(0),
                low: Slot(0),
                divisor: Slot(1),
                signed: false,
            },
            Op::Store {
                address: Slot(3),
                value: Value::Literal(Type::U8, 0),
            },
            Op::Store {
                address: Slot(3),
                value: 1u32.into(),
            },
            zero(Slot(1)),
            zero(Slot(0)),
        ] {
            let (f, p) = analyse(vec![
                Op::Binary(Binary::Add, Slot(0), 4u32.into()),
                Op::Binary(Binary::Add, Slot(0), 8u32.into()),
                zero(Slot(0)),
                zero(Slot(2)),
                barrier,
                zero(Slot(3)),
            ]);
            assert!(runs(&f.body, &p, 2).is_empty(), "{barrier:?}");
        }
    }

    #[test]
    fn typed_field_stores_stay_individual() {
        let (f, p) = analyse(vec![
            zero(Slot(0)),
            Op::Binary(Binary::Add, Slot(0), 4u32.into()),
            zero(Slot(2)),
            Op::Binary(Binary::Add, Slot(0), 8u32.into()),
            zero(Slot(3)),
        ]);
        assert_eq!(runs(&f.body, &p, 2).len(), 1);
        let mut bodies = [(1, f, p)];
        views::recover(&mut bodies, None, &mut None);
        let [(_, f, p)] = &bodies;
        assert!(p.fields.contains_key(&2));
        assert!(runs(&f.body, p, 2).is_empty());
    }

    #[test]
    fn wrapping_literals_and_dynamic_offsets_are_distinct() {
        let (f, p) = analyse(vec![
            zero(0xffff_fffcu32.into()),
            zero(0u32.into()),
            zero(4u32.into()),
            zero(Slot(0)),
            Op::Binary(Binary::Add, Slot(0), Slot(1)),
            zero(Slot(2)),
            Op::Binary(Binary::Add, Slot(0), 8u32.into()),
            zero(Slot(3)),
        ]);
        assert_eq!(
            runs(&f.body, &p, 2),
            [Run {
                base: 0xffff_fffcu32.into(),
                stores: vec![0, 1, 2]
            }]
        );
    }
}
