//! A masked handle contributes a byte offset, never a borrow. Follow only
//! local u32 arithmetic feeding a guest address. The table base and every
//! access (including reloads across stores) stay exactly where they were.
use super::{
    Binary::*,
    Block, Op,
    Type::U32,
    Value::{self, Literal, Slot},
    validate::Plan,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Action {
    Hide,
    Index {
        handle: Value,
        mask: u32,
        stride: u32,
    },
}

#[derive(Clone, Copy)]
struct Scale {
    handle: Value,
    mask: u32,
    stride: u32,
}

struct BlockOps<'a> {
    base: usize,
    ops: Vec<Op>,
    plan: &'a Plan,
}

impl BlockOps<'_> {
    // Every successful node is exactly (handle & mask) * stride modulo
    // 2^32. Count edges within this DAG once, including repeated operands.
    fn scale(
        &self,
        slot: usize,
        seen: &mut BTreeMap<usize, (Scale, usize)>,
        depth: u8,
    ) -> Option<Scale> {
        if let Some((term, uses)) = seen.get_mut(&slot) {
            *uses += 1;
            return Some(*term);
        }
        let next = depth.checked_sub(1)?;
        if self.plan.types[slot] != U32 || self.plan.steps.iter().any(|s| s.result == slot) {
            return None;
        }
        let op = *self.ops.get(slot.checked_sub(self.base)?)?;
        let term = match op {
            Op::Binary(And, handle @ Slot(_), Literal(U32, mask))
            | Op::Binary(And, Literal(U32, mask), handle @ Slot(_)) => {
                let mask = mask as u32;
                if mask == 0 || !mask.checked_add(1)?.is_power_of_two() {
                    return None;
                }
                Scale {
                    handle,
                    mask,
                    stride: 1,
                }
            }
            Op::Binary(Mul, Slot(a), Literal(U32, factor))
            | Op::Binary(Mul, Literal(U32, factor), Slot(a)) => {
                let x = self.scale(a, seen, next)?;
                Scale {
                    stride: x.stride.checked_mul(factor as u32)?,
                    ..x
                }
            }
            Op::Binary(Shl, Slot(a), Literal(_, count)) => {
                let factor = 1u32.checked_shl(count.try_into().ok()?)?;
                let x = self.scale(a, seen, next)?;
                Scale {
                    stride: x.stride.checked_mul(factor)?,
                    ..x
                }
            }
            Op::Binary(Add, Slot(a), Slot(b)) => {
                let x = self.scale(a, seen, next)?;
                let y = self.scale(b, seen, next)?;
                if (x.handle, x.mask) != (y.handle, y.mask) {
                    return None;
                }
                Scale {
                    stride: x.stride.checked_add(y.stride)?,
                    ..x
                }
            }
            _ => return None,
        };
        seen.insert(slot, (term, 1));
        Some(term)
    }
}

pub(super) fn actions(body: &Block, plan: &Plan, base: usize) -> BTreeMap<usize, Action> {
    let mut result = BTreeMap::new();
    if !body.ops.iter().any(|op| matches!(op, Op::Binary(And, ..))) {
        return result;
    }
    let local = BlockOps {
        base,
        ops: body
            .ops
            .iter()
            .copied()
            .filter(|op| op.produces_value())
            .collect(),
        plan,
    };
    let mut addresses = BTreeSet::new();
    for (index, op) in body.ops.iter().enumerate() {
        if plan.fields.contains_key(&index) {
            continue;
        }
        if let Op::Load {
            address: Slot(i), ..
        }
        | Op::Store {
            address: Slot(i), ..
        }
        | Op::Wide {
            address: Slot(i), ..
        } = *op
        {
            addresses.insert(i);
        }
    }
    while let Some(root) = addresses.pop_last() {
        let Some(n) = root.checked_sub(base) else {
            break;
        };
        let mut seen = BTreeMap::new();
        if let Some(Scale {
            handle,
            mask,
            stride,
        }) = local.scale(root, &mut seen, 12)
            && stride > 1
            && seen
                .iter()
                .all(|(&i, &(_, uses))| i == root || plan.uses[i] == uses)
        {
            seen.remove(&root);
            for &i in seen.keys() {
                result.insert(i, Action::Hide);
            }
            result.insert(
                root,
                Action::Index {
                    handle,
                    mask,
                    stride,
                },
            );
        } else if let Op::Binary(Add | Sub, a, b) = local.ops[n] {
            for v in [a, b] {
                if let Slot(i) = v {
                    addresses.insert(i);
                }
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Exit, Function, Linker, Type, validate};

    fn plan(ops: Vec<Op>, value: Value) -> BTreeMap<usize, Action> {
        let f = Function {
            inputs: vec![("handle".into(), U32), ("base".into(), U32)],
            body: Block {
                ops,
                exit: Exit::Return(value),
            },
        };
        let p = validate::analyse(&f, None, &Linker::default(), false).unwrap();
        actions(&f.body, &p, 2)
    }

    #[test]
    fn folds_a_shared_mask_only_inside_one_address_expression() {
        let ops = vec![
            Op::Binary(And, Slot(0), 0x3ffu32.into()),
            Op::Binary(Mul, Slot(2), 4u32.into()),
            Op::Binary(Add, Slot(3), Slot(2)),
            Op::Binary(Shl, Slot(4), Literal(Type::U8, 2)),
            Op::Binary(Add, Slot(1), Slot(5)),
            Op::Binary(Add, Slot(6), 7u32.into()),
            Op::Load {
                address: Slot(7),
                ty: U32,
            },
        ];
        let a = plan(ops.clone(), Slot(8));
        assert_eq!(
            a[&5],
            Action::Index {
                handle: Slot(0),
                mask: 0x3ff,
                stride: 20
            }
        );
        assert_eq!(a.len(), 4);
        for i in 2..5 {
            assert_eq!(a[&i], Action::Hide);
            assert!(plan(ops.clone(), Slot(i)).is_empty());
        }
        assert!(plan(ops[..4].to_vec(), Slot(5)).is_empty());
    }

    #[test]
    fn retain_effects_and_reject_non_index_masks_and_overshifts() {
        let index = |mask: u32, shift: u32| {
            plan(
                vec![
                    Op::Load {
                        address: Slot(0),
                        ty: U32,
                    },
                    Op::Binary(And, mask.into(), Slot(2)),
                    Op::StoreFence,
                    Op::Binary(Shl, Slot(3), shift.into()),
                    Op::Binary(Add, Slot(4), Slot(1)),
                    Op::Store {
                        address: Slot(5),
                        value: Slot(0),
                    },
                ],
                Slot(0),
            )
        };
        let a = index(0x7f, 3);
        assert_eq!(a.len(), 2);
        assert_eq!(
            a[&4],
            Action::Index {
                handle: Slot(2),
                mask: 0x7f,
                stride: 8
            }
        );
        for mask in [0, 0xf0, 0x101, u32::MAX] {
            assert!(index(mask, 3).is_empty());
        }
        assert!(index(0xff, 32).is_empty());
    }
}
