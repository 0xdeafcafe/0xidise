//! Only collapse local, single-consumer arithmetic. The classifier selects
//! a spelling. The exact operand tree determines whether it is admissible.
mod features;
use super::{Binary::*, Block, Op, Value, validate::Plan};
use features::{Model, Term, classify, observe};
use std::{collections::BTreeMap, sync::OnceLock};

fn model() -> &'static Model {
    static MODEL: OnceLock<Model> = OnceLock::new();
    MODEL.get_or_init(|| {
        let bytes: &[u8; 640] = include_bytes!("../../models/cleanup.bin");
        let mut net = Model::default();
        for (weight, word) in net.parameters().zip(bytes.as_chunks::<4>().0) {
            *weight = f32::from_le_bytes(*word);
        }
        net
    })
}

pub(super) enum Action {
    Hide,
    Reduce {
        name: &'static str,
        method: &'static str,
        left: Vec<Value>,
        right: Vec<Value>,
    },
}

struct Local<'a> {
    base: usize,
    ops: Vec<Op>,
    uses: &'a [usize],
}

impl Local<'_> {
    fn binary(&self, v: Value, kind: super::Binary) -> Option<(usize, Value, Value)> {
        let Value::Slot(i) = v else { return None };
        let Op::Binary(op, a, b) = *self.ops.get(i.checked_sub(self.base)?)? else {
            return None;
        };
        (op == kind).then_some((i, a, b))
    }

    fn reduction(&self, root: usize) -> Option<(Action, Vec<usize>)> {
        let mut hidden = Vec::new();
        let mut products = Vec::new();
        let mut value = Value::Slot(root);
        // Follow only the left spine. A different tree can round differently.
        while let Some((i, a, b)) = self.binary(value, F32QuietAdd) {
            if products.len() == 3 {
                return None;
            }
            if i != root {
                hidden.push(i);
            }
            products.push(b);
            value = a;
        }
        products.push(value);
        let mut terms = Vec::new();
        let mut pairs = Vec::new();
        for v in products.into_iter().rev() {
            let (i, a, b) = self.binary(v, F32QuietMul)?;
            hidden.push(i);
            terms.push(Term {
                product: true,
                same: a == b,
                difference: self.binary(a, F32QuietSub).is_some()
                    || self.binary(b, F32QuietSub).is_some(),
                constant: matches!(a, Value::Literal(..)) || matches!(b, Value::Literal(..)),
            });
            pairs.push((a, b));
        }
        if hidden.iter().any(|&i| self.uses[i] != 1) {
            return None;
        }
        let choice = classify(model(), &observe(&terms));
        let action = self.checked(choice, &pairs, &mut hidden)?;
        Some((action, hidden))
    }

    fn checked(
        &self,
        choice: usize,
        pairs: &[(Value, Value)],
        hidden: &mut Vec<usize>,
    ) -> Option<Action> {
        let (left, right): (Vec<_>, Vec<_>) = pairs.iter().copied().unzip();
        let length = |name| Action::Reduce {
            name,
            method: "length_squared",
            left: left.clone(),
            right: vec![],
        };
        match choice {
            1 => Some(Action::Reduce {
                name: "dot",
                method: "dot",
                left,
                right,
            }),
            2 if left == right => Some(length("length_squared")),
            3 if left == right => {
                let deltas = left
                    .iter()
                    .map(|&v| self.binary(v, F32QuietSub))
                    .collect::<Option<Vec<_>>>()?;
                // Preserve shared deltas as bindings. Recomputing them inside
                // distance_squared would duplicate work and obscure reuse.
                if deltas.iter().any(|&(i, _, _)| self.uses[i] != 2) {
                    return Some(length("distance_squared"));
                }
                let (left, right) = deltas
                    .into_iter()
                    .map(|(i, a, b)| {
                        hidden.push(i);
                        (a, b)
                    })
                    .unzip();
                Some(Action::Reduce {
                    name: "distance_squared",
                    method: "distance_squared",
                    left,
                    right,
                })
            }
            _ => None,
        }
    }
}

pub(super) fn actions(body: &Block, plan: &Plan, base: usize) -> BTreeMap<usize, Action> {
    let mut actions = BTreeMap::new();
    if !plan.learned_cleanup
        || !body
            .ops
            .iter()
            .any(|op| matches!(op, Op::Binary(F32QuietAdd, ..)))
    {
        return actions;
    }
    let local = Local {
        base,
        ops: body
            .ops
            .iter()
            .copied()
            .filter(|op| op.produces_value())
            .collect(),
        uses: &plan.uses,
    };
    for (n, op) in local.ops.iter().enumerate().rev() {
        let i = base + n;
        if matches!(op, Op::Binary(F32QuietAdd, ..))
            && plan.uses[i] != 0
            && !actions.contains_key(&i)
            && let Some((action, hidden)) = local.reduction(i)
        {
            actions.insert(i, action);
            for slot in hidden {
                actions.insert(slot, Action::Hide);
            }
        }
    }
    actions
}

#[cfg(test)]
mod tests {
    use super::*;
    use Value::Slot;

    #[test]
    fn wrong_predictions_cannot_discard_operands() {
        let local = Local {
            base: 4,
            ops: vec![
                Op::Binary(F32QuietSub, Slot(0), Slot(1)),
                Op::Binary(F32QuietSub, Slot(2), Slot(3)),
            ],
            uses: &[1, 1, 1, 1, 2, 2],
        };
        let mut hidden = vec![];
        for label in [0, 2, 3, 4] {
            assert!(
                local
                    .checked(
                        label,
                        &[(Slot(4), Slot(5)), (Slot(5), Slot(5))],
                        &mut hidden
                    )
                    .is_none()
            );
        }
        assert!(
            local
                .checked(3, &[(Slot(4), Slot(4)), (Slot(2), Slot(2))], &mut hidden)
                .is_none()
        );
        assert!(hidden.is_empty());
    }

    #[test]
    fn keep_shared_products_and_non_quiet_arithmetic() {
        let mut local = Local {
            base: 4,
            ops: vec![
                Op::Binary(F32QuietMul, Slot(0), Slot(1)),
                Op::Binary(F32QuietMul, Slot(2), Slot(3)),
                Op::Binary(F32QuietAdd, Slot(4), Slot(5)),
            ],
            uses: &[1, 1, 1, 1, 2, 1, 1],
        };
        assert!(local.reduction(6).is_none());
        local.uses = &[1; 7];
        assert!(local.reduction(6).is_some());
        local.ops[0] = Op::Binary(F32Mul, Slot(0), Slot(1));
        assert!(local.reduction(6).is_none());
    }
}
