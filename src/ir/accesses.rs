//! List each guest memory access in a body, in a fixed order.
use super::{Block, Intrinsic, Op, Type, Value, validate::Plan, views};

/// One access in the simplified body and the view field it goes through.
#[derive(Debug)]
pub(crate) struct AccessView {
    pub store: bool,
    pub width: u32,
    pub field: Option<(String, u32)>,
}

pub(super) fn list(body: &Block, plan: &mut Plan, out: &mut Vec<AccessView>) {
    let mut types = plan.types.clone();
    for (i, &op) in body.ops.iter().enumerate() {
        let width = |v| match v {
            Value::Slot(i) => types[i].bits() / 8,
            Value::Literal(ty, _) => ty.bits() / 8,
        };
        let access = match op {
            Op::Load { ty, .. } => Some((false, ty.bits() / 8)),
            Op::Store { value, .. } => Some((true, width(value))),
            Op::Wide { store, .. } => Some((store.is_some(), 4)),
            Op::Intrinsic(Intrinsic::Atomic(_, ty), _) => Some((true, ty.bits() / 8)),
            _ => None,
        };
        if let Some((store, width)) = access {
            let field = plan.fields.get(&i).map(|s| (s.name(), s.offset));
            out.push(AccessView {
                store,
                width,
                field,
            });
        }
        if op.produces_value() {
            let ty = super::infer(op, &types).ok().flatten();
            types.push(ty.unwrap_or(Type::U32));
        }
    }
    views::children(body, plan, |b, p| list(b, p, out));
}
