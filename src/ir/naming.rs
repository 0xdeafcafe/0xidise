//! Suggest roles after validation, linking and field recovery. A predicted
//! role can guide a search, but only verified operations change the code.
use super::{
    validate::Plan,
    views::{self, Base, Site},
    *,
};
mod features;
use features::{
    Feature::{self, *},
    INPUTS, LABELS, Model, ROLES, Structural, WIDTH,
};
use std::collections::BTreeMap;
use std::sync::OnceLock;

type Key = (Base, u32);
// Each field has one stem and a flag indicating a collision within its view.
type Roles = BTreeMap<Key, (&'static str, bool)>;
type Summaries = BTreeMap<u32, Vec<Uses>>;

fn bundled<const I: usize, const O: usize>(bytes: &[u8]) -> crate::mlp::Mlp<I, O, 32> {
    let mut model = crate::mlp::Mlp::default();
    let (weights, tail) = bytes.as_chunks::<4>();
    assert!(tail.is_empty() && weights.len() == model.parameters().count());
    for (parameter, &bits) in model.parameters().zip(weights) {
        *parameter = f32::from_le_bytes(bits);
    }
    model
}

#[derive(Default, Clone, Copy)]
struct Uses {
    bits: [f32; WIDTH],
    literal: Option<u64>,
}

impl Uses {
    fn mark(&mut self, feature: Feature) {
        self.bits[feature as usize] = 1.;
    }

    fn compare(&mut self, n: u64) {
        self.mark(Compared);
        if n == 0 {
            self.mark(ZeroTest);
        }
        if self.literal.is_some_and(|prev| prev != n) {
            self.mark(Alternatives);
        }
        self.literal = Some(n);
    }

    fn merge(&mut self, other: Self) {
        for (a, b) in self.bits.iter_mut().zip(other.bits) {
            *a = a.max(b);
        }
        if let Some(n) = other.literal {
            self.compare(n);
        }
    }

    fn predict(&self, structure: bool) -> Option<&'static str> {
        if structure {
            static NET: OnceLock<Structural> = OnceLock::new();
            let net = NET.get_or_init(|| bundled(include_bytes!("../../models/roles-v3.bin")));
            let role = features::classify(net, &self.bits);
            return (role != 0).then_some(ROLES[role]);
        }
        static MODEL: OnceLock<Model> = OnceLock::new();
        let (_, logits) = MODEL
            .get_or_init(|| bundled(include_bytes!("../../models/roles-v2.bin")))
            .forward(self.bits[..INPUTS].try_into().unwrap());
        let best = (0..LABELS.len()).max_by(|&a, &b| logits[a].total_cmp(&logits[b]))?;
        let score = 1. / logits.iter().map(|x| (x - logits[best]).exp()).sum::<f32>();
        // A softmax score is a selection threshold, not calibrated accuracy.
        (best != 0 && score >= 0.85).then_some(LABELS[best])
    }
}

#[derive(Default, Clone, Copy)]
enum Origin {
    #[default]
    Unknown,
    Load(usize),
    Offset(usize),
    ScaledBy(usize),
    Element(usize, Option<usize>),
    Step(usize),
    Bits(usize),
    Masked(usize),
    Tagged(usize),
}

// Direction describes actual dereferences of this value. Never infer it
// from a predicted field role or from passing the value to another call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgumentRole {
    Source,
    Destination,
    Pointer,
}

impl ArgumentRole {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Destination => "destination",
            Self::Pointer => "pointer",
        }
    }
}

struct LoadUse {
    read_from: Option<usize>,
    through: Option<ArgumentRole>,
    address: Option<Value>,
    field: Option<Site>,
    uses: Uses,
}

impl LoadUse {
    fn same_address(&self, address: Value, field: Option<Site>) -> bool {
        self.address == Some(address)
            || matches!((self.field,field), (Some(a),Some(b))
            if a.slot == b.slot && a.offset == b.offset && a.base == b.base)
    }
}

fn address_use(loads: &mut [LoadUse], origin: Origin) {
    match origin {
        Origin::Load(i) => loads[i].uses.mark(Deref),
        Origin::Masked(i) => loads[i].uses.mark(MaskAddress),
        Origin::Offset(i) | Origin::Step(i) => loads[i].uses.mark(Displaced),
        Origin::Element(i, base) => {
            loads[i].uses.mark(Indexed);
            if let Some(base) = base {
                loads[base].uses.mark(Displaced);
            }
        }
        _ => {}
    }
}

fn binary(loads: &mut [LoadUse], op: Binary, a: Value, b: Value, x: Origin, y: Origin) -> Origin {
    use Binary::*;
    use Origin::*;
    if let Load(i) = y {
        match op {
            Shr | Shl | Sar | RotateLeft | RotateRight => loads[i].uses.mark(ShiftAmount),
            Ult | Ule | Slt | Sle if matches!(a, Value::Slot(_)) => loads[i].uses.mark(UpperBound),
            _ => {}
        }
    }
    if op == Add {
        let element = |i, base| {
            Element(
                i,
                match base {
                    Load(j) | Offset(j) => Some(j),
                    _ => None,
                },
            )
        };
        match (x, y) {
            (ScaledBy(i), base) | (base, ScaledBy(i)) => return element(i, base),
            _ => {}
        }
    }
    let (origin, ty, n) = match (a, b) {
        (_, Value::Literal(t, n)) => (x, t, n),
        (Value::Literal(t, n), _) if matches!(op, Add | Mul | Eq | Ne | And | Or | Xor) => {
            (y, t, n)
        }
        _ => return Unknown,
    };
    if matches!(op, Add | Sub) {
        match origin {
            Offset(i) | Step(i) => return Offset(i),
            Element(..) => return origin,
            _ => {}
        }
    }
    if let Masked(i) | Bits(i) | Tagged(i) = origin {
        match op {
            Eq | Ne if n == 0 && matches!(origin, Masked(_)) => loads[i].uses.mark(MaskTest),
            Add | Sub if matches!(origin, Masked(_)) => return origin,
            Add | Sub | And | Or | Xor => return Tagged(i),
            _ => {}
        }
    }
    let Load(i) = origin else { return Unknown };
    let features = &mut loads[i].uses;
    match op {
        Eq | Ne => features.compare(n),
        And if n.is_power_of_two() => {
            features.mark(BitTest);
            return Tagged(i);
        }
        Or | Xor if n.is_power_of_two() => return Bits(i),
        And if (ty.mask() ^ n).is_power_of_two() && n & 1 != 0 => return Bits(i),
        And if n != 0 && (ty.mask() ^ n).wrapping_add(1).is_power_of_two() => {
            features.mark(Aligned);
            return Masked(i);
        }
        And if !n.wrapping_add(1).is_power_of_two() => {
            features.mark(SparseMask);
            return Masked(i);
        }
        And | Or | Xor => return Tagged(i),
        Add | Sub if n == 1 || n == ty.mask() => {
            features.mark(if (op == Add) == (n == 1) {
                Increment
            } else {
                Decrement
            });
            return Step(i);
        }
        Add | Sub => return Offset(i),
        Shl if (1..=5).contains(&n) => {
            features.mark(Scaled);
            return ScaledBy(i);
        }
        Mul if (2..=256).contains(&n) => {
            features.mark(Scaled);
            return ScaledBy(i);
        }
        _ => {}
    }
    Unknown
}

// Match only direct operands. Following arbitrary integer arithmetic could
// turn a pointer to a float into a float itself.
fn structural_uses(op: Op, get: impl Fn(Value) -> Origin, loads: &mut [LoadUse]) {
    use Binary::*;
    use Unary::*;
    let mut mark = |v, flag| {
        if let Origin::Load(i) = get(v) {
            loads[i].uses.mark(flag);
        }
    };
    match op {
        Op::Binary(
            b @ (F32Add | F32QuietAdd | F32Sub | F32QuietSub | F32Mul | F32QuietMul | F32Div
            | F32QuietDiv | F32ProductToI32),
            x,
            y,
        ) => {
            mark(x, FloatArithmetic);
            mark(y, FloatArithmetic);
            if x == y && matches!(b, F32Mul | F32QuietMul) {
                mark(x, Square);
            }
        }
        Op::Binary(F32Eq | F32Lt | F32Unordered, x, y) => {
            mark(x, FloatCompare);
            mark(y, FloatCompare);
        }
        Op::Unary(F32Sqrt | F32QuietSqrt, x) => mark(x, FloatArithmetic),
        Op::Unary(F32ToF80 | F64ToF80 | F32TruncToI32 | F32RoundToI32, x) => mark(x, FloatConvert),
        Op::Divide { divisor, .. } => mark(divisor, DivideBy),
        _ => {}
    }
}

fn collect(
    body: &Block,
    plan: &mut Plan,
    outer: &[Origin],
    loads: &mut Vec<LoadUse>,
    summaries: &Summaries,
) {
    use Origin::*;
    let mut scope = outer.to_vec();
    let get = |v, scope: &[Origin]| match v {
        Value::Slot(i) => scope[i],
        _ => Unknown,
    };
    for (index, &op) in body.ops.iter().enumerate() {
        if !op.has_effect() && plan.uses[scope.len()] == 0 {
            scope.push(Unknown);
            continue;
        }
        let field = plan.fields.get(&index).copied();
        // View recovery can eliminate the arithmetic producing the original
        // address slot. Use the surviving base for displaced field accesses.
        let observe_address = |loads: &mut [LoadUse], address, write: bool| {
            let origin = field.map_or_else(|| get(address, &scope), |site| scope[site.slot]);
            if let Load(i)
            | Offset(i)
            | Step(i)
            | Element(_, Some(i))
            | Masked(i)
            | Bits(i)
            | Tagged(i) = origin
            {
                use ArgumentRole::*;
                // A masked address may also carry a tag. Avoid claiming a
                // direction, especially if other uses bypass the mask.
                let seen = match origin {
                    Masked(_) | Bits(_) | Tagged(_) => Pointer,
                    _ if write => Destination,
                    _ => Source,
                };
                loads[i].through = Some(match loads[i].through {
                    Some(previous) if previous != seen => Pointer,
                    _ => seen,
                });
            }
            if let Some(site) = field {
                if let Load(i) = scope[site.slot] {
                    loads[i]
                        .uses
                        .mark(if site.offset == 0 { Deref } else { Displaced });
                }
            } else {
                address_use(loads, get(address, &scope));
            }
        };
        let base =
            |address| match field.map_or_else(|| get(address, &scope), |site| scope[site.slot]) {
                Load(i) | Offset(i) | Step(i) if plan.structure => Some(i),
                _ => None,
            };
        if plan.structure {
            structural_uses(op, |v| get(v, &scope), loads);
        }
        let result = match op {
            Op::Wide { address, store, .. } => {
                observe_address(loads, address, store.is_some());
                if store.is_some() {
                    continue;
                }
                Unknown
            }
            Op::CheckFrame { .. } | Op::CheckTarget { .. } | Op::StoreFence => continue,
            Op::Intrinsic(op, _) if !op.produces_value() => continue,
            Op::Intrinsic(..) => Unknown,
            Op::Load { address, ty } => {
                observe_address(loads, address, false);
                let mut uses = Uses::default();
                if ty != Type::U32 {
                    uses.mark(Narrow);
                }
                loads.push(LoadUse {
                    read_from: base(address),
                    through: None,
                    address: Some(address),
                    field,
                    uses,
                });
                Load(loads.len() - 1)
            }
            Op::Store { address, value } => {
                observe_address(loads, address, true);
                match get(value, &scope) {
                    Load(i) => {
                        loads[i].uses.mark(Stored);
                        if let (Some(src), Some(dst)) = (loads[i].read_from, base(address))
                            && src != dst
                        {
                            loads[src].uses.mark(CopyFrom);
                            loads[dst].uses.mark(CopyTo);
                        }
                    }
                    Step(i) | Bits(i) if loads[i].same_address(address, field) => {
                        loads[i].uses.mark(StoredBack);
                        if matches!(get(value, &scope), Bits(_)) {
                            loads[i].uses.mark(BitChange);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            Op::Binary(op, a, b) => binary(loads, op, a, b, get(a, &scope), get(b, &scope)),
            Op::Cast(Cast::ZeroExtend, v, _) => get(v, &scope),
            _ => Unknown,
        };
        scope.push(result);
    }
    if plan.structure {
        for action in handles::actions(body, plan, outer.len()).values() {
            if let handles::Action::Index {
                handle: Value::Slot(slot),
                ..
            } = action
                && let Load(i) = scope[*slot]
            {
                for flag in [LowMask, Scaled, Indexed] {
                    loads[i].uses.mark(flag);
                }
            }
        }
    }
    if let Exit::Call {
        target, arguments, ..
    }
    | Exit::CallMany {
        target, arguments, ..
    }
    | Exit::TailCall {
        target, arguments, ..
    } = &body.exit
    {
        if let Load(i) = get(*target, &scope) {
            loads[i].uses.mark(IndirectCall);
        }
        let callee = plan.link.as_ref().and_then(|s| summaries.get(&s.target));
        for (index, &arg) in arguments.iter().enumerate() {
            let origin = get(arg, &scope);
            if let Load(i) = origin {
                loads[i].uses.mark(Passed);
                if let Some(params) = callee {
                    loads[i].uses.merge(params[index]);
                    loads[i].uses.mark(Forwarded);
                }
            } else if matches!(origin, Offset(_) | Step(_) | Element(..) | Masked(_))
                && callee.is_some_and(|params| {
                    matches!(
                        params[index].predict(plan.structure),
                        Some("pointer" | "source" | "destination")
                    )
                })
            {
                // Passing base + index * stride to a reader is evidence for
                // both operands. Don't copy the pointer role onto the index
                // or propagate a guess when the callee's uses conflict.
                address_use(loads, origin);
            }
        }
    }
    let outer = scope.len();
    views::children_with_slots(body, plan, |b, p, slots| {
        scope.resize(outer + slots, Unknown);
        collect(b, p, &scope, loads, summaries)
    });
}

fn key(site: Site) -> Key {
    (site.base, site.offset)
}

pub(super) fn annotate(bodies: &mut [(u32, Function, Plan)]) -> Roles {
    let mut loads = Vec::new();
    let mut shared = BTreeMap::<Key, Uses>::new();
    // The linker supplies callee-first order. Track each formal through the
    // body like a load, then forward its uses to matching argument slots.
    let mut summaries = Summaries::new();
    for (id, f, p) in bodies.iter_mut() {
        let mut local = Vec::new();
        let inputs = f
            .inputs
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| {
                local.push(LoadUse {
                    read_from: None,
                    through: None,
                    address: None,
                    field: None,
                    uses: Uses::default(),
                });
                if *ty == Type::U32
                    && p.uses[i] != 0
                    && !p
                        .frame
                        .as_ref()
                        .is_some_and(|fr| fr.offset(Value::Slot(i)).is_some())
                {
                    Origin::Load(i)
                } else {
                    Origin::Unknown
                }
            })
            .collect::<Vec<_>>();
        collect(&f.body, p, &inputs, &mut local, &summaries);
        summaries.insert(*id, local.drain(..inputs.len()).map(|x| x.uses).collect());
        loads.append(&mut local);
    }
    for load in &loads {
        if let Some(site) = load.field {
            shared.entry(key(site)).or_default().merge(load.uses);
        }
    }
    let mut roles = Roles::new();
    let mut counts = BTreeMap::new();
    let structure = bodies.first().is_some_and(|(_, _, p)| p.structure);
    for (field, uses) in shared {
        if let Some(role) = uses.predict(structure) {
            *counts.entry((field.0, role)).or_insert(0usize) += 1;
            roles.insert(field, (role, false));
        }
    }
    for (&(base, _), (role, repeated)) in &mut roles {
        *repeated = counts[&(base, *role)] > 1;
    }
    fn apply(
        body: &Block,
        plan: &mut Plan,
        roles: &Roles,
        loads: &mut impl Iterator<Item = LoadUse>,
    ) {
        for site in plan.fields.values_mut() {
            if let Some(&(role, repeated)) = roles.get(&key(*site)) {
                site.role = Some(role);
                site.repeated = repeated;
            }
        }
        for (index, op) in body.ops.iter().enumerate() {
            if let Op::Load { .. } = op {
                let load = loads.next().unwrap();
                if let Op::Load {
                    address,
                    ty: Type::U32,
                } = *op
                    && let Some(direction) = load.through
                    && plan
                        .frame
                        .as_ref()
                        .is_some_and(|frame| frame.argument(address, 4).is_some())
                {
                    plan.argument_roles.insert(index, direction);
                }
                let role = if let Some(site) = load.field {
                    roles.get(&key(site)).map(|&(role, _)| role)
                } else {
                    load.uses.predict(plan.structure)
                };
                if let Some(site) = load.field
                    && site.record.is_some()
                {
                    let record = site.record.unwrap();
                    plan.locals.insert(
                        index,
                        record.fields.iter().find(|f| f.0 == site.offset).unwrap().2,
                    );
                } else if let Some(role) = role {
                    plan.locals.insert(index, role);
                }
            } else if let Some(name) = float_local(*op) {
                plan.locals.insert(index, name);
            }
        }
        views::children(body, plan, |b, p| apply(b, p, roles, loads));
    }
    let mut loads = loads.into_iter();
    for (_, f, p) in bodies {
        apply(&f.body, p, &roles, &mut loads);
    }
    assert!(loads.next().is_none());
    roles
}

/// Reuse roles learned from the same bodies without any symbols. Fields that
/// a shared type joins keep a role only if every access agrees on it.
pub(super) fn carry(
    bodies: &mut [(u32, Function, Plan)],
    learned: &[(u32, Function, Plan)],
) -> Roles {
    fn visit(plan: &mut Plan, from: &Plan, seen: &mut BTreeMap<Key, Option<&'static str>>) {
        plan.argument_roles.clone_from(&from.argument_roles);
        plan.locals.clone_from(&from.locals);
        for (index, site) in &plan.fields {
            let role = from.fields.get(index).and_then(|s| s.role);
            seen.entry(key(*site))
                .and_modify(|r| *r = r.filter(|r| Some(*r) == role))
                .or_insert(role);
        }
        for (child, from) in plan.children.iter_mut().zip(&from.children) {
            visit(child, from, seen);
        }
    }
    fn apply(plan: &mut Plan, roles: &Roles) {
        for site in plan.fields.values_mut() {
            if let Some(&(role, repeated)) = roles.get(&key(*site)) {
                site.role = Some(role);
                site.repeated = repeated;
            }
        }
        for child in &mut plan.children {
            apply(child, roles);
        }
    }
    let mut seen = BTreeMap::new();
    for ((_, _, plan), (_, _, from)) in bodies.iter_mut().zip(learned) {
        visit(plan, from, &mut seen);
    }
    let mut counts = BTreeMap::new();
    for (field, role) in &seen {
        if let Some(role) = role {
            *counts.entry((field.0, *role)).or_insert(0usize) += 1;
        }
    }
    let roles = seen
        .into_iter()
        .filter_map(|(field, role)| Some((field, (role?, counts[&(field.0, role?)] > 1))))
        .collect();
    for (_, _, plan) in bodies {
        apply(plan, &roles);
    }
    roles
}

// Describe the operation even when its enclosing function does too much
// to name. In particular, keep the two roundings in a product then sum.
fn float_local(op: Op) -> Option<&'static str> {
    use Binary::*;
    use Unary::*;
    Some(match op {
        Op::Binary(F32Mul | F32QuietMul | F80Mul, a, b) if a == b => "square",
        Op::Binary(F32Mul | F32QuietMul | F80Mul, ..) => "product",
        Op::Binary(F32Add | F32QuietAdd | F80Add, ..) => "sum",
        Op::Binary(F32Sub | F32QuietSub | F80Sub | F80ReverseSub, ..) => "difference",
        Op::Binary(F32Div | F32QuietDiv | F80Div | F80ReverseDiv, ..) => "quotient",
        Op::Binary(F32ProductToI32, ..) => "rounded_product",
        Op::Unary(F32Sqrt | F32QuietSqrt | F80Sqrt, _) => "root",
        Op::Unary(F32RoundToI32 | F80RoundToI32, _) => "rounded",
        Op::Unary(F32TruncToI32 | F80TruncToI32, _) => "truncated",
        _ => return None,
    })
}

// For output axis i, the two terms must be a[j]*b[k] - a[k]*b[j]
// with (i,j,k) cyclic. Match the access sites, not the instruction order.
// Repeated reads stay separate, even when they use the same address.
fn cross_product(f: &Function, plan: &mut Plan) -> Option<&'static str> {
    use Binary::*;
    use Unary::*;
    use Value::Slot;
    let (Exit::Return(Slot(result))
    | Exit::ReturnWithStack {
        value: Slot(result),
        ..
    }) = f.body.exit
    else {
        return None;
    };
    let mut defs = Vec::new();
    let mut outputs = [None; 3];
    let mut loads = 0;
    for (i, &op) in f.body.ops.iter().enumerate() {
        match op {
            Op::Load { ty: Type::U32, .. } if outputs == [None; 3] => loads += 1,
            Op::Store { value, .. } => {
                let dst = plan.fields.get(&i)?;
                if dst.slot != result
                    || !matches!(dst.offset, 0 | 4 | 8)
                    || outputs[dst.offset as usize / 4].replace(value).is_some()
                {
                    return None;
                }
                continue;
            }
            _ if op.has_effect() => return None,
            _ => {}
        }
        defs.push(i);
    }
    let index = |v| {
        let Slot(slot) = v else { return None };
        defs.get(slot.checked_sub(f.inputs.len())?).copied()
    };
    let op = |v| Some(f.body.ops[index(v)?]);
    let mut bases = [None; 2];
    let mut labels = BTreeMap::new();
    for (axis, out) in outputs.into_iter().enumerate() {
        let (extended, a, b) = match op(out?)? {
            Op::Unary(F80ToF32, v) => match op(v)? {
                Op::Binary(F80Sub, a, b) => (true, a, b),
                Op::Binary(F80ReverseSub, a, b) => (true, b, a),
                _ => return None,
            },
            Op::Binary(F32Sub | F32QuietSub, a, b) => (false, a, b),
            _ => return None,
        };
        let j = (axis + 1) % 3;
        let k = (axis + 2) % 3;
        for (term, expected) in [(a, [j, k]), (b, [k, j])] {
            let (x, y) = match op(term)? {
                Op::Binary(F80Mul, x, y) if extended => (x, y),
                Op::Binary(F32Mul | F32QuietMul, x, y) if !extended => (x, y),
                _ => return None,
            };
            let mut seen = [false; 2];
            for mut v in [x, y] {
                if extended {
                    if let Op::Unary(F80Quiet, raw) = op(v)? {
                        v = raw;
                    }
                    let Op::Unary(F32ToF80, raw) = op(v)? else {
                        return None;
                    };
                    v = raw;
                }
                let i = index(v)?;
                let src = plan.fields.get(&i)?;
                let side = expected.iter().position(|&n| src.offset == n as u32 * 4)?;
                if seen[side] || bases[side].replace(src.slot).is_some_and(|s| s != src.slot) {
                    return None;
                }
                seen[side] = true;
                let names = [["lhs_x", "lhs_y", "lhs_z"], ["rhs_x", "rhs_y", "rhs_z"]];
                labels.insert(i, names[side][expected[side]]);
            }
        }
    }
    if labels.len() != loads || bases[0] == bases[1] {
        return None;
    }
    for (i, label) in labels {
        plan.locals.entry(i).or_insert(label);
    }
    Some("cross_product")
}

// The root must be a register or a load, possibly with constant
// displacement. Do not lose data dependencies through masks or indexing.
fn address_root(f: &Function, mut address: Value) -> Option<Value> {
    use Value::{Literal, Slot};
    loop {
        let Slot(slot) = address else {
            return Some(address);
        };
        let Some(index) = slot.checked_sub(f.inputs.len()) else {
            return Some(address);
        };
        match *f.body.ops.get(index)? {
            Op::Load { .. } => return Some(address),
            Op::Binary(Binary::Add | Binary::Sub, base, Literal(..))
            | Op::Binary(Binary::Add, Literal(..), base) => address = base,
            _ => return None,
        }
    }
}

// A scalar transfer may return either the source or destination pointer.
// Account for every access, including the argument loads.
// The final store is the only slotless operation in accepted sequences.
fn output_leaf(f: &Function, plan: &Plan, result: Value) -> Option<&'static str> {
    use Value::{Literal, Slot};
    if plan.argument_roles.is_empty() {
        return None;
    }
    let role = |v| {
        let Slot(slot) = v else { return None };
        plan.argument_roles
            .get(&slot.checked_sub(f.inputs.len())?)
            .copied()
    };
    let mut effects = f
        .body
        .ops
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, op)| op.has_effect());
    let (_, Op::Store { address, value }) = effects.next_back()? else {
        return None;
    };
    if role(address) != Some(ArgumentRole::Destination)
        || (address != result && role(result) != Some(ArgumentRole::Source))
    {
        return None;
    }
    let destination = address;
    let mut payload = None;
    for (i, op) in effects {
        let Op::Load { address, ty } = op else {
            return None;
        };
        if Slot(f.inputs.len() + i) == destination
            || plan.argument_roles.get(&i) == Some(&ArgumentRole::Source)
        {
            continue;
        }
        // A scalar argument written straight to the output is a setter.
        // Reserve copy names for a separate, non-frame data read.
        let frame = plan.frame.as_ref()?;
        let by_value = frame.argument(address, ty.bits() / 8).is_some();
        if !by_value {
            let base = address_root(f, address)?;
            if base == destination || (result != destination && result != base) {
                return None;
            }
        }
        if (!by_value && frame.offset(address).is_some())
            || value != Slot(f.inputs.len() + i)
            || payload.replace((ty, by_value)).is_some()
        {
            return None;
        }
    }
    if result != destination && !matches!(payload, Some((_, false))) {
        return None;
    }
    match (payload, value) {
        (Some((Type::U8, false)), _) => Some("copy_u8"),
        (Some((Type::U16, false)), _) => Some("copy_u16"),
        (Some((Type::U32, false)), _) => Some("copy_u32"),
        (None, Literal(Type::U8, 0)) => Some("clear_u8"),
        (None, Literal(Type::U16, 0)) => Some("clear_u16"),
        (None, Literal(Type::U32, 0)) => Some("clear_u32"),
        (Some((Type::U8, true)), _) | (None, Literal(Type::U8, _)) => Some("write_u8"),
        (Some((Type::U16, true)), _) | (None, Literal(Type::U16, _)) => Some("write_u16"),
        (Some((Type::U32, true)), _) | (None, Literal(Type::U32, _)) => Some("write_u32"),
        _ => None,
    }
}

// A leaf describes the value exposed by the translated signature. An
// unchanged result register does not establish that the guest did nothing.
fn scalar_leaf(f: &Function, plan: &Plan) -> Option<&'static str> {
    use Value::{Literal, Slot};
    let (Exit::Return(value) | Exit::ReturnWithStack { value, .. }) = f.body.exit else {
        return None;
    };
    if f.body.ops.iter().any(|op| op.has_effect()) {
        return None;
    }
    match value {
        Literal(Type::U32, 0) => Some("return_zero"),
        Literal(Type::U32, _) => Some("return_constant"),
        Slot(i) if i < f.inputs.len() => Some("return_input"),
        Slot(i) => {
            // A partial register update is a mask only when the entire
            // returned value is the masked input.
            let Op::Binary(Binary::And, Slot(x), Literal(Type::U32, mask)) =
                *f.body.ops.get(i - f.inputs.len())?
            else {
                return None;
            };
            if x >= f.inputs.len() || plan.types[x] != Type::U32 || mask == 0 {
                return None;
            }
            Some("mask_u32")
        }
        _ => None,
    }
}

// A predicted field role can describe a getter only when the function
// returns that exact load. Fixed-address transfers need no domain guess.
// Check the whole effect sequence, including unused reads and fences.
fn memory_leaf(f: &Function, plan: &mut Plan) -> Option<&'static str> {
    use Value::{Literal, Slot};
    let (Exit::Return(result) | Exit::ReturnWithStack { value: result, .. }) = f.body.exit else {
        return None;
    };
    if let Some(name) = output_leaf(f, plan, result) {
        return Some(name);
    }
    let mut effects = f
        .body
        .ops
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, op)| op.has_effect());
    let first = effects.next()?;
    let second = effects.next();
    let third = effects.next();
    let input = |v| matches!(v, Slot(i) if i < f.inputs.len());
    // All operations before the final store in these shapes produce a slot.
    let slot = |i| Slot(f.inputs.len() + i);
    let absolute = |v| matches!(v, Literal(Type::U32, _));
    if let Some((_, fourth)) = effects.next() {
        use Binary::*;
        let Op::Store { address, value } = fourth else {
            return None;
        };
        if effects.next().is_some() || !absolute(address) || !(input(result) || result == value) {
            return None;
        }
        let source = |(i, op)| match op {
            Op::Load {
                address,
                ty: Type::U32,
            } if absolute(address) => Some(slot(i)),
            _ => None,
        };
        let reads = [source(first)?, source(second?)?, source(third?)?];
        let operands = |v| {
            let Slot(out) = v else { return None };
            let Op::Binary(op, a, b) = f.body.ops[out.checked_sub(f.inputs.len())?] else {
                return None;
            };
            Some((op, a, b))
        };
        let (outer, x, y) = operands(value)?;
        let (term, other) = if reads.contains(&x) { (y, x) } else { (x, y) };
        let (inner, a, b) = operands(term)?;
        // All three loads must contribute. Do not treat a multiply followed
        // by an add as a fused multiply-add, even for the quiet variants.
        if !reads.iter().all(|v| [a, b, other].contains(v)) {
            return None;
        }
        let (name, labels) = match (outer, inner) {
            (F32Mul | F32QuietMul, F32Sub | F32QuietSub) => {
                ("store_f32_scaled_difference", ["lhs", "rhs", "scale"])
            }
            (F32Mul | F32QuietMul, F32Add | F32QuietAdd) => {
                ("store_f32_scaled_sum", ["lhs", "rhs", "scale"])
            }
            (F32Mul | F32QuietMul, F32Mul | F32QuietMul) => {
                ("store_f32_product", ["factor_a", "factor_b", "factor_c"])
            }
            (F32Add | F32QuietAdd, F32Mul | F32QuietMul) => {
                ("store_f32_product_plus_term", ["lhs", "rhs", "term"])
            }
            (F32Sub | F32QuietSub, F32Mul | F32QuietMul) => {
                let name = if x == term {
                    "store_f32_product_minus_term"
                } else {
                    "store_f32_term_minus_product"
                };
                (name, ["lhs", "rhs", "term"])
            }
            _ => return None,
        };
        // Name the operands by their use, even when the loads interleave.
        // Leave the expression tree, rounding and access order untouched.
        for (v, label) in [a, b, other].into_iter().zip(labels) {
            let Slot(id) = v else { unreachable!() };
            plan.locals.entry(id - f.inputs.len()).or_insert(label);
        }
        return Some(name);
    }
    match (first, second, third) {
        (
            (base, Op::Load { ty: Type::U32, .. }),
            Some((i, Op::Load { ty: Type::U32, .. })),
            None,
        ) if result == slot(i) && plan.argument_roles.get(&base) == Some(&ArgumentRole::Source) => {
            Some("read_u32")
        }
        (
            (i, Op::Load { ty: Type::U32, .. }),
            Some((
                j,
                Op::Load {
                    address,
                    ty: Type::U32,
                },
            )),
            None,
        ) if result == slot(j) && address_root(f, address) == Some(slot(i)) => {
            Some("read_indirect_u32")
        }
        ((i, Op::Load { address, ty }), None, None) if result == slot(i) => {
            if absolute(address) && ty == Type::U32 {
                return Some("read_u32");
            }
            let generic = || {
                if plan
                    .frame
                    .as_ref()
                    .is_some_and(|frame| frame.offset(address).is_some())
                    || !input(address_root(f, address)?)
                {
                    return None;
                }
                match ty {
                    Type::U8 => Some("read_u8"),
                    Type::U16 => Some("read_u16"),
                    Type::U32 => Some("read_u32"),
                    _ => None,
                }
            };
            let Some(field) = plan.fields.get(&i) else {
                return generic();
            };
            if field.record.is_some() || field.repeated {
                return None;
            }
            let Some(role) = field.role else {
                return generic();
            };
            match role {
                "pointer" => Some("read_pointer"),
                "index" => Some("read_index"),
                "flags" => Some("read_flags"),
                "tag" => Some("read_tag"),
                "counter" => Some("read_counter"),
                "shift" => Some("read_shift"),
                "limit" => Some("read_limit"),
                "callback" => Some("read_callback"),
                _ => None,
            }
        }
        ((_, Op::Store { address, value }), None, None)
            if (input(result) || result == value)
                && (absolute(address)
                    || (input(address_root(f, address)?)
                        && plan
                            .frame
                            .as_ref()
                            .is_none_or(|frame| frame.offset(address).is_none())
                        && !plan.fields.contains_key(&first.0))) =>
        {
            match value {
                Literal(Type::U32, 0) => Some("clear_u32"),
                Literal(Type::U32, _) => Some("write_u32"),
                Slot(id) if input(value) && plan.types[id] == Type::U32 => Some("write_u32"),
                _ => None,
            }
        }
        (
            (
                i,
                Op::Load {
                    address: from,
                    ty: Type::U32,
                },
            ),
            Some((_, Op::Store { address: to, value })),
            None,
        ) if absolute(from)
            && absolute(to)
            && from != to
            && value == slot(i)
            && (input(result) || result == value) =>
        {
            Some("copy_u32")
        }
        (
            (
                i,
                Op::Load {
                    address: a,
                    ty: Type::U32,
                },
            ),
            Some((
                j,
                Op::Load {
                    address: b,
                    ty: Type::U32,
                },
            )),
            Some((
                _,
                Op::Store {
                    address,
                    value: Slot(out),
                },
            )),
        ) if absolute(a)
            && absolute(b)
            && absolute(address)
            && (input(result) || result == Slot(out)) =>
        {
            let Op::Binary(op, lhs, rhs) = f.body.ops[out.checked_sub(f.inputs.len())?] else {
                return None;
            };
            if (lhs, rhs) != (slot(i), slot(j)) && (lhs, rhs) != (slot(j), slot(i)) {
                return None;
            }
            use Binary::*;
            match op {
                F32Add | F32QuietAdd => Some("store_f32_sum"),
                F32Sub | F32QuietSub => Some("store_f32_difference"),
                F32Mul | F32QuietMul => Some("store_f32_product"),
                F32Div | F32QuietDiv => Some("store_f32_quotient"),
                _ => None,
            }
        }
        _ => None,
    }
}

// Summarise known effects. These templates keep the guest
// address in the symbol and leave arbitrary or mixed calls unnamed.
pub(super) fn function(
    function: &Function,
    plan: &mut Plan,
    defs: &BTreeMap<u32, link::Signature>,
) -> &'static str {
    #[derive(Default)]
    struct Effects {
        reads: usize,
        writes: usize,
        constants: usize,
        unknown: bool,
        counter: bool,
        flags: bool,
    }
    fn visit(b: &Block, p: &mut Plan, defs: &BTreeMap<u32, link::Signature>, e: &mut Effects) {
        if let Some(link) = &mut p.link {
            let callee = &defs[&link.target];
            link.symbol.clone_from(&callee.symbol);
            link.nominal.clone_from(&callee.nominal);
        }
        for (i, &op) in b.ops.iter().enumerate() {
            let (Op::Load { address, .. } | Op::Store { address, .. }) = op else {
                continue;
            };
            if p.frame
                .as_ref()
                .is_some_and(|fr| fr.offset(address).is_some())
            {
                continue;
            }
            let Some(site) = p.fields.get(&i) else {
                e.unknown = true;
                continue;
            };
            if let Op::Store { value, .. } = op {
                e.writes += 1;
                e.constants += usize::from(matches!(value, Value::Literal(..)));
                e.counter |= site.role == Some("counter");
                e.flags |= site.role == Some("flags");
            } else {
                e.reads += 1;
            }
        }
        views::children(b, p, |b, p| visit(b, p, defs, e));
    }
    if let Some(transform) = &plan.transform {
        return transform.name;
    }
    let mut e = Effects::default();
    visit(&function.body, plan, defs, &mut e);
    // Both models can abstain. A descriptive name for a numeric function
    // needs an independent check of its result over the entire input domain.
    if !plan.calls
        && !plan.writes
        && let Some(summary) = interval::recognise(&function.body, plan)
        && let Some(hint) = concepts::predict(function)
    {
        use interval::Operation::*;
        match (hint, summary.op) {
            (Concept::Contains, Contains(..)) => return "in_range",
            (Concept::Min, Min(_) | MinOf(_)) => return "min",
            (Concept::Max, Max(_) | MaxOf(_)) => return "max",
            (Concept::Clamp, Clamp(..)) => return "clamp",
            _ => {}
        }
    }
    if let Some(name) = scalar_leaf(function, plan) {
        return name;
    }
    if let Some(name) = memory_leaf(function, plan) {
        return name;
    }
    if e.writes == 3
        && (6..=12).contains(&e.reads)
        && let Some(name) = cross_product(function, plan)
    {
        return name;
    }
    if plan.calls || e.unknown {
        return "sub";
    }
    match (e.reads, e.writes) {
        (_, 1) if e.counter => "update_counter",
        (_, 1) if e.flags => "update_flags",
        (_, n) if n >= 2 && e.constants == n => "set_fields",
        (_, n) if n >= 2 => "write_fields",
        (n, 0) if n >= 2 && !plan.writes => "read_fields",
        _ => "sub",
    }
}
