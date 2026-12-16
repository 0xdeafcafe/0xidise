//! Role suggestions run after validation, linking and field recovery. They can
//! select identifier stems only. The model never receives source identifiers,
//! absolute addresses or project data.
use super::{
    validate::Plan,
    views::{self, Base, Site},
    *,
};
use crate::mlp::{Mlp, generator};
use std::collections::BTreeMap;
use std::sync::OnceLock;

type Key = (Base, u32);
type Roles = BTreeMap<Key, &'static str>;

// Binary observations about uses of a loaded value. The same observations
// can be pooled across all loads from a shared field.
#[derive(Clone, Copy)]
enum Feature {
    Deref,
    Displaced,
    Scaled,
    Indexed,
    BitTest,
    BitChange,
    Compared,
    Alternatives,
    Increment,
    Decrement,
    StoredBack,
    ShiftAmount,
    UpperBound,
    IndirectCall,
    ZeroTest,
    Narrow,
    Passed,
    Stored,
}
use Feature::*;
const INPUTS: usize = Stored as usize + 1;
const LABELS: [&str; 9] = [
    "", "pointer", "index", "flags", "tag", "counter", "shift", "limit", "callback",
];
type Model = Mlp<INPUTS, { LABELS.len() }>;

#[derive(Default, Clone, Copy)]
struct Uses {
    bits: [f32; INPUTS],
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

    fn predict(&self) -> Option<&'static str> {
        static MODEL: OnceLock<Model> = OnceLock::new();
        let (_, logits) = MODEL.get_or_init(train).forward(&self.bits);
        let best = (0..LABELS.len()).max_by(|&a, &b| logits[a].total_cmp(&logits[b]))?;
        let score = 1. / logits.iter().map(|x| (x - logits[best]).exp()).sum::<f32>();
        // A softmax score is a selection threshold, not calibrated accuracy.
        (best != 0 && score >= 0.85).then_some(LABELS[best])
    }
}

// Hand-labelled use patterns with random incidental uses. Negative rows
// cover common near misses, e.g. x + 1 passed elsewhere is not a counter.
fn train() -> Model {
    let families: &[&[&[Feature]]] = &[
        &[
            &[],
            &[Compared],
            &[Increment],
            &[Decrement],
            &[StoredBack],
            &[Scaled],
            &[Indexed],
            &[Compared, ZeroTest],
        ],
        &[&[Deref], &[Displaced], &[Deref, Displaced]],
        &[&[Scaled, Indexed]],
        &[
            &[BitTest],
            &[BitChange],
            &[BitTest, BitChange],
            &[BitChange, StoredBack],
        ],
        &[&[Compared, Alternatives]],
        &[
            &[Increment, StoredBack],
            &[Decrement, StoredBack],
            &[Increment, Decrement, StoredBack],
        ],
        &[&[ShiftAmount]],
        &[&[UpperBound]],
        &[&[IndirectCall]],
    ];
    let mut random = generator(0x75b1_0da3);
    let mut net = Model::new(&mut random);
    for step in 0..32_000 {
        let label = if step % 4 == 0 {
            0
        } else {
            random() as usize % families.len()
        };
        let rows = families[label];
        let mut sample = Uses::default();
        for &feature in rows[random() as usize % rows.len()] {
            sample.mark(feature);
        }
        // Train the unknown class on conflicting evidence from two roles.
        if label == 0 && random().is_multiple_of(2) {
            let a = 1 + random() as usize % (LABELS.len() - 1);
            let b = 1 + (a + random() as usize % (LABELS.len() - 2)) % (LABELS.len() - 1);
            for family in [families[a], families[b]] {
                for &feature in family[random() as usize % family.len()] {
                    sample.mark(feature);
                }
            }
        }
        for feature in [ZeroTest, Narrow, Passed, Stored, Compared] {
            if random().is_multiple_of(3) {
                sample.mark(feature);
            }
        }
        net.update(&sample.bits, label);
    }
    net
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
}

struct LoadUse {
    address: Value,
    field: Option<Site>,
    uses: Uses,
}

impl LoadUse {
    fn same_address(&self, address: Value, field: Option<Site>) -> bool {
        self.address == address
            || matches!((self.field,field), (Some(a),Some(b))
            if a.slot == b.slot && a.offset == b.offset && a.base == b.base)
    }
}

fn address_use(loads: &mut [LoadUse], origin: Origin) {
    match origin {
        Origin::Load(i) => loads[i].uses.mark(Deref),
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
    let Load(i) = origin else { return Unknown };
    let features = &mut loads[i].uses;
    match op {
        Eq | Ne => features.compare(n),
        And if n.is_power_of_two() => features.mark(BitTest),
        Or | Xor if n.is_power_of_two() => return Bits(i),
        And if (ty.mask() ^ n).is_power_of_two() => return Bits(i),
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

fn collect(body: &Block, plan: &mut Plan, outer: &[Origin], loads: &mut Vec<LoadUse>) {
    use Origin::*;
    let mut scope = outer.to_vec();
    let get = |v, scope: &[Origin]| match v {
        Value::Slot(i) => scope[i],
        _ => Unknown,
    };
    for (index, &op) in body.ops.iter().enumerate() {
        if !op.touches_memory() && plan.uses[scope.len()] == 0 {
            scope.push(Unknown);
            continue;
        }
        let field = plan.fields.get(&index).copied();
        // View recovery can eliminate the arithmetic producing the original
        // address slot. Use the surviving base for displaced field accesses.
        let observe_address = |loads: &mut [LoadUse], address| {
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
        let result = match op {
            Op::Load { address, ty } => {
                observe_address(loads, address);
                let mut uses = Uses::default();
                if ty != Type::U32 {
                    uses.mark(Narrow);
                }
                loads.push(LoadUse {
                    address,
                    field,
                    uses,
                });
                Load(loads.len() - 1)
            }
            Op::Store { address, value } => {
                observe_address(loads, address);
                match get(value, &scope) {
                    Load(i) => loads[i].uses.mark(Stored),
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
        for &arg in arguments {
            if let Load(i) = get(arg, &scope) {
                loads[i].uses.mark(Passed);
            }
        }
    }
    scope.extend(body.exit.call_results().iter().map(|_| Unknown));
    views::children(body, plan, |b, p| collect(b, p, &scope, loads));
}

fn key(site: Site) -> Key {
    (site.base, site.offset)
}

pub(super) fn annotate(bodies: &mut [(u32, Function, Plan)]) -> Roles {
    let mut loads = Vec::new();
    let mut shared = BTreeMap::<Key, Uses>::new();
    for (_, f, p) in bodies.iter_mut() {
        collect(
            &f.body,
            p,
            &vec![Origin::Unknown; f.inputs.len()],
            &mut loads,
        );
    }
    for load in &loads {
        if let Some(site) = load.field {
            shared.entry(key(site)).or_default().merge(load.uses);
        }
    }
    let roles: Roles = shared
        .into_iter()
        .filter_map(|(k, f)| Some((k, f.predict()?)))
        .collect();
    fn apply(
        body: &Block,
        plan: &mut Plan,
        roles: &Roles,
        loads: &mut impl Iterator<Item = LoadUse>,
    ) {
        for site in plan.fields.values_mut() {
            site.role = roles.get(&key(*site)).copied();
        }
        for (index, op) in body.ops.iter().enumerate() {
            if let Op::Load { .. } = op {
                let load = loads.next().unwrap();
                let role = if let Some(site) = load.field {
                    roles.get(&key(site)).copied()
                } else {
                    load.uses.predict()
                };
                if let Some(role) = role {
                    plan.locals.insert(index, role);
                }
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

// Summarise only known field effects. These templates keep the guest
// address in the symbol and leave arbitrary or mixed calls unnamed.
pub(super) fn function(
    body: &Block,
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
            link.prefix = defs[&link.target].prefix;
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
    let mut e = Effects::default();
    visit(body, plan, defs, &mut e);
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
