//! Recover the value of a decision before assembling the guest ABI return.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReloadSource {
    Local { base: usize, depth: u32 },
    Guest(Value),
}

#[derive(PartialEq, Eq)]
struct Reload {
    source: ReloadSource,
    fields: Vec<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckKind {
    Frame(Value),
    Target(u32),
}

impl CheckKind {
    fn binding(self) -> &'static str {
        match self {
            Self::Frame(_) => "return_stack",
            Self::Target(_) => "jump_target",
        }
    }

    fn emit(self, actual: &str, scope: &[Option<Expr>], indent: &str, out: &mut String) {
        let (expected, error) = match self {
            Self::Frame(expected) => (resolve(expected, scope).text, "FrameError"),
            Self::Target(expected) => (format!("{expected:#010x}u32"), "TargetError"),
        };
        guard_error(actual, &expected, error, indent, out);
    }
}

struct Check {
    actual: Value,
    kind: CheckKind,
}

struct ReturnCheck {
    shared_actual: Option<Value>,
    kind: CheckKind,
}

#[derive(Default)]
struct Cleanup {
    // Collected from the return backwards.
    checks: Vec<(usize, Check)>,
    reads: Vec<(usize, Reload)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Shared(Value),
    UpperBytes(Value, Type),
}

impl Word {
    fn emit(self, scope: &[Option<Expr>]) -> String {
        match self {
            Self::Shared(value) => resolve(value, scope).atom(),
            Self::UpperBytes(value, low) => {
                format!("({} & !{:#x}u32)", resolve(value, scope).atom(), low.mask())
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Field {
    Shared(Value),
    Reload(usize),
    Selected(Type),
    Packed(Word, Type),
}

#[derive(Clone, Copy)]
struct Site<'a> {
    plan: &'a Plan,
    slot: usize,
}

impl Site<'_> {
    fn key(self) -> (*const Plan, usize) {
        (std::ptr::from_ref(self.plan), self.slot)
    }
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    op: Op,
    site: Site<'a>,
}

#[derive(Clone, Copy)]
struct Packed<'a> {
    word: Word,
    low: Value,
    merge: Option<Site<'a>>,
    widening: Option<Site<'a>>,
}

fn append_defs<'a>(defs: &mut Vec<Option<Definition<'a>>>, body: &Block, plan: &'a Plan) {
    let start = defs.len();
    defs.extend(
        body.ops
            .iter()
            .copied()
            .filter(|op| op.produces_value())
            .enumerate()
            .map(|(i, op)| {
                Some(Definition {
                    op,
                    site: Site {
                        plan,
                        slot: start + i,
                    },
                })
            }),
    );
}

struct Path<'a> {
    plan: &'a Plan,
    block: &'a Block,
    values: &'a [Value],
    cleanup: Cleanup,
    words: Vec<Option<Packed<'a>>>,
}

pub(super) struct Arm {
    values: Vec<(Value, Type)>,
    pub(super) cleanup_start: Option<usize>,
    pub(super) dead: Vec<usize>,
}

pub(super) struct Breaks<'a> {
    pub condition: String,
    pub value: String,
    pub next: &'a Block,
    pub plan: &'a Plan,
    pub slots: usize,
}

pub(super) struct Epilogue<'a> {
    arms: Vec<(&'a Plan, Arm)>,
    fields: Vec<Field>,
    reloads: Vec<Reload>,
    checks: Vec<ReturnCheck>,
    elided: Vec<Site<'a>>,
}

fn parts<'a>(
    value: Value,
    defs: &[Option<Definition<'a>>],
    types: &[Type],
    shared: usize,
    leaf_start: usize,
) -> Option<Packed<'a>> {
    let definition = |value| match value {
        Value::Slot(i) => defs[i],
        Value::Literal(..) => None,
    };
    let def = |value| definition(value).map(|d| d.op);
    let available = |v| !matches!(v, Value::Slot(i) if i >= shared);
    let base = |v| {
        if available(v) {
            return Some(Word::Shared(v));
        }
        // Only peel arm-local operations. The enclosing scope may still
        // need its own binding, and a sibling's slots have different owners.
        let Value::Slot(i) = v else { return None };
        if i < leaf_start {
            return None;
        }
        let Op::Binary(Binary::And, a, b) = def(v)? else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(value, mask)| {
            [Type::U8, Type::U16]
                .into_iter()
                .find(|ty| available(value) && mask == Value::from(!(ty.mask() as u32)))
                .map(|ty| Word::UpperBytes(value, ty))
        })
    };
    let narrow = |v| match v {
        Value::Literal(Type::U32, 0..=65535) => Some((v, None)),
        _ => match def(v)? {
            Op::Cast(Cast::ZeroExtend, Value::Slot(i), Type::U32)
                if matches!(types[i], Type::U16 | Type::U8 | Type::Bool) =>
            {
                Some((Value::Slot(i), Some(definition(v)?.site)))
            }
            _ => None,
        },
    };
    if let Some(Definition {
        op: Op::Binary(Binary::Or, a, b),
        site,
    }) = definition(value)
    {
        for (word, low) in [(a, b), (b, a)] {
            if site.slot < shared && !matches!(low, Value::Literal(..)) {
                continue;
            }
            if let (Some(word), Some((low, widening))) = (base(word), narrow(low)) {
                return Some(Packed {
                    word,
                    low,
                    merge: Some(site),
                    widening,
                });
            }
        }
    }
    Some(Packed {
        word: base(value)?,
        low: 0u32.into(),
        merge: None,
        widening: None,
    })
}

fn suffix(body: &Block, plan: &Plan, values: &[Value], shared: usize) -> Cleanup {
    let mut cleanup = Cleanup::default();
    let ready = |v| !matches!(v, Value::Slot(i) if i >= shared);
    let mut slot = plan.types.len();
    for (index, &op) in body.ops.iter().enumerate().rev() {
        slot -= usize::from(op.produces_value());
        if !op.has_effect() {
            continue;
        }
        let check = match op {
            Op::CheckFrame { actual, expected } if ready(expected) => Some(Check {
                actual,
                kind: CheckKind::Frame(expected),
            }),
            Op::CheckTarget { actual, expected } => Some(Check {
                actual,
                kind: CheckKind::Target(expected),
            }),
            _ => None,
        };
        if cleanup.reads.is_empty()
            && let Some(check) = check
        {
            cleanup.checks.push((index, check));
            continue;
        }
        let Op::Load {
            address,
            ty: Type::U32,
        } = op
        else {
            break;
        };
        if plan.fields.contains_key(&index)
            || plan.lookups.contains_key(&index)
            || plan.transfer.is_some()
            || !plan.steps.is_empty()
        {
            break;
        }
        let source =
            if let Some((base, depth)) = plan.frame.as_ref().and_then(|f| f.word_local(address)) {
                if base >= shared {
                    break;
                }
                ReloadSource::Local { base, depth }
            } else {
                // Matching arm-local slot numbers do not imply matching addresses.
                // Keep argument and table accesses with their specialized emitters.
                if !ready(address)
                    || plan
                        .frame
                        .as_ref()
                        .is_some_and(|f| f.word_argument(address).is_some())
                    || plan
                        .lookups
                        .values()
                        .any(|l| l.hidden.contains(&slot) || l.saved == Some(Value::Slot(slot)))
                {
                    break;
                }
                ReloadSource::Guest(address)
            };
        let fields: Vec<_> = values
            .iter()
            .enumerate()
            .filter_map(|(i, v)| (*v == Value::Slot(slot)).then_some(i))
            .collect();
        // These words may only be forwarded directly, or discarded. In
        // particular a read used in an address cannot move past that use.
        if plan.uses[slot] != fields.len() {
            break;
        }
        cleanup.reads.push((index, Reload { source, fields }));
    }
    cleanup
}

fn trace<'a>(
    body: &'a Block,
    plan: &'a Plan,
    defs: &mut Vec<Option<Definition<'a>>>,
    shared: usize,
    looping: bool,
    paths: &mut Vec<Path<'a>>,
    fuel: &mut usize,
) -> Option<()> {
    *fuel = fuel.checked_sub(1)?;
    let start = defs.len();
    append_defs(defs, body, plan);
    match &body.exit {
        Exit::Branch { yes, no, .. } => {
            trace(yes, &plan.children[0], defs, shared, looping, paths, fuel)?;
            trace(no, &plan.children[1], defs, shared, looping, paths, fuel)?;
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } | Exit::Join { next, .. } => {
            // Call results and yielded values have their own slots.
            // Effects in the call or the join stay before this continuation.
            defs.resize(defs.len() + body.exit.child_slots(), None);
            trace(
                next,
                plan.children.last()?,
                defs,
                shared,
                looping,
                paths,
                fuel,
            )?;
        }
        Exit::Continue(_) if looping => {}
        exit => {
            let values = match exit {
                Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                    std::slice::from_ref(value)
                }
                Exit::ReturnMany { values, .. } => values,
                _ => return None,
            };
            let words = values
                .iter()
                .zip(&plan.outputs)
                .map(|(&v, &ty)| {
                    if ty == Type::U32 && plan.steps.is_empty() && plan.transfer.is_none() {
                        parts(v, defs, &plan.types, shared, start)
                    } else {
                        None
                    }
                })
                .collect();
            paths.push(Path {
                plan,
                block: body,
                values,
                cleanup: suffix(body, plan, values, shared),
                words,
            });
        }
    }
    defs.truncate(start);
    Some(())
}

// Reclaim only now-dead, pure arm temporaries. Use counts still account for
// all original effects. The leaf has no calls, joins, or descendant uses.
fn dead(path: &Path<'_>, selected: &[(Value, Type)]) -> Vec<usize> {
    let mut uses = path.plan.uses.clone();
    for &(value, _) in selected {
        if let Value::Slot(i) = value {
            uses[i] += 1;
        }
    }
    for &value in path.values {
        if let Value::Slot(i) = value {
            uses[i] -= 1;
        }
    }
    let mut slot = path.plan.types.len();
    let mut dead = Vec::new();
    for &op in path.block.ops.iter().rev() {
        slot -= usize::from(op.produces_value());
        if op.has_effect() || uses[slot] != 0 || path.plan.uses[slot] == 0 {
            continue;
        }
        dead.push(slot);
        let mut remove_use = |v| {
            if let Value::Slot(i) = v {
                uses[i] -= 1;
            }
        };
        match op {
            Op::Unary(_, v) | Op::Cast(_, v, _) => remove_use(v),
            Op::Binary(_, a, b) => {
                remove_use(a);
                remove_use(b);
            }
            Op::Select { condition, yes, no } => {
                remove_use(condition);
                remove_use(yes);
                remove_use(no);
            }
            _ => unreachable!(),
        }
    }
    dead
}

// Count removed uses at the actual definition, not at a sibling slot
// with the same index. Each eliminated OR removes one use of its widening.
fn unused_packs<'a>(root: &Plan, paths: &[Path<'a>], fields: &[Field]) -> Vec<Site<'a>> {
    let mut merges = std::collections::BTreeMap::<_, (Site<'a>, Option<Site<'a>>, usize)>::new();
    for path in paths {
        for (&field, packed) in fields.iter().zip(&path.words) {
            if matches!(field, Field::Packed(..))
                && let Some(Packed {
                    merge: Some(site),
                    widening,
                    ..
                }) = *packed
            {
                merges.entry(site.key()).or_insert((site, widening, 0)).2 += 1;
            }
        }
    }
    let used_at_boundary =
        |site: Site<'_>| {
            std::ptr::eq(site.plan, root) && fields.iter().any(|f| matches!(f,
            Field::Packed(Word::Shared(Value::Slot(i)) | Word::UpperBytes(Value::Slot(i), _), _)
                if *i == site.slot
        ))
        };
    let mut elided = Vec::new();
    let mut widenings = std::collections::BTreeMap::<_, (Site<'a>, usize)>::new();
    for (site, widening, count) in merges.into_values() {
        if site.plan.uses[site.slot] != count || used_at_boundary(site) {
            continue;
        }
        elided.push(site);
        if let Some(site) = widening {
            widenings.entry(site.key()).or_insert((site, 0)).1 += 1;
        }
    }
    elided.extend(widenings.into_values().filter_map(|(site, count)| {
        (site.plan.uses[site.slot] == count && !used_at_boundary(site)).then_some(site)
    }));
    elided
}

impl<'a> Epilogue<'a> {
    pub(super) fn find(
        body: &'a Block,
        plan: &'a Plan,
        start: usize,
        access: &Access,
    ) -> Option<Self> {
        if !plan.structure {
            return None;
        }
        let shared = plan.types.len();
        let mut defs = vec![None; start];
        append_defs(&mut defs, body, plan);
        let mut paths = Vec::new();
        let mut fuel = 128;
        match &body.exit {
            Exit::Branch { yes, no, .. } => {
                trace(
                    yes,
                    &plan.children[0],
                    &mut defs,
                    shared,
                    false,
                    &mut paths,
                    &mut fuel,
                )?;
                trace(
                    no,
                    &plan.children[1],
                    &mut defs,
                    shared,
                    false,
                    &mut paths,
                    &mut fuel,
                )?;
            }
            Exit::Loop { initial, body } => {
                defs.resize(shared + initial.len(), None);
                trace(
                    body,
                    &plan.children[0],
                    &mut defs,
                    shared,
                    true,
                    &mut paths,
                    &mut fuel,
                )?;
            }
            _ => return None,
        }
        if paths.len() < 2 {
            return None;
        }
        let first = &paths[0];
        let checks = paths[1..]
            .iter()
            .fold(first.cleanup.checks.len(), |count, path| {
                first.cleanup.checks[..count]
                    .iter()
                    .zip(&path.cleanup.checks)
                    .take_while(|((_, first), (_, other))| first.kind == other.kind)
                    .count()
            });
        // Reads can move with the checks they precede only if every
        // intervening check is also part of the shared suffix.
        let count = if matches!(access, Access::Memory(_))
            && paths.iter().all(|p| p.cleanup.checks.len() == checks)
        {
            paths[1..]
                .iter()
                .fold(first.cleanup.reads.len(), |count, path| {
                    first.cleanup.reads[..count]
                        .iter()
                        .zip(&path.cleanup.reads)
                        .take_while(|((_, first), (_, other))| first == other)
                        .count()
                })
        } else {
            0
        };
        let mut fields: Vec<_> = plan.outputs.iter().copied().map(Field::Selected).collect();
        for (i, (_, reload)) in first.cleanup.reads[..count].iter().rev().enumerate() {
            for &field in &reload.fields {
                fields[field] = Field::Reload(i);
            }
        }
        for (i, field) in fields.iter_mut().enumerate() {
            let v = first.values[i];
            if matches!(field, Field::Reload(_)) {
                continue;
            }
            if !matches!(v, Value::Slot(n) if n >= shared) && paths.iter().all(|p| p.values[i] == v)
            {
                *field = Field::Shared(v);
            } else if let Some(packed) = first.words[i]
                && paths
                    .iter()
                    .all(|p| p.words[i].is_some_and(|value| value.word == packed.word))
            {
                // Widen each arm to the smallest type that fits every low part.
                let ty = paths
                    .iter()
                    .map(|p| match p.words[i].unwrap().low {
                        Value::Literal(_, 0 | 1) => Type::Bool,
                        Value::Literal(_, 0..=255) => Type::U8,
                        Value::Literal(..) => Type::U16,
                        Value::Slot(n) => p.plan.types[n],
                    })
                    .max_by_key(|ty| ty.bits())
                    .unwrap();
                *field = Field::Packed(packed.word, ty);
            }
        }
        // Keep the existing guard, predicate and match recovery when there
        // is neither a restore sequence nor a packed return to separate.
        if count == 0 && checks == 0 && !fields.iter().any(|f| matches!(f, Field::Packed(..))) {
            return None;
        }
        let return_checks: Vec<_> = (0..checks)
            .rev()
            .map(|i| {
                let check = &first.cleanup.checks[i].1;
                let shared_actual = (!matches!(check.actual, Value::Slot(slot) if slot >= shared)
                    && paths
                        .iter()
                        .all(|p| p.cleanup.checks[i].1.actual == check.actual))
                .then_some(check.actual);
                ReturnCheck {
                    shared_actual,
                    kind: check.kind,
                }
            })
            .collect();

        let elided = unused_packs(plan, &paths, &fields);
        let arms = paths
            .iter()
            .map(|p| {
                let mut values: Vec<_> = fields
                    .iter()
                    .enumerate()
                    .filter_map(|(i, f)| match *f {
                        Field::Selected(ty) => Some((p.values[i], ty)),
                        Field::Packed(_, ty) => {
                            let low = match p.words[i].unwrap().low {
                                Value::Literal(_, n) => Value::Literal(ty, n),
                                slot => slot,
                            };
                            Some((low, ty))
                        }
                        _ => None,
                    })
                    .collect();
                values.extend(return_checks.iter().enumerate().filter_map(|(i, check)| {
                    check
                        .shared_actual
                        .is_none()
                        .then(|| (p.cleanup.checks[checks - 1 - i].1.actual, Type::U32))
                }));
                (
                    p.plan,
                    Arm {
                        dead: dead(p, &values),
                        values,
                        cleanup_start: count
                            .checked_sub(1)
                            .map(|i| p.cleanup.reads[i].0)
                            .or_else(|| checks.checked_sub(1).map(|i| p.cleanup.checks[i].0)),
                    },
                )
            })
            .collect();
        let cleanup = paths.into_iter().next()?.cleanup;
        let reloads = cleanup
            .reads
            .into_iter()
            .take(count)
            .rev()
            .map(|(_, r)| r)
            .collect();
        Some(Self {
            arms,
            fields,
            reloads,
            checks: return_checks,
            elided,
        })
    }

    pub(super) fn elided<'b>(&'b self, plan: &'b Plan) -> impl Iterator<Item = usize> + 'b {
        self.elided
            .iter()
            .filter_map(move |site| std::ptr::eq(site.plan, plan).then_some(site.slot))
    }

    pub(super) fn arm(&self, plan: &Plan) -> Option<&Arm> {
        self.arms
            .iter()
            .find(|(key, _)| std::ptr::eq(*key, plan))
            .map(|(_, arm)| arm)
    }

    pub(super) fn forwards_call_result(
        &self,
        next: &Block,
        plan: &Plan,
        result: usize,
        ty: Type,
    ) -> bool {
        self.arm(plan).is_some_and(|arm| {
            arm.values == [(Value::Slot(result), ty)]
                && !next.ops[..arm.cleanup_start.unwrap_or(next.ops.len())]
                    .iter()
                    .any(|op| op.has_effect())
        })
    }

    pub(super) fn breaks<'b>(
        &self,
        body: &'b Block,
        plan: &'b Plan,
        scope: &[Option<Expr>],
        access: &Access,
        indent: &str,
    ) -> Option<Breaks<'b>> {
        let mut next = body;
        let mut next_plan = plan;
        let mut slots = scope.to_vec();
        let mut terms = Vec::new();
        let mut common = None;
        while let Exit::Branch { condition, yes, no } = &next.exit {
            let arms = [
                (yes.as_ref(), &next_plan.children[0]),
                (no.as_ref(), &next_plan.children[1]),
            ];
            let hit = arms.iter().enumerate().find_map(|(i, &(body, plan))| {
                let arm = self.arm(plan)?;
                (arm.is_decision_leaf(body, scope.len())
                    && common.is_none_or(|old| old == &arm.values))
                .then_some((i, arm))
            });
            let Some((i, arm)) = hit else { break };
            let test = if terms.is_empty() {
                resolve(*condition, scope)
            } else {
                let Some(test) = structured::test(
                    next,
                    next_plan,
                    *condition,
                    &slots,
                    access,
                    &format!("{indent}    "),
                ) else {
                    break;
                };
                test
            };
            terms.push((test, i == 0));
            common = Some(&arm.values);
            slots.resize(next_plan.types.len(), None);
            (next, next_plan) = arms[1 - i];
        }
        if terms.len() < 2 {
            return None;
        }
        let fields = common?
            .iter()
            .map(|&(v, ty)| selected_value(v, ty, scope))
            .collect::<Vec<_>>();
        Some(Breaks {
            condition: structured::guard_expression(terms, true, indent),
            value: tuple(&fields),
            next,
            plan: next_plan,
            slots: slots.len(),
        })
    }

    pub(super) fn predicate(
        &self,
        body: &Block,
        plan: &Plan,
        scope: &[Option<Expr>],
        access: &Access,
        indent: &str,
        binding: Option<&str>,
        out: &mut String,
    ) -> bool {
        let Some((terms, common, other)) =
            structured::guard_chain(body, plan, scope, access, indent, |body, plan| {
                let arm = self.arm(plan)?;
                arm.is_decision_leaf(body, scope.len())
                    .then_some(&arm.values)
            })
        else {
            return false;
        };
        let mut differences = common
            .iter()
            .zip(other)
            .enumerate()
            .filter(|&(_, (a, b))| a != b);
        let Some((index, (&(Value::Literal(ty, hit), _), &(Value::Literal(other_ty, miss), _)))) =
            differences.next()
        else {
            return false;
        };
        if ty != other_ty
            || !matches!(ty, Type::Bool | Type::U32)
            || !matches!((hit, miss), (0, 1) | (1, 0))
            || differences.next().is_some()
            || (binding.is_some() && common.len() != 1)
        {
            return false;
        }
        let check = structured::guard_expression(terms, hit != 0, indent);
        let check = if ty == Type::Bool {
            check
        } else {
            format!("u32::from({check})")
        };
        if let Some(binding) = binding {
            writeln!(out, "{indent}{binding}{check};").unwrap();
        } else if common.len() == 1 {
            writeln!(out, "{indent}{check}").unwrap();
        } else {
            let name = fresh_name("flag", scope);
            writeln!(out, "{indent}let {name} = {check};").unwrap();
            let fields = common
                .iter()
                .enumerate()
                .map(|(i, &(v, ty))| {
                    if i == index {
                        name.clone()
                    } else {
                        selected_value(v, ty, scope)
                    }
                })
                .collect::<Vec<_>>();
            writeln!(out, "{indent}{}", tuple(&fields)).unwrap();
        }
        true
    }

    pub(super) fn binding(&self, scope: &[Option<Expr>]) -> (String, Vec<String>) {
        let mut names = Vec::new();
        let mut scope = scope.to_vec();
        let return_values = self.fields.iter().filter_map(|field| match *field {
            Field::Packed(_, Type::Bool) => Some(("flag", Type::Bool)),
            Field::Packed(_, Type::U16) => Some(("low_halfword", Type::U16)),
            Field::Packed(_, ty) => Some(("low_byte", ty)),
            Field::Selected(ty) => Some(("result", ty)),
            _ => None,
        });
        let check_values = self.checks.iter().filter_map(|check| {
            check
                .shared_actual
                .is_none()
                .then(|| (check.kind.binding(), Type::U32))
        });
        for (prefix, ty) in return_values.chain(check_values) {
            let name = fresh_name(prefix, &scope);
            scope.push(Some(Expr {
                text: name.clone(),
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }));
            names.push(name);
        }
        let binding = if names.is_empty() {
            String::new()
        } else {
            format!("let {} = ", tuple(&names))
        };
        (binding, names)
    }

    pub(super) fn finish(
        &self,
        names: &[String],
        scope: &[Option<Expr>],
        access: &Access,
        indent: &str,
        out: &mut String,
    ) -> String {
        let mut reload_names = Vec::new();
        if !self.reloads.is_empty()
            && let Access::Memory(memory) = access
        {
            let mut used = scope.to_vec();
            for reload in &self.reloads {
                if reload.fields.is_empty() {
                    reload_names.push("_".to_owned());
                } else {
                    let name = match reload.source {
                        ReloadSource::Local { depth, .. } => {
                            fresh_name(&format!("local_{depth}"), &used)
                        }
                        ReloadSource::Guest(_) => fresh_name("word", &used),
                    };
                    used.push(Some(Expr {
                        text: name.clone(),
                        ty: Type::U32,
                        atomic: true,
                        float: None,
                        signed: None,
                        inverse: None,
                        view: None,
                    }));
                    reload_names.push(name);
                }
            }
            let mut offset = 0;
            for run in self.reloads.chunk_by(|prev, next| {
                matches!((prev.source, next.source),
                    (ReloadSource::Local { base, depth }, ReloadSource::Local { base: other, depth: following })
                        if base == other && following.checked_add(4) == Some(depth))
            }) {
                let names = &reload_names[offset..offset + run.len()];
                offset += run.len();
                let (base, depth) = match run[0].source {
                    ReloadSource::Guest(address) => {
                        let read = access.read(&resolve(address, scope).text, 4);
                        writeln!(out, "{indent}let {} = {read}?;", names[0]).unwrap();
                        continue;
                    }
                    ReloadSource::Local { base, depth } => (base, depth),
                };
                let stack = resolve(Value::Slot(base), scope).text;
                match names {
                    [name] => writeln!(
                        out,
                        "{indent}let {name} = {memory}.read_local({stack}, {depth})?;"
                    )
                    .unwrap(),
                    names if names.iter().all(|n| n == "_") => {
                        writeln!(
                            out,
                            "{indent}{memory}.read_locals::<{}>({stack}, {depth})?;",
                            names.len()
                        )
                        .unwrap();
                    }
                    names => writeln!(
                        out,
                        "{indent}let [{}] = {memory}.read_locals({stack}, {depth})?;",
                        names.join(", ")
                    )
                    .unwrap(),
                }
            }
        }
        let mut names = names.iter();
        let fields: Vec<_> = self
            .fields
            .iter()
            .map(|field| match *field {
                Field::Shared(v) => resolve(v, scope).text,
                Field::Reload(i) => reload_names[i].clone(),
                Field::Selected(_) => names.next().unwrap().clone(),
                Field::Packed(base, _) => format!(
                    "{} | u32::from({})",
                    base.emit(scope),
                    names.next().unwrap()
                ),
            })
            .collect();
        for check in &self.checks {
            let actual = check.shared_actual.map_or_else(
                || names.next().unwrap().clone(),
                |value| resolve(value, scope).text,
            );
            check.kind.emit(&actual, scope, indent, out);
        }
        let value = tuple(&fields);
        if matches!(access, Access::Pure) {
            value
        } else {
            format!("Ok({value})")
        }
    }
}

impl Arm {
    fn is_decision_leaf(&self, body: &Block, slots: usize) -> bool {
        let end = self.cleanup_start.unwrap_or(body.ops.len());
        !body.ops[..end].iter().any(|op| op.has_effect())
            && self
                .values
                .iter()
                .all(|(value, _)| !matches!(value, Value::Slot(i) if *i >= slots))
    }

    pub(super) fn value(&self, scope: &[Option<Expr>]) -> String {
        let fields: Vec<_> = self
            .values
            .iter()
            .map(|&(v, ty)| selected_value(v, ty, scope))
            .collect();
        tuple(&fields)
    }
}

fn selected_value(v: Value, ty: Type, scope: &[Option<Expr>]) -> String {
    let expr = resolve(v, scope);
    if ty != expr.ty {
        format!("{}::from({})", ty.rust(), expr.text)
    } else {
        expr.text
    }
}

fn tuple(fields: &[String]) -> String {
    match fields {
        [one] => one.clone(),
        fields => format!("({})", fields.join(", ")),
    }
}
