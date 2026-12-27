//! Structured expressions from checked, block-local data flow.
use super::*;
use std::collections::BTreeMap;

// Both comparisons are pure and their operands are already evaluated.
// In particular, never negate a reversed comparison: NaN is unordered.
pub(super) fn ordered_tests(
    body: &Block,
    plan: &Plan,
    start: usize,
) -> BTreeMap<usize, (Value, Value)> {
    use Binary::{F32Eq, F32Lt, Or};
    use Value::Slot;
    let mut result = BTreeMap::new();
    if !plan.structure
        || !body
            .ops
            .iter()
            .any(|op| matches!(op, Op::Binary(F32Lt, ..)))
    {
        return result;
    }
    let defs: Vec<_> = body
        .ops
        .iter()
        .copied()
        .filter(|op| op.produces_value())
        .collect();
    for (i, &op) in defs.iter().enumerate() {
        let Op::Binary(Or, Slot(x), Slot(y)) = op else {
            continue;
        };
        if x < start || y < start || plan.uses[x] != 1 || plan.uses[y] != 1 {
            continue;
        }
        for (lt, eq) in [(x, y), (y, x)] {
            if let Op::Binary(F32Lt, a, b) = defs[lt - start]
                && let Op::Binary(F32Eq, l, r) = defs[eq - start]
                && ((a, b) == (l, r) || (a, b) == (r, l))
            {
                result.insert(i + start, (a, b));
            }
        }
    }
    result
}

fn returned(block: &Block, shared: usize) -> Option<&[Value]> {
    let Exit::ReturnMany { values, .. } = &block.exit else {
        return None;
    };
    // Slots defined in sibling arms are unrelated even when numbered alike.
    if block.ops.iter().any(|op| op.has_effect())
        || values
            .iter()
            .any(|v| matches!(v,Value::Slot(i) if *i>=shared))
    {
        return None;
    }
    Some(values)
}

// A subsequent guard may read through an existing view. Keep this read
// directly inside its comparison, on the lazy side of the OR.
pub(super) fn test(
    body: &Block,
    plan: &Plan,
    condition: Value,
    scope: &[Option<Expr>],
    access: &Access,
    indent: &str,
) -> Option<Expr> {
    if plan.children.iter().any(|child| {
        child.uses[scope.len()..plan.types.len()]
            .iter()
            .any(|&n| n != 0)
    }) || !plan.steps.is_empty()
        || !plan.lookups.is_empty()
        || plan.transfer.is_some()
    {
        return None;
    }
    let Value::Slot(end) = condition else {
        return None;
    };
    let mut local = scope.to_vec();
    let mut read = None;
    let last_load = body
        .ops
        .iter()
        .rposition(|op| matches!(op, Op::Load { .. }));
    let mut statements = String::new();
    for (index, &op) in body.ops.iter().enumerate() {
        let slot = local.len();
        if !op.produces_value() || plan.uses[slot] > 1 {
            return None;
        }
        if !op.has_effect() && plan.uses[slot] == 0 {
            local.push(None);
            continue;
        }
        let mut expr = if let Op::Load { ty, .. } = op {
            if plan.uses[slot] != 1 {
                return None;
            }
            read = Some(slot);
            if let Some(site) = plan.fields.get(&index) {
                let view = local.get(site.slot)?.as_ref()?.view.as_ref()?;
                let field = plan
                    .labels
                    .get(&index)
                    .and_then(|l| l.field.clone())
                    .unwrap_or_else(|| site.field_name());
                let text = match access {
                    Access::Reader => format!("{view}.read_{field}(&mut read)?"),
                    Access::Memory(m) => format!("{view}.{field}({m})?"),
                    _ => return None,
                };
                Expr {
                    text,
                    ty,
                    atomic: true,
                    float: None,
                    signed: None,
                    inverse: None,
                    view: None,
                }
            } else {
                written(plan, op, ty, access, |v| resolve(v, &local))
            }
        } else {
            if op.has_effect() || matches!(op, Op::Select { .. }) {
                return None;
            }
            if slot == end
                && let Some(s) = read
            {
                let Op::Binary(
                    Binary::Eq | Binary::Ne | Binary::Slt | Binary::Sle | Binary::Ult | Binary::Ule,
                    x,
                    y,
                ) = op
                else {
                    return None;
                };
                if x != Value::Slot(s) && y != Value::Slot(s) {
                    return None;
                }
            }
            written(plan, op, plan.types[slot], access, |v| resolve(v, &local))
        };
        if matches!(op, Op::Load { .. }) && last_load.is_some_and(|last| index < last) {
            let prefix = if matches!(body.ops.get(index + 1),
                Some(Op::Load { address: Value::Slot(i), .. }) if *i == slot)
            {
                "pointer"
            } else {
                "word"
            };
            let name = fresh_name(prefix, &local);
            writeln!(statements, "{indent}    let {name} = {};", expr.text).unwrap();
            expr.text = name;
            expr.atomic = true;
        }
        local.push(Some(expr));
    }
    if end < scope.len() || end + 1 != local.len() {
        return None;
    }
    let mut result = local.pop()??;
    if !statements.is_empty() {
        result.text = format!("{{\n{statements}{indent}    {}\n{indent}}}", result.text);
        result.inverse = None;
        result.atomic = true;
    }
    Some(result)
}

pub(super) fn guard_chain<'a, T: PartialEq>(
    body: &'a Block,
    plan: &'a Plan,
    scope: &[Option<Expr>],
    access: &Access,
    indent: &str,
    result: impl Fn(&'a Block, &'a Plan) -> Option<T>,
) -> Option<(Vec<(Expr, bool)>, T, T)> {
    let mut node = body;
    let mut p = plan;
    let mut common = None;
    let mut terms = Vec::new();
    let mut local = scope.to_vec();
    let other = loop {
        let Exit::Branch { condition, yes, no } = &node.exit else {
            return None;
        };
        let test = if terms.is_empty() {
            resolve(*condition, scope)
        } else {
            test(
                node,
                p,
                *condition,
                &local,
                access,
                &format!("{indent}    "),
            )?
        };
        local.resize(p.types.len(), None);
        let mut arms = [
            (yes.as_ref(), &p.children[0]),
            (no.as_ref(), &p.children[1]),
        ];
        let hit = |(b, p)| result(b, p).filter(|v| common.as_ref().is_none_or(|c| c == v));
        if let Some(v) = hit(arms[0]) {
            common = Some(v);
            terms.push((test, true));
        } else {
            common = Some(hit(arms[1])?);
            terms.push((test, false));
            arms.swap(0, 1);
        }
        (node, p) = arms[1];
        if let Some(values) = result(node, p) {
            break values;
        }
    };
    Some((terms, common?, other))
}

pub(super) fn guard_expression(terms: Vec<(Expr, bool)>, when_hit: bool, indent: &str) -> String {
    let terms = terms
        .into_iter()
        .map(|(test, hit)| {
            if hit == when_hit {
                test.text
            } else {
                test.negated()
            }
        })
        .collect::<Vec<_>>();
    let join = if when_hit { "||" } else { "&&" };
    let flat = terms.join(&format!(" {join} "));
    if !flat.contains('\n') && indent.len() + flat.len() <= 72 {
        flat
    } else {
        terms.join(&format!("\n{indent}    {join} "))
    }
}

// Factor a chain of early tuple returns only if the final alternative
// changes one component. Never evaluate an arm's loads unconditionally.
pub(super) fn choice(
    body: &Block,
    plan: &Plan,
    scope: &[Option<Expr>],
    access: &Access,
    indent: &str,
) -> Option<(String, String)> {
    if !plan.structure || plan.outputs.len() < 2 {
        return None;
    }
    let (terms, common, other) = guard_chain(body, plan, scope, access, indent, |block, _| {
        returned(block, scope.len())
    })?;
    let mut diff = common
        .iter()
        .zip(other)
        .enumerate()
        .filter(|(_, (a, b))| a != b);
    let (index, (&yes, &no)) = diff.next()?;
    if diff.next().is_some() || terms.len() < 2 {
        return None;
    }
    let condition = guard_expression(terms, true, indent);
    let mut fields: Vec<_> = common.iter().map(|&v| resolve(v, scope).text).collect();
    let yes = resolve(yes, scope).text;
    let no = resolve(no, scope).text;
    let name = fresh_name("selected", scope);
    let binding = format!(
        "{indent}let {name} = if {condition}\n{indent}{{\n{indent}    {yes}\n{indent}}} else {{\n{indent}    {no}\n{indent}}};\n"
    );
    fields[index] = name;
    let tuple = format!("({})", fields.join(", "));
    Some((
        binding,
        if matches!(access, Access::Pure) {
            tuple
        } else {
            format!("Ok({tuple})")
        },
    ))
}

// Adjacent stack traffic is a sequence of individual word accesses. Group
// pushes in increasing depth order and pops in decreasing depth order.
// A call, possible fault, field method or any other effect ends the run.
#[derive(Default)]
pub(super) struct StackRuns {
    writes: BTreeMap<usize, (usize, u32, Vec<Value>)>,
    reads: BTreeMap<usize, (usize, u32, Vec<usize>)>,
    deferred: std::collections::BTreeSet<usize>,
    skip: std::collections::BTreeSet<usize>,
}

impl StackRuns {
    pub(super) fn find(
        body: &Block,
        plan: &Plan,
        compact: &Compact,
        reload_start: Option<usize>,
    ) -> Self {
        let mut runs = Self::default();
        let Some(frame) = plan.frame.as_ref().filter(|_| plan.structure) else {
            return runs;
        };
        let mut writes: Vec<(usize, usize, u32, Value)> = vec![];
        let mut reads: Vec<(usize, usize, u32)> = vec![];
        let mut flush = |reads: &mut Vec<(usize, usize, u32)>,
                         writes: &mut Vec<(usize, usize, u32, Value)>| {
            if reads.len() >= 2 {
                let (_, base, depth) = reads[0];
                let end = reads.last().unwrap().0;
                runs.reads
                    .insert(end, (base, depth, reads.iter().map(|r| r.0).collect()));
                runs.deferred
                    .extend(reads.iter().take(reads.len() - 1).map(|r| r.0));
            }
            if writes.len() >= 2 {
                let (_, base, depth, _) = writes[0];
                let end = writes.last().unwrap().0;
                runs.writes
                    .insert(end, (base, depth, writes.iter().map(|r| r.3).collect()));
                runs.skip
                    .extend(writes.iter().take(writes.len() - 1).map(|r| r.0));
            }
            reads.clear();
            writes.clear();
        };
        let mut slot = plan.types.len() - body.ops.iter().filter(|op| op.produces_value()).count();
        for (i, &op) in body
            .ops
            .iter()
            .take(reload_start.unwrap_or(body.ops.len()))
            .enumerate()
        {
            let current = slot;
            slot += usize::from(op.produces_value());
            if !op.has_effect() {
                // Canonical addresses use only the entry stack pointer. No
                // other expression may inspect a deferred read before it binds.
                if !reads.is_empty() && frame.canonical(current) != Some(op) {
                    flush(&mut reads, &mut writes);
                }
                continue;
            }
            if plan.fields.contains_key(&i)
                || plan.lookups.contains_key(&i)
                || compact.clears.contains_key(&i)
                || plan
                    .transfer
                    .as_ref()
                    .is_some_and(|t| t.hidden.contains(&i))
            {
                flush(&mut reads, &mut writes);
                continue;
            }
            match op {
                Op::Store { address, value }
                    if matches!(value, Value::Literal(Type::U32, _))
                        || matches!(value, Value::Slot(s) if plan.types[s]==Type::U32) =>
                {
                    let Some((base, depth)) = frame.word_local(address) else {
                        flush(&mut reads, &mut writes);
                        continue;
                    };
                    if !reads.is_empty()
                        || writes
                            .last()
                            .is_some_and(|&(_, _, prev, _)| prev.checked_add(4) != Some(depth))
                    {
                        flush(&mut reads, &mut writes);
                    }
                    writes.push((i, base, depth, value));
                }
                Op::Load {
                    address,
                    ty: Type::U32,
                } => {
                    let Some((base, depth)) = frame.word_local(address) else {
                        flush(&mut reads, &mut writes);
                        continue;
                    };
                    if !writes.is_empty()
                        || reads
                            .last()
                            .is_some_and(|&(_, _, prev)| depth.checked_add(4) != Some(prev))
                    {
                        flush(&mut reads, &mut writes);
                    }
                    reads.push((i, base, depth));
                }
                _ => flush(&mut reads, &mut writes),
            }
        }
        flush(&mut reads, &mut writes);
        runs
    }

    pub(super) fn emit(
        &self,
        index: usize,
        plan: &Plan,
        scope: &mut Vec<Option<Expr>>,
        memory: &str,
        indent: &str,
        out: &mut String,
    ) -> bool {
        if self.skip.contains(&index) {
            return true;
        }
        if let Some((base, depth, words)) = self.writes.get(&index) {
            let stack = resolve(Value::Slot(*base), scope).text;
            let words = words
                .iter()
                .map(|&v| resolve(v, scope).text)
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(
                out,
                "{indent}{memory}.write_locals({stack}, {depth}, [{words}])?;"
            )
            .unwrap();
            return true;
        }
        if self.deferred.contains(&index) {
            scope.push(None);
            return true;
        }
        if let Some((base, depth, reads)) = self.reads.get(&index) {
            let stack = resolve(Value::Slot(*base), scope).text;
            let mut names = Vec::new();
            let last = scope.len();
            scope.push(None);
            for (i, &op) in reads.iter().enumerate() {
                // All intervening ops produce one slot, including addresses.
                let slot = last - (index - op);
                if plan.uses[slot] == 0 {
                    names.push("_".into());
                } else {
                    let fallback = format!("local_{}", depth - i as u32 * 4);
                    let name =
                        fresh_name(plan.locals.get(&op).copied().unwrap_or(&fallback), scope);
                    names.push(name.clone());
                    scope[slot] = Some(Expr {
                        text: name,
                        ty: Type::U32,
                        atomic: true,
                        float: None,
                        signed: None,
                        inverse: None,
                        view: None,
                    });
                }
            }
            if names.iter().all(|n| n == "_") {
                writeln!(
                    out,
                    "{indent}{memory}.read_locals::<{}>({stack}, {depth})?;",
                    names.len()
                )
                .unwrap();
            } else {
                writeln!(
                    out,
                    "{indent}let [{}] = {memory}.read_locals({stack}, {depth})?;",
                    names.join(", ")
                )
                .unwrap();
            }
            return true;
        }
        false
    }
}

// A countdown with a single word store can use the same primitive as an
// unrolled clear. Both paths, including zero trips, leave the count at zero
// and the address one word beyond the last write.
pub(super) fn clear_loop<'a>(
    header: &'a Block,
    plan: &'a Plan,
    initial: &[Value],
    scope: &mut Vec<Option<Expr>>,
    memory: &str,
    indent: &str,
    out: &mut String,
) -> Option<(&'a Block, &'a Plan)> {
    use Binary::{Add, Eq, Ne, Sub};
    use Value::{Literal, Slot};
    let shape = flow::while_loop(header, plan)?;
    let [Op::Binary(cmp, a, b)] = header.ops.as_slice() else {
        return None;
    };
    if *cmp != if shape.inverted { Eq } else { Ne } {
        return None;
    }
    let count = match (*a, *b) {
        (Slot(i), Literal(Type::U32, 0)) | (Literal(Type::U32, 0), Slot(i)) => i,
        _ => return None,
    };
    let (body, _) = shape.body;
    let Exit::Continue(next) = &body.exit else {
        return None;
    };
    let mut effects = body.ops.iter().filter(|op| op.has_effect());
    let Op::Store {
        address: Slot(cursor),
        value: Literal(Type::U32, 0),
    } = *effects.next()?
    else {
        return None;
    };
    if effects.next().is_some() || cursor == count {
        return None;
    }
    let start = scope.len();
    let n = count.checked_sub(start)?;
    let dest = cursor.checked_sub(start)?;
    let step = |i: usize| {
        let Slot(slot) = *next.get(i)? else {
            return None;
        };
        body.ops
            .iter()
            .filter(|op| op.produces_value())
            .nth(slot.checked_sub(plan.types.len())?)
            .copied()
    };
    if step(n)? != Op::Binary(Sub, Slot(count), 1u32.into())
        || ![
            Op::Binary(Add, Slot(cursor), 4u32.into()),
            Op::Binary(Add, 4u32.into(), Slot(cursor)),
        ]
        .contains(&step(dest)?)
        || next
            .iter()
            .enumerate()
            .any(|(i, &v)| i != dest && i != n && v != Slot(start + i))
    {
        return None;
    }
    let words = resolve(initial[n], scope);
    let base = resolve(initial[dest], scope);
    let (len, bytes) = match initial[n] {
        Literal(_, size) => (size.to_string(), (size as u32).wrapping_mul(4).to_string()),
        _ => (
            words.text.clone(),
            format!("{}.wrapping_mul(4)", words.atom()),
        ),
    };
    writeln!(out, "{indent}{memory}.clear_words({}, {len})?;", base.text).unwrap();
    for (i, &v) in initial.iter().enumerate() {
        let slot = start + i;
        if shape.after.1.uses[slot] == 0 {
            scope.push(None);
        } else if i == n {
            scope.push(Some(literal(Type::U32, 0)));
        } else if i == dest {
            let name = fresh_name("end", scope);
            writeln!(
                out,
                "{indent}let {name} = {}.wrapping_add({bytes});",
                base.atom()
            )
            .unwrap();
            scope.push(Some(Expr {
                text: name,
                view: None,
                ..literal(Type::U32, 0)
            }));
        } else {
            scope.push(Some(resolve(v, scope)));
        }
    }
    scope.resize(plan.types.len(), None);
    Some(shape.after)
}
