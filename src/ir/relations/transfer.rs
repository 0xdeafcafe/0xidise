//! Share only a proven sequence of alternating field reads and guest writes.
//! The caller owns the destination addresses, which may alias one another
//! and the source. Never snapshot the record or delay a write.
use super::*;

#[derive(PartialEq, Eq)]
struct Field {
    name: String,
    ty: Type,
    extend: Option<Cast>,
}

pub(crate) struct Transfer {
    pub first: usize,
    pub hidden: BTreeSet<usize>,
    pub addresses: Vec<Value>,
}

fn inspect(f: &Function, p: &Plan, view: &str) -> Option<(Vec<Field>, Transfer)> {
    if !p.writes || !p.steps.is_empty() || p.transform.is_some() {
        return None;
    }
    let sites: Vec<_> = p
        .fields
        .iter()
        .filter(|(i, _)| p.labels.get(i).and_then(|l| l.owner.as_deref()) == Some(view))
        .collect();
    if sites.len() < 2 {
        return None;
    }
    let (&first, start) = sites[0];
    let mut group = Transfer {
        first,
        hidden: BTreeSet::new(),
        addresses: Vec::new(),
    };
    let ops = &f.body.ops;
    let mut slot = f.inputs.len() + ops[..first].iter().filter(|op| op.produces_value()).count();
    let base = slot;
    let mut i = first;
    let mut fields = Vec::new();
    for (&index, site) in sites {
        if site.slot != start.slot || index < i {
            return None;
        }
        for op in &ops[i..index] {
            if op.has_effect() {
                return None;
            }
            slot += usize::from(op.produces_value());
        }
        let Op::Load { ty, .. } = ops[index] else {
            return None;
        };
        if p.uses[slot] != 1 {
            return None;
        }
        group.hidden.insert(index);
        let mut prev = Value::Slot(slot);
        slot += 1;
        i = index + 1;
        let mut extend = None;
        while !ops.get(i)?.has_effect() {
            if let Op::Cast(kind, from, Type::U32) = ops[i]
                && from == prev
                // Register assembly may also widen the byte in a dead expression.
                && p.uses[slot] != 0
            {
                if extend.is_some()
                    || !matches!(kind, Cast::SignExtend | Cast::ZeroExtend)
                    || p.uses[slot] != 1
                {
                    return None;
                }
                extend = Some(kind);
                prev = Value::Slot(slot);
                group.hidden.insert(i);
            }
            slot += usize::from(ops[i].produces_value());
            i += 1;
        }
        let Op::Store { address, value } = ops[i] else {
            return None;
        };
        if value != prev || p.fields.contains_key(&i) || matches!(address,Value::Slot(j) if j>=base)
        {
            return None;
        }
        group.hidden.insert(i);
        group.addresses.push(address);
        fields.push(Field {
            name: site.field_name(),
            ty,
            extend,
        });
        i += 1;
    }
    Some((fields, group))
}

fn method(fields: &[Field]) -> String {
    let mut code = format!(
        "    fn copy_fields_to<E>(self, memory: &mut impl Memory<Error = E>, destinations: [u32; {}]) -> Result<(), E> {{\n",
        fields.len()
    );
    for (i, f) in fields.iter().enumerate() {
        let bits = f.ty.bits();
        let width = if f.extend.is_some() { 4 } else { bits / 8 };
        let cast = match (f.extend, bits) {
            (Some(Cast::SignExtend), _) => format!(" as i{bits} as u32"),
            (_, 32) => String::new(),
            _ => " as u32".into(),
        };
        writeln!(code,"        let value = self.{}(memory)?{cast};\n        memory.write(destinations[{i}], {width}, value)?;",f.name).unwrap();
    }
    code.push_str("        Ok(())\n    }\n}");
    code
}

pub(super) fn factor(graph: &mut LinkedGraph, bodies: &mut [(u32, Function, Plan)]) {
    let ids: BTreeMap<_, _> = bodies
        .iter()
        .enumerate()
        .map(|(i, (id, ..))| (*id, i))
        .collect();
    let eligible: BTreeSet<_> = graph.relations.iter().map(|r| &r.view).collect();
    for v in &mut graph.structs {
        if !eligible.contains(&v.name) {
            continue;
        }
        let Some(mut rows) = v
            .functions
            .iter()
            .map(|id| {
                let (_, f, p) = &bodies[ids[id]];
                if p.transfer.is_some() {
                    return None;
                }
                inspect(f, p, &v.name)
            })
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        if rows.iter().any(|(fields, _)| *fields != rows[0].0) {
            continue;
        }
        v.source.pop();
        v.source.push_str(&method(&rows[0].0));
        for (id, (_, transfer)) in v.functions.iter().zip(rows.drain(..)) {
            bodies[ids[id]].2.transfer = Some(Box::new(transfer));
        }
    }
}
