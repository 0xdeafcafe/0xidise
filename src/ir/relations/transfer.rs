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

#[derive(Clone)]
pub(crate) struct Transfer {
    pub first: usize,
    pub lookup: Option<usize>,
    pub hidden: BTreeSet<usize>,
    pub addresses: Vec<Value>,
    pub destination: Option<Value>,
    projected: Vec<u32>,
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
        lookup: None,
        hidden: BTreeSet::new(),
        addresses: Vec::new(),
        destination: None,
        projected: Vec::new(),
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
        if value != prev {
            return None;
        }
        // Projected stores keep only the view base live. Use that exact slot
        // and its recorded displacements, never resurrect dead address math.
        if let Some(dst) = p.fields.get(&i) {
            if dst.slot >= base
                || dst.slot == start.slot
                || dst.record.is_some()
                || group.addresses.iter().any(|&a| a != Value::Slot(dst.slot))
            {
                return None;
            }
            group.projected.push(dst.offset);
            group.addresses.push(Value::Slot(dst.slot));
        } else {
            if matches!(address,Value::Slot(j) if j>=base) {
                return None;
            }
            group.addresses.push(address);
        }
        group.hidden.insert(i);
        fields.push(Field {
            name: site.field_name(),
            ty,
            extend,
        });
        i += 1;
    }
    if !group.projected.is_empty() && group.projected.len() != fields.len() {
        return None;
    }
    Some((fields, group))
}

// Trace only constant displacements. Even two loads from the same
// address introduce different roots because memory reads are observable.
fn relative(inputs: usize, ops: &[Op], addresses: &[Value]) -> Option<(Value, Vec<u32>)> {
    use Binary::{Add, Sub};
    use Value::{Literal, Slot};
    let mut roots: Vec<_> = (0..inputs).map(|i| (i, 0u32)).collect();
    for &op in ops.iter().filter(|op| op.produces_value()) {
        let root = match op {
            Op::Binary(Add, Slot(i), Literal(Type::U32, n))
            | Op::Binary(Add, Literal(Type::U32, n), Slot(i)) => {
                let (base, offset) = roots[i];
                (base, offset.wrapping_add(n as u32))
            }
            Op::Binary(Sub, Slot(i), Literal(Type::U32, n)) => {
                let (base, offset) = roots[i];
                (base, offset.wrapping_sub(n as u32))
            }
            _ => (roots.len(), 0),
        };
        roots.push(root);
    }
    let Slot(first) = *addresses.first()? else {
        return None;
    };
    let (base, initial) = roots[first];
    let mut offsets = Vec::with_capacity(addresses.len());
    for &address in addresses {
        let Slot(i) = address else { return None };
        let (source, offset) = roots[i];
        if source != base {
            return None;
        }
        offsets.push(offset.wrapping_sub(initial));
    }
    // Choose an existing live address even if the stores are out of
    // order or the first displacement straddles the u32 wrap point.
    let anchor = (0..offsets.len()).min_by_key(|&i| offsets[i] as i32)?;
    let start = offsets[anchor];
    for offset in &mut offsets {
        *offset = offset.wrapping_sub(start);
    }
    Some((addresses[anchor], offsets))
}

fn method(fields: &[Field], offsets: Option<&[u32]>) -> String {
    let parameter = if offsets.is_some() {
        "destination: u32".to_owned()
    } else {
        format!("destinations: [u32; {}]", fields.len())
    };
    let mut code = format!(
        "    fn copy_fields_to<E>(self, memory: &mut impl Memory<Error = E>, {parameter}) -> Result<(), E> {{\n"
    );
    for (i, f) in fields.iter().enumerate() {
        let bits = f.ty.bits();
        let width = if f.extend.is_some() { 4 } else { bits / 8 };
        let cast = match (f.extend, bits) {
            (Some(Cast::SignExtend), _) => format!(" as i{bits} as u32"),
            (_, 32) => String::new(),
            _ => " as u32".into(),
        };
        let address = match offsets.map(|v| v[i]) {
            Some(0) => "destination".to_owned(),
            Some(n) => format!("destination.wrapping_add({n})"),
            None => format!("destinations[{i}]"),
        };
        writeln!(code,"        let value = self.{}(memory)?{cast};\n        memory.write({address}, {width}, value)?;",f.name).unwrap();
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
        let destinations = v
            .functions
            .iter()
            .zip(&rows)
            .map(|(id, (_, t))| {
                if !t.projected.is_empty() {
                    return Some((t.addresses[0], t.projected.clone()));
                }
                let f = &bodies[ids[id]].1;
                relative(f.inputs.len(), &f.body.ops[..t.first], &t.addresses)
            })
            .collect::<Option<Vec<_>>>();
        let offsets = if let Some(destinations) = &destinations
            && let Some((_, layout)) = destinations.first()
            && destinations.iter().all(|(_, other)| other == layout)
        {
            for ((_, t), (address, _)) in rows.iter_mut().zip(destinations) {
                t.destination = Some(*address);
            }
            Some(layout.as_slice())
        } else if rows.iter().any(|(_, t)| !t.projected.is_empty()) {
            // The address-array fallback needs live, independent addresses.
            continue;
        } else {
            None
        };
        v.source.pop();
        v.source.push_str(&method(&rows[0].0, offsets));
        for (id, (_, transfer)) in v.functions.iter().zip(rows.drain(..)) {
            bodies[ids[id]].2.transfer = Some(Box::new(transfer));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Binary::{Add, Sub};
    use Value::Slot;

    #[test]
    fn offsets_follow_store_order_across_wrap_and_repeated_writes() {
        let ops = [
            Op::Binary(Sub, Slot(0), 4u32.into()),
            Op::StoreFence,
            Op::Binary(Add, 12u32.into(), Slot(1)),
            Op::Binary(Add, Slot(0), 4u32.into()),
        ];
        let addresses = [Slot(0), Slot(1), Slot(3), Slot(2), Slot(0)];
        assert_eq!(
            relative(1, &ops, &addresses),
            Some((Slot(1), vec![4, 0, 8, 12, 4]))
        );
    }

    #[test]
    fn never_coalesce_independent_reads_or_distinct_arguments() {
        let load = Op::Load {
            address: Slot(0),
            ty: Type::U32,
        };
        assert_eq!(relative(1, &[load, load], &[Slot(1), Slot(2)]), None);
        assert_eq!(relative(2, &[], &[Slot(1), Slot(0)]), None);
    }
}
