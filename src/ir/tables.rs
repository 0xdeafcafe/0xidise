//! Repeated indexed word loads from a global table. A descriptor contains
//! addresses and arithmetic only. Each lookup repeats every guest read.
mod names;
use super::{
    Binary::Add,
    Type::U32,
    Value::{Literal, Slot},
    handles::Action,
    validate::Plan,
    *,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RecoveredTable {
    pub root: u32,
    pub indirect: Option<u32>,
    pub mask: u32,
    pub stride: u32,
    pub offset: u32,
}

#[derive(Clone)]
pub(super) struct Lookup {
    pub table: RecoveredTable,
    pub name: String,
    pub handle: Value,
    pub hidden: Vec<usize>,
    pub index: usize,
    // Address of an already computed base-pointer slot, not its contents.
    pub saved: Option<Value>,
    pub read_slot: bool,
}

struct Local<'a> {
    outer: usize,
    defs: Vec<(usize, Op)>,
    effects: Vec<usize>,
    plan: &'a Plan,
    indices: BTreeMap<usize, Action>,
}

impl Local<'_> {
    // Every intermediate, including the table pointer, must be private to this read.
    fn consume(&self, v: Value, hidden: &mut Vec<usize>) -> Option<Op> {
        let Slot(slot) = v else { return None };
        let &(index, op) = self.defs.get(slot.checked_sub(self.outer)?)?;
        if self.plan.uses[slot] != 1 || self.plan.fields.contains_key(&index) {
            return None;
        }
        hidden.push(slot);
        Some(op)
    }

    fn lookup(&self, address: Value, at: usize) -> Option<Lookup> {
        let mut hidden = vec![];
        let (sum, offset) = match self.consume(address, &mut hidden)? {
            Op::Binary(Add, v, Literal(U32, n)) | Op::Binary(Add, Literal(U32, n), v) => {
                (self.consume(v, &mut hidden)?, n as u32)
            }
            op => (op, 0),
        };
        let Op::Binary(Add, Slot(a), Slot(b)) = sum else {
            return None;
        };
        let (index, base) = if self.indices.contains_key(&a) {
            (a, b)
        } else {
            (b, a)
        };
        let &Action::Index {
            handle,
            mask,
            stride,
        } = self.indices.get(&index)?
        else {
            return None;
        };
        // The scaled index can be shared by multiple lookups.
        if self.plan.uses[index] == 1 {
            self.consume(Slot(index), &mut hidden)?;
        }
        let Op::Load { address, ty: U32 } = self.consume(Slot(base), &mut hidden)? else {
            return None;
        };
        let base_op = self.defs[base - self.outer].0;
        // The entire read chain is contiguous in the effect stream. Arithmetic
        // can be skipped, but never a fault, fence or unrelated memory access.
        let pos = self.effects.binary_search(&at).ok()?;
        if self.effects[pos.checked_sub(1)?] != base_op {
            return None;
        }
        let mut saved = None;
        let mut read_slot = false;
        let (root, indirect) = match address {
            Literal(U32, n) => (n as u32, None),
            Literal(..) => return None,
            Slot(slot) => {
                let op = if self.plan.uses[slot] > 1 {
                    // The guest retained a slot address across other effects.
                    // Keep the original root load and reload only through this slot.
                    saved = Some(address);
                    self.defs.get(slot.checked_sub(self.outer)?)?.1
                } else {
                    self.consume(address, &mut hidden)?
                };
                let (v, off) = match op {
                    Op::Binary(Add, v, Literal(U32, n)) | Op::Binary(Add, Literal(U32, n), v) => {
                        (v, n as u32)
                    }
                    _ => return None,
                };
                let Slot(root_slot) = v else { return None };
                let (at, root_op) = *self.defs.get(root_slot.checked_sub(self.outer)?)?;
                let Op::Load {
                    address: Literal(U32, n),
                    ty: U32,
                } = root_op
                else {
                    return None;
                };
                if saved.is_none() {
                    self.consume(v, &mut hidden)?;
                    if self.effects[pos.checked_sub(2)?] != at {
                        return None;
                    }
                } else if self.plan.fields.contains_key(&at) {
                    return None;
                } else if self.plan.uses[root_slot] == 1 && self.defs[slot - self.outer].0 == at + 1
                {
                    // Only the adjacent add consumes this root. Keep a single
                    // slot address live for every original use, including writes.
                    hidden.push(root_slot);
                    read_slot = true;
                }
                (n as u32, Some(off))
            }
        };
        if offset.checked_add(4)? > stride {
            return None;
        }
        Some(Lookup {
            table: RecoveredTable {
                root,
                indirect,
                mask,
                stride,
                offset,
            },
            name: String::new(),
            handle,
            hidden,
            index,
            saved,
            read_slot,
        })
    }
}

fn discover(
    body: &Block,
    p: &mut Plan,
    counts: &mut BTreeMap<RecoveredTable, BTreeSet<u32>>,
    id: u32,
) {
    let defs: Vec<_> = body
        .ops
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, op)| op.produces_value())
        .collect();
    let outer = p.types.len() - defs.len();
    let indices = handles::actions(body, p, outer);
    if !indices.is_empty() {
        let local = Local {
            outer,
            defs,
            indices,
            plan: p,
            effects: body
                .ops
                .iter()
                .enumerate()
                .filter_map(|(i, op)| op.has_effect().then_some(i))
                .collect(),
        };
        let mut found = BTreeMap::new();
        for (i, &op) in body.ops.iter().enumerate() {
            if let Op::Load { address, ty: U32 } = op
                && !p.fields.contains_key(&i)
                && let Some(l) = local.lookup(address, i)
            {
                counts.entry(l.table).or_default().insert(id);
                found.insert(i, l);
            }
        }
        p.lookups = found;
    }
    views::children(body, p, |child, plan| discover(child, plan, counts, id));
}

// Only fuse a lookup when its result is private to the proven field copy.
// The destination is evaluated in the caller, so any intervening effect
// (including a faulting load) must keep the original two operations.
fn copy_lookup(f: &Function, p: &Plan) -> Option<usize> {
    let transfer = p.transfer.as_ref()?;
    transfer.destination?;
    let source = p.fields[&transfer.first].slot;
    let (index, _) = f
        .body
        .ops
        .iter()
        .enumerate()
        .filter(|(_, op)| op.produces_value())
        .nth(source.checked_sub(f.inputs.len())?)?;
    p.lookups.get(&index)?;
    let reads = transfer
        .hidden
        .iter()
        .filter(|&&i| matches!(f.body.ops[i], Op::Load { .. }))
        .count();
    (p.uses[source] == reads
        && !f.body.ops[index + 1..transfer.first]
            .iter()
            .any(|op| op.has_effect()))
    .then_some(index)
}

pub(super) fn recover(
    graph: &mut LinkedGraph,
    bodies: &mut [(u32, Function, Plan)],
    symbols: &Symbols,
) {
    let mut counts = BTreeMap::new();
    for (id, f, p) in bodies.iter_mut() {
        if p.transform.is_none() {
            discover(&f.body, p, &mut counts, *id);
        }
    }
    let names = names::recover(bodies, symbols, &counts);
    fn assign(plan: &mut Plan, names: &BTreeMap<RecoveredTable, String>) {
        plan.lookups.retain(|_, l| {
            let Some(name) = names.get(&l.table) else {
                return false;
            };
            l.name.clone_from(name);
            true
        });
        // Drop a shared scaled index only if all its uses became lookups.
        let mut consumed = BTreeMap::<usize, usize>::new();
        for l in plan.lookups.values() {
            *consumed.entry(l.index).or_default() += 1;
        }
        for (index, count) in consumed {
            if count > 1
                && count == plan.uses[index]
                && let Some(l) = plan.lookups.values_mut().find(|l| l.index == index)
            {
                l.hidden.push(index);
            }
        }
        for child in &mut plan.children {
            assign(child, names);
        }
    }
    let mut methods = BTreeMap::<String, BTreeSet<bool>>::new();
    for (_, f, p) in bodies {
        assign(p, &names);
        if let Some(i) = copy_lookup(f, p) {
            let t = p.transfer.as_mut().unwrap();
            let owner = p.labels[&t.first].owner.as_deref().unwrap();
            methods
                .entry(owner.to_owned())
                .or_default()
                .insert(p.lookups[&i].saved.is_some());
            t.lookup = Some(i);
            t.hidden.insert(i);
        }
    }
    for view in &mut graph.structs {
        let Some(kinds) = methods.get(&view.name) else {
            continue;
        };
        for &saved in kinds {
            let (method, slot, lookup, arg) = if saved {
                (
                    "copy_from_slot",
                    "slot: u32, ",
                    "lookup_from_slot",
                    "slot, ",
                )
            } else {
                ("copy_from", "", "lookup", "")
            };
            view.source.pop();
            write!(view.source, "    fn {method}<E>(memory: &mut impl Memory<Error = E>, table: GuestTable, {slot}handle: u32, destination: u32) -> Result<(), E> {{\n        let source = Self(table.{lookup}(memory, {arg}handle)?);\n        source.copy_fields_to(memory, destination)\n    }}\n}}").unwrap();
        }
    }
}

pub(super) fn emit(graph: &LinkedGraph, out: &mut String) {
    let tables: BTreeMap<_, _> = graph.functions.values().flat_map(|f| &f.tables).collect();
    if tables.is_empty() {
        return;
    }
    out.push_str(include_str!("guest_table.rs"));
    if graph
        .functions
        .values()
        .any(|f| !f.tables.is_empty() && (f.writes_memory || f.calls_host || f.uses_wide_memory))
    {
        out.push_str(
            r#"
impl GuestTable {
    pub fn lookup<E>(self, memory: &mut impl Memory<Error = E>, handle: u32) -> Result<u32, E> {
        self.lookup_with(|address, width| memory.read(address, width), handle)
    }

    pub fn slot_address<E>(self, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
        self.slot_address_with(|address, width| memory.read(address, width))
    }

    pub fn lookup_from_slot<E>(self, memory: &mut impl Memory<Error = E>, slot: u32, handle: u32) -> Result<u32, E> {
        self.lookup_from_slot_with(|address, width| memory.read(address, width), slot, handle)
    }
}
"#,
        );
    }
    for (name, t) in tables {
        writeln!(out,"\npub const {name}: GuestTable = GuestTable {{\n    root: {:#x},\n    indirect: ::core::option::Option::{:?},\n    mask: {:#x},\n    stride: {},\n    offset: {},\n}};",t.root,t.indirect,t.mask,t.stride,t.offset).unwrap();
    }
}
