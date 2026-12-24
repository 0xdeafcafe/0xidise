//! Repeated indexed word loads from a global table. A descriptor contains
//! addresses and arithmetic only. Each lookup repeats every guest read.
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

pub(super) struct Lookup {
    pub table: RecoveredTable,
    pub name: String,
    pub handle: Value,
    pub hidden: Vec<usize>,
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
        self.consume(Slot(index), &mut hidden)?;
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
        let (root, indirect) = match address {
            Literal(U32, n) => (n as u32, None),
            Literal(..) => return None,
            Slot(_) => {
                let (v, off) = match self.consume(address, &mut hidden)? {
                    Op::Binary(Add, v, Literal(U32, n)) | Op::Binary(Add, Literal(U32, n), v) => {
                        (v, n as u32)
                    }
                    _ => return None,
                };
                let Op::Load {
                    address: Literal(U32, n),
                    ty: U32,
                } = self.consume(v, &mut hidden)?
                else {
                    return None;
                };
                let Slot(root_slot) = v else { return None };
                if self.effects[pos.checked_sub(2)?] != self.defs[root_slot - self.outer].0 {
                    return None;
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

pub(super) fn recover(bodies: &mut [(u32, Function, Plan)], symbols: &Symbols) {
    let mut counts = BTreeMap::new();
    for (id, f, p) in bodies.iter_mut() {
        if p.transform.is_none() {
            discover(&f.body, p, &mut counts, *id);
        }
    }
    let mut names = BTreeMap::new();
    let mut seen = BTreeMap::<u32, usize>::new();
    for (table, users) in counts {
        if users.len() < 2 || symbols.globals.contains_key(&table.root) {
            continue;
        }
        let n = seen.entry(table.root).or_default();
        *n += 1;
        let mut name = format!("TABLE_{:08X}", table.root);
        if *n > 1 {
            write!(name, "_{n}").unwrap();
        }
        names.insert(table, name);
    }
    fn assign(plan: &mut Plan, names: &BTreeMap<RecoveredTable, String>) {
        plan.lookups.retain(|_, l| {
            let Some(name) = names.get(&l.table) else {
                return false;
            };
            l.name.clone_from(name);
            true
        });
        for child in &mut plan.children {
            assign(child, names);
        }
    }
    for (_, _, p) in bodies {
        assign(p, &names);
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
}
"#,
        );
    }
    for (name, t) in tables {
        writeln!(out,"\npub const {name}: GuestTable = GuestTable {{\n    root: {:#x},\n    indirect: ::core::option::Option::{:?},\n    mask: {:#x},\n    stride: {},\n    offset: {},\n}};",t.root,t.indirect,t.mask,t.stride,t.offset).unwrap();
    }
}
