//! Recognise the product from the def-use graph of the stored words.
//! Input order, load grouping and instruction order do not select the
//! operation. The original memory schedule remains the emitted schedule.
use super::{Binary::*, Exit, Function, Op, Type, Value, Wide};
use std::collections::BTreeMap;

mod emit;

type Record = BTreeMap<u32, Value>;

struct Access {
    base: usize,
    offset: u32,
    width: Option<Wide>,
    store: bool,
}

impl Access {
    fn offsets(&self) -> impl Iterator<Item = u32> {
        (0..self.width.map_or(1, Wide::words)).map(|n| self.offset.wrapping_add(n as u32 * 4))
    }
}

struct Graph {
    defs: Vec<Option<Op>>,
    reads: BTreeMap<usize, Record>,
    writes: Record,
    output: usize,
    schedule: Vec<Access>,
    // Some ABIs pass the destination through a pointer slot.
    indirect: Option<(usize, u32)>,
}

fn slot(v: Value) -> Option<usize> {
    if let Value::Slot(i) = v {
        Some(i)
    } else {
        None
    }
}

impl Graph {
    fn collect(f: &Function) -> Option<Self> {
        let output = match f.body.exit {
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => slot(v)?,
            _ => return None,
        };
        let mut graph = Self {
            defs: vec![None; f.inputs.len()],
            reads: BTreeMap::new(),
            writes: Record::new(),
            output,
            schedule: Vec::new(),
            indirect: None,
        };
        let mut addresses: Vec<_> = (0..f.inputs.len()).map(|i| Some((i, 0u32))).collect();
        for &op in &f.body.ops {
            let at = graph.defs.len();
            let addr = |v| *addresses.get(slot(v)?)?;
            let result = match op {
                Op::Binary(Add, v, Value::Literal(Type::U32, n))
                | Op::Binary(Add, Value::Literal(Type::U32, n), v) => {
                    addr(v).map(|(base, off)| (base, off.wrapping_add(n as u32)))
                }
                Op::Binary(Sub, v, Value::Literal(Type::U32, n)) => {
                    addr(v).map(|(base, off)| (base, off.wrapping_sub(n as u32)))
                }
                Op::Load { ty: Type::U32, .. } if at == output => Some((at, 0)),
                _ => None,
            };
            if op.produces_value() {
                addresses.push(result);
                graph.defs.push(Some(op));
            }
            let (address, width, lane, store) = match op {
                Op::Load {
                    address,
                    ty: Type::U32,
                } => (address, None, 0, None),
                Op::Store { address, value } => (address, None, 0, Some(value)),
                Op::Wide {
                    address,
                    width,
                    lane,
                    store,
                } => (address, Some(width), lane, store),
                _ if op.has_effect() => return None,
                _ => continue,
            };
            let (base, offset) = addresses[slot(address)?]?;
            if store.is_none() && at == output {
                if width.is_some() || !graph.schedule.is_empty() {
                    return None;
                }
                graph.indirect = Some((base, offset));
                continue;
            }
            let off = offset.wrapping_add(u32::from(lane) * 4);
            let duplicate = if let Some(v) = store {
                if base != output {
                    return None;
                }
                graph.writes.insert(off, v)
            } else {
                if base == output {
                    return None;
                }
                graph
                    .reads
                    .entry(base)
                    .or_default()
                    .insert(off, Value::Slot(at))
            };
            if duplicate.is_some() {
                return None;
            }
            if lane == 0 {
                graph.schedule.push(Access {
                    base,
                    offset,
                    width,
                    store: store.is_some(),
                });
            }
        }
        Some(graph)
    }

    fn operands(&self, v: Value, kind: super::Binary) -> Option<[Value; 2]> {
        match self.defs[slot(v)?]? {
            Op::Binary(k, a, b) if k == kind => Some([a, b]),
            _ => None,
        }
    }

    // Decode the original parenthesisation and operand order. Even swapping
    // the two operands of MUL can change which NaN payload survives.
    fn dot(&self, root: Value, row: [Value; 3], column: [Value; 3]) -> Option<Dot> {
        let [a, b] = self.operands(root, F32QuietAdd)?;
        let (products, group_left) = if let Some([x, y]) = self.operands(a, F32QuietAdd) {
            ([x, y, b], true)
        } else {
            let [y, z] = self.operands(b, F32QuietAdd)?;
            ([a, y, z], false)
        };
        let mut order = [0; 3];
        let mut first = [false; 3];
        for (i, p) in products.into_iter().enumerate() {
            let pair = self.operands(p, F32QuietMul)?;
            let axis =
                (0..3).find(|&j| pair == [row[j], column[j]] || pair == [column[j], row[j]])?;
            if order[..i].contains(&axis) {
                return None;
            }
            order[i] = axis;
            first[axis] = pair[0] == row[axis];
        }
        Some(Dot {
            order,
            first,
            group_left,
        })
    }
}

#[derive(PartialEq, Eq)]
struct Dot {
    order: [usize; 3],
    first: [bool; 3],
    group_left: bool,
}

#[derive(PartialEq, Eq)]
struct Translation {
    dot: Dot,
    origin_first: bool,
    scale_first: bool,
}

struct Product {
    left: usize,
    right: usize,
    axes: [[u32; 3]; 3],
    origin: Option<[u32; 3]>,
    scale: Option<u32>,
    left_scale_first: bool,
    basis: Dot,
    translation: Option<Translation>,
}

fn separate(pair: [Value; 2], known: Value) -> Option<(Value, bool)> {
    if pair[0] == known {
        Some((pair[1], true))
    } else if pair[1] == known {
        Some((pair[0], false))
    } else {
        None
    }
}

impl Graph {
    fn product(&self, left: usize, right: usize) -> Option<Product> {
        let a = &self.reads[&left];
        let b = &self.reads[&right];
        if !self.writes.keys().eq(a.keys()) || !a.keys().eq(b.keys()) {
            return None;
        }
        let mut scale = None;
        let mut left_scale_first = false;
        let mut origin = Vec::new();
        let mut basis = Vec::new();
        // Locate fields by their arithmetic roles. Padding and the position
        // of the scale or translation within the record are immaterial.
        for (&off, &value) in &self.writes {
            if let Some(pair) = self.operands(value, F32QuietMul) {
                let (other, first) = separate(pair, a[&off])?;
                if other != b[&off] || scale.replace(off).is_some() {
                    return None;
                }
                left_scale_first = first;
            } else if self.operands(value, F32QuietAdd)?.contains(&a[&off]) {
                origin.push(off);
            } else {
                basis.push(off);
            }
        }
        let axes: [[u32; 3]; 3] = basis.as_chunks::<3>().0.try_into().ok()?;
        if basis.len() != 9 {
            return None;
        }
        let origin: Option<[u32; 3]> = if origin.is_empty() && scale.is_none() {
            None
        } else {
            Some(origin.try_into().ok()?)
        };
        let row = |i: usize| axes.map(|col| a[&col[i]]);
        let mut common = None;
        for column in axes {
            for (i, off) in column.iter().enumerate() {
                let dot = self.dot(self.writes[off], row(i), column.map(|k| b[&k]))?;
                if common.as_ref().is_some_and(|d| *d != dot) {
                    return None;
                }
                common = Some(dot);
            }
        }
        let mut translation = None;
        if let Some(offsets) = origin {
            for (i, off) in offsets.iter().enumerate() {
                let pair = self.operands(self.writes[off], F32QuietAdd)?;
                let (rotated, origin_first) = separate(pair, a[off])?;
                let (sum, scale_first) = if let Some(s) = scale {
                    separate(self.operands(rotated, F32QuietMul)?, a[&s])?
                } else {
                    (rotated, false)
                };
                let dot = self.dot(sum, row(i), offsets.map(|k| b[&k]))?;
                let t = Translation {
                    dot,
                    origin_first,
                    scale_first,
                };
                if translation.as_ref().is_some_and(|prev| prev != &t) {
                    return None;
                }
                translation = Some(t);
            }
        }
        Some(Product {
            left,
            right,
            axes,
            origin,
            scale,
            left_scale_first,
            basis: common?,
            translation,
        })
    }
}

#[derive(Clone)]
pub(super) struct Recovery {
    pub name: &'static str,
    pub args: BTreeMap<usize, &'static str>,
    pub body: String,
}

pub(super) fn recover(f: &Function, plan: &super::validate::Plan) -> Option<Recovery> {
    if !plan.writes
        || plan.calls
        // Each of the nine matrix entries needs three products.
        || f.body.ops.len() < 9 * 3
        || !f
            .body
            .ops
            .iter()
            .any(|op| matches!(op, Op::Binary(F32QuietMul, ..)))
    {
        return None;
    }
    let graph = Graph::collect(f)?;
    let [a, b]: [usize; 2] = graph
        .reads
        .keys()
        .copied()
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    graph
        .product(a, b)
        .or_else(|| graph.product(b, a))?
        .render(&graph, f, plan)
}
