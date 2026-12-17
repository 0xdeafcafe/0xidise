use super::*;
use std::collections::BTreeSet;
use std::fmt::Write;
const AXES: [&str; 3] = ["x", "y", "z"];
fn binary(method: &str, a: &str, b: &str, reverse: bool) -> String {
    let (a, b) = if reverse { (b, a) } else { (a, b) };
    format!("Float32::{method}({a}, {b})")
}

impl Dot {
    fn emit(&self, out: &mut String, vector: &str) -> String {
        for (j, axis) in AXES.iter().enumerate() {
            let product = binary(
                "mul",
                &format!("{vector}_{axis}"),
                &format!("basis_{axis}[i]"),
                self.first[j],
            );
            writeln!(out, "        let {axis} = {product};").unwrap();
        }
        let [x, y, z] = self.order.map(|i| AXES[i]);
        if self.group_left {
            format!("Float32::add(Float32::add({x}, {y}), {z})")
        } else {
            format!("Float32::add({x}, Float32::add({y}, {z}))")
        }
    }
}

fn address(base: &str, off: u32) -> String {
    if off == 0 {
        base.into()
    } else {
        format!("{base}.wrapping_add({off})")
    }
}

// Only combine adjacent accesses when the helper has exactly the same
// width, alignment, address sequence and failure points.
const READ_VEC: &str =
    "    fn read_vec3<E>(memory: &mut impl WideMemory<Error = E>, at: u32) -> Result<[u32; 3], E> {
        let x = memory.read(at, 4)?;
        let [y, z] = memory.read_words::<2>(at.wrapping_add(4), 1)?;
        Ok([x, y, z])
    }

";
const WRITE_VEC: &str = "    fn write_vec3<E>(memory: &mut impl WideMemory<Error = E>, at: u32, [x, y, z]: [u32; 3]) -> Result<(), E> {
        memory.write(at, 4, x)?;
        memory.write_words(at.wrapping_add(4), 1, [y, z])
    }

";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Column {
    Axis(usize),
    Translation,
    Scale,
}

impl Column {
    fn name(self) -> &'static str {
        match self {
            Self::Axis(i) => AXES[i],
            Self::Translation => "translation",
            Self::Scale => "scale",
        }
    }

    fn result(self) -> String {
        match self {
            Self::Axis(i) => format!("axis_{}", AXES[i]),
            _ => self.name().to_owned(),
        }
    }

    fn field(self, lane: usize) -> String {
        if self == Self::Scale {
            return self.result();
        }
        format!("{}_{}", self.name(), AXES[lane])
    }

    fn vector(self) -> String {
        match self {
            Self::Axis(i) => format!("basis_{}", AXES[i]),
            Self::Translation => "origin".into(),
            Self::Scale => unreachable!(),
        }
    }
}

impl Product {
    fn offsets(&self, col: Column) -> [u32; 3] {
        match col {
            Column::Axis(k) => self.axes[k],
            Column::Translation => self.origin.unwrap(),
            Column::Scale => [self.scale.unwrap(); 3],
        }
    }

    fn columns(&self) -> impl Iterator<Item = Column> {
        (0..3)
            .map(Column::Axis)
            .chain(self.origin.map(|_| Column::Translation))
            .chain(self.scale.map(|_| Column::Scale))
    }

    fn field(&self, off: u32) -> Option<(Column, usize)> {
        self.columns().find_map(|col| {
            self.offsets(col)
                .iter()
                .position(|&n| n == off)
                .map(|i| (col, i))
        })
    }

    fn contiguous(&self, access: &[Access]) -> Option<Column> {
        let [a, b, ..] = access else { return None };
        let (col, 0) = self.field(a.offset)? else {
            return None;
        };
        if col == Column::Scale
            || a.base != b.base
            || a.store != b.store
            || a.width.is_some()
            || b.width != Some(Wide::Pair)
            || b.offset != a.offset.wrapping_add(4)
        {
            return None;
        }
        if !a.offsets().chain(b.offsets()).eq(self.offsets(col)) {
            return None;
        }
        Some(col)
    }

    pub(super) fn render(
        &self,
        g: &Graph,
        f: &Function,
        plan: &super::super::validate::Plan,
    ) -> Option<Recovery> {
        let mut args = BTreeMap::from([(self.left, "left"), (self.right, "right")]);
        let mut state = Emitter::default();
        if let Some((base, off)) = g.indirect {
            let name = if plan
                .frame
                .as_ref()
                .and_then(|frame| frame.offset(Value::Slot(base)))
                == Some(0)
            {
                "stack"
            } else {
                "output_slot"
            };
            args.insert(base, name);
            writeln!(
                state.body,
                "    let output = memory.read({}, 4)?;",
                address(name, off)
            )
            .unwrap();
        } else {
            args.insert(g.output, "output");
        }
        let used = f
            .inputs
            .iter()
            .enumerate()
            .filter(|(i, _)| plan.uses[*i] > 0);
        if args.len() != 3
            || used
                .map(|(i, (_, t))| (i, *t))
                .ne(args.keys().map(|&i| (i, Type::U32)))
        {
            return None;
        }
        let mut remaining = g.schedule.as_slice();
        while let Some(access) = remaining.first() {
            let base = if access.store {
                "output"
            } else {
                args[&access.base]
            };
            let addr = address(base, access.offset);
            if let Some(col) = self.contiguous(remaining) {
                if access.store {
                    state.compute(self, col)?;
                    writeln!(
                        state.body,
                        "    write_vec3(memory, {addr}, {})?;",
                        col.result()
                    )
                    .unwrap();
                    state.write_vec = true;
                    remaining = &remaining[2..];
                    continue;
                }
                if access.base == self.left {
                    writeln!(
                        state.body,
                        "    let {} = read_vec3(memory, {addr})?;",
                        col.vector()
                    )
                    .unwrap();
                    state
                        .loaded
                        .extend(self.offsets(col).map(|off| (access.base, off)));
                    state.vectors.insert(col);
                    state.read_vec = true;
                    remaining = &remaining[2..];
                    continue;
                }
            }
            let mut words = Vec::new();
            for off in access.offsets() {
                let (col, i) = self.field(off)?;
                if access.store {
                    state.compute(self, col)?;
                    let value = col.result();
                    words.push(if col == Column::Scale {
                        value
                    } else {
                        format!("{value}[{i}]")
                    });
                } else {
                    state.loaded.insert((access.base, off));
                    words.push(format!("{base}_{}", col.field(i)));
                }
            }
            let words = words.join(", ");
            let body = &mut state.body;
            match (access.width, access.store) {
                (None, false) => writeln!(body, "    let {words} = memory.read({addr}, 4)?;"),
                (None, true) => writeln!(body, "    memory.write({addr}, 4, {words})?;"),
                (Some(w), false) => writeln!(
                    body,
                    "    let [{words}] = memory.read_words::<{}>({addr}, {})?;",
                    w.words(),
                    w.alignment()
                ),
                (Some(w), true) => writeln!(
                    body,
                    "    memory.write_words({addr}, {}, [{words}])?;",
                    w.alignment()
                ),
            }
            .unwrap();
            remaining = &remaining[1..];
        }
        let mut body = String::new();
        if state.read_vec {
            body.push_str(READ_VEC);
        }
        if state.write_vec {
            body.push_str(WRITE_VEC);
        }
        body.push_str(&state.body);
        body.push_str("    Ok(output)\n");
        Some(Recovery {
            name: if self.origin.is_some() {
                "compose_transform"
            } else {
                "multiply_mat3"
            },
            args,
            body,
        })
    }
}

#[derive(Default)]
struct Emitter {
    body: String,
    loaded: BTreeSet<(usize, u32)>,
    vectors: BTreeSet<Column>,
    ready: BTreeSet<Column>,
    read_vec: bool,
    write_vec: bool,
    apply_basis: bool,
}

impl Emitter {
    fn vector(&mut self, p: &Product, col: Column) -> Option<()> {
        if self.vectors.insert(col) {
            if !self.has(p, p.left, col) {
                return None;
            }
            let n = col.name();
            writeln!(
                self.body,
                "    let {} = [left_{n}_x, left_{n}_y, left_{n}_z];",
                col.vector()
            )
            .unwrap();
        }
        Some(())
    }

    fn has(&self, p: &Product, base: usize, col: Column) -> bool {
        p.offsets(col)
            .iter()
            .all(|&off| self.loaded.contains(&(base, off)))
    }

    // Only move pure arithmetic. Every word used by a vector expression
    // must have been loaded before the first store of any of its lanes.
    fn compute(&mut self, p: &Product, col: Column) -> Option<()> {
        if !self.ready.insert(col) {
            return Some(());
        }
        if !self.has(p, p.right, col) {
            return None;
        }
        self.body.push('\n');
        if col != Column::Scale {
            for i in 0..3 {
                self.vector(p, Column::Axis(i))?;
            }
        }
        match col {
            Column::Scale => {
                if !self.has(p, p.left, col) {
                    return None;
                }
                let scale = binary("mul", "right_scale", "left_scale", p.left_scale_first);
                writeln!(self.body, "    let scale = {scale};").unwrap();
            }
            Column::Translation => {
                self.vector(p, col)?;
                if p.scale.is_some() && !self.has(p, p.left, Column::Scale) {
                    return None;
                }
                let t = p.translation.as_ref()?;
                self.body
                    .push_str("    let translation: [u32; 3] = std::array::from_fn(|i| {\n");
                let sum = t.dot.emit(&mut self.body, "right_translation");
                writeln!(self.body, "        let rotated = {sum};").unwrap();
                let delta = if p.scale.is_some() {
                    let scaled = binary("mul", "rotated", "left_scale", t.scale_first);
                    writeln!(self.body, "        let scaled = {scaled};").unwrap();
                    "scaled"
                } else {
                    "rotated"
                };
                let final_sum = binary("add", delta, "origin[i]", t.origin_first);
                writeln!(self.body, "        {final_sum}\n    }});").unwrap();
            }
            Column::Axis(_) => {
                if !self.apply_basis {
                    self.body.push_str("    let apply_basis = |[v_x, v_y, v_z]: [u32; 3]| -> [u32; 3] {\n        std::array::from_fn(|i| {\n");
                    let mut products = String::new();
                    let sum = p.basis.emit(&mut products, "v");
                    for line in products.lines() {
                        writeln!(self.body, "    {line}").unwrap();
                    }
                    writeln!(self.body, "            {sum}\n        }})\n    }};").unwrap();
                    self.apply_basis = true;
                }
                let n = col.name();
                writeln!(
                    self.body,
                    "    let axis_{n} = apply_basis([right_{n}_x, right_{n}_y, right_{n}_z]);"
                )
                .unwrap();
            }
        }
        Some(())
    }
}
