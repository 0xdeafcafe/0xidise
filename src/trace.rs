//! Learn small read-only programs from successful traces. Inputs and
//! observed values are unsigned words. A failing read propagates unchanged.
mod field;
mod layout;
mod refine;
use crate::synth::Network;
pub use refine::{RefineError, Refinement};
use std::cell::OnceCell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Read {
    pub address: u32,
    pub width: u8,
    /// Little-endian, zero-extended value.
    pub value: u32,
}

#[derive(Clone, Debug)]
pub struct Trace {
    pub inputs: [u32; 2],
    pub reads: Vec<Read>,
    pub output: u32,
}

type Values = [u32; 4];
const VAR: [&str; 4] = ["x", "y", "a", "b"];
type Rows<'a> = [&'a Trace];

impl Trace {
    pub fn valid(&self) -> bool {
        self.reads.len() <= 2
            && self.reads.iter().all(|r| match r.width {
                1 => r.value <= 255,
                2 => r.value <= 65535,
                4 => true,
                _ => false,
            })
    }
    fn values(&self) -> Values {
        let mut v = [self.inputs[0], self.inputs[1], 0, 0];
        for (i, r) in self.reads.iter().enumerate() {
            v[2 + i] = r.value;
        }
        v
    }
}

#[derive(Clone, Copy, Debug)]
enum Binary {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Min,
    Max,
    LowByte,
    LowWord,
    Shl,
    Shr,
}
const OPS: [Binary; 8] = [
    Binary::Add,
    Binary::Sub,
    Binary::Mul,
    Binary::And,
    Binary::Or,
    Binary::Xor,
    Binary::Min,
    Binary::Max,
];

impl Binary {
    fn eval(self, x: u32, y: u32) -> u32 {
        match self {
            Self::Add => x.wrapping_add(y),
            Self::Sub => x.wrapping_sub(y),
            Self::Mul => x.wrapping_mul(y),
            Self::And => x & y,
            Self::Or => x | y,
            Self::Xor => x ^ y,
            Self::Min => x.min(y),
            Self::Max => x.max(y),
            Self::LowByte => (x & !255) | (y & 255),
            Self::LowWord => (x & !65535) | (y & 65535),
            Self::Shl => x.wrapping_shl(y),
            Self::Shr => x.wrapping_shr(y),
        }
    }

    fn rust(self, x: &str, y: &str) -> String {
        match self {
            Self::Add => format!("{x}.wrapping_add({y})"),
            Self::Sub => format!("{x}.wrapping_sub({y})"),
            Self::Mul => format!("{x}.wrapping_mul({y})"),
            Self::And => format!("{x} & {y}"),
            Self::Or => format!("{x} | {y}"),
            Self::Xor => format!("{x} ^ {y}"),
            Self::Min => format!("{x}.min({y})"),
            Self::Max => format!("{x}.max({y})"),
            Self::LowByte => format!("({x} & !0xff) | ({y} & 0xff)"),
            Self::LowWord => format!("({x} & !0xffff) | ({y} & 0xffff)"),
            Self::Shl => format!("{x}.wrapping_shl({y})"),
            Self::Shr => format!("{x}.wrapping_shr({y})"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Value {
    Indexed(layout::Indexed),
    Field(field::Field),
    Constant(u32),
    Offset(usize, u32),
    Signed(usize, u8),
    Zero(usize, bool),
    Pair(Binary, usize, usize),
}

impl Value {
    fn eval(self, v: Values) -> u32 {
        match self {
            Self::Indexed(e) => e.eval(v),
            Self::Field(e) => e.eval(v),
            Self::Constant(k) => k,
            Self::Offset(i, k) => v[i].wrapping_add(k),
            Self::Zero(i, when_zero) => u32::from((v[i] == 0) == when_zero),
            Self::Signed(i, 8) => v[i] as i8 as i32 as u32,
            Self::Signed(i, _) => v[i] as i16 as i32 as u32,
            Self::Pair(op, i, j) => op.eval(v[i], v[j]),
        }
    }
    fn rust(self) -> String {
        match self {
            Self::Indexed(e) => e.rust(),
            Self::Field(e) => e.rust(),
            Self::Constant(u32::MAX) => "u32::MAX".to_owned(),
            Self::Constant(k) => format!("{k}"),
            Self::Offset(i, 0) => VAR[i].to_owned(),
            Self::Offset(i, k) => format!("{}.wrapping_add({k:#x})", VAR[i]),
            Self::Zero(i, when_zero) => format!(
                "u32::from({} {} 0)",
                VAR[i],
                if when_zero { "==" } else { "!=" }
            ),
            Self::Signed(i, bits) => format!("{} as i{bits} as i32 as u32", VAR[i]),
            Self::Pair(op, i, j) => op.rust(VAR[i], VAR[j]),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Test {
    Range(usize, u32, u32),
    PowerOfTwo(usize, bool),
    Masked(usize, u32),
    Bound(usize, u32, bool),
    Equal(usize, Value),
    Less(usize, usize, bool),
    Negative(usize),
}
impl Test {
    fn eval(self, v: Values) -> bool {
        match self {
            Self::Range(i, lo, hi) => (lo..=hi).contains(&v[i]),
            Self::PowerOfTwo(i, skip_one) => v[i].is_power_of_two() && (!skip_one || v[i] != 1),
            Self::Masked(i, k) => v[i] & k == 0,
            Self::Bound(i, k, false) => v[i] < k,
            Self::Bound(i, k, true) => (v[i] as i32) < (k as i32),
            Self::Equal(i, rhs) => v[i] == rhs.eval(v),
            Self::Less(i, j, false) => v[i] < v[j],
            Self::Less(i, j, true) => (v[i] as i32) < (v[j] as i32),
            Self::Negative(i) => (v[i] as i32) < 0,
        }
    }
    fn rust(self) -> String {
        match self {
            Self::Range(i, lo, hi) => format!("({lo}..={hi}).contains(&{})", VAR[i]),
            Self::PowerOfTwo(i, false) => format!("{}.is_power_of_two()", VAR[i]),
            Self::PowerOfTwo(i, true) => format!("{0} > 1 && {0}.is_power_of_two()", VAR[i]),
            Self::Masked(i, k) => format!("{} & {k:#x} == 0", VAR[i]),
            Self::Bound(i, k, false) => format!("{} < {k}", VAR[i]),
            Self::Bound(i, k, true) => format!("({} as i32) < {}", VAR[i], k as i32),
            Self::Equal(i, rhs) => format!("{} == {}", VAR[i], rhs.rust()),
            Self::Less(i, j, false) => format!("{} < {}", VAR[i], VAR[j]),
            Self::Less(i, j, true) => format!("({} as i32) < ({} as i32)", VAR[i], VAR[j]),
            Self::Negative(i) => format!("({} as i32) < 0", VAR[i]),
        }
    }
}

#[derive(Debug)]
enum Node {
    Return(Value),
    Lookup(usize, std::collections::BTreeMap<u32, u32>, u32),
    Read(Value, u8, Box<Node>),
    If(Test, Box<Node>, Box<Node>),
}

/// A program may read twice in order, and branch once on an available value.
#[derive(Debug)]
pub struct Program(Node);

impl Program {
    pub fn run<E>(
        &self,
        x: u32,
        y: u32,
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
    ) -> Result<u32, E> {
        let mut v = [x, y, 0, 0];
        let mut at = 2;
        let mut node = &self.0;
        loop {
            match node {
                Node::Return(out) => return Ok(out.eval(v)),
                Node::Lookup(i, cases, default) => {
                    return Ok(*cases.get(&v[*i]).unwrap_or(default));
                }
                Node::Read(addr, width, next) => {
                    v[at] = read(addr.eval(v), *width)?;
                    at += 1;
                    node = next;
                }
                Node::If(test, yes, no) => node = if test.eval(v) { yes } else { no },
            }
        }
    }

    /// Check all attempted reads, including order and width, and the result.
    pub fn matches(&self, t: &Trace) -> bool {
        let mut it = t.reads.iter();
        let out = self.run(t.inputs[0], t.inputs[1], |addr, width| {
            let r = it.next().ok_or(())?;
            if (r.address, r.width) != (addr, width) {
                return Err(());
            }
            Ok(r.value)
        });
        t.valid() && out == Ok(t.output) && it.next().is_none()
    }

    pub fn rust(&self) -> String {
        fn emit(node: &Node, at: usize, indent: &str) -> String {
            match node {
                Node::Return(v) => format!("{indent}Ok({})", v.rust()),
                Node::Lookup(i, cases, default) => {
                    use std::fmt::Write;
                    let mut code = format!("{indent}Ok(match {} {{\n", VAR[*i]);
                    for (key, value) in cases {
                        writeln!(
                            code,
                            "{indent}    {key} => {},",
                            Value::Constant(*value).rust()
                        )
                        .unwrap();
                    }
                    format!(
                        "{code}{indent}    _ => {},\n{indent}}})",
                        Value::Constant(*default).rust()
                    )
                }
                Node::Read(addr, width, next) => format!(
                    "{indent}let {} = read({}, {width})?;\n{}",
                    VAR[at],
                    addr.rust(),
                    emit(next, at + 1, indent)
                ),
                Node::If(test, yes, no)
                    if matches!(**yes, Node::Return(Value::Constant(1)))
                        && matches!(**no, Node::Return(Value::Constant(0))) =>
                {
                    format!("{indent}Ok(u32::from({}))", test.rust())
                }
                Node::If(test, yes, no) => {
                    let inner = format!("{indent}    ");
                    format!(
                        "{indent}if {} {{\n{}\n{indent}}} else {{\n{}\n{indent}}}",
                        test.rust(),
                        emit(yes, at, &inner),
                        emit(no, at, &inner)
                    )
                }
            }
        }
        format!(
            "pub fn candidate<E>(x: u32, y: u32, mut read: impl FnMut(u32, u8) -> Result<u32, E>) -> Result<u32, E> {{\n{}\n}}",
            emit(&self.0, 2, "    ")
        )
    }
}

// Encode relationships, independent of input names and address layout.
fn features(mut sample: impl FnMut(usize) -> (u32, u32, u32)) -> [f32; 80] {
    let mut f = [0.; 80];
    for (n, part) in f.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let (x, y, z) = sample(n);
        part.copy_from_slice(&[
            f32::from(z == x),
            f32::from(z == y),
            f32::from(z > x),
            f32::from(z > y),
            (x ^ z).count_ones() as f32 / 32.,
            (y ^ z).count_ones() as f32 / 32.,
            z.count_ones() as f32 / 32.,
            f32::from((x | y) == z),
        ]);
    }
    f
}

#[derive(Default)]
pub struct Engine {
    network: OnceCell<Network>,
}

impl Engine {
    fn order(&self, rows: &Rows<'_>, i: usize, j: usize) -> [usize; 8] {
        let net = self.network.get_or_init(|| {
            Network::train_features(|label, _, rng| {
                features(|_| {
                    let (x, y) = (rng(), rng());
                    (x, y, OPS[label].eval(x, y))
                })
            })
        });
        net.rank_features(&features(|n| {
            let t = rows[n * rows.len() / 10];
            let v = t.values();
            (v[i], v[j], t.output)
        }))
    }

    /// Search first with the original grammar, then with inferred layouts
    /// and fields. Unsupported traces are left unresolved.
    pub fn solve(&self, traces: &[Trace], guided: bool) -> Option<Program> {
        self.solve_with_hints(traces, guided, &[])
    }

    /// Literal suggestions can come from lifted instructions, metadata, or
    /// another tool. Only numbers enter the grammar. They cannot introduce
    /// source text, suppress a read, or override an observation.
    pub fn solve_with_hints(
        &self,
        traces: &[Trace],
        guided: bool,
        literals: &[u32],
    ) -> Option<Program> {
        if traces.is_empty() || !traces.iter().all(Trace::valid) {
            return None;
        }
        self.solve_rows(&traces.iter().collect::<Vec<_>>(), guided, literals)
    }

    fn solve_rows(&self, rows: &Rows<'_>, guided: bool, literals: &[u32]) -> Option<Program> {
        let try_fit = |extra| self.fit(rows, 0, true, guided, extra, false);
        let node = try_fit(None).or_else(|| try_fit(Some(&[]))).or_else(|| {
            if literals.is_empty() {
                None
            } else {
                try_fit(Some(literals))
            }
        })?;
        let p = Program(node);
        rows.iter().all(|t| p.matches(t)).then_some(p)
    }

    fn fit(
        &self,
        rows: &Rows<'_>,
        at: usize,
        branch: bool,
        guided: bool,
        extra: Option<&[u32]>,
        retry: bool,
    ) -> Option<Node> {
        let count = 2 + at;
        if rows.iter().all(|t| t.reads.len() == at) {
            let result = self.result(rows, count, guided).or_else(|| {
                let hints = extra?;
                field::infer(rows, count, hints)
                    .map(Value::Field)
                    .or_else(|| layout::infer(rows, count, |t| t.output).map(Value::Indexed))
            });
            if let Some(v) = result {
                return Some(Node::Return(v));
            }
            if retry
                && branch
                && let Some(table) = refine::lookup(rows, count, extra?)
            {
                return Some(table);
            }
        } else if let Some(&read) = rows[0].reads.get(at)
            && rows
                .iter()
                .all(|t| t.reads.get(at).is_some_and(|r| r.width == read.width))
        {
            let address = |t: &Trace| t.reads[at].address;
            if let Some(addr) = offset(rows, count, address).or_else(|| {
                extra?;
                layout::infer(rows, count, address).map(Value::Indexed)
            }) && let Some(next) = self.fit(rows, at + 1, branch, guided, extra, retry)
            {
                return Some(Node::Read(addr, read.width, Box::new(next)));
            }
        }
        if !branch {
            return None;
        }
        let split = |test: Test| {
            let (yes, no): (Vec<_>, Vec<_>) =
                rows.iter().copied().partition(|t| test.eval(t.values()));
            if yes.is_empty() || no.is_empty() {
                return None;
            }
            let a = self.fit(&yes, at, false, guided, extra, retry)?;
            let b = self.fit(&no, at, false, guided, extra, retry)?;
            Some(Node::If(test, Box::new(a), Box::new(b)))
        };
        if retry && let Some(node) = refine::guards(rows, count, split) {
            return Some(node);
        }
        for i in 0..count {
            let unary = [
                Test::Equal(i, Value::Constant(0)),
                Test::Equal(i, Value::Constant(u32::MAX)),
                Test::Negative(i),
            ];
            let pairs = (0..count).filter(|&j| j != i).flat_map(|j| {
                [
                    Test::Equal(i, Value::Offset(j, 0)),
                    Test::Less(i, j, false),
                    Test::Less(i, j, true),
                ]
            });
            if let Some(node) = unary.into_iter().chain(pairs).find_map(split) {
                return Some(node);
            }
        }
        let hints = extra?;
        // A varying read count requires a split. For a transfer without
        // reads, a single observed flag can still select two results.
        for i in 0..count {
            for &k in hints {
                if let Some(node) = [
                    Test::Equal(i, Value::Constant(k)),
                    Test::Bound(i, k, false),
                    Test::Bound(i, k, true),
                    Test::Masked(i, k),
                ]
                .into_iter()
                .find_map(split)
                {
                    return Some(node);
                }
            }
        }
        for i in 0..count {
            for bit in 0..32 {
                if let Some(node) = split(Test::Masked(i, 1 << bit)) {
                    return Some(node);
                }
            }
        }
        None
    }

    fn result(&self, rows: &Rows<'_>, count: usize, guided: bool) -> Option<Value> {
        if let Some(simple) = offset(rows, count, |t| t.output) {
            return Some(simple);
        }
        let fits = |e: Value| rows.iter().all(|t| e.eval(t.values()) == t.output);
        for i in 0..count {
            for b in [true, false] {
                let e = Value::Zero(i, b);
                if fits(e) {
                    return Some(e);
                }
            }
            for bits in [8, 16] {
                let e = Value::Signed(i, bits);
                if fits(e) {
                    return Some(e);
                }
            }
            for j in 0..count {
                if i == j {
                    continue;
                }
                let order = if guided && rows.len() >= 10 {
                    self.order(rows, i, j)
                } else {
                    std::array::from_fn(|k| k)
                };
                let extra = [Binary::LowByte, Binary::LowWord, Binary::Shl, Binary::Shr];
                for op in order.map(|k| OPS[k]).into_iter().chain(extra) {
                    let e = Value::Pair(op, i, j);
                    if fits(e) {
                        return Some(e);
                    }
                }
            }
        }
        None
    }
}

fn offset(rows: &Rows<'_>, count: usize, target: impl Fn(&Trace) -> u32) -> Option<Value> {
    let out = target(rows[0]);
    if rows.iter().all(|t| target(t) == out) {
        return Some(Value::Constant(out));
    }
    (0..count)
        .map(|i| Value::Offset(i, out.wrapping_sub(rows[0].values()[i])))
        .find(|e| rows.iter().all(|t| e.eval(t.values()) == target(t)))
}
