//! Run once per split in train_cleanup/sources.tsv, passing the local project
//! directories (or individual .rs files) as arguments. Redirect stdout to a
//! TSV. Only labels and observed features leave the syntax visitor.
//! No macro expansion, dependency resolution, compilation or execution.
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Write},
    path::Path,
};
use syn::{
    BinOp, Expr, Lit, Pat, Type,
    visit::{self, Visit},
};

type Word = &'static str;
type Features = BTreeSet<Word>;

#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum Kind {
    #[default]
    Unknown,
    Float,
    Integer,
    Pointer,
    Slice,
    Callback,
    Other,
}

fn primitive(ty: &Type) -> Option<String> {
    let Type::Path(p) = ty else { return None };
    Some(p.path.get_ident()?.to_string())
}

fn kind(ty: &Type) -> Kind {
    match ty {
        Type::FnPtr(_) => Kind::Callback,
        Type::Ptr(_) => Kind::Pointer,
        Type::Reference(r) => {
            let element = match &*r.elem {
                Type::Slice(s) => &s.elem,
                Type::Array(a) => &a.elem,
                _ => return Kind::Pointer,
            };
            // Only infer scaled addresses for known multi-byte elements.
            if matches!(
                primitive(element).as_deref(),
                Some(
                    "u16"
                        | "i16"
                        | "u32"
                        | "i32"
                        | "f32"
                        | "u64"
                        | "i64"
                        | "f64"
                        | "usize"
                        | "isize"
                )
            ) {
                Kind::Slice
            } else {
                Kind::Pointer
            }
        }
        _ => match primitive(ty).as_deref() {
            Some("f32") => Kind::Float,
            Some("u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "usize" | "isize") => Kind::Integer,
            _ => Kind::Other,
        },
    }
}

fn inner(mut e: &Expr) -> &Expr {
    loop {
        e = match e {
            Expr::Paren(p) => &p.expr,
            Expr::Group(g) => &g.expr,
            _ => return e,
        };
    }
}

// Keep fields separate even when two locals access a field with the same name.
fn key(e: &Expr) -> Option<String> {
    match inner(e) {
        Expr::Path(p) => Some(p.path.get_ident()?.to_string()),
        Expr::Field(f) if matches!(inner(&f.base), Expr::Path(_)) => {
            let syn::Member::Named(field) = &f.member else {
                return None;
            };
            Some(format!("{}.{field}", key(&f.base)?))
        }
        _ => None,
    }
}

fn integer(e: &Expr) -> Option<u32> {
    let Expr::Lit(x) = inner(e) else { return None };
    let Lit::Int(n) = &x.lit else { return None };
    n.base10_parse().ok()
}

#[derive(Default)]
struct Uses {
    kind: Kind,
    features: Features,
    comparisons: BTreeSet<u32>,
}

impl Uses {
    // Naming or an explicit type supplies the target. An observation must
    // support it. Never teach the classifier that a bare name implies a use.
    fn label(&self, name: &str) -> Option<Word> {
        let has = |s: &str| self.features.contains(s);
        let suffix = name.rsplit(['.', '_']).next()?;
        let pointer = matches!(self.kind, Kind::Pointer | Kind::Slice);
        let int = matches!(self.kind, Kind::Integer | Kind::Unknown);
        let mut choices = Vec::new();
        if self.kind == Kind::Float
            && (has("FloatArithmetic") || has("FloatCompare") || has("FloatConvert"))
        {
            choices.push("float_bits");
        }
        if has("IndirectCall")
            && (self.kind == Kind::Callback
                || matches!(suffix, "callback" | "handler" | "predicate" | "cb"))
        {
            choices.push("callback");
        }
        if has("Deref") || has("Displaced") {
            match (has("CopyFrom"), has("CopyTo")) {
                (true, true) => return None,
                (true, false) if pointer || matches!(suffix, "source" | "src" | "input") => {
                    choices.push("source")
                }
                (false, true)
                    if pointer || matches!(suffix, "destination" | "dst" | "dest" | "output") =>
                {
                    choices.push("destination")
                }
                (false, false) if pointer || matches!(suffix, "ptr" | "pointer") => {
                    choices.push("pointer")
                }
                _ => {}
            }
        }
        if int {
            if has("DivideBy")
                && (self.kind == Kind::Integer
                    || matches!(suffix, "divisor" | "denominator" | "denom"))
            {
                choices.push("divisor");
            }
            if has("Indexed") && has("Scaled") {
                if has("LowMask") && matches!(suffix, "handle" | "id" | "key") {
                    choices.push("handle");
                } else if !has("LowMask")
                    && matches!(
                        suffix,
                        "idx" | "index" | "i" | "j" | "k" | "row" | "col" | "column" | "offset"
                    )
                {
                    choices.push("index");
                }
            }
            if matches!(suffix, "flags" | "mask" | "bits" | "bitmask")
                && (has("BitTest") || has("BitChange") || has("MaskTest"))
            {
                choices.push("flags");
            }
            if matches!(suffix, "count" | "counter" | "remaining" | "ticks" | "num")
                && has("StoredBack")
                && (has("Increment") || has("Decrement"))
            {
                choices.push("counter");
            }
            if has("ShiftAmount")
                && (self.kind == Kind::Integer || matches!(suffix, "shift" | "bits" | "amount"))
            {
                choices.push("shift");
            }
            if has("UpperBound")
                && matches!(
                    suffix,
                    "limit" | "end" | "max" | "length" | "len" | "capacity" | "bound" | "size"
                )
            {
                choices.push("limit");
            }
        }
        if matches!(suffix, "kind" | "tag" | "mode" | "state" | "opcode")
            && has("Alternatives")
            && (int || self.kind == Kind::Other)
        {
            choices.push("tag");
        }
        match choices.as_slice() {
            [only] => Some(*only),
            _ => None,
        }
    }
}

#[derive(Default)]
struct Function {
    bindings: BTreeMap<String, usize>,
    uses: BTreeMap<String, Uses>,
}

impl Function {
    fn mark(&mut self, e: &Expr, features: &[Word]) {
        if let Some(k) = key(e) {
            self.uses
                .entry(k)
                .or_default()
                .features
                .extend(features.iter().copied());
        }
    }

    fn kind(&self, e: &Expr) -> Kind {
        key(e)
            .and_then(|k| self.uses.get(&k))
            .map(|u| u.kind)
            .unwrap_or_default()
    }

    fn index(&mut self, base: &Expr, index: &Expr) {
        self.mark(base, &["Displaced"]);
        let mut scaled = self.kind(base) == Kind::Slice;
        let mut masked = false;
        let mut x = inner(index);
        loop {
            x = match x {
                Expr::Cast(c) if primitive(&c.ty).as_deref() == Some("usize") => inner(&c.expr),
                Expr::Binary(b)
                    if matches!(b.op, BinOp::Mul(_))
                        && matches!(integer(&b.right), Some(2..=256)) =>
                {
                    scaled = true;
                    inner(&b.left)
                }
                Expr::Binary(b)
                    if matches!(b.op, BinOp::BitAnd(_))
                        && integer(&b.right)
                            .is_some_and(|n| n > 1 && n.wrapping_add(1).is_power_of_two()) =>
                {
                    masked = true;
                    inner(&b.left)
                }
                _ => break,
            }
        }
        self.mark(x, &["Indexed"]);
        if scaled {
            self.mark(x, &["Scaled"]);
        }
        if masked {
            self.mark(x, &["LowMask"]);
        }
    }

    fn operand(&mut self, x: &Expr, op: &BinOp, y: &Expr, left: bool) {
        use BinOp::*;
        let Some(k) = key(x) else { return };
        let u = self.uses.entry(k).or_default();
        let f = &mut u.features;
        let n = integer(y);
        let float = u.kind == Kind::Float;
        match op {
            Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) | AddAssign(_) | SubAssign(_)
            | MulAssign(_) | DivAssign(_) | RemAssign(_)
                if float =>
            {
                f.insert("FloatArithmetic");
                if matches!(op, Mul(_) | MulAssign(_)) && inner(x) == inner(y) {
                    f.insert("Square");
                }
            }
            Lt(_) | Le(_) | Gt(_) | Ge(_) | Eq(_) | Ne(_) if float => {
                f.insert("FloatCompare");
            }
            Lt(_) | Le(_) if !left => {
                f.insert("UpperBound");
            }
            Gt(_) | Ge(_) if left => {
                f.insert("UpperBound");
            }
            Eq(_) | Ne(_) if n.is_some() => {
                let n = n.unwrap();
                f.insert("Compared");
                if n == 0 {
                    f.insert("ZeroTest");
                }
                u.comparisons.insert(n);
                if u.comparisons.len() > 1 {
                    f.insert("Alternatives");
                }
            }
            Div(_) | Rem(_) | DivAssign(_) | RemAssign(_) if !left => {
                f.insert("DivideBy");
            }
            Shl(_) | Shr(_) | ShlAssign(_) | ShrAssign(_) if !left => {
                f.insert("ShiftAmount");
            }
            AddAssign(_) | SubAssign(_) if left && n == Some(1) => {
                f.insert(if matches!(op, AddAssign(_)) {
                    "Increment"
                } else {
                    "Decrement"
                });
                f.insert("StoredBack");
            }
            BitAnd(_) if n.is_some_and(u32::is_power_of_two) => {
                f.insert("BitTest");
            }
            BitAndAssign(_) | BitOrAssign(_) | BitXorAssign(_) if left => {
                f.extend(["BitChange", "StoredBack"]);
            }
            _ => {}
        }
    }
}

fn place(e: &Expr) -> Option<(&Expr, Word)> {
    match inner(e) {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => Some((&u.expr, "Deref")),
        Expr::Index(i) => Some((&i.expr, "Displaced")),
        Expr::Field(f) => Some((&f.base, "Displaced")),
        _ => None,
    }
}

impl<'a> Visit<'a> for Function {
    fn visit_item(&mut self, _: &'a syn::Item) {}
    fn visit_local(&mut self, local: &'a syn::Local) {
        if let Pat::Ident(i) = &local.pat
            && let Some(init) = &local.init
        {
            // Unsuffixed literals can resolve to f64. Restrict inference
            // to a declared cast or an explicitly suffixed f32 literal.
            let ty = match inner(&init.expr) {
                Expr::Cast(c) => kind(&c.ty),
                Expr::Lit(x) if matches!(&x.lit, Lit::Float(v) if v.suffix()=="f32") => Kind::Float,
                _ => Kind::Unknown,
            };
            if ty != Kind::Unknown {
                self.uses.entry(i.ident.to_string()).or_default().kind = ty;
            }
        }
        visit::visit_local(self, local);
    }
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        *self.bindings.entry(p.ident.to_string()).or_default() += 1;
        visit::visit_pat_ident(self, p);
    }
    fn visit_pat_type(&mut self, p: &'a syn::PatType) {
        if let Pat::Ident(i) = &*p.pat {
            self.uses.entry(i.ident.to_string()).or_default().kind = kind(&p.ty);
        }
        visit::visit_pat_type(self, p);
    }
    fn visit_expr(&mut self, expr: &'a Expr) {
        match expr {
            Expr::Closure(_) => return,
            Expr::Binary(b) => {
                self.operand(&b.left, &b.op, &b.right, true);
                self.operand(&b.right, &b.op, &b.left, false);
            }
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => self.mark(&u.expr, &["Deref"]),
            Expr::Field(f) => self.mark(&f.base, &["Displaced"]),
            Expr::Index(i) => self.index(&i.expr, &i.index),
            Expr::Range(r) => {
                if let Some(end) = &r.end {
                    self.mark(end, &["UpperBound"]);
                }
            }
            Expr::Match(m) => {
                let mut values = BTreeSet::new();
                let mut variants = BTreeMap::<_, BTreeSet<_>>::new();
                for a in &m.arms {
                    if let Pat::Lit(p) = &a.pat
                        && let Lit::Int(n) = &p.lit
                        && let Ok(v) = n.base10_parse::<u32>()
                    {
                        values.insert(v);
                    } else if let Pat::Path(p) = &a.pat
                        && p.path.segments.len() == 2
                    {
                        // Only repeated unit variants of a single type.
                        // Tuple and struct patterns also inspect a payload.
                        variants
                            .entry(p.path.segments[0].ident.to_string())
                            .or_default()
                            .insert(p.path.segments[1].ident.to_string());
                    }
                }
                if values.len() >= 2 || variants.values().any(|set| set.len() >= 2) {
                    self.mark(&m.expr, &["Compared", "Alternatives"]);
                    if values.contains(&0) {
                        self.mark(&m.expr, &["ZeroTest"]);
                    }
                }
            }
            Expr::Cast(c) => {
                if self.kind(&c.expr) == Kind::Float && kind(&c.ty) == Kind::Integer {
                    self.mark(&c.expr, &["FloatConvert"]);
                } else if matches!(
                    primitive(&c.ty).as_deref(),
                    Some("u8" | "i8" | "u16" | "i16")
                ) {
                    self.mark(&c.expr, &["Narrow"]);
                }
            }
            Expr::Call(c) => {
                self.mark(&c.func, &["IndirectCall"]);
                for a in &c.args {
                    self.mark(a, &["Passed"]);
                }
            }
            Expr::MethodCall(c) => {
                let method = c.method.to_string();
                let x = &*c.receiver;
                if self.kind(x) == Kind::Float {
                    match method.as_str() {
                        "powi" if c.args.len() == 1 && integer(&c.args[0]) == Some(2) => {
                            self.mark(x, &["FloatArithmetic", "Square"])
                        }
                        "sqrt" | "abs" | "mul_add" | "recip" => self.mark(x, &["FloatArithmetic"]),
                        "max" | "min" | "clamp" => self.mark(x, &["FloatCompare"]),
                        _ => {}
                    }
                }
                match method.as_str() {
                    "copy_from_slice" | "clone_from_slice" if c.args.len() == 1 => {
                        self.mark(x, &["Deref", "CopyTo"]);
                        let source = match inner(&c.args[0]) {
                            Expr::Reference(r) => &*r.expr,
                            e => e,
                        };
                        self.mark(source, &["Deref", "CopyFrom"]);
                    }
                    "get" | "get_mut" if c.args.len() == 1 && self.kind(x) == Kind::Slice => {
                        self.index(x, &c.args[0])
                    }
                    _ => {
                        for a in &c.args {
                            self.mark(a, &["Passed"]);
                        }
                    }
                }
            }
            Expr::Assign(a) => {
                if let (Some((dst, to)), Some((src, from))) = (place(&a.left), place(&a.right)) {
                    self.mark(dst, &[to, "CopyTo"]);
                    self.mark(src, &[from, "CopyFrom"]);
                } else if place(&a.left).is_some() {
                    self.mark(&a.right, &["Stored"]);
                }
            }
            _ => {}
        }
        visit::visit_expr(self, expr);
    }
}

#[derive(Default)]
struct Corpus {
    parsed: usize,
    failed: usize,
    functions: usize,
    samples: BTreeMap<Word, usize>,
    rows: BTreeMap<Features, BTreeSet<Word>>,
}

impl Corpus {
    fn function(&mut self, sig: &syn::Signature, body: &syn::Block) {
        let mut f = Function::default();
        for arg in &sig.inputs {
            match arg {
                syn::FnArg::Typed(p) => f.visit_pat_type(p),
                syn::FnArg::Receiver(_) => {
                    f.bindings.insert("self".into(), 1);
                }
            }
        }
        f.visit_block(body);
        self.functions += 1;
        for (name, uses) in f.uses {
            // Discard shadowed and free identifiers, including function names
            // that would otherwise masquerade as an indirect call.
            if f.bindings.get(name.split('.').next().unwrap()) == Some(&1)
                && let Some(label) = uses.label(&name)
            {
                *self.samples.entry(label).or_default() += 1;
                self.rows.entry(uses.features).or_default().insert(label);
            }
        }
    }

    fn read(&mut self, path: &Path) -> io::Result<()> {
        let info = fs::symlink_metadata(path)?;
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        if info.is_dir() {
            if matches!(
                name.as_ref(),
                ".git"
                    | "target"
                    | "tests"
                    | "generated"
                    | "vendor"
                    | "benches"
                    | "fixtures"
                    | "third_party"
            ) {
                return Ok(());
            }
            for child in fs::read_dir(path)? {
                self.read(&child?.path())?;
            }
        } else if info.is_file()
            && path.extension().is_some_and(|s| s == "rs")
            && !name.contains("generated")
            && !name.ends_with("tests.rs")
        {
            let text = fs::read_to_string(path)?;
            if text.lines().take(6).any(|line| {
                let s = line.to_ascii_lowercase();
                [
                    "automatically generated",
                    "@generated",
                    "generated from",
                    "do not edit",
                ]
                .iter()
                .any(|tag| s.contains(tag))
            }) {
                return Ok(());
            }
            match syn::parse_file(&text) {
                Ok(file) => {
                    self.parsed += 1;
                    self.visit_file(&file);
                }
                Err(_) => self.failed += 1,
            }
        }
        Ok(())
    }

    fn unique(&self) -> BTreeSet<(Word, String)> {
        self.rows
            .iter()
            .filter(|(_, labels)| labels.len() == 1)
            .map(|(features, labels)| {
                (
                    *labels.first().unwrap(),
                    features.iter().copied().collect::<Vec<_>>().join(","),
                )
            })
            .collect()
    }
}

impl<'a> Visit<'a> for Corpus {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.function(&f.sig, &f.block);
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.function(&f.sig, &f.block);
    }
    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        if let Some(body) = &f.default {
            self.function(&f.sig, body);
        }
    }
}

fn main() -> io::Result<()> {
    let mut corpus = Corpus::default();
    let mut paths = std::env::args_os().skip(1).peekable();
    if paths.peek().is_none() {
        return Err(io::Error::other(
            "usage: role_corpus <crate-directory-or-rs-file>...",
        ));
    }
    for path in paths {
        corpus.read(Path::new(&path))?;
    }
    let rows = corpus.unique();
    eprintln!(
        "parsed={} invalid={} functions={} rows={} conflicting={}",
        corpus.parsed,
        corpus.failed,
        corpus.functions,
        rows.len(),
        corpus.rows.len() - rows.len()
    );
    for (label, samples) in &corpus.samples {
        eprintln!(
            "{label} samples={samples} unique={}",
            rows.iter().filter(|(l, _)| l == label).count()
        );
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (label, features) in rows {
        writeln!(out, "{label}\t{features}")?;
    }
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(code: &str) -> BTreeSet<(Word, String)> {
        let mut corpus = Corpus::default();
        corpus.visit_file(&syn::parse_file(code).unwrap());
        corpus.unique()
    }

    #[test]
    fn typed_uses_and_copy_direction() {
        let mined = rows(
            r#"
            fn f(dst: &mut [u32], src: &[u32], secret_handle: u32) {
                dst[0] = src[(secret_handle & 0x7ff) as usize];
            }
            fn float(x: f32) -> i32 { if x * x > 0.1 && x < 3.0 { x as i32 } else { 0 } }
            fn div(x: u32, y: u32) -> u32 { x / y }
            fn apply(cb: fn()) { cb(); }
        "#,
        );
        assert_eq!(
            mined,
            BTreeSet::from([
                ("destination", "CopyTo,Displaced".into()),
                ("source", "CopyFrom,Displaced".into()),
                ("handle", "Indexed,LowMask,Scaled".into()),
                (
                    "float_bits",
                    "FloatArithmetic,FloatCompare,FloatConvert,Square".into()
                ),
                ("divisor", "DivideBy".into()),
                ("callback", "IndirectCall".into()),
            ])
        );
    }

    #[test]
    fn labels_from_declared_casts_and_named_unit_variants() {
        let mined = rows(
            r#"
            fn choose(mode: Mode) -> u32 {
                match mode { Mode::A => 1, Mode::B => 2, _ => 0 }
            }
            fn squared(z: i32) -> f32 { let x = z as f32; x * x }
            fn inferred() -> f64 { let y = 2.0; y + 1.0 }
        "#,
        );
        assert_eq!(
            mined,
            BTreeSet::from([
                ("tag", "Alternatives,Compared".into()),
                ("float_bits", "FloatArithmetic,Square".into()),
            ])
        );
    }

    #[test]
    fn one_vote_per_pattern_and_no_weak_or_conflicting_uses() {
        let mined = rows(
            r#"
            fn first(mut counter: u32) { counter += 1; }
            fn second(mut count: u32) { count += 1; }
            fn shadow(x: f32) { let a = x * x; let x = 1; }
            fn float64(y: f64) -> f64 { y * y }
            fn no_scale(bytes: &[u8], i: usize) -> u8 { bytes[i] }
            fn bad(divisor: usize) { let n = 88 / divisor; let bit = 1 << divisor; }
            fn free() { callback(); }
            fn swap(a: &mut [u8]) { a[0] = a[1]; }
        "#,
        );
        assert_eq!(
            mined,
            BTreeSet::from([
                ("counter", "Increment,StoredBack".into()),
                ("pointer", "Displaced".into()),
            ])
        );
    }
}
