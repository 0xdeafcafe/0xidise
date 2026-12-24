//! Learn vector idioms from the names Rust authors give expressions.
//! Parse local files as syntax only. Never build, expand macros or run projects.
#[path = "../src/ir/cleanup/features.rs"]
mod features;
#[path = "../src/mlp.rs"]
#[allow(dead_code)]
mod mlp;
use features::{Features, Model, Term, classify, observe};
use std::{
    fs,
    io::{self, Write},
    path::Path,
};
use syn::{
    BinOp, Expr, Pat, Stmt,
    visit::{self, Visit},
};

fn label(name: &str) -> usize {
    let n = name.trim_matches('_').to_ascii_lowercase();
    let squared = ["squared", "_sq", "_sqr", "_sqr_", "_square"]
        .iter()
        .any(|s| n.contains(s))
        || matches!(
            n.as_str(),
            "d2" | "len2" | "dist2" | "distance2" | "norm2" | "magnitude2" | "length2"
        );
    if squared && (n.contains("dist") || n == "d2") {
        3
    } else if squared && ["len", "mag", "norm"].iter().any(|s| n.contains(s)) {
        2
    } else if n
        .split('_')
        .any(|s| matches!(s, "dot" | "dot2" | "dot3" | "dot4"))
    {
        1
    } else {
        0
    }
}

fn inner(mut x: &Expr) -> &Expr {
    loop {
        x = match x {
            Expr::Paren(p) => &p.expr,
            Expr::Group(g) => &g.expr,
            Expr::Reference(r) => &r.expr,
            Expr::Try(t) => &t.expr,
            Expr::Return(r) if r.expr.is_some() => r.expr.as_deref().unwrap(),
            _ => return x,
        }
    }
}
fn sub(x: &Expr) -> bool {
    matches!(inner(x),Expr::Binary(b) if matches!(b.op,BinOp::Sub(_)))
}
fn term(a: &Expr, b: &Expr) -> Term {
    Term {
        product: true,
        same: inner(a) == inner(b),
        difference: sub(a) || sub(b),
        constant: matches!(inner(a), Expr::Lit(_)) || matches!(inner(b), Expr::Lit(_)),
    }
}
fn scalar(x: &Expr, terms: &mut Vec<Term>) {
    if terms.len() > 4 {
        return;
    }
    match inner(x) {
        Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => {
            scalar(&b.left, terms);
            scalar(&b.right, terms);
        }
        Expr::Binary(b) if matches!(b.op, BinOp::Mul(_)) => terms.push(term(&b.left, &b.right)),
        Expr::MethodCall(c)
            if c.method == "powi"
                && matches!(c.args.first(),Some(Expr::Lit(l)) if matches!(&l.lit,syn::Lit::Int(n) if n.base10_digits()=="2")) =>
        {
            terms.push(term(&c.receiver, &c.receiver))
        }
        _ => terms.push(Term::default()),
    }
}

// Vector syntax leaves the dimension implicit. Expand over the supported
// widths, giving each source occurrence the same sampling weight.
fn vector(x: &Expr) -> Option<Term> {
    match inner(x) {
        Expr::MethodCall(c) if c.method == "dot" && c.args.len() == 1 => {
            Some(term(&c.receiver, &c.args[0]))
        }
        Expr::Call(c)
            if c.args.len() == 2
                && matches!(&*c.func,Expr::Path(p) if p.path.segments.last()?.ident=="dot") =>
        {
            Some(term(&c.args[0], &c.args[1]))
        }
        Expr::MethodCall(c)
            if c.args.is_empty()
                && matches!(
                    c.method.to_string().as_str(),
                    "length_squared"
                        | "norm_squared"
                        | "magnitude_squared"
                        | "mag_sq"
                        | "magnitude2"
                ) =>
        {
            Some(term(&c.receiver, &c.receiver))
        }
        Expr::MethodCall(c)
            if c.args.len() == 1
                && matches!(
                    c.method.to_string().as_str(),
                    "distance_squared" | "distance2"
                ) =>
        {
            Some(Term {
                product: true,
                same: true,
                difference: true,
                constant: false,
            })
        }
        _ => None,
    }
}
#[derive(Default)]
struct Corpus {
    rows: Vec<(Vec<Term>, usize)>,
    files: usize,
    failed: usize,
    scalar: usize,
}
impl Corpus {
    fn example(&mut self, name: &str, expr: &Expr) {
        let y = label(name);
        let mut terms = Vec::new();
        if vector(expr).is_some() {
            return; // Collected once at the call site below.
        }
        scalar(expr, &mut terms);
        if !(2..=4).contains(&terms.len()) || !terms.iter().any(|t| t.product) {
            return;
        }
        self.scalar += 1;
        self.rows.push((terms, y));
    }
    fn function(&mut self, sig: &syn::Signature, block: &syn::Block) {
        if let Some(Stmt::Expr(expr, _)) = block.stmts.last() {
            self.example(&sig.ident.to_string(), expr);
        }
    }
    fn read(&mut self, path: &Path) -> io::Result<()> {
        if path.is_symlink() {
            return Ok(());
        }
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        if path.is_dir() {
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
            let mut paths = fs::read_dir(path)?
                .map(|e| e.map(|e| e.path()))
                .collect::<io::Result<Vec<_>>>()?;
            paths.sort();
            for p in paths {
                self.read(&p)?
            }
        } else if path.extension().is_some_and(|s| s == "rs")
            && !name.contains("generated")
            && !name.ends_with("tests.rs")
        {
            let text = fs::read_to_string(path)?;
            if text.lines().take(6).any(|line| {
                let s = line.to_lowercase();
                s.contains("automatically generated")
                    || s.contains("@generated")
                    || s.contains("generated from")
                    || s.contains("do not edit")
            }) {
                return Ok(());
            }
            match syn::parse_file(&text) {
                Ok(file) => {
                    self.files += 1;
                    self.visit_file(&file)
                }
                Err(_) => self.failed += 1,
            }
        }
        Ok(())
    }
    fn add(&mut self, path: &Path) -> io::Result<()> {
        let mut data = Self::default();
        data.read(path)?;
        let mut counts = [0; 4];
        for (_, y) in &data.rows {
            counts[*y] += 1;
        }
        eprintln!(
            "{} parsed={} invalid={} arithmetic={} labels={counts:?}",
            path.display(),
            data.files,
            data.failed,
            data.scalar
        );
        self.rows.extend(data.rows);
        Ok(())
    }
}
impl<'a> Visit<'a> for Corpus {
    fn visit_expr(&mut self, expr: &'a Expr) {
        if matches!(expr, Expr::MethodCall(_) | Expr::Call(_))
            && let Some(t) = vector(expr)
        {
            let y = match expr {
                Expr::MethodCall(c) => label(&c.method.to_string()),
                _ => 1,
            };
            self.rows.push((vec![t], y));
        }
        visit::visit_expr(self, expr);
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.function(&f.sig, &f.block);
        visit::visit_item_fn(self, f)
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.function(&f.sig, &f.block);
        visit::visit_impl_item_fn(self, f)
    }
    fn visit_local(&mut self, s: &'a syn::Local) {
        let pat = match &s.pat {
            Pat::Type(p) => &*p.pat,
            p => p,
        };
        if let (Pat::Ident(p), Some(i)) = (pat, &s.init) {
            self.example(&p.ident.to_string(), &i.expr);
        }
        visit::visit_local(self, s)
    }
}
fn inputs(t: &[Term], n: usize) -> Features {
    if t.len() == 1 {
        observe(&[t[0]; 4][..n])
    } else {
        observe(t)
    }
}
fn score(model: &Model, data: &Corpus, report: bool) -> f32 {
    let mut matrix = [[0usize; 4]; 4];
    for (t, y) in &data.rows {
        for n in 2..=4 {
            matrix[*y][classify(model, &inputs(t, n))] += 1;
        }
    }
    if report {
        eprintln!("test confusion by label (3 widths per source row): {matrix:?}");
        let mut explicit = [[0usize; 4]; 4];
        let mut baseline = [[0usize; 4]; 4];
        for (t, y) in &data.rows {
            if t.len() > 1 {
                explicit[*y][classify(model, &observe(t))] += 1;
                // Control: choose the most specific available helper every time.
                let rule = if t.iter().any(|v| !v.product) {
                    0
                } else if t.iter().any(|v| !v.same) {
                    1
                } else if t.iter().any(|v| !v.difference) {
                    2
                } else {
                    3
                };
                baseline[*y][rule] += 1;
            }
        }
        eprintln!("test explicit scalar rule baseline: {baseline:?}");
        eprintln!("test explicit scalar only: {explicit:?}");
    }
    let mut total = 0.;
    let mut classes = 0;
    for (y, r) in matrix.iter().enumerate() {
        let n: usize = r.iter().sum();
        if n > 0 {
            total += r[y] as f32 / n as f32;
            classes += 1;
        }
    }
    total / classes as f32
}
fn main() -> io::Result<()> {
    let mut sets = [Corpus::default(), Corpus::default(), Corpus::default()];
    let mut split = 0;
    for path in std::env::args_os().skip(1) {
        if path == "--valid" {
            split = 1;
        } else if path == "--test" {
            split = 2;
        } else {
            sets[split].add(Path::new(&path))?
        }
    }
    let [train, valid, test] = sets;
    if valid.rows.is_empty() || test.rows.is_empty() {
        return Err(io::Error::other(
            "expected TRAIN... --valid VALID... --test TEST...",
        ));
    }
    let mut groups: [Vec<_>; 4] = std::array::from_fn(|_| vec![]);
    for (terms, y) in train.rows {
        groups[y].push(terms);
    }
    if groups.iter().any(Vec::is_empty) {
        return Err(io::Error::other("missing training class"));
    }
    let distinct = groups
        .iter()
        .flatten()
        .flat_map(|t| (2..=4).map(|n| inputs(t, n).map(f32::to_bits)))
        .collect::<std::collections::BTreeSet<_>>();
    eprintln!(
        "training rows={:?} distinct feature vectors={}",
        groups.each_ref().map(Vec::len),
        distinct.len()
    );
    let mut r = mlp::generator(0x4182_9bed);
    let mut net = Model::new(&mut r);
    let mut best = vec![];
    let mut high = -1.;
    let mut selected = 0;
    // Balance the four source labels, including the 'leave it alone' class.
    for step in 1..=100_000 {
        let y = r() as usize % 4;
        let t = &groups[y][r() as usize % groups[y].len()];
        let x = inputs(t, 2 + r() as usize % 3);
        net.update_with_rate(&x, y, 0.02 / (1. + step as f32 / 20000.));
        if step % 2000 == 0 {
            let value = score(&net, &valid, false);
            if value > high {
                high = value;
                selected = step;
                best = net.parameters().map(|p| *p).collect();
            }
        }
    }
    for (p, w) in net.parameters().zip(best) {
        *p = w;
    }
    eprintln!(
        "selected={selected} validation_macro_recall={high:.4} test_macro_recall={:.4}",
        score(&net, &test, true)
    );
    let mut stdout = io::stdout().lock();
    for p in net.parameters() {
        stdout.write_all(&p.to_le_bytes())?
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn collect_each_idiom_once_and_keep_scalar_negatives() {
        let file = syn::parse_file(
            r#"
            fn dot(a: V, b: V) -> f32 { a.x * b.x + a.y * b.y }
            fn length_squared(a: V) -> f32 { a.x.powi(2) + a.y.powi(2) }
            fn call(a: V,b: V) {
                let distance_squared = a.distance_squared(b);
                let projection = a.dot(b);
                let weighted = 0.3 * a.x + b.x;
            }
        "#,
        )
        .unwrap();
        let mut corpus = Corpus::default();
        corpus.visit_file(&file);
        let labels: Vec<_> = corpus.rows.iter().map(|(t, y)| (t.len(), *y)).collect();
        assert_eq!(labels, [(2, 1), (2, 2), (1, 3), (1, 1), (2, 0)]);
        assert!(corpus.rows[1].0.iter().all(|t| t.same));
        assert!(corpus.rows[2].0[0].difference);
    }
}
