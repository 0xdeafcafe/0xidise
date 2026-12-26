//! Learn structural suggestions from stripped code. No source path, symbol,
//! project, machine address or clean token is a model input.
mod learn;
#[allow(dead_code)]
#[path = "../../src/mlp.rs"]
mod mlp;
use quote::ToTokens;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{
    Expr,
    spanned::Spanned,
    visit::{self, Visit},
};

const N: usize = 128;
const K: usize = 9;
const LABELS: [&str; K] = [
    "guard", "loop", "match", "iterator", "option", "field", "method", "mutate", "result",
];
#[derive(Clone, Debug)]
struct Function {
    name: String,
    start: usize,
    end: usize,
    text: String,
    body: String,
    features: [f32; N],
    labels: [bool; K],
}
#[derive(Default)]
struct Index(Vec<Function>);
impl Index {
    fn add(&mut self, sig: &syn::Signature, block: &syn::Block, text: String) {
        let mut v = Facts {
            features: [0.; N],
            labels: [false; K],
            previous: 0,
        };
        v.visit_block(block);
        for x in &mut v.features {
            *x = x.ln_1p();
        }
        v.labels[6] = sig.receiver().is_some();
        let ret = sig.output.to_token_stream().to_string();
        v.labels[4] |= ret.split_whitespace().any(|s| s == "Option");
        v.labels[8] |= ret.split_whitespace().any(|s| s == "Result");
        self.0.push(Function {
            name: sig.ident.to_string(),
            start: sig.fn_token.span().start().line,
            end: block.brace_token.span.close().end().line,
            text,
            body: block.to_token_stream().to_string(),
            features: v.features,
            labels: v.labels,
        });
    }
}
impl<'a> Visit<'a> for Index {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.add(&f.sig, &f.block, f.to_token_stream().to_string())
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.add(&f.sig, &f.block, f.to_token_stream().to_string())
    }
}
struct Facts {
    features: [f32; N],
    labels: [bool; K],
    previous: usize,
}
impl<'a> Visit<'a> for Facts {
    fn visit_expr(&mut self, e: &'a Expr) {
        let kind = match e {
            Expr::If(i) => {
                if i.else_branch.is_none()
                    && matches!(
                        i.then_branch.stmts.last(),
                        Some(syn::Stmt::Expr(
                            Expr::Return(_) | Expr::Continue(_) | Expr::Break(_),
                            _
                        ))
                    )
                {
                    self.labels[0] = true;
                }
                1
            }
            Expr::ForLoop(_) | Expr::While(_) | Expr::Loop(_) => {
                self.labels[1] = true;
                2
            }
            Expr::Match(_) => {
                self.labels[2] = true;
                3
            }
            Expr::MethodCall(m) => match m.method.to_string().as_str() {
                "iter" | "iter_mut" | "into_iter" | "filter" | "fold" | "collect" | "enumerate"
                | "zip" => {
                    self.labels[3] = true;
                    4
                }
                "read" | "read_locals" | "load" => 5,
                "write" | "write_locals" | "store" => 6,
                "wrapping_add" | "wrapping_sub" => 7,
                "wrapping_mul" => 8,
                _ => 9,
            },
            Expr::Field(_) => {
                self.labels[5] = true;
                10
            }
            Expr::Assign(_) => {
                self.labels[7] = true;
                11
            }
            Expr::Binary(b) => match &b.op {
                syn::BinOp::Eq(_) | syn::BinOp::Ne(_) => 12,
                syn::BinOp::Lt(_) | syn::BinOp::Le(_) | syn::BinOp::Gt(_) | syn::BinOp::Ge(_) => 13,
                syn::BinOp::And(_) | syn::BinOp::Or(_) => 14,
                _ => {
                    if b.op.to_token_stream().to_string().ends_with('=') {
                        self.labels[7] = true;
                    }
                    15
                }
            },
            Expr::Call(_) => 16,
            Expr::Index(_) => 17,
            Expr::Return(_) => 18,
            Expr::Cast(_) => 19,
            Expr::Try(_) => 20,
            Expr::Break(_) => 21,
            Expr::Continue(_) => 22,
            Expr::Tuple(_) => 23,
            Expr::Reference(_) => 24,
            Expr::Unary(_) => 25,
            Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) if i.base10_digits() == "0" => 26,
                _ => 27,
            },
            Expr::Path(_) => 28,
            Expr::Struct(_) => 29,
            _ => 30,
        };
        self.features[kind] += 1.;
        self.features[32 + (self.previous * 31 + kind) % 96] += 1.;
        self.previous = kind;
        visit::visit_expr(self, e);
    }
}
#[derive(Default)]
struct Files(BTreeMap<PathBuf, Vec<Function>>);
impl Files {
    fn read(&mut self, path: &Path) -> &[Function] {
        self.0.entry(path.into()).or_insert_with(|| {
            let mut index = Index::default();
            if let Ok(file) = syn::parse_file(&fs::read_to_string(path).unwrap()) {
                index.visit_file(&file);
            }
            index.0
        })
    }
}
fn rough(root: &Path) -> BTreeMap<String, Function> {
    let mut files = Files::default();
    let mut out = BTreeMap::new();
    for row in fs::read_to_string(root.join("index.tsv"))
        .unwrap()
        .lines()
        .skip(1)
    {
        let cols: Vec<_> = row.split('\t').collect();
        let line: usize = cols[4].parse().unwrap();
        let path = Path::new(cols[3]);
        assert!(
            path.components()
                .all(|c| matches!(c, std::path::Component::Normal(_)))
        );
        let funcs = files.read(&root.join(path));
        if let Some(f) = funcs
            .iter()
            .find(|f| f.start >= line && f.start <= line + 8)
        {
            assert!(out.insert(cols[0].to_owned(), f.clone()).is_none());
        }
    }
    out
}
fn pair(source: &Path, out: &Path) {
    let recovered = rough(&out.join("export"));
    let mut clean = Files::default();
    let mut count = 0;
    for row in fs::read_to_string(out.join("locations.tsv"))
        .unwrap()
        .lines()
    {
        let mut cols = row.split('\t');
        let (Some(entry), Some(symbol), Some(loc)) = (cols.next(), cols.next(), cols.next()) else {
            continue;
        };
        let Some(f) = recovered.get(entry) else {
            continue;
        };
        let Some((file, line)) = loc
            .split_whitespace()
            .next()
            .and_then(|s| s.rsplit_once(':'))
        else {
            continue;
        };
        let Ok(line) = line.parse::<usize>() else {
            continue;
        };
        let file = Path::new(file);
        if !file.starts_with(source) || !file.is_file() {
            continue;
        }
        let mut candidates = clean
            .read(file)
            .iter()
            .filter(|c| c.start <= line && line <= c.end);
        let Some(c) = candidates.next() else { continue };
        if candidates.next().is_some() || !symbol.split("::").any(|s| s == c.name) {
            continue;
        }
        let dir = out.join("pairs").join(entry);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("rough.rs"), &f.text).unwrap();
        fs::write(dir.join("clean.rs"), &c.text).unwrap();
        fs::write(
            dir.join("origin.tsv"),
            format!(
                "{}\t{}\t{}\n",
                file.strip_prefix(source).unwrap().display(),
                c.start,
                c.name
            ),
        )
        .unwrap();
        count += 1;
    }
    eprintln!(
        "{} paired {count} of {} recovered entries",
        out.display(),
        recovered.len()
    );
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, src, out] if cmd == "pair" => pair(Path::new(src), Path::new(out)),
        [cmd, src, out] if cmd == "train" => learn::train(Path::new(src), Path::new(out)),
        [cmd, model, root] if cmd == "suggest" => learn::suggest(Path::new(model), Path::new(root)),
        _ => panic!("pair SOURCE BUILD | train CORPUS REPORT | suggest MODEL EXPORT"),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn index(src: &str) -> Function {
        let mut i = Index::default();
        i.visit_file(&syn::parse_file(src).unwrap());
        i.0.pop().unwrap()
    }
    #[test]
    fn method_and_control_flow() {
        let f = index(
            "impl X {\nfn run(&mut self)->Option<u8>{if self.ready {return None;} for x in self.items.iter(){self.count = *x;} Some(self.count)}\n}",
        );
        assert_eq!((f.start, f.end), (2, 2));
        assert_eq!(
            f.labels,
            [true, true, false, true, true, true, true, true, false]
        );
    }
    #[test]
    fn names_and_addresses_are_hidden() {
        assert_eq!(
            index("fn a(){foo(0x1234);}").features,
            index("fn b(){bar(0xabcdef);}").features
        );
    }
}
