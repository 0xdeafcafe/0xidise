//! Empty lines between the parts of a function.
//!
//! How long a statement is shows only once it is formatted. So [mark] puts a
//! note between two statements that may need an empty line, and [space] turns
//! it into one or drops it in the formatted text.

use super::flow::{names, text};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Block, Expr, ItemFn, Pat, Stmt, parse_quote};

const NOTE: &str = "let _ = \"__gap:";
/// A function with fewer lines has no empty ones.
const SHORT: usize = 6;

/// Format the written sources, given their paths relative to the export.
pub fn format_sources(root: &Path, sources: BTreeSet<PathBuf>) -> Result<(), String> {
    // Formatting is only for reading, so runs do not format. The output is
    // formatted once, when it is fully moved over or lifting has made big
    // progress (owner, 29 Dec): OXIDISE_FORMAT=yes for that final run.
    if !std::env::var("OXIDISE_FORMAT").is_ok_and(|v| v == "yes") {
        return Ok(());
    }
    let mut crates = BTreeMap::<PathBuf, Vec<PathBuf>>::new();
    for path in sources {
        let krate = if let Ok(path) = path.strip_prefix("crates")
            && let Some(name) = path.components().next()
        {
            Path::new("crates").join(name.as_os_str())
        } else if path.starts_with("replay") {
            PathBuf::from("replay")
        } else {
            PathBuf::new()
        };
        let file = path.strip_prefix(&krate).unwrap().to_owned();
        crates.entry(krate).or_default().push(file);
    }

    // One rustfmt per chunk of files, as many at once as there are cores:
    // each file is formatted on its own (skip_children), so the order does
    // not matter and the result is the same as one run per crate.
    const CHUNK: usize = 64;
    let jobs: Vec<(PathBuf, Vec<PathBuf>)> = crates
        .into_iter()
        .flat_map(|(krate, files)| {
            let dir = root.join(krate);
            files
                .chunks(CHUNK)
                .map(|c| (dir.clone(), c.to_vec()))
                .collect::<Vec<_>>()
        })
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let errors = std::sync::Mutex::new(Vec::<String>::new());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some((dir, files)) = jobs.get(i) else { break };
                let run = || -> Result<(), String> {
                    let status = std::process::Command::new("rustfmt")
                        .args(["--edition", "2024", "--config", "skip_children=true"])
                        .args(files)
                        .current_dir(dir)
                        .status()
                        .map_err(|e| format!("rustfmt: {e}"))?;
                    if !status.success() {
                        return Err(format!(
                            "rustfmt could not read the generated files in {}",
                            dir.display()
                        ));
                    }
                    for file in files {
                        let path = dir.join(file);
                        let error = |e| format!("{}: {e}", path.display());
                        let text = std::fs::read_to_string(&path).map_err(error)?;
                        std::fs::write(&path, space(&text)).map_err(error)?;
                    }
                    Ok(())
                };
                if let Err(why) = run() {
                    errors.lock().unwrap().push(why);
                }
            });
        }
    });
    let mut errors = errors.into_inner().unwrap();
    errors.sort();
    if let Some(first) = errors.into_iter().next() {
        return Err(first);
    }
    Ok(())
}

fn block_like(s: &Stmt) -> bool {
    let Stmt::Expr(e, _) = s else { return false };
    matches!(
        e,
        Expr::If(_) | Expr::Match(_) | Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_)
    )
}

fn leaves(s: &Stmt) -> bool {
    let out = |b: &Block| {
        matches!(b.stmts.last(), Some(Stmt::Expr(e, _))
            if matches!(e, Expr::Return(_) | Expr::Continue(_) | Expr::Break(_)))
    };
    match s {
        Stmt::Expr(Expr::If(i), _) => i.else_branch.is_none() && out(&i.then_branch),
        Stmt::Local(l) => l.init.as_ref().is_some_and(|i| i.diverge.is_some()),
        _ => false,
    }
}

fn is_let(s: &Stmt) -> bool {
    matches!(s, Stmt::Local(_)) && !leaves(s)
}

/// Whether a statement is there for what it does.
fn acts(s: &Stmt) -> bool {
    let Stmt::Expr(e, Some(_)) = s else {
        return false;
    };
    let mut e = e;
    while let Expr::Try(t) = e {
        e = &t.expr;
    }
    match e {
        Expr::Call(_) | Expr::MethodCall(_) => true,
        Expr::Assign(a) => !matches!(&*a.left, Expr::Path(_)),
        Expr::Binary(b) => !matches!(&*b.left, Expr::Path(_)),
        _ => false,
    }
}

struct Bound(BTreeSet<String>);

impl<'a> Visit<'a> for Bound {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.0.insert(p.ident.to_string());
    }
}

struct Mark;

/// A lifted body stays as it is.
fn is_lifted(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| text(a).contains(super::whole::NOTE))
}

impl VisitMut for Mark {
    fn visit_block_mut(&mut self, b: &mut Block) {
        visit_mut::visit_block_mut(self, b);
        let old = std::mem::take(&mut b.stmts);
        let first = old.iter().take_while(|s| leaves(s)).count();
        // Values that only a test at the top needs belong to it.
        let top = old.iter().take_while(|s| leaves(s) || is_let(s)).count();
        let guards = old[..top].iter().rposition(leaves).map_or(0, |n| n + 1);
        for (n, s) in old.iter().enumerate() {
            if n != 0 {
                let mut why = String::new();
                let lets = old[..n].iter().rev().take_while(|s| is_let(s)).count();
                let mut bound = Bound(BTreeSet::new());
                for s in &old[n - lets..n] {
                    if let Stmt::Local(l) = s {
                        bound.visit_pat(&l.pat as &Pat);
                    }
                }
                let used = bound.0.iter().any(|name| names(s, name));
                if n == first || n == guards || lets > 1 && acts(s) && used {
                    why.push('A');
                }
                if block_like(&old[n - 1]) {
                    why.push('B');
                }
                if block_like(s) {
                    why.push('C');
                }
                if n + 1 == old.len() && matches!(s, Stmt::Expr(_, None)) && !block_like(s) {
                    why.push('F');
                }
                if !why.is_empty() {
                    let why = format!("__gap:{why}");
                    b.stmts.push(parse_quote!(let _ = #why;));
                }
            }
            b.stmts.push(s.clone());
        }
    }
}

/// Note in the source of one function where an empty line may go.
pub fn mark(source: &str) -> String {
    let Ok(mut file) = syn::parse_file(source) else {
        return source.to_owned();
    };
    if source.contains("//") {
        // Comments would be lost.
        return source.to_owned();
    }
    for item in &mut file.items {
        match item {
            syn::Item::Fn(ItemFn { attrs, block, .. }) if !is_lifted(attrs) => {
                Mark.visit_block_mut(block);
            }
            syn::Item::Impl(i) => {
                for item in &mut i.items {
                    if let syn::ImplItem::Fn(f) = item
                        && !is_lifted(&f.attrs)
                    {
                        Mark.visit_block_mut(&mut f.block);
                    }
                }
            }
            _ => {}
        }
    }
    // Items keep the empty lines between them.
    let items = file.items.iter().map(text);
    let mut out = String::new();
    let mut before = false;
    for (item, text) in file.items.iter().zip(items) {
        let import = matches!(item, syn::Item::Use(_));
        if !out.is_empty() && !(before && import) {
            out.push('\n');
        }
        out.push_str(&docs(&text));
        out.push('\n');
        before = import;
    }
    out
}

/// Doc attributes as comments again.
fn docs(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("# [doc = \"") {
        let Some(end) = rest[at..].find("\"]") else {
            break;
        };
        // One comment of several lines stays one.
        let before = &rest[..at];
        if !(out.ends_with('\n') && before.trim().is_empty()) {
            out.push_str(before);
            out.push('\n');
        }
        let words = rest[at + 10..at + end].replace("\\\"", "\"");
        out.push_str(&format!("///{words}\n"));
        rest = &rest[at + end + 2..];
    }
    out + rest
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Lines of the block that a note on line `n` lies in.
fn own_lines(lines: &[&str], n: usize, at: usize) -> usize {
    let inside = |line: &&&str| line.is_empty() || indent(line) >= at;
    let mine = |line: &&&str| !line.trim_start().starts_with(NOTE);
    let before = lines[..n].iter().rev().take_while(inside).filter(mine);
    before.count() + lines[n..].iter().take_while(inside).filter(mine).count()
}

/// Turn the notes in formatted text into empty lines, or drop them.
pub fn space(source: &str) -> String {
    let lines: Vec<&str> = source.lines().collect();
    let note = |n: usize| lines[n].trim_start().starts_with(NOTE);
    // Lines from `n` on, or before it, that belong to one statement.
    let size = |mut n: usize, back: bool, at: usize| {
        let mut size = 0;
        loop {
            let next = if back { n.checked_sub(1) } else { Some(n) };
            let Some(line) = next.filter(|&l| l < lines.len()) else {
                break size;
            };
            let closes = indent(lines[line]) < at;
            if closes || note(line) && indent(lines[line]) == at {
                break size;
            }
            size += usize::from(!note(line));
            // The statement before a one-line statement starts at its indent.
            let whole = lines[line].trim_end();
            if back
                && indent(lines[line]) == at
                && size > 1
                && !whole.trim_start().starts_with(['}', ')', ']'])
            {
                break size;
            }
            if !back && indent(lines[line]) == at && size > 1 && !whole.ends_with('{') {
                break size;
            }
            n = if back { line } else { line + 1 };
        }
    };
    let mut out = String::new();
    for (n, line) in lines.iter().enumerate() {
        if !note(n) {
            // Functions of one block stand apart.
            let starts = ["pub fn ", "fn ", "///", "#["];
            let start = starts.iter().any(|s| line.trim_start().starts_with(s));
            let ends = |l: &&str| l.trim() == "}" && indent(l) == indent(line);
            if start && n.checked_sub(1).is_some_and(|n| ends(&lines[n])) {
                out.push('\n');
            }
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let at = indent(line);
        // The function around it, by its own indent.
        let opens = |l: &usize| lines[*l].contains("fn ") && indent(lines[*l]) < at;
        let top = (0..n).rev().find(opens).unwrap_or(0);
        let own = indent(lines[top]);
        let body = (top..lines.len()).find(|&l| lines[l].ends_with('{') && indent(lines[l]) == own);
        let body = body.unwrap_or(top);
        let close = (n..lines.len()).find(|&l| indent(lines[l]) <= own && !lines[l].is_empty());
        let total = (body + 1..close.unwrap_or(lines.len()))
            .filter(|&l| !note(l))
            .count();
        let why = line.trim_start().trim_start_matches(NOTE);
        // `if c {`, two lines and `}`.
        let wanted = why.contains('A')
            || why.contains('B') && size(n, true, at) >= 4
            || why.contains('C') && size(n + 1, false, at) >= 4
            || why.contains('F') && own_lines(&lines, n, at) > SHORT;
        if wanted && total >= SHORT {
            out.push('\n');
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_comment_of_several_lines_stays_whole() {
        let source =
            "#[doc = \" One.\"]\n#[doc = \" Two.\"]\nstruct A;\n#[doc = \" B.\"]\nstruct B;";
        let out = mark(source);
        assert!(out.contains("/// One.\n/// Two.\n"), "{out}");
        assert!(out.contains("\n\n/// B.\n"), "{out}");
    }

    #[test]
    fn a_lifted_body_gets_no_empty_lines() {
        let body = "fn f(n: u32) -> u32 { if n == 0 { return 1; } let a = g(n); a }";
        assert!(mark(body).contains("__gap"));
        let out = mark(&format!("#[doc = \" NOT CLEAN: a reason\"]\n{body}"));
        assert!(out.contains("/// NOT CLEAN: a reason\n"), "{out}");
        assert!(!out.contains("__gap"), "{out}");
    }

    #[test]
    fn parts_of_a_function_stand_apart() {
        let marked = mark(
            "fn f(n: u32) -> u32 { if n == 0 { return 1; } let a = g(n); let b = g(a); h(a, b); if a < b { h(b, a); h(a, a); } let c = g(b); c }",
        );
        assert_eq!(marked.matches("__gap").count(), 5, "{marked}");
        let formatted = r#"fn f(n: u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let _ = "__gap:AB";
    let a = g(n);
    let b = g(a);
    let _ = "__gap:A";
    h(a, b);
    let _ = "__gap:C";
    if a < b {
        h(b, a);
        h(a, a);
    }
    let _ = "__gap:B";
    let c = g(b);
    let _ = "__gap:F";
    c
}
"#;
        let want = "\
fn f(n: u32) -> u32 {
    if n == 0 {
        return 1;
    }

    let a = g(n);
    let b = g(a);

    h(a, b);

    if a < b {
        h(b, a);
        h(a, a);
    }

    let c = g(b);

    c
}
";
        assert_eq!(space(formatted), want);
    }

    #[test]
    fn functions_of_one_block_stand_apart() {
        let source = "impl A {\n    fn f() {\n    }\n    /// Text.\n    pub fn g() {\n    }\n}\n";
        assert_eq!(space(source), source.replace("    ///", "\n    ///"));
    }

    #[test]
    fn a_short_function_or_test_has_none() {
        let formatted =
            "fn f() {\n    if a {\n        b();\n    }\n    let _ = \"__gap:AB\";\n    c()\n}\n";
        assert!(!space(formatted).contains("\n\n"));
    }
}
