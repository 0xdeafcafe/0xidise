//! Check the final Rust independently of the linker's emission path.
//! The index records guest identities. Parse calls from the generated pages
//! so even a type-compatible retargeting is visible.
use super::{BTreeMap, BTreeSet, Path, fs, invalid, io};
use std::borrow::Cow;
use syn::visit::{self, Visit};

#[derive(Debug, Default)]
pub struct Wiring {
    pub functions: usize,
    pub calls: usize,
    pub cross_crate: usize,
    edges: BTreeMap<u32, Vec<u32>>,
}

impl Wiring {
    /// Compare exports of the same input by guest address. Names, file
    /// placement and lexical order may change. Repeated calls still count.
    pub fn compare(&self, before: &Self) -> io::Result<()> {
        let mut changes = Vec::new();
        for (pc, expected) in &before.edges {
            match self.edges.get(pc) {
                None => changes.push(format!("lost definition {pc:08x}")),
                Some(actual) if actual != expected => {
                    let mut counts = BTreeMap::<u32, (usize, usize)>::new();
                    for &target in expected {
                        counts.entry(target).or_default().0 += 1;
                    }
                    for &target in actual {
                        counts.entry(target).or_default().1 += 1;
                    }
                    for (target, (old, new)) in counts {
                        if old != new {
                            changes.push(format!(
                                "direct calls changed at {pc:08x} to {target:08x} ({old} -> {new})"
                            ));
                        }
                    }
                }
                _ => (),
            }
        }
        for pc in self
            .edges
            .keys()
            .filter(|pc| !before.edges.contains_key(pc))
        {
            changes.push(format!("added definition {pc:08x}"));
        }
        if changes.is_empty() {
            Ok(())
        } else {
            Err(invalid(changes.join(", ")))
        }
    }
}

#[derive(Default)]
struct Calls(Vec<String>);
impl<'ast> Visit<'ast> for Calls {
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*call.func {
            let path = &p.path;
            if path
                .segments
                .first()
                .is_some_and(|s| s.ident == "self" || s.ident == "super")
            {
                self.0.push(
                    path.segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect::<Vec<_>>()
                        .join("::"),
                );
            }
        }
        visit::visit_expr_call(self, call);
    }
}

struct Row<'a> {
    symbol: &'a str,
    owner: &'a str,
    file: &'a str,
    calls: &'a str,
}

/// Recheck a generated workspace against its original index.
pub fn check_project(dir: &Path) -> io::Result<Wiring> {
    let index = fs::read_to_string(dir.join("index.tsv"))?;
    let entries = match fs::read_to_string(dir.join("entries.tsv")) {
        Ok(s) => Some(s),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    verify(&index, entries.as_deref(), |path| {
        fs::read_to_string(dir.join(path)).map(Cow::Owned)
    })
}

pub(super) fn verify<'a>(
    index: &str,
    entries: Option<&str>,
    read: impl Fn(&str) -> io::Result<Cow<'a, str>>,
) -> io::Result<Wiring> {
    let mut defs = BTreeMap::new();
    let mut symbols = BTreeSet::new();
    let mut pages = BTreeMap::<_, BTreeMap<_, _>>::new();
    let mut crates = BTreeSet::new();
    let mut rows = index.lines();
    if rows.next() != Some("entry\tsymbol\tcrate\tfile\tline\tcallees") {
        return Err(invalid("invalid index.tsv header"));
    }
    for line in rows {
        let fields: Vec<_> = line.split('\t').collect();
        let [pc, symbol, owner, file, _, calls] = fields[..] else {
            return Err(invalid("invalid index row"));
        };
        let prefix = format!("crates/{owner}/src/");
        if !owner
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || owner.is_empty()
            || !file.starts_with(&prefix)
            || !file.ends_with(".rs")
            || file
                .split('/')
                .any(|p| matches!(p, "" | "." | "..") || p.contains('\\'))
            || pc.len() != 8
            || u32::from_str_radix(pc, 16).is_err()
        {
            return Err(invalid(format!("invalid index location for {pc}")));
        }
        let name = symbol.rsplit("::").next().unwrap();
        if defs
            .insert(
                pc,
                Row {
                    symbol,
                    owner,
                    file,
                    calls,
                },
            )
            .is_some()
            || !symbols.insert(symbol)
            || pages.entry(file).or_default().insert(name, pc).is_some()
        {
            return Err(invalid(format!("duplicate definition {pc} {symbol}")));
        }
        crates.insert(owner);
    }
    if let Some(report) = entries {
        let mut seen = BTreeSet::new();
        for row in report.lines().skip(1) {
            let fields: Vec<_> = row.split('\t').collect();
            let [pc, status, symbol, _, _, _, calls, ..] = fields[..] else {
                return Err(invalid("invalid entries.tsv row"));
            };
            if !seen.insert(pc) {
                return Err(invalid(format!("duplicate candidate {pc}")));
            }
            match (status, defs.get(pc)) {
                ("skipped", None) => (),
                ("emitted" | "external" | "bridged" | "frame_block", Some(def))
                    if def.symbol == symbol && def.calls == calls => {}
                _ => return Err(invalid(format!("index disagrees with entries.tsv at {pc}"))),
            }
        }
        if let Some(pc) = defs.keys().find(|pc| !seen.contains(**pc)) {
            return Err(invalid(format!("missing candidate {pc}")));
        }
    }
    let root = read("src/lib.rs")?;
    let manifest = read("Cargo.toml")?;
    let root = root.lines().collect::<BTreeSet<_>>();
    let manifest = manifest.lines().collect::<BTreeSet<_>>();
    let mut links = BTreeMap::new();
    for owner in crates {
        let lib = read(&format!("crates/{owner}/src/lib.rs"))?;
        let cargo = read(&format!("crates/{owner}/Cargo.toml"))?;
        if !root.contains(format!("pub use ::ox_{owner}::*;").as_str())
            || !manifest.contains(format!("ox_{owner} = {{ path = \"crates/{owner}\" }}").as_str())
        {
            return Err(invalid(format!("missing root export for ox_{owner}")));
        }
        links.insert(owner, (lib, cargo));
    }
    // Rust takes a name only once per module, and reports a name that two
    // exports share only where it is used.
    let mut topics = BTreeMap::<&str, usize>::new();
    for (owner, (lib, _)) in &links {
        let lib: &str = lib;
        let mut names = BTreeSet::new();
        for line in lib.lines() {
            let import = line
                .strip_prefix("use ::")
                .and_then(|l| l.strip_suffix(';'))
                .and_then(|l| l.rsplit("::").next());
            let public = line.strip_prefix("pub mod ");
            let module = public
                .or_else(|| line.strip_prefix("mod "))
                .map(|l| l.trim_end_matches([';', ' ', '{']));
            if let Some(name) = import.or(module)
                && !names.insert(name)
            {
                return Err(invalid(format!("ox_{owner} defines {name} twice")));
            }
            if public.is_some() {
                *topics.entry(module.unwrap()).or_default() += 1;
            }
        }
    }
    for (topic, _) in topics.iter().filter(|(_, n)| **n > 1) {
        if !root.contains(format!("pub mod {topic} {{").as_str()) {
            return Err(invalid(format!("{topic} is ambiguous in the root crate")));
        }
    }
    let mut checked = Wiring::default();
    let mut imports = BTreeSet::new();
    for (file, mut names) in pages {
        let text = read(file)?;
        // Follow the generated module declaration and public re-export. An
        // orphaned source file can look correct while never reaching rustc.
        let first = &defs[names.first_key_value().unwrap().1];
        let lib = &links[first.owner].0;
        let relative = file.split_once("/src/").unwrap().1;
        let declaration = if relative.contains('/') {
            let marker = format!("#[path = {relative:?}]\n");
            lib.split_once(&marker)
                .and_then(|(_, rest)| rest.lines().next())
        } else {
            let page = relative.strip_suffix(".rs").unwrap();
            let decl = format!("mod {page};");
            lib.lines()
                .find(|l| l.strip_prefix("pub ").unwrap_or(l) == decl)
        }
        .ok_or_else(|| invalid(format!("orphaned page {file}")))?;
        let exported = if let Some((topic, _)) = first.symbol.split_once("::") {
            declaration == format!("pub mod {topic};")
                || declaration
                    .strip_prefix("mod ")
                    .and_then(|l| l.strip_suffix(';'))
                    .is_some_and(|page| {
                        lib.split_once(&format!("pub mod {topic} {{\n"))
                            .and_then(|(_, s)| s.split_once("\n}"))
                            .is_some_and(|(body, _)| {
                                body.contains(&format!("pub use super::{page}::*;"))
                            })
                    })
        } else {
            declaration
                .strip_prefix("mod ")
                .and_then(|l| l.strip_suffix(';'))
                .is_some_and(|page| lib.lines().any(|l| l == format!("pub use {page}::*;")))
        };
        if !exported {
            return Err(invalid(format!("missing public export for {file}")));
        }
        let uses = text
            .lines()
            .filter(|l| l.starts_with("use super::"))
            .collect::<BTreeSet<_>>();
        let ast = syn::parse_file(&text).map_err(|e| invalid(format!("{file}: {e}")))?;
        for item in ast.items {
            let syn::Item::Fn(f) = item else {
                continue;
            };
            let name = f.sig.ident.to_string();
            let Some(pc) = names.remove(name.as_str()) else {
                return Err(invalid(format!("unexpected function {file} {name}")));
            };
            let caller = &defs[pc];
            if !matches!(f.vis, syn::Visibility::Public(_)) {
                return Err(invalid(format!("{pc} is no longer public")));
            }
            let mut targets = Vec::new();
            let mut expected = Vec::new();
            for addr in caller.calls.split(',').filter(|s| !s.is_empty()) {
                let target = defs
                    .get(addr)
                    .ok_or_else(|| invalid(format!("{pc} calls missing {addr}")))?;
                targets.push(
                    u32::from_str_radix(addr, 16).map_err(|_| invalid("invalid call target"))?,
                );
                let prefix = if caller.symbol.contains("::") {
                    "super"
                } else {
                    "self"
                };
                expected.push(format!("{prefix}::{}", target.symbol));
                let item = target.symbol.split("::").next().unwrap();
                if prefix == "self"
                    && target.file != caller.file
                    && !uses.contains(format!("use super::{item};").as_str())
                {
                    return Err(invalid(format!("{pc} missing import for {addr} in {file}")));
                }
                if caller.owner != target.owner {
                    imports.insert((caller.owner, target.owner, target.symbol));
                    checked.cross_crate += 1;
                }
            }
            let mut calls = Calls::default();
            calls.visit_block(&f.block);
            // Branch inversion can legitimately reverse lexical order.
            expected.sort_unstable();
            calls.0.sort_unstable();
            if calls.0 != expected {
                return Err(invalid(format!(
                    "wiring mismatch at {pc} ({file}): expected {expected:?}, found {:?}",
                    calls.0
                )));
            }
            targets.sort_unstable();
            checked
                .edges
                .insert(u32::from_str_radix(pc, 16).unwrap(), targets);
            checked.calls += expected.len();
            checked.functions += 1;
        }
        if let Some((name, pc)) = names.first_key_value() {
            return Err(invalid(format!("missing {pc} {name} in {file}")));
        }
    }
    // A chosen layout leaves out the dependencies it lists as conflicts.
    let conflicts = read("layout-conflicts.tsv").unwrap_or_default();
    let omitted: BTreeSet<_> = conflicts
        .lines()
        .skip(1)
        .filter_map(|line| {
            let mut fields = line.split('\t').skip(3);
            Some((fields.next()?, fields.next()?))
        })
        .collect();
    for (owner, dep, symbol) in imports {
        if omitted.contains(&(owner, dep)) {
            continue;
        }
        let (lib, cargo) = &links[owner];
        let item = symbol.split("::").next().unwrap();
        let import = format!("use ::ox_{dep}::{item};");
        // The module of a topic spread over crates names each function.
        let joined = lib
            .split_once(&format!("mod {item} {{\n"))
            .and_then(|(_, s)| s.split_once("\n}"))
            .is_some_and(|(body, _)| {
                let import = format!("pub(crate) use ::ox_{dep}::{symbol};");
                body.lines().any(|l| l.trim_start() == import)
            });
        let dependency = format!("ox_{dep} = {{ path = \"../{dep}\" }}");
        if !(joined || lib.lines().any(|l| l == import)) || !cargo.lines().any(|l| l == dependency)
        {
            return Err(invalid(format!(
                "missing import ox_{dep}::{item} in ox_{owner}"
            )));
        }
    }
    Ok(checked)
}
