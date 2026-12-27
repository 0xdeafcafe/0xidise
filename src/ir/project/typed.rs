//! Typed entry points beside the lifted bodies, and the files that hold the
//! shared guest types. An entry point lays out the call exactly as the guest
//! caller would, then runs the unchanged body.
use super::{BTreeMap, BTreeSet, Files, LinkedGraph, RustFunction, Unit};
use crate::ir::Type;
use crate::ir::contracts::{Nominal, mentioned};
use crate::signatures::{Access, Contract, Parameter, Place, Shape};
use std::fmt::Write as _;

/// Crate defining each shared type that has methods. Others are in runtime.
pub(super) type Homes<'a> = BTreeMap<&'a str, &'a str>;

const REGISTERS: [&str; 8] = ["eax", "ecx", "edx", "ebx", "stack", "ebp", "esi", "edi"];

/// Import path of a shared type from inside the given crate.
pub(super) fn import(name: &str, owner: &str, homes: &Homes<'_>) -> String {
    match homes.get(name) {
        Some(&home) if home == owner => format!("crate::{name}"),
        Some(home) => format!("::ox_{home}::{name}"),
        None => format!("::ox_runtime::types::{name}"),
    }
}

/// Crates whose types a unit needs in its bodies, views and entry points.
pub(super) fn dependencies<'a>(
    unit: &Unit<'_>,
    graph: &LinkedGraph,
    owner: &str,
    homes: &Homes<'a>,
) -> BTreeSet<&'a str> {
    let mut names = BTreeSet::new();
    for (id, f) in &unit.functions {
        names.extend(mentioned(&f.source, &graph.types));
        if let Some(c) = graph.contracts.get(id) {
            names.extend(shapes(c).filter_map(Shape::nominal));
        }
    }
    for source in unit
        .views
        .iter()
        .map(|v| &v.source)
        .chain(unit.types.keys().map(|t| &graph.types[*t].source))
    {
        names.extend(mentioned(source, &graph.types));
    }
    names
        .into_iter()
        .filter_map(|name| homes.get(name).copied())
        .filter(|&home| home != owner)
        .collect()
}

pub(super) fn shapes(c: &Contract) -> impl Iterator<Item = &Shape> {
    c.parameters.iter().map(|p| &p.shape).chain([&c.result])
}

/// Guest words for one parameter, lowest address first.
fn words(p: &Parameter, name: &str) -> Vec<String> {
    match &p.shape {
        Shape::Unit => vec![],
        Shape::Bool => vec![format!("u32::from({name})")],
        Shape::Integer { bits: 64, .. } => {
            vec![format!("{name} as u32"), format!("({name} >> 32) as u32")]
        }
        Shape::Integer {
            bits: 32,
            signed: false,
        } => vec![name.into()],
        Shape::Integer { signed: false, .. } => vec![format!("u32::from({name})")],
        Shape::Integer { .. } => vec![format!("{name} as u32")],
        Shape::Float => vec![format!("{name}.to_bits()")],
        Shape::Double => vec![
            format!("{name}.to_bits() as u32"),
            format!("({name}.to_bits() >> 32) as u32"),
        ],
        Shape::Handle(_) | Shape::Enum(_) => vec![format!("{name}.0")],
        Shape::Record(n) => (0..n.unwrap_or(0))
            .map(|i| format!("{name}[{i}]"))
            .collect(),
    }
}

/// Parameters of the emitted body, as (name, type), and its generic bounds.
fn header(f: &RustFunction) -> Option<(Vec<(&str, &str)>, &str, bool)> {
    let start = f.source.find("pub fn ")?;
    let text = &f.source[start..f.source.find(" {\n")?];
    let (name, rest) = text.split_once('(')?;
    let bounds = name.split_once('<').map_or("", |p| &p.1[..p.1.len() - 1]);
    // The result follows the last closing parenthesis before an arrow.
    let at = rest.find("\n) ->").or_else(|| rest.find(") ->"))?;
    let fallible = rest[at..].contains("Result<");
    let separator = if rest.starts_with('\n') { ",\n" } else { ", " };
    let parameters = rest[..at]
        .split(separator)
        .map(|p| p.trim().trim_end_matches(','))
        .filter(|p| !p.is_empty())
        .map(|p| p.split_once(": "))
        .collect::<Option<Vec<_>>>()?;
    Some((parameters, bounds, fallible))
}

/// Emit a typed entry point. None if the body needs state the declared
/// interface cannot express, such as an incoming x87 stack.
fn entry(id: u32, f: &RustFunction, c: &Contract, name: &str, method: bool) -> Option<String> {
    let complete = c.complete() && !matches!(c.result, Shape::Integer { bits: 64, .. });
    let (parameters, bounds, fallible) = header(f)?;
    if !complete || parameters.iter().any(|(_, ty)| *ty == "Extended") {
        return None;
    }
    let binding = |p: &Parameter| {
        if method && p.name == "this" {
            if c.constructs { "at" } else { "self" }.to_owned()
        } else {
            p.name.clone()
        }
    };
    let mut used = BTreeSet::new();
    let mut frame = false;
    let mut stack = false;
    let mut arguments = Vec::new();
    let mut inputs = parameters.iter();
    for &slot in &f.used_inputs {
        let &(input, ty) = inputs.next()?;
        if let Some(p) = c.register(slot) {
            let name = binding(p);
            used.insert(p.name.as_str());
            arguments.push(if p.shape.nominal() == Some(ty) {
                if c.constructs && name == "at" {
                    format!("{ty}(at.0)")
                } else if p.access == Access::Value {
                    name
                } else {
                    format!("*{name}")
                }
            } else {
                words(p, &name).pop()?
            });
        } else if slot == 4 {
            stack = true;
            arguments.push("stack".into());
        } else {
            frame = true;
            arguments.push(if let Some(register) = REGISTERS.get(slot) {
                format!("frame.{register}")
            } else if let Some((register, lane)) =
                input.strip_prefix("xmm").and_then(|s| s.split_once('_'))
            {
                format!("frame.xmm[{register}][{lane}]")
            } else if matches!(input, "fs_base" | "gs_base") {
                format!("frame.{input}")
            } else {
                return None;
            });
        }
    }
    let mut lines = String::new();
    let mut adapter = None;
    if let Some(&(name, ty)) = inputs.next() {
        if ty.starts_with("impl FnMut") {
            adapter = Some("memory: &mut impl Memory<Error = E>".to_owned());
            arguments.push("|a, w| memory.read(a, w)".into());
        } else {
            adapter = Some(format!("{name}: {ty}"));
            arguments.push(name.into());
        }
    }
    if stack {
        // Without an adapter the body cannot read its stack arguments.
        let port = adapter.as_ref()?.split(':').next()?;
        let mut pushed = vec!["frame.return_address".to_owned()];
        for p in &c.parameters {
            if matches!(p.place, Place::Stack(_)) {
                used.insert(p.name.as_str());
                pushed.extend(words(p, &binding(p)));
            }
        }
        pushed.reverse();
        writeln!(
            lines,
            "    {port}.write_locals(frame.stack, 4, [{}])?;\n    let stack = frame.stack.wrapping_sub({});",
            pushed.join(", "),
            pushed.len() * 4
        )
        .unwrap();
        frame = true;
    }
    let mut signature = Vec::new();
    for p in &c.parameters {
        let name = binding(p);
        let access = match p.access {
            Access::Value => "",
            Access::Shared => "&",
            Access::Mutable => "&mut ",
        };
        signature.push(if name == "self" {
            format!("{access}self")
        } else if c.constructs && name == "at" {
            "at: GuestPointer".into()
        } else {
            let unused = if used.contains(p.name.as_str()) {
                ""
            } else {
                "_"
            };
            format!("{unused}{name}: {access}{}", p.shape.rust())
        });
    }
    if frame {
        signature.push("frame: &Frame".into());
    }
    signature.extend(adapter);
    let call = format!(
        "crate::{}({}){}",
        f.symbol,
        arguments.join(", "),
        if fallible { "?" } else { "" }
    );
    let word = if f.additional_outputs.is_empty() {
        "result"
    } else {
        "result.0"
    };
    let value = match &c.result {
        Shape::Unit => String::new(),
        Shape::Bool => format!("{word} as u8 != 0"),
        Shape::Integer {
            bits: 32,
            signed: false,
        }
        | Shape::Record(_) => word.into(),
        shape @ Shape::Integer { .. } => format!("{word} as {}", shape.rust()),
        Shape::Handle(name) | Shape::Enum(name) => format!("{name}({word})"),
        shape @ (Shape::Float | Shape::Double) => {
            let at = f.additional_outputs.iter().position(|t| *t == Type::F80)? + 1;
            let ty = shape.rust();
            format!("{ty}::from_bits(result.{at}.to_{ty}())")
        }
    };
    let ret = match &c.result {
        Shape::Record(_) => "u32".into(),
        shape => shape.rust(),
    };
    if value.is_empty() {
        writeln!(
            lines,
            "    {}{call};{}",
            if fallible { "" } else { "let _ = " },
            if fallible { "\n    Ok(())" } else { "" }
        )
        .unwrap();
    } else {
        writeln!(lines, "    let result = {call};").unwrap();
        writeln!(
            lines,
            "    {}",
            if fallible {
                format!("Ok({value})")
            } else {
                value
            }
        )
        .unwrap();
    }
    let error = if bounds.is_empty() {
        "DivideError"
    } else {
        "E"
    };
    let ret = match (fallible, ret.as_str()) {
        (true, ty) => format!(" -> Result<{ty}, {error}>"),
        (false, "()") => String::new(),
        (false, ty) => format!(" -> {ty}"),
    };
    let generics = if bounds.is_empty() {
        String::new()
    } else {
        format!("<{bounds}>")
    };
    Some(format!(
        "/// `{}`\n///\n/// Guest entry `{id:#010x}`.\npub fn {name}{generics}(\n    {},\n){ret} {{\n{lines}}}\n",
        c.text,
        signature.join(",\n    "),
    )
    .replace("(\n    ,\n)", "()"))
}

/// Bring exactly the runtime items a generated file mentions into scope.
fn imports(source: &str, owner: &str, graph: &LinkedGraph, homes: &Homes<'_>) -> String {
    let code = source
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    let words: BTreeSet<_> = code
        .split(|c: char| c != '_' && !c.is_ascii_alphanumeric())
        .collect();
    let mut uses = BTreeSet::new();
    for name in [
        "DivideError",
        "Frame",
        "FrameError",
        "Host",
        "Machine",
        "Memory",
        "TargetError",
        "WideMemory",
        "WordHost",
    ] {
        if words.contains(name) {
            uses.insert(format!("::ox_runtime::{name}"));
        }
    }
    for name in mentioned(source, &graph.types) {
        if !source.contains(&format!("pub struct {name}(")) {
            uses.insert(import(name, owner, homes));
        }
    }
    uses.iter().fold(String::new(), |mut out, path| {
        writeln!(out, "use {path};").unwrap();
        out
    })
}

/// Definitions of the types this crate owns, each with its class methods,
/// and entry points for the free functions of every named module.
pub(super) fn write(
    unit: &Unit<'_>,
    name: &str,
    graph: &LinkedGraph,
    homes: &Homes<'_>,
    lib: &mut String,
    files: &mut Files,
) {
    let mut methods = BTreeMap::<&str, String>::new();
    let mut free = BTreeMap::<&str, String>::new();
    for (&id, f) in &unit.functions {
        let Some(c) = graph.contracts.get(&id) else {
            continue;
        };
        if let Some(class) = &c.class {
            let taken = [
                &graph.types[class].source,
                methods.entry(class).or_default(),
            ]
            .iter()
            .any(|s| {
                s.contains(&format!("fn {}<", c.name)) || s.contains(&format!("fn {}(", c.name))
            });
            let local = if taken {
                format!("{}_{id:08x}", c.name)
            } else {
                c.name.clone()
            };
            if let Some(text) = entry(id, f, c, &local, true) {
                files.typed.insert(id);
                let out = methods.get_mut(class.as_str()).unwrap();
                for line in text.lines() {
                    if line.is_empty() {
                        out.push('\n');
                    } else {
                        writeln!(out, "    {line}").unwrap();
                    }
                }
                out.push('\n');
            }
        } else if let Some(text) = entry(id, f, c, &c.name, false) {
            files.typed.insert(id);
            let out = free.entry(&c.module).or_default();
            out.push_str(&text);
            out.push('\n');
        }
    }
    let mut pages = BTreeMap::<&str, String>::new();
    for (&ty, &module) in &unit.types {
        let page = pages.entry(module).or_default();
        writeln!(page, "{}", graph.types[ty].source.trim_end()).unwrap();
        page.push('\n');
        if let Some(text) = methods.get(ty).filter(|s| !s.is_empty()) {
            writeln!(page, "impl {ty} {{\n{}\n}}\n", text.trim_end()).unwrap();
        }
    }
    let mut add = |module: &str, suffix: &str, text: &str, public: bool| {
        let area = graph.homes.get(module).map_or("misc", String::as_str);
        let page = format!("{module}_{suffix}");
        let file = if area.is_empty() {
            format!("{page}.rs")
        } else {
            let file = format!("{area}/{page}.rs");
            writeln!(lib, "#[path = {file:?}]").unwrap();
            file
        };
        if public {
            writeln!(lib, "pub mod {page};").unwrap();
        } else {
            writeln!(lib, "mod {page};\npub use {page}::*;").unwrap();
        }
        let header = imports(text, name, graph, homes);
        files.add(
            &format!("crates/{name}/src/{file}"),
            format!("{header}\n{}\n", text.trim_end()),
        );
    };
    for (module, text) in &pages {
        add(module, "handle", text, false);
    }
    for (module, text) in &free {
        add(module, "api", text, true);
    }
}

/// Types without methods have no home of their own. Group them by the first
/// subsystem that uses them.
pub(super) fn shared(graph: &LinkedGraph, homes: &Homes<'_>, files: &mut Files) {
    let mut pages = BTreeMap::<&str, Vec<&Nominal>>::new();
    let mut areas = BTreeMap::new();
    for (id, c) in &graph.contracts {
        for name in shapes(c).filter_map(Shape::nominal) {
            areas.entry(name).or_insert(*id);
        }
    }
    for (name, ty) in &graph.types {
        if homes.contains_key(name.as_str()) {
            continue;
        }
        let area = areas
            .get(name.as_str())
            .or_else(|| ty.functions.first())
            .and_then(|id| graph.functions.get(id))
            .and_then(|f| f.symbol.split_once("::"))
            .and_then(|(module, _)| {
                let area = graph.homes.get(module)?;
                Some(match area.rsplit('/').next() {
                    Some("") | None => module,
                    Some(area) => area,
                })
            })
            .unwrap_or("misc");
        pages.entry(area).or_default().push(ty);
    }
    let mut root = String::from("//! Shared guest types. A handle grants no exclusive access.\n");
    for (area, types) in pages {
        writeln!(root, "mod {area};\npub use {area}::*;").unwrap();
        let body = types.iter().fold(String::new(), |mut out, ty| {
            writeln!(out, "{}\n", ty.source.trim_end()).unwrap();
            out
        });
        let mut header = String::new();
        if body.contains("impl Memory") {
            header.push_str("use crate::Memory;\n");
        }
        for name in mentioned(&body, &graph.types) {
            if !body.contains(&format!("pub struct {name}(")) {
                writeln!(header, "use super::{name};").unwrap();
            }
        }
        files.add(
            &format!("crates/runtime/src/types/{area}.rs"),
            format!("{header}\n{}\n", body.trim_end()),
        );
    }
    files.add("crates/runtime/src/types.rs", root);
}

/// One row per shared type.
pub(super) fn report(graph: &LinkedGraph, homes: &Homes<'_>) -> String {
    let mut out = String::from("type\tguest\tkind\tcrate\tfields\tfunctions\n");
    for (name, ty) in &graph.types {
        writeln!(
            out,
            "{name}\t{}\t{}\t{}\t{}\t{}",
            ty.origin.path,
            if ty.origin.enumeration {
                "enum"
            } else {
                "handle"
            },
            homes.get(name.as_str()).unwrap_or(&"runtime"),
            ty.fields.len(),
            ty.functions.len()
        )
        .unwrap();
    }
    out
}
