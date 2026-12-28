//! Check a hand-written Rust function against the original machine code. Both
//! start from the same registers and memory. The original runs in the replay
//! interpreter with its real callees. The rewrite runs in its own process and
//! asks for each guest access and call.
use super::calls::replay::{Event, Machine, Returned, World, mix, plausible};
use super::image::Image;
use super::lift::INPUTS;
use super::profile::ResultRegisters;
use super::{Externals, Profile, STACK, calls, regions};
use crate::ir::{
    DIVISION_SOURCE, EXTENDED_SOURCE, FLOAT32_SOURCE, HOST_SOURCE, MEMORY_SOURCE, Symbols,
};
use crate::signatures::{Contract, Place, Shape, Table};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

/// Entry stack pointer. Memory this close to it is the frame, not a result.
const ESP: u32 = 0x7000_0000;
const FRAME: std::ops::Range<u32> = 0x6ff0_0000..0x7001_0000;
/// Return addresses and arguments for calls the rewrite makes.
const SCRATCH: u32 = 0x6ff8_0000;
const FS: u32 = 0x6000_0000;
const FUEL: usize = 2_000_000;
const CONTRADICTED: &str =
    "  the code contradicts the signature, so registers come from parameter names\n";

pub struct Options {
    pub entry: u32,
    pub profile: Profile,
    pub signatures: Option<Table>,
    /// Name of the function in the rewrite. The first `pub fn` otherwise.
    pub function: Option<String>,
    /// An adapter with the raw interface that calls the rewrite.
    pub bind: Option<std::path::PathBuf>,
    /// Directory of the crate the rewrite belongs to, with its `lib.rs`. The
    /// whole crate is compiled, so the rewrite can call its other functions.
    pub root: Option<std::path::PathBuf>,
    pub cases: usize,
    /// Cases to run instead of made-up ones, in the recorded format.
    pub inputs: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Equal,
    Different,
    /// No case reached a return in the original.
    Undecided,
}

pub struct Report {
    pub verdict: Verdict,
    pub text: String,
    /// Inputs and the original's results. Feed it back through `inputs`.
    pub record: String,
}

#[derive(Clone, Debug, PartialEq)]
enum Kind {
    Unit,
    Bool,
    Integer {
        bits: u32,
        signed: bool,
    },
    Float,
    Double,
    /// `[u32; N]`, a record passed by value.
    Words(u32),
    /// A tuple struct over one guest word, and how it is borrowed.
    Handle(String, &'static str),
}

impl Kind {
    fn parse(ty: &syn::Type) -> Result<Self, String> {
        let bad = || {
            Err("cannot bind this type. Expected (), bool, an integer, f32, f64, [u32; N] or a one-word tuple struct by value or reference. Otherwise bind it with an adapter, see --bind".to_owned())
        };
        Ok(match ty {
            syn::Type::Tuple(t) if t.elems.is_empty() => Self::Unit,
            syn::Type::Paren(t) => Self::parse(&t.elem)?,
            syn::Type::Reference(r) => {
                let borrow = if r.mutability.is_some() { "&mut " } else { "&" };
                match Self::parse(&r.elem)? {
                    Self::Handle(name, "") => Self::Handle(name, borrow),
                    _ => return bad(),
                }
            }
            syn::Type::Array(a) => {
                let syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Int(n),
                    ..
                }) = &a.len
                else {
                    return bad();
                };
                if Self::parse(&a.elem)?
                    != (Self::Integer {
                        bits: 32,
                        signed: false,
                    })
                {
                    return bad();
                }
                Self::Words(n.base10_parse().map_err(|e| e.to_string())?)
            }
            syn::Type::Path(p) if p.qself.is_none() => {
                let last = p.path.segments.last().unwrap();
                if !last.arguments.is_none() {
                    return bad();
                }
                let name = last.ident.to_string();
                match name.as_str() {
                    "bool" => Self::Bool,
                    "f32" => Self::Float,
                    "f64" => Self::Double,
                    "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" => Self::Integer {
                        bits: name[1..].parse().unwrap(),
                        signed: name.starts_with('i'),
                    },
                    _ => {
                        let path = p.path.segments.iter().map(|s| s.ident.to_string());
                        Self::Handle(path.collect::<Vec<_>>().join("::"), "")
                    }
                }
            }
            _ => return bad(),
        })
    }

    fn words(&self) -> u32 {
        match self {
            Self::Unit => 0,
            Self::Integer { bits: 64, .. } | Self::Double => 2,
            Self::Words(n) => *n,
            _ => 1,
        }
    }

    /// A Rust expression for the argument whose first word is `w[at]`.
    fn argument(&self, at: u32) -> String {
        match self {
            Self::Unit => "()".into(),
            Self::Bool => format!("w[{at}] != 0"),
            Self::Integer { bits: 64, signed } => format!(
                "(u64::from(w[{at}]) | u64::from(w[{}]) << 32) as {}64",
                at + 1,
                if *signed { "i" } else { "u" }
            ),
            Self::Integer { bits, signed } => {
                format!("w[{at}] as {}{bits}", if *signed { "i" } else { "u" })
            }
            Self::Float => format!("f32::from_bits(w[{at}])"),
            Self::Double => format!(
                "f64::from_bits(u64::from(w[{at}]) | u64::from(w[{}]) << 32)",
                at + 1
            ),
            Self::Words(n) => {
                let words: Vec<_> = (at..at + n).map(|i| format!("w[{i}]")).collect();
                format!("[{}]", words.join(", "))
            }
            Self::Handle(name, borrow) => format!("{borrow}{name}(w[{at}])"),
        }
    }

    /// The result `v` as raw bits.
    fn answer(&self) -> Result<&'static str, String> {
        Ok(match self {
            Self::Unit => "0",
            Self::Bool => "u64::from(v)",
            Self::Integer { bits: 64, .. } => "v as u64",
            Self::Integer { .. } => "u64::from(v as u32)",
            Self::Float => "u64::from(v.to_bits())",
            Self::Double => "v.to_bits()",
            Self::Handle(_, "") => "u64::from(v.0)",
            Self::Handle(..) | Self::Words(_) => {
                return Err("a result must be a value of at most eight bytes".into());
            }
        })
    }

    /// The caller only reads as much of EAX as the type holds.
    fn narrow(&self, bits: u64) -> u64 {
        match self {
            Self::Unit => 0,
            Self::Bool => u64::from(bits as u8 != 0),
            Self::Integer { bits: n, .. } if *n < 64 => bits & ((1 << n) - 1),
            _ => bits,
        }
    }

    fn same(&self, a: u64, b: u64) -> bool {
        match self {
            Self::Float => {
                let [x, y] = [a, b].map(|v| f32::from_bits(v as u32));
                a == b || x.is_nan() && y.is_nan()
            }
            Self::Double => a == b || f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan(),
            _ => self.narrow(a) == self.narrow(b),
        }
    }

    fn show(&self, bits: u64) -> String {
        match self {
            Self::Float => format!("{:?} ({bits:08x})", f32::from_bits(bits as u32)),
            Self::Double => format!("{:?} ({bits:016x})", f64::from_bits(bits)),
            _ => format!("{:#x}", self.narrow(bits)),
        }
    }

    fn shape(s: &Shape) -> Self {
        match s {
            Shape::Unit => Self::Unit,
            Shape::Bool => Self::Bool,
            Shape::Integer { bits, signed } => Self::Integer {
                bits: (*bits).into(),
                signed: *signed,
            },
            Shape::Float => Self::Float,
            Shape::Double => Self::Double,
            Shape::Handle(name) | Shape::Enum(name) => Self::Handle(name.clone(), ""),
            Shape::Record(n) => Self::Words(n.unwrap_or(0)),
        }
    }

    /// Types may be renamed in a rewrite, but not change size or register.
    fn fits(&self, declared: &Self) -> bool {
        let float = |k: &Self| matches!(k, Self::Float | Self::Double);
        self.words() == declared.words() && float(self) == float(declared)
    }
}

/// The rewrite's own signature.
struct Interface {
    name: String,
    /// None is the guest itself.
    parameters: Vec<(String, Option<Kind>)>,
    result: Kind,
    fallible: bool,
}

fn guest(ty: &syn::Type, generics: &BTreeSet<String>) -> bool {
    let known = ["Memory", "WideMemory", "Host", "WordHost", "Guest"];
    match ty {
        syn::Type::Reference(r) => guest(&r.elem, generics),
        syn::Type::ImplTrait(t) => t.bounds.iter().any(|b| match b {
            syn::TypeParamBound::Trait(t) => {
                let last = t.path.segments.last().unwrap();
                known.iter().any(|k| last.ident == k)
            }
            _ => false,
        }),
        syn::Type::Path(p) => {
            let last = p.path.segments.last().unwrap().ident.to_string();
            generics.contains(&last) || known.contains(&last.as_str())
        }
        _ => false,
    }
}

impl Interface {
    fn parse(source: &str, function: Option<&str>) -> Result<Self, String> {
        let file = syn::parse_file(source).map_err(|e| format!("cannot parse: {e}"))?;
        let f = file
            .items
            .iter()
            .find_map(|item| match item {
                syn::Item::Fn(f) => match function {
                    Some(name) => f.sig.ident == name,
                    None => matches!(f.vis, syn::Visibility::Public(_)),
                }
                .then_some(f),
                _ => None,
            })
            .ok_or("no such free function. Bind a method with an adapter, see --bind")?;
        let generics = f.sig.generics.type_params();
        let generics = generics.map(|p| p.ident.to_string()).collect();
        let mut parameters = Vec::new();
        for (n, input) in f.sig.inputs.iter().enumerate() {
            let syn::FnArg::Typed(p) = input else {
                return Err("write a method as a free function taking `this`".into());
            };
            let name = match &*p.pat {
                syn::Pat::Ident(i) => i.ident.to_string(),
                _ => format!("parameter {}", n + 1),
            };
            let kind = if guest(&p.ty, &generics) {
                None
            } else {
                Some(Kind::parse(&p.ty).map_err(|e| format!("{name}: {e}"))?)
            };
            parameters.push((name.trim_start_matches('_').to_owned(), kind));
        }
        let (mut result, mut fallible) = (Kind::Unit, false);
        if let syn::ReturnType::Type(_, ty) = &f.sig.output {
            let mut ty = &**ty;
            if let syn::Type::Path(p) = ty
                && let last = p.path.segments.last().unwrap()
                && last.ident == "Result"
                && let syn::PathArguments::AngleBracketed(a) = &last.arguments
                && let Some(syn::GenericArgument::Type(inner)) = a.args.first()
            {
                fallible = true;
                ty = inner;
            }
            result = Kind::parse(ty).map_err(|e| format!("result: {e}"))?;
        }
        Ok(Self {
            name: f.sig.ident.to_string(),
            parameters,
            result,
            fallible,
        })
    }

    fn arguments(&self) -> impl Iterator<Item = (&str, &Kind)> {
        self.parameters
            .iter()
            .filter_map(|(n, k)| Some((n.as_str(), k.as_ref()?)))
    }

    /// Where each argument lives when the original is entered.
    fn places(&self, contract: Option<&Contract>) -> Result<Vec<Place>, String> {
        let Some(c) = contract else {
            let mut word = 1;
            return Ok(self
                .arguments()
                .map(|(name, kind)| {
                    let name = if name == "this" { "ecx" } else { name };
                    let slot = INPUTS.iter().position(|r| *r == name && name != "stack");
                    slot.map_or_else(
                        || {
                            word += kind.words();
                            Place::Stack(word - kind.words())
                        },
                        Place::Register,
                    )
                })
                .collect());
        };
        let expected = c.parameters.iter().map(|p| Kind::shape(&p.shape));
        let fits = self.arguments().count() == c.parameters.len()
            && self.arguments().zip(expected).all(|((_, a), b)| a.fits(&b))
            && self.result.fits(&Kind::shape(&c.result));
        if !fits {
            let parameters = c.parameters.iter();
            let parameters = parameters.map(|p| format!("{}: {}", p.name, p.shape.rust()));
            return Err(format!(
                "the signature is ({}) -> {}, besides any memory or host parameter",
                parameters.collect::<Vec<_>>().join(", "),
                c.result.rust()
            ));
        }
        Ok(c.parameters.iter().map(|p| p.place.clone()).collect())
    }

    /// The rewrite's module, with the call at the end so that inner comments
    /// stay first, line numbers hold and private items are in reach.
    fn module(&self, source: &str, adapter: Option<&str>) -> Result<String, String> {
        let mut at = 0;
        let mut arguments = Vec::new();
        for (_, kind) in &self.parameters {
            if let Some(kind) = kind {
                arguments.push(kind.argument(at));
                at += kind.words();
            } else {
                arguments.push("guest".into());
            }
        }
        let call = format!("{}({})", self.name, arguments.join(", "));
        let answer = self.result.answer()?;
        let body = if self.fallible {
            format!("let v = {call}.ok()?;")
        } else {
            format!("let v = {call};")
        };
        let entry = format!(
            "pub fn replay_entry(guest: &mut Guest, w: &[u32]) -> Option<u64> {{\n{body}\nSome({answer})\n}}\n"
        );
        Ok(match adapter {
            Some(adapter) => format!(
                "{source}\nuse crate::*;\npub mod replay_adapter {{\nuse super::*;\n{adapter}\n{entry}}}\n"
            ),
            None => format!(
                "{source}\nuse crate::*;\npub mod replay_adapter {{\nuse super::*;\n{entry}}}\n"
            ),
        })
    }
}

fn program() -> String {
    format!(
        "#![allow(warnings)]\n// Lets a rewrite import from the exported runtime crate.\nextern crate self as ox_runtime;\n{DIVISION_SOURCE}\n{MEMORY_SOURCE}\n{HOST_SOURCE}\n{FLOAT32_SOURCE}\n{EXTENDED_SOURCE}\n{}\nmod rewrite;\n",
        include_str!("oracle/guest.rs"),
    )
}

/// A scratch directory and the process in it, both gone at the end.
struct Harness {
    dir: std::path::PathBuf,
    child: Option<Child>,
    lines: mpsc::Receiver<String>,
}

impl Drop for Harness {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn copy_sources(from: &std::path::Path, to: &std::path::Path) -> Result<(), String> {
    for entry in std::fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            std::fs::create_dir(&target).map_err(|e| e.to_string())?;
            copy_sources(&path, &target)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            std::fs::copy(&path, &target).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

enum Request {
    Read(u32, u32),
    Write(u32, u32, u32),
    Call(u32, [u32; 8], Vec<u32>),
    Done(u64),
    Failed,
    Panicked,
}

impl Harness {
    fn build(
        module: &str,
        path: &std::path::Path,
        root: Option<&std::path::Path>,
    ) -> Result<Self, String> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("oxidise-replay-{}-{n}", std::process::id()));
        std::fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let (_, lines) = mpsc::channel();
        let harness = Self {
            dir,
            child: None,
            lines,
        };
        let source = harness.dir.join("main.rs");
        let mut copy = harness.dir.join("rewrite.rs");
        let mut program = program();
        if let Some(root) = root {
            let root = root
                .canonicalize()
                .map_err(|e| format!("{}: {e}", root.display()))?;
            let inside = path
                .strip_prefix(&root)
                .map_err(|_| format!("{} is outside {}", path.display(), root.display()))?;
            copy_sources(&root, &harness.dir)?;
            let library =
                std::fs::read_to_string(root.join("lib.rs")).map_err(|e| format!("lib.rs: {e}"))?;
            // Two files cannot be the same module, so point at this one.
            let mut parts: Vec<_> = inside
                .with_extension("")
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            if parts.last().is_some_and(|p| p == "mod") {
                parts.pop();
            }
            copy = harness.dir.join(inside);
            let call = "rewrite::replay_adapter::replay_entry";
            if !program.contains(call) {
                return Err("the replay entry moved".into());
            }
            program = program
                .replace("\nmod rewrite;\n", &format!("\n{library}\n"))
                .replace(call, "replay_entry");
            // The path down to a private module is only open from inside it.
            let mut above = harness.dir.clone();
            for pair in parts.windows(2) {
                let [part, next] = pair else { unreachable!() };
                above.push(part);
                let file = [above.join("mod.rs"), above.with_extension("rs")];
                let file = file.iter().find(|f| f.exists());
                let file = file.ok_or_else(|| format!("no file for module {part}"))?;
                let mut text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
                text.push_str(&format!("\npub use {next}::replay_entry;\n"));
                std::fs::write(file, text).map_err(|e| e.to_string())?;
            }
            program.push_str(&format!("\nuse {}::replay_entry;\n", parts[0]));
        }
        let module = if root.is_some() {
            format!("{module}\npub use replay_adapter::replay_entry;\n")
        } else {
            module.to_owned()
        };
        std::fs::write(&source, program).map_err(|e| e.to_string())?;
        std::fs::write(&copy, module).map_err(|e| e.to_string())?;
        let output = Command::new("rustc")
            .args([
                "--edition=2024",
                "-Cdebug-assertions=on",
                "-Copt-level=1",
                "-o",
            ])
            .arg(harness.dir.join("rewrite"))
            .arg(&source)
            .output()
            .map_err(|e| format!("rustc: {e}"))?;
        if !output.status.success() {
            let text = String::from_utf8_lossy(&output.stderr);
            let text = text.replace(&*copy.to_string_lossy(), &path.to_string_lossy());
            return Err(format!("the rewrite does not compile\n{text}"));
        }
        Ok(harness)
    }

    fn start(&mut self) -> Result<(), String> {
        let mut child = Command::new(self.dir.join("rewrite"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        let out = BufReader::new(child.stdout.take().unwrap());
        let (send, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in out.lines().map_while(Result::ok) {
                match line.strip_prefix('\u{1}') {
                    Some(request) => {
                        if send.send(request.to_owned()).is_err() {
                            break;
                        }
                    }
                    // The rewrite's own printing.
                    None if !line.is_empty() => eprintln!("{line}"),
                    None => {}
                }
            }
        });
        self.lines = lines;
        if let Some(mut old) = self.child.replace(child) {
            let _ = old.kill();
            let _ = old.wait();
        }
        Ok(())
    }

    fn send(&mut self, line: &str) {
        // A dead child shows up as a missing request.
        if let Some(input) = self.child.as_mut().and_then(|c| c.stdin.as_mut()) {
            let _ = writeln!(input, "{line}");
        }
    }

    fn next(&mut self) -> Result<Request, &'static str> {
        let line = self
            .lines
            .recv_timeout(Duration::from_secs(10))
            .map_err(|e| match e {
                mpsc::RecvTimeoutError::Timeout => "ran for ten seconds without finishing",
                mpsc::RecvTimeoutError::Disconnected => "aborted",
            })?;
        let mut words = line.split(' ');
        let kind = words.next().unwrap_or("");
        let hex = |w: Option<&str>| w.and_then(|w| u64::from_str_radix(w, 16).ok());
        let mut word = || hex(words.next()).ok_or("sent an invalid request");
        Ok(match kind {
            "r" => Request::Read(word()? as u32, word()? as u32),
            "w" => Request::Write(word()? as u32, word()? as u32, word()? as u32),
            "d" => Request::Done(word()?),
            "e" => Request::Failed,
            "p" => Request::Panicked,
            _ => {
                let (target, named) = (word()? as u32, word()?);
                let mut registers = [0; 8];
                for _ in 0..named {
                    let name = words.next().unwrap_or("");
                    let slot = INPUTS.iter().position(|r| *r == name && name != "stack");
                    let slot = slot.ok_or("named an unknown register in a call")?;
                    registers[slot] = hex(words.next()).ok_or("sent an invalid request")? as u32;
                }
                let stack = words.map(|w| u32::from_str_radix(w, 16).unwrap_or(0));
                Request::Call(target, registers, stack.collect())
            }
        })
    }
}

/// One set of starting registers and memory.
#[derive(Clone, Default)]
struct Case {
    seed: u64,
    registers: BTreeMap<usize, u32>,
    memory: BTreeMap<u32, u8>,
    answers: Vec<[u32; 3]>,
}

impl Case {
    fn parse(text: &str) -> Result<Vec<Self>, String> {
        let mut cases: Vec<Self> = Vec::new();
        for (n, line) in text.lines().enumerate() {
            let error = || format!("line {}: invalid case: {line}", n + 1);
            let line = line.split('#').next().unwrap();
            let words: Vec<_> = line.split_whitespace().collect();
            let hex = |w: &str| u32::from_str_radix(w, 16).map_err(|_| error());
            match words.as_slice() {
                [] => {}
                ["case", seed] => cases.push(Self {
                    seed: u64::from_str_radix(seed, 16).map_err(|_| error())?,
                    ..Self::default()
                }),
                // Results of the original, for training and for reading.
                ["return" | "write" | "outcome", ..] if !cases.is_empty() => {}
                [kind, rest @ ..] => {
                    let case = cases.last_mut().ok_or_else(error)?;
                    match (*kind, rest) {
                        ("register", [name, value]) => {
                            let slot = INPUTS.iter().position(|r| r == name).ok_or_else(error)?;
                            case.registers.insert(slot, hex(value)?);
                        }
                        ("memory", [at, bytes]) if bytes.len() % 2 == 0 && bytes.is_ascii() => {
                            let at = hex(at)?;
                            for (i, pair) in bytes.as_bytes().as_chunks::<2>().0.iter().enumerate()
                            {
                                let b = hex(std::str::from_utf8(pair).unwrap())? as u8;
                                case.memory.insert(at.wrapping_add(i as u32), b);
                            }
                        }
                        ("answer", [_, a, c, d]) => {
                            case.answers.push([hex(a)?, hex(c)?, hex(d)?]);
                        }
                        _ => return Err(error()),
                    }
                }
            }
        }
        if cases.is_empty() {
            return Err("no cases".into());
        }
        Ok(cases)
    }

    fn write(&self, out: &mut String, m: &Machine<'_>, inputs: &[u32], result: Option<&Returned>) {
        writeln!(out, "case {:016x}", self.seed).unwrap();
        for (name, value) in INPUTS.iter().zip(inputs) {
            writeln!(out, "register {name} {value:08x}").unwrap();
        }
        let list = |out: &mut String, kind: &str, bytes: &BTreeMap<u32, u8>| {
            let mut next = None;
            for (&at, b) in bytes {
                if next != Some(at) || at % 16 == 0 {
                    let gap = if next.is_some() { "\n" } else { "" };
                    write!(out, "{gap}{kind} {at:08x} ").unwrap();
                }
                write!(out, "{b:02x}").unwrap();
                next = Some(at.wrapping_add(1));
            }
            if next.is_some() {
                out.push('\n');
            }
        };
        let mut known = self.memory.clone();
        known.extend(&m.first);
        list(out, "memory", &known);
        for s in &m.stubs {
            let [a, c, d] = s.answer;
            writeln!(out, "answer {:08x} {a:08x} {c:08x} {d:08x}", s.target).unwrap();
        }
        let outside = |(at, _): &(&u32, &u8)| !FRAME.contains(at);
        let written = m.memory.iter().filter(outside);
        list(out, "write", &written.map(|(a, b)| (*a, *b)).collect());
        match result {
            Some(r) => {
                let st0 = r.st0.map_or("-".into(), |x| format!("{:016x}", x.to_f64()));
                let [a, _, d, ..] = r.registers;
                writeln!(out, "return {a:08x} {d:08x} {st0}\noutcome returned").unwrap();
            }
            None => writeln!(out, "outcome {}", stopped(m)).unwrap(),
        }
    }
}

fn stopped(m: &Machine<'_>) -> &'static str {
    match m.trace.last() {
        Some(Event::Divide) => "divide fault",
        Some(Event::Frame) => "stack check",
        Some(Event::Target(_)) => "jump check",
        Some(Event::Unmodelled(_)) => "processor state",
        _ => "limit",
    }
}

fn blocks(b: &crate::ir::Block) -> Vec<&crate::ir::Block> {
    use crate::ir::Exit;
    let mut out = Vec::new();
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        out.push(b);
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
    out
}

/// Numbers the body compares with or combines, in order.
pub(super) fn constants(b: &crate::ir::Block) -> Vec<u32> {
    use crate::ir::{Op, Value};
    let mut out = BTreeSet::new();
    for b in blocks(b) {
        for &op in &b.ops {
            if let Op::Binary(..) = op {
                let mut op = op;
                op.map_values(&mut |v| {
                    if let Value::Literal(_, n) = v {
                        out.insert(n as u32);
                    }
                    v
                });
            }
        }
    }
    out.into_iter().collect()
}

/// Lift the entry and everything it can call directly.
fn load(
    image: &mut Image<'_>,
    options: &Options,
    profile: &Profile,
) -> Result<(World, Option<Contract>, bool), String> {
    let entry = options.entry;
    if !image.seed(entry) {
        return Err(format!("{entry:#x} is outside the image's code"));
    }
    let mut d = image.discover(&profile.analysis)?;
    let slots = Externals::default().resolve(image, profile, &d)?;
    let mut reached = BTreeSet::new();
    let mut work = vec![entry];
    while let Some(id) = work.pop() {
        if !d.entries.contains(&id) || !reached.insert(id) {
            continue;
        }
        for pc in regions::reach(image, &d.code, vec![id]) {
            let i = &d.code[&pc];
            if i.op0_kind() == iced_x86::OpKind::NearBranch32 {
                work.push(i.near_branch32());
            }
        }
    }
    d.entries = reached;
    d.evidence.retain(|id, _| d.entries.contains(id));
    let batch = calls::lower(&d, profile, &slots, image)?;
    if let Some(reason) = batch.skipped.get(&entry) {
        return Err(format!("{entry:08x} has no lifted original: {reason}"));
    }
    if batch.stack_results.contains(&entry) {
        return Err(format!(
            "{entry:08x} starts inside another function's frame"
        ));
    }
    if !batch.functions.contains_key(&entry) {
        return Err(format!("no function starts at {entry:#x}"));
    }
    if batch.functions[&entry]
        .inputs
        .iter()
        .any(|(_, ty)| *ty == crate::ir::Type::F80)
    {
        return Err(format!("{entry:08x} takes values on the x87 stack"));
    }
    let mut contract = None;
    let mut contradicted = false;
    if let Some(table) = &options.signatures {
        contradicted = table.contracts.contains_key(&entry);
        let cleanup = calls::return_cleanup(&d, entry, profile, image, &Default::default());
        let symbols = Symbols {
            cleanups: cleanup.map(|n| (entry, n)).into_iter().collect(),
            signatures: Some(std::sync::Arc::new(table.clone())),
            ..Symbols::default()
        };
        let mut functions = batch.functions.clone();
        let graph = calls::linker(profile, &batch.host_reasons, &batch.stack_results)
            .with_symbols(symbols)
            .link_named([entry], |id| {
                let layout = (!batch.stack_results.contains(&id)).then_some(STACK);
                Ok(functions.remove(&id).map(|f| (f, layout)))
            })
            .map_err(|(id, e)| format!("link at {id:#x}: {e}"))?;
        contract = graph.contracts.get(&entry).map(|c| (**c).clone());
        contradicted &= contract.is_none();
    }
    let mut functions = batch.functions;
    // These return ESP, which an ordinary call cannot take.
    functions.retain(|id, _| !batch.stack_results.contains(id));
    let world = World {
        functions,
        extra: batch.extra_registers,
    };
    Ok((world, contract, contradicted))
}

/// Compare a rewrite with the original function at one entry.
pub fn replay(
    bytes: &[u8],
    rewrite: &std::path::Path,
    options: &Options,
) -> Result<Report, String> {
    let path = rewrite
        .canonicalize()
        .map_err(|e| format!("{}: {e}", rewrite.display()))?;
    let source = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
    let adapter = match &options.bind {
        Some(file) => {
            let text = std::fs::read_to_string(file);
            Some((text.map_err(|e| format!("{}: {e}", file.display()))?, file))
        }
        None => None,
    };
    let (outer, at) = match &adapter {
        Some((text, file)) => (text, file.as_path()),
        None => (&source, rewrite),
    };
    let interface = Interface::parse(outer, options.function.as_deref())
        .map_err(|e| format!("{}: {e}", at.display()))?;
    let module = interface.module(&source, adapter.as_ref().map(|a| a.0.as_str()))?;
    let cases = match &options.inputs {
        Some(text) => Case::parse(text)?,
        None => (0..options.cases as u64)
            .map(|n| Case {
                seed: mix(n ^ u64::from(options.entry) << 16),
                ..Case::default()
            })
            .collect(),
    };
    let mut profile = options.profile;
    if interface.result.words() == 2 && interface.result != Kind::Double {
        profile.target.result = ResultRegisters::EaxEdx;
    }
    // Nested guest calls recurse here, so leave room for them.
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, || {
                run(bytes, &module, &path, &interface, options, &profile, &cases)
            })
            .map_err(|e| e.to_string())?
            .join()
            .map_err(|_| "the replay panicked".to_owned())?
    })
}

fn run(
    bytes: &[u8],
    module: &str,
    path: &std::path::Path,
    interface: &Interface,
    options: &Options,
    profile: &Profile,
    cases: &[Case],
) -> Result<Report, String> {
    // Find a mistake in the rewrite before the slower lift.
    let mut harness = Harness::build(module, path, options.root.as_deref())?;
    let mut image = Image::parse(bytes)?;
    let (world, contract, contradicted) = load(&mut image, options, profile)?;
    let places = interface.places(contract.as_ref())?;
    let function = &world.functions[&options.entry];
    let read = |at: u32| {
        let s = image.section(at)?;
        s.bytes.get((at - s.base) as usize).copied()
    };
    let all: BTreeSet<*const _> = blocks(&function.body)
        .into_iter()
        .map(std::ptr::from_ref)
        .collect();
    let constants = constants(&function.body);
    let mut report = Report {
        verdict: Verdict::Undecided,
        text: String::new(),
        record: String::new(),
    };
    let (mut equal, mut skipped) = (0, BTreeMap::<&str, usize>::new());
    let mut visited = BTreeSet::<*const crate::ir::Block>::new();
    harness.start()?;
    for (n, case) in cases.iter().enumerate() {
        let machine = || {
            let mut m = Machine::new(case.seed, &read);
            m.world = Some(&world);
            m.fuel = FUEL;
            m.given.clone_from(&case.memory);
            m.answers.clone_from(&case.answers);
            m
        };
        let mut a = machine();
        let mut inputs: Vec<u32> = (0..function.inputs.len() as u64)
            .map(|i| plausible(mix(case.seed ^ (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15))))
            .collect();
        inputs[4] = ESP;
        for (slot, base) in [(40, FS), (41, FS + 0x10000)] {
            if let Some(input) = inputs.get_mut(slot) {
                *input = base;
            }
        }
        // Give each argument a value of its own type.
        let mut words = Vec::new();
        for ((_, kind), place) in interface.arguments().zip(&places) {
            for i in 0..kind.words() {
                let salt = (words.len() as u64 + 99) << 32;
                let x = mix(case.seed ^ salt);
                let near = mix(x ^ 0x2545_f491_4f6c_dd1d);
                let made = match kind {
                    // A path behind a comparison needs that very number.
                    Kind::Integer { bits, signed }
                        if near.is_multiple_of(3) && !constants.is_empty() =>
                    {
                        let n = constants[(near >> 8) as usize % constants.len()];
                        let n = n.wrapping_add((near >> 40) as u32 % 3).wrapping_sub(1);
                        match (*bits < 32, signed) {
                            (false, _) => n,
                            (true, true) => ((n << (32 - bits)) as i32 >> (32 - bits)) as u32,
                            (true, false) => n & (u32::MAX >> (32 - bits)),
                        }
                    }
                    Kind::Bool => (x & 1) as u32,
                    Kind::Integer { bits, signed } if *bits < 32 => {
                        let v = plausible(x) << (32 - bits);
                        if *signed {
                            ((v as i32) >> (32 - bits)) as u32
                        } else {
                            v >> (32 - bits)
                        }
                    }
                    Kind::Float => ((x as i32 as f32) / 134_217_728.0).to_bits(),
                    Kind::Handle(..) if x % 8 != 0 => 0x0100_0000 + ((x >> 8) as u32 & 0xff_fff0),
                    _ => plausible(x),
                };
                words.push(match *place {
                    Place::Register(slot) => {
                        inputs[slot] = case.registers.get(&slot).copied().unwrap_or(made);
                        inputs[slot]
                    }
                    Place::Stack(word) => {
                        let at = ESP + 4 * (word + i);
                        if !case.memory.contains_key(&at) {
                            for (b, byte) in (0u32..).zip(made.to_le_bytes()) {
                                a.given.insert(at + b, byte);
                            }
                        }
                        u32::from_le_bytes([0, 1, 2, 3].map(|b| a.byte(at + b)))
                    }
                });
            }
        }
        for (&slot, &value) in &case.registers {
            if slot != 4 {
                inputs[slot] = value;
            }
        }
        let mut b = machine();
        b.given.clone_from(&a.given);
        let result = a.run(function, &inputs).map(|values| {
            let mut r = Returned {
                registers: [values[0].bits as u32, 0, 0, 0, 0, 0, 0, 0],
                st0: None,
            };
            let names = world.extra.get(&options.entry).into_iter().flatten();
            for (name, v) in names.zip(&values[1..]) {
                match *name {
                    "edx" => r.registers[2] = v.bits as u32,
                    "st0" => r.st0 = Some(a.extended(*v)),
                    _ => {}
                }
            }
            r
        });
        let mut recorded = case.clone();
        recorded.memory.clone_from(&a.given);
        recorded.write(&mut report.record, &a, &inputs, result.as_ref());
        visited.extend(a.visited.iter().filter(|b| all.contains(*b)));
        let expected = match &result {
            Some(r) => match interface.result {
                Kind::Float | Kind::Double => {
                    let Some(x) = r.st0 else {
                        return Err("the original returns no floating-point value".into());
                    };
                    Some(if interface.result == Kind::Float {
                        x.to_f32().into()
                    } else {
                        x.to_f64()
                    })
                }
                _ => Some(u64::from(r.registers[0]) | u64::from(r.registers[2]) << 32),
            },
            None if stopped(&a) == "divide fault" => None,
            None => {
                *skipped.entry(stopped(&a)).or_default() += 1;
                continue;
            }
        };
        let line: Vec<_> = words.iter().map(|w| format!("{w:x}")).collect();
        // Never an empty line, which would look like no case at all.
        harness.send(&format!("{} 0", line.join(" ")));
        let difference = match (serve(&mut harness, &mut b), expected) {
            (Err(why), _) => {
                harness.start()?;
                Some(format!("the rewrite {why}"))
            }
            (Ok(None), None) => None,
            (Ok(Some(_)), None) => Some("the original faults on a division".into()),
            (Ok(None), Some(_)) => Some("the rewrite returned an error".into()),
            (Ok(Some(v)), Some(e)) => compare(&a, &b).or_else(|| {
                (!interface.result.same(e, v)).then(|| {
                    let [e, v] = [e, v].map(|v| interface.result.show(v));
                    format!("result: original {e}, rewrite {v}")
                })
            }),
        };
        let Some(difference) = difference else {
            equal += 1;
            continue;
        };
        report.verdict = Verdict::Different;
        writeln!(
            report.text,
            "different at case {} of {}",
            n + 1,
            cases.len()
        )
        .unwrap();
        for ((name, _), place) in interface.arguments().zip(&places) {
            let (at, value) = match *place {
                Place::Register(slot) => (INPUTS[slot].to_owned(), inputs[slot]),
                Place::Stack(word) => {
                    let at = ESP + 4 * word;
                    let bytes = [0, 1, 2, 3].map(|b| a.given.get(&(at + b)).copied().unwrap_or(0));
                    (format!("stack word {word}"), u32::from_le_bytes(bytes))
                }
            };
            writeln!(report.text, "  {name} = {value:#x} in {at}").unwrap();
        }
        if contradicted {
            report.text.push_str(CONTRADICTED);
        }
        writeln!(report.text, "  {difference}").unwrap();
        let mut only = String::new();
        recorded.write(&mut only, &a, &inputs, result.as_ref());
        report.record = only;
        return Ok(report);
    }
    if equal != 0 {
        report.verdict = Verdict::Equal;
    }
    let verdict = if equal == 0 { "undecided" } else { "equal" };
    write!(report.text, "{verdict} on {equal} of {} cases", cases.len()).unwrap();
    for (why, n) in skipped {
        write!(report.text, ", {n} stopped in the original ({why})").unwrap();
    }
    let seen = visited.len();
    writeln!(
        report.text,
        "\n{seen} of {} paths in the original ran",
        all.len()
    )
    .unwrap();
    if contradicted {
        report.text.push_str(
            "the code contradicts the signature, so registers came from parameter names\n",
        );
    }
    Ok(report)
}

/// Answer the rewrite until it returns. None is an error it reported.
fn serve(harness: &mut Harness, m: &mut Machine<'_>) -> Result<Option<u64>, &'static str> {
    let mut requests = 0;
    loop {
        let request = harness.next()?;
        requests += 1;
        if requests > FUEL {
            return Err("made two million guest accesses without finishing");
        }
        let reply = match request {
            Request::Read(at, width) if matches!(width, 1 | 2 | 4) => {
                format!("{:x}", m.read(at, width))
            }
            Request::Write(at, width, value) if matches!(width, 1 | 2 | 4) => {
                m.write(at, width, value.into());
                "0".into()
            }
            Request::Read(..) | Request::Write(..) => return Err("used an invalid access width"),
            Request::Call(target, mut registers, stack) => {
                registers[4] = SCRATCH;
                for (i, word) in (1..).zip(stack) {
                    m.write(SCRATCH + 4 * i, 4, word.into());
                }
                m.fuel = FUEL;
                // A stopped callee leaves an empty reply.
                m.dispatch(target, registers).map_or(String::new(), |r| {
                    let st0 = r.st0.map_or(0, |x| x.to_f64());
                    format!("{:x} {:x} {st0:x}", r.registers[0], r.registers[2])
                })
            }
            Request::Done(v) => return Ok(Some(v)),
            Request::Failed => return Ok(None),
            Request::Panicked => return Err("panicked"),
        };
        harness.send(&reply);
    }
}

/// The first call or byte that differs, in the original's order.
fn compare(a: &Machine<'_>, b: &Machine<'_>) -> Option<String> {
    for n in 0..a.stubs.len().max(b.stubs.len()) {
        let (Some(x), Some(y)) = (a.stubs.get(n), b.stubs.get(n)) else {
            let (side, s) = match a.stubs.get(n) {
                Some(s) => ("only the original", s),
                None => ("only the rewrite", &b.stubs[n]),
            };
            return Some(format!("call {}: {side} calls {:#x}", n + 1, s.target));
        };
        if x.target != y.target {
            return Some(format!(
                "call {}: original {:#x}, rewrite {:#x}",
                n + 1,
                x.target,
                y.target
            ));
        }
        // Compare what the rewrite supplied. The rest is leftover state.
        for (slot, name) in INPUTS.iter().enumerate() {
            let (old, new) = (x.registers[slot], y.registers[slot]);
            if slot != 4 && new != 0 && old != new {
                return Some(format!(
                    "call {} to {:#x}, {name}: original {old:#x}, rewrite {new:#x}",
                    n + 1,
                    x.target
                ));
            }
        }
        let supplied = (1..=16).take_while(|i| {
            let at = SCRATCH + 4 * i;
            y.registers[4] == SCRATCH && b.memory.contains_key(&at)
        });
        for i in supplied.map(|i| i as usize - 1) {
            let (old, new) = (x.stack[i], y.stack[i]);
            if old != new {
                return Some(format!(
                    "call {} to {:#x}, stack argument {}: original {old:#x}, rewrite {new:#x}",
                    n + 1,
                    x.target,
                    i + 1
                ));
            }
        }
    }
    let writes = |m: &Machine<'_>| {
        let writes = m.trace.iter().filter_map(|e| match *e {
            Event::Write(at, bytes, _) => Some((0..bytes).map(move |n| at.wrapping_add(n))),
            _ => None,
        });
        writes.flatten().collect::<Vec<_>>()
    };
    let changed = writes(a).into_iter().chain(writes(b));
    for at in changed.filter(|at| !FRAME.contains(at)) {
        let (old, new) = (a.byte(at), b.byte(at));
        if old != new {
            return Some(format!(
                "memory {at:#010x}: original {old:#04x}, rewrite {new:#04x}"
            ));
        }
    }
    None
}
