//! Turn a parsed signature into names and an x86 calling contract. Sizes of
//! records passed by value are unknown until the return cleanup supplies them.
use super::parse::{Convention, Kind, Name, Signature, Type};
use std::collections::{BTreeMap, BTreeSet};

/// How one parameter or result appears in Rust. Every handle holds only a
/// guest address, and every enumeration only its guest word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Unit,
    Bool,
    Integer {
        bits: u8,
        signed: bool,
    },
    Float,
    Double,
    /// Shared handle type over a guest address.
    Handle(String),
    /// Shared newtype over an integer.
    Enum(String),
    /// A record copied onto the stack. None until its size is known.
    Record(Option<u32>),
}

impl Shape {
    pub fn words(&self) -> Option<u32> {
        Some(match self {
            Shape::Unit => 0,
            Shape::Integer { bits: 64, .. } | Shape::Double => 2,
            Shape::Record(words) => return *words,
            _ => 1,
        })
    }

    /// The shared type wrapping this word, if it has one.
    pub fn nominal(&self) -> Option<&str> {
        match self {
            Shape::Handle(name) | Shape::Enum(name) => Some(name),
            _ => None,
        }
    }

    pub fn rust(&self) -> String {
        match self {
            Shape::Unit => "()".into(),
            Shape::Bool => "bool".into(),
            Shape::Integer { bits, signed } => {
                format!("{}{bits}", if *signed { "i" } else { "u" })
            }
            Shape::Float => "f32".into(),
            Shape::Double => "f64".into(),
            Shape::Handle(name) | Shape::Enum(name) => name.clone(),
            Shape::Record(words) => format!("[u32; {}]", words.unwrap_or(0)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    /// Index in the lifter's register order: EAX, ECX, EDX and so on.
    Register(usize),
    /// First stack word, counting from one after the return address.
    Stack(u32),
}

/// How a typed entry point receives a handle.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Access {
    #[default]
    Value,
    /// `T const *` or `T const &`.
    Shared,
    /// `T *` or `T &`.
    Mutable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub name: String,
    pub shape: Shape,
    pub access: Access,
    pub place: Place,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    /// Rust module, unique across the workspace.
    pub module: String,
    /// Function name, unique inside its module.
    pub name: String,
    /// Original object file. Selects the directory and crate.
    pub unit: String,
    /// Handle type of the enclosing class.
    pub class: Option<String>,
    pub is_static: bool,
    /// Takes the address to initialise instead of a receiver.
    pub constructs: bool,
    /// Qualified C++ name, without its parameters.
    pub original: String,
    /// Demangled text, kept for the generated documentation.
    pub text: String,
    pub parameters: Vec<Parameter>,
    pub result: Shape,
    pub convention: Convention,
    pub variadic: bool,
    /// A result returned by value may use a hidden output pointer.
    aggregate: bool,
    /// The code takes its parameters another way than the symbol says, and
    /// this is the one arrangement of them that fits.
    pub placed: bool,
}

impl Contract {
    /// Names for the stack arguments with a shared type, by stack word.
    pub(crate) fn typed_words(&self) -> BTreeMap<u32, String> {
        (self.parameters.iter())
            .filter_map(|p| match (&p.place, &p.shape) {
                (Place::Stack(word), Shape::Handle(name)) => {
                    Some((*word, format!("{}_ptr", snake(name))))
                }
                (Place::Stack(word), Shape::Enum(name)) => Some((*word, snake(name))),
                _ => None,
            })
            .collect()
    }
}

/// What the lifter saw in the code, independently of any symbol.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Evidence {
    /// Bytes removed by every decoded return, when they agree.
    pub cleanup: Option<u16>,
    /// Highest stack argument word read, counting from one.
    pub stack_words: u32,
    /// Registers used as addresses before being written.
    pub registers: BTreeSet<usize>,
    /// Incoming registers whose value matters, not merely preserved.
    pub used_registers: BTreeSet<usize>,
    /// Stack words used as addresses.
    pub addresses: BTreeSet<u32>,
    pub float_result: bool,
}

pub const REGISTERS: [&str; 8] = ["EAX", "ECX", "EDX", "EBX", "ESP", "EBP", "ESI", "EDI"];

impl Contract {
    /// Settle unknown sizes from the code, then compare. An error describes
    /// (symbol, code). The caller must keep the lifter's view in that case.
    pub fn check(&mut self, seen: &Evidence) -> Result<(), (String, String)> {
        let mut settled = self.clone();
        settled
            .compare(seen)
            .map_err(|(symbol, code)| (symbol, format!("{code} ({})", Self::describe(seen))))?;
        *self = settled;
        Ok(())
    }

    /// Observed interface for a report.
    fn describe(seen: &Evidence) -> String {
        let mut text = seen
            .cleanup
            .map_or_else(|| "mixed returns".into(), |n| format!("ret {n}"));
        if !seen.used_registers.is_empty() {
            text.push_str(", uses");
            for &i in &seen.used_registers {
                text.push(' ');
                text.push_str(REGISTERS[i]);
                if seen.registers.contains(&i) {
                    text.push('*');
                }
            }
        }
        text
    }

    /// Whole-program optimisation can move arguments into registers and pop
    /// fewer bytes than the convention requires. Follow the code's interface
    /// if exactly one placement of the declared parameters explains it.
    pub fn relocate(&mut self, seen: &Evidence) -> Option<String> {
        let count = self.parameters.len();
        if self.variadic
            || count > 12
            || matches!(self.result, Shape::Float | Shape::Double) != seen.float_result
            || matches!(self.convention, Convention::Cdecl) && seen.cleanup != Some(0)
        {
            return None;
        }
        let stack_words = u32::from(seen.cleanup.filter(|n| n % 4 == 0)?) / 4;
        let caller_cleans = self.convention == Convention::Cdecl;
        let registers: Vec<_> = seen.used_registers.iter().copied().collect();
        if registers.len() > count.min(5) || seen.stack_words > stack_words && !caller_cleans {
            return None;
        }
        let words = self
            .parameters
            .iter()
            .map(|p| p.shape.words())
            .collect::<Option<Vec<_>>>()?;
        let mut best: Option<(usize, usize, Vec<Place>)> = None;
        let mut valid = 0;
        for mask in 0u32..1 << count {
            if mask.count_ones() as usize != registers.len() {
                continue;
            }
            let moved: Vec<_> = (0..count).filter(|i| mask >> i & 1 == 1).collect();
            let mut places = vec![Place::Stack(0); count];
            let mut next = 1;
            let mut fits = true;
            for (i, p) in self.parameters.iter().enumerate() {
                let address = matches!(p.shape, Shape::Handle(_));
                if mask >> i & 1 == 1 {
                    fits &= words[i] == 1 && p.shape != Shape::Float;
                } else {
                    fits &= address || !seen.addresses.contains(&next);
                    places[i] = Place::Stack(next);
                    next += words[i];
                }
            }
            if !fits
                || !caller_cleans && next - 1 != stack_words
                || caller_cleans && next - 1 < seen.stack_words
            {
                continue;
            }
            permute(&registers, &mut |order| {
                let mut cost = 0;
                for (&i, register) in moved.iter().zip(order) {
                    let address = matches!(self.parameters[i].shape, Shape::Handle(_));
                    match (address, seen.registers.contains(register)) {
                        (false, true) => return,
                        (true, false) => cost += 1,
                        _ => {}
                    }
                    places[i] = Place::Register(*register);
                }
                valid += 1;
                match &mut best {
                    Some((least, ties, _)) if *least == cost => *ties += 1,
                    Some((least, ..)) if *least < cost => {}
                    _ => best = Some((cost, 1, places.clone())),
                }
            });
        }
        let (cost, ties, places) = best?;
        if ties != 1 || cost != 0 && valid != 1 {
            return None;
        }
        let mut notes = Vec::new();
        for (p, place) in self.parameters.iter_mut().zip(places) {
            if let Place::Register(i) = place {
                notes.push(format!("{} in {}", p.name, REGISTERS[i]));
            }
            p.place = place;
        }
        if matches!(self.result, Shape::Record(_)) {
            return None;
        }
        self.placed = true;
        Some(notes.join(", "))
    }

    /// Every way to take the parameters that the code allows, for the ones it
    /// reads. A parameter without a place is one that the compiler left out.
    /// Nothing if there are too many ways to list.
    pub fn arrangements(&self, seen: &Evidence) -> Vec<Arrangement> {
        let float = matches!(self.result, Shape::Float | Shape::Double);
        let known = |p: &Parameter| p.shape.words().is_some();
        if self.variadic
            || self.aggregate
            || float != seen.float_result
            || !self.parameters.iter().all(known)
        {
            return Vec::new();
        }
        let Some(bytes) = seen.cleanup.filter(|n| n % 4 == 0) else {
            return Vec::new();
        };
        let mut search = Arranger {
            parameters: &self.parameters,
            seen,
            popped: (self.convention != Convention::Cdecl).then_some(u32::from(bytes) / 4),
            free: seen.used_registers.iter().copied().collect(),
            tries: 0,
            way: Vec::new(),
            found: Vec::new(),
        };
        if search.popped.is_none() && bytes != 0 {
            return Vec::new();
        }
        search.step(0, 1);
        if search.undecided() {
            return Vec::new();
        }
        search.found
    }

    fn compare(&mut self, seen: &Evidence) -> Result<(), (String, String)> {
        let callee_cleans = !self.variadic
            && matches!(
                self.convention,
                Convention::Stdcall | Convention::Thiscall | Convention::Fastcall
            );
        let stack = |c: &Self| -> (u32, usize) {
            c.parameters
                .iter()
                .filter(|p| matches!(p.place, Place::Stack(_)))
                .fold((0, 0), |(n, unknown), p| match p.shape.words() {
                    Some(words) => (n + words, unknown),
                    None => (n, unknown + 1),
                })
        };
        let (known, unknown) = stack(self);
        if callee_cleans && let Some(bytes) = seen.cleanup {
            if bytes % 4 != 0 {
                return Err((format!("{} stack bytes", known * 4), format!("ret {bytes}")));
            }
            let words = u32::from(bytes) / 4;
            if self.aggregate && unknown == 0 && words == known + 1 {
                self.hidden_output();
            } else if unknown == 1 && words > known {
                for p in &mut self.parameters {
                    if p.shape == Shape::Record(None) {
                        p.shape = Shape::Record(Some(words - known));
                    }
                }
            } else if unknown > 1 && words >= known + unknown as u32 {
                // Several sizes with one equation. Names stay unplaced.
            } else if words != known {
                return Err((
                    format!("{} pops {} bytes", self.convention_name(), known * 4),
                    format!("ret {bytes}"),
                ));
            }
        } else if !callee_cleans && seen.cleanup.is_some_and(|n| n != 0) {
            return Err((
                format!("{} leaves cleanup to the caller", self.convention_name()),
                format!("ret {}", seen.cleanup.unwrap()),
            ));
        }
        let (known, unknown) = stack(self);
        if !self.variadic && unknown == 0 && seen.stack_words > known {
            return Err((
                format!("{known} stack words"),
                format!("reads stack word {}", seen.stack_words),
            ));
        }
        let declared: BTreeSet<_> = self
            .parameters
            .iter()
            .filter_map(|p| match p.place {
                Place::Register(i) => Some(i),
                Place::Stack(_) => None,
            })
            .collect();
        let extra: Vec<_> = seen
            .registers
            .difference(&declared)
            .map(|&i| REGISTERS[i])
            .collect();
        if !extra.is_empty() {
            let declared = declared
                .iter()
                .map(|&i| REGISTERS[i])
                .collect::<Vec<_>>()
                .join(" ");
            return Err((
                format!(
                    "{} takes {}",
                    self.convention_name(),
                    if declared.is_empty() {
                        "no registers"
                    } else {
                        &declared
                    }
                ),
                format!("dereferences incoming {}", extra.join(" ")),
            ));
        }
        let float = matches!(self.result, Shape::Float | Shape::Double);
        if float != seen.float_result {
            return Err(if float {
                (
                    "floating-point result in ST0".into(),
                    "no ST0 result".into(),
                )
            } else {
                (
                    format!("result {}", self.result.rust()),
                    "leaves a value in ST0".into(),
                )
            });
        }
        self.place();
        Ok(())
    }

    /// The stack parameters alone, for code that takes its registers another
    /// way. Every return pops exactly the declared words, so their places hold.
    /// They do not if a register stands in for a declared one that the code
    /// never reads: any parameter can be in it, and its word can hold another.
    pub fn stack_only(&self, seen: &Evidence) -> Option<Self> {
        let callee_cleans = matches!(
            self.convention,
            Convention::Stdcall | Convention::Thiscall | Convention::Fastcall
        );
        let float = matches!(self.result, Shape::Float | Shape::Double);
        if self.variadic || self.aggregate || !callee_cleans || float != seen.float_result {
            return None;
        }
        let declared: BTreeMap<_, _> = (self.parameters.iter())
            .filter_map(|p| match p.place {
                Place::Register(i) => Some((i, matches!(p.shape, Shape::Handle(_)))),
                Place::Stack(_) => None,
            })
            .collect();
        // Passing a pointer on is no read, unless the callee looks behind it.
        let read = |(i, address): (&usize, &bool)| {
            seen.registers.contains(i) || !address && seen.used_registers.contains(i)
        };
        let mut others = seen.used_registers.iter().chain(&seen.registers);
        if !declared.iter().all(read) && others.any(|i| !declared.contains_key(i)) {
            return None;
        }
        let mut out = self.clone();
        out.parameters
            .retain(|p| matches!(p.place, Place::Stack(_)));
        let words = out.parameters.iter().map(|p| p.shape.words());
        let words = words.sum::<Option<u32>>().filter(|&n| n > 0)?;
        if u32::from(seen.cleanup?) != words * 4 || seen.stack_words > words {
            return None;
        }
        out.place();
        Some(out)
    }

    fn convention_name(&self) -> &'static str {
        match self.convention {
            Convention::Cdecl => "__cdecl",
            Convention::Stdcall => "__stdcall",
            Convention::Thiscall => "__thiscall",
            Convention::Fastcall => "__fastcall",
        }
    }

    fn hidden_output(&mut self) {
        let at = self
            .parameters
            .iter()
            .take_while(|p| matches!(p.place, Place::Register(_)))
            .count();
        self.parameters.insert(
            at,
            Parameter {
                name: "output".into(),
                shape: Shape::Handle("GuestPointer".into()),
                access: Access::Value,
                place: Place::Stack(0),
            },
        );
        self.result = Shape::Handle("GuestPointer".into());
        self.aggregate = false;
    }

    /// Number stack words in order. Nothing after a record of unknown size
    /// has a known place, so drop those parameters from the typed interface.
    fn place(&mut self) {
        let mut next = Some(1);
        self.parameters.retain_mut(|p| {
            let Place::Stack(word) = &mut p.place else {
                return true;
            };
            let (Some(at), Some(size)) = (next, p.shape.words()) else {
                next = None;
                return false;
            };
            *word = at;
            next = Some(at + size);
            true
        });
    }

    /// Every parameter has a register or stack word.
    pub fn complete(&self) -> bool {
        !self.variadic && self.parameters.iter().all(|p| p.place != Place::Stack(0))
    }

    pub fn register(&self, slot: usize) -> Option<&Parameter> {
        self.parameters
            .iter()
            .find(|p| p.place == Place::Register(slot))
    }

    pub fn stack_word(&self, word: u32) -> Option<&Parameter> {
        self.parameters
            .iter()
            .find(|p| p.place == Place::Stack(word))
    }
}

/// Ways to list before a function counts as undecided.
const WAYS: usize = 4096;
/// Parameters to try in a place before it does. A long list that never fits
/// has no ways to count, but exponentially many to try.
const TRIES: usize = 64 * WAYS;

/// The parameters with a place, in declared order.
pub type Arrangement = Vec<(Place, Shape)>;

struct Arranger<'a> {
    parameters: &'a [Parameter],
    seen: &'a Evidence,
    /// Stack words that every return pops, if the function pops its own.
    popped: Option<u32>,
    /// Registers that still need a parameter.
    free: Vec<usize>,
    tries: usize,
    way: Arrangement,
    found: Vec<Arrangement>,
}

impl Arranger<'_> {
    fn undecided(&self) -> bool {
        self.found.len() > WAYS || self.tries > TRIES
    }

    /// Place the parameters from the `n`th on. `word` is the next stack word.
    fn step(&mut self, n: usize, word: u32) {
        self.tries += 1;
        if self.undecided() {
            return;
        }
        let left = &self.parameters[n..];
        let most: u32 = left.iter().map(|p| p.shape.words().unwrap_or(1)).sum();
        let needed = self.popped.unwrap_or(self.seen.stack_words);
        if self.free.len() > left.len() || word - 1 + most < needed {
            return;
        }
        let Some(p) = self.parameters.get(n) else {
            let words = word - 1;
            if self
                .popped
                .map_or(words >= self.seen.stack_words, |n| n == words)
            {
                self.found.push(self.way.clone());
            }
            return;
        };
        let address = matches!(p.shape, Shape::Handle(_));
        let words = p.shape.words().unwrap_or(1);
        if words == 1 && p.shape != Shape::Float {
            for i in 0..self.free.len() {
                if !address && self.seen.registers.contains(&self.free[i]) {
                    continue;
                }
                let register = self.free.remove(i);
                self.way.push((Place::Register(register), p.shape.clone()));
                self.step(n + 1, word);
                self.way.pop();
                self.free.insert(i, register);
            }
        }
        let mut taken = word..word + words;
        let fits = self.popped.is_none_or(|popped| taken.end - 1 <= popped);
        if fits && (address || !taken.any(|n| self.seen.addresses.contains(&n))) {
            self.way.push((Place::Stack(word), p.shape.clone()));
            self.step(n + 1, word + words);
            self.way.pop();
        }
        self.step(n + 1, word);
    }
}

/// Visit every ordering of a few registers.
fn permute(items: &[usize], visit: &mut impl FnMut(&[usize])) {
    fn step(items: &mut Vec<usize>, at: usize, visit: &mut impl FnMut(&[usize])) {
        if at == items.len() {
            return visit(items);
        }
        for i in at..items.len() {
            items.swap(at, i);
            step(items, at + 1, visit);
            items.swap(at, i);
        }
    }
    step(&mut items.to_vec(), 0, visit);
}

/// Convert mixed case to Rust snake case. Runs of capitals stay together.
pub fn snake(name: &str) -> String {
    let chars: Vec<_> = name.chars().collect();
    let mut out = String::new();
    for (i, &c) in chars.iter().enumerate() {
        if !c.is_ascii_alphanumeric() {
            if !out.is_empty() && !out.ends_with('_') {
                out.push('_');
            }
            continue;
        }
        let previous = i.checked_sub(1).map(|i| chars[i]);
        let next = chars.get(i + 1);
        if c.is_ascii_uppercase()
            && !out.is_empty()
            && !out.ends_with('_')
            && (previous.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit())
                || previous.is_some_and(|p| p.is_ascii_uppercase())
                    && next.is_some_and(|n| n.is_ascii_lowercase()))
        {
            out.push('_');
        }
        out.push(c.to_ascii_lowercase());
    }
    while out.ends_with('_') {
        out.pop();
    }
    identifier(out)
}

fn identifier(mut name: String) -> String {
    if !name.starts_with(|c: char| c.is_ascii_lowercase()) {
        name.insert_str(0, "n");
        if name.len() == 1 {
            name = "unnamed".into();
        }
    }
    if matches!(
        name.as_str(),
        "as" | "async"
            | "read"
            | "std"
            | "core"
            | "alloc"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "gen"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "try"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
    ) {
        name.push('_');
    }
    name
}

fn camel(name: &str) -> String {
    let mut out = String::new();
    for part in name.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut chars = part.chars();
        if let Some(c) = chars.next() {
            // Keep separate numbers apart, for example 4_16.
            if c.is_ascii_digit() && out.ends_with(|c: char| c.is_ascii_digit()) {
                out.push('_');
            }
            out.push(c.to_ascii_uppercase());
            // Rust spells acronyms like ordinary words.
            if part.chars().any(|c| c.is_ascii_lowercase()) {
                out.push_str(chars.as_str());
            } else {
                out.push_str(&chars.as_str().to_ascii_lowercase());
            }
        }
    }
    out
}

fn bare(name: &str) -> &str {
    let name = name.trim_start_matches('_');
    ["s_", "c_", "e_", "u_"]
        .iter()
        .find_map(|p| name.strip_prefix(p))
        .filter(|s| s.starts_with(|c: char| c.is_ascii_alphabetic()))
        .unwrap_or(name)
        .trim_end_matches("_s")
}

/// Scopes outside template arguments.
fn scopes(path: &str) -> Vec<&str> {
    let mut depth = 0;
    let mut start = 0;
    let mut out = Vec::new();
    for (i, c) in path.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            ':' if depth == 0 => {
                if i > start {
                    out.push(&path[start..i]);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&path[start..]);
    out
}

/// A type local to a function is spelled with that function's whole signature.
/// Keep the function's name: `long __cdecl scan(int)::4::c_hit` is `scan::c_hit`.
fn local_type(path: &str) -> Option<String> {
    let open = path.find('(').filter(|_| path.contains(" __"))?;
    let function = path[..open].rsplit([' ', ':']).next()?;
    let tail = path.rsplit("::").next()?;
    Some(format!("{function}::{tail}"))
}

fn type_stem(path: &str) -> String {
    let local = local_type(path);
    let path = local.as_deref().unwrap_or(path);
    scopes(path)
        .into_iter()
        .map(|scope| {
            let (head, arguments) = scope.split_once('<').unwrap_or((scope, ""));
            let mut out = camel(bare(head));
            for word in arguments.split(|c: char| c != '_' && !c.is_ascii_alphanumeric()) {
                if !matches!(word, "" | "struct" | "class" | "union" | "enum") {
                    let word = camel(bare(word));
                    if word.starts_with(|c: char| c.is_ascii_digit())
                        && out.ends_with(|c: char| c.is_ascii_digit())
                    {
                        out.push('_');
                    }
                    out.push_str(&word);
                }
            }
            out
        })
        .collect()
}

/// Names with another meaning in generated code.
const RESERVED: &[&str] = &[
    "Option",
    "Some",
    "None",
    "Result",
    "Ok",
    "Err",
    "Self",
    "String",
    "Vec",
    "Box",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "Into",
    "Default",
    "Clone",
    "Copy",
    "Drop",
    "Iterator",
    "Memory",
    "WideMemory",
    "Host",
    "WordHost",
    "Hooks",
    "Transfer",
    "Extended",
    "Float32",
    "Frame",
    "FrameError",
    "TargetError",
    "DivideError",
    "GuestHandle",
    "GuestTable",
    "GuestPtr",
    "HookError",
    "Fault",
    "Handler",
    "E",
    "Send",
    "Sync",
    "Sized",
    "PartialEq",
    "Eq",
    "Debug",
    "FnError",
    "Address",
];

fn short_stem(path: &str) -> String {
    let mut stem = type_stem(path);
    if stem.len() > 64 {
        // Nested template arguments can run to hundreds of characters.
        stem = type_stem(path.split_once('<').map_or(path, |p| p.0));
        stem.truncate(64);
    }
    if !stem.starts_with(|c: char| c.is_ascii_alphabetic()) {
        stem.insert_str(0, "Type");
    }
    stem
}

/// The letter of a Hungarian prefix on the innermost name, if it has one.
fn prefix_letter(path: &str) -> Option<char> {
    let name = scopes(path).pop()?.trim_start_matches('_');
    let name = name.split('<').next()?;
    (bare(name) != name).then(|| name.as_bytes()[0].to_ascii_uppercase() as char)
}

/// One Rust type for each guest type, stable for a given set of symbols.
#[derive(Clone, Debug, Default)]
pub(super) struct Types {
    names: BTreeMap<String, String>,
    taken: BTreeSet<String>,
    pub enums: BTreeSet<String>,
}

impl Types {
    /// Name every path up front so results do not depend on row order.
    pub fn new(paths: &BTreeMap<String, bool>) -> Self {
        let mut types = Types {
            taken: PRIMITIVES.iter().map(|p| p.0.to_owned()).collect(),
            ..Types::default()
        };
        let mut stems = BTreeMap::<String, usize>::new();
        for path in paths.keys() {
            *stems.entry(short_stem(path)).or_default() += 1;
        }
        for (path, &enumeration) in paths {
            let mut stem = short_stem(path);
            let reserved = RESERVED.contains(&stem.as_str());
            // A clash keeps the prefix letter: `c_box` and `s_box` are `BoxC`
            // and `BoxS`.
            if reserved || stem.len() == 1 || stems[&stem] > 1 {
                stem.extend(prefix_letter(path));
            }
            let mut name = stem.clone();
            let mut n = 2;
            while RESERVED.contains(&name.as_str()) || !types.taken.insert(name.clone()) {
                name = format!("{stem}{n}");
                n += 1;
            }
            if enumeration {
                types.enums.insert(name.clone());
            }
            types.names.insert(path.clone(), name);
        }
        types
    }

    pub fn get(&self, path: &str) -> Option<&String> {
        self.names.get(path)
    }

    fn shape(&self, ty: &Type) -> Shape {
        match ty {
            Type::Void => Shape::Unit,
            Type::Bool => Shape::Bool,
            Type::Integer { bits, signed, .. } => Shape::Integer {
                bits: *bits,
                signed: *signed,
            },
            Type::Float => Shape::Float,
            Type::Double => Shape::Double,
            Type::Named(Kind::Enum, path) => Shape::Enum(self.names[path].clone()),
            Type::Named(..) | Type::Array(..) | Type::Function => Shape::Record(None),
            Type::Pointer { to, .. } => Shape::Handle(self.handle(to)),
        }
    }

    fn handle(&self, to: &Type) -> String {
        match to {
            Type::Named(kind, path) if *kind != Kind::Enum => self.names[path].clone(),
            Type::Array(element, _) => self.handle(element),
            _ => match to {
                Type::Bool => "GuestBools",
                Type::Integer { wide: true, .. } => "GuestWideStr",
                Type::Integer {
                    bits: 8,
                    signed: true,
                    ..
                } => "GuestCStr",
                Type::Integer { bits: 8, .. } => "GuestBytes",
                Type::Integer { bits: 16, .. } => "GuestShorts",
                Type::Integer { bits: 64, .. } => "GuestQuads",
                Type::Integer { .. } | Type::Named(..) => "GuestWords",
                Type::Float => "GuestFloats",
                Type::Double => "GuestDoubles",
                Type::Pointer { .. } => "GuestPointers",
                Type::Function => "GuestCode",
                Type::Void | Type::Array(..) => "GuestPointer",
            }
            .into(),
        }
    }
}

/// Handles for pointers to unnamed types, with a short description.
pub const PRIMITIVES: [(&str, &str); 12] = [
    ("GuestPointer", "Untyped guest address, `void *`."),
    ("GuestBools", "Address of a guest `bool`."),
    ("GuestBytes", "Address of unsigned bytes."),
    ("GuestCode", "Address of guest code."),
    ("GuestDoubles", "Address of a binary64 value."),
    ("GuestFloats", "Address of binary32 values."),
    ("GuestPointers", "Address of a guest pointer."),
    ("GuestQuads", "Address of a 64-bit integer."),
    ("GuestShorts", "Address of 16-bit integers."),
    (
        "GuestCStr",
        "Address of a null-terminated guest `char` string.",
    ),
    (
        "GuestWideStr",
        "Address of a null-terminated guest `wchar_t` string.",
    ),
    ("GuestWords", "Address of 32-bit integers."),
];

/// Named types in a signature. The value is true for enumerations.
pub(super) fn collect(s: &Signature, out: &mut BTreeMap<String, bool>) {
    fn visit(ty: &Type, out: &mut BTreeMap<String, bool>) {
        match ty {
            Type::Named(kind, path) => {
                let entry = out.entry(path.clone()).or_insert(true);
                *entry &= *kind == Kind::Enum;
            }
            Type::Pointer { to, .. } | Type::Array(to, _) => visit(to, out),
            _ => {}
        }
    }
    for ty in s.parameters.iter().chain(&s.result) {
        visit(ty, out);
    }
    if let Some(class) = &s.class {
        out.insert(class.clone(), false);
    }
}

/// Module for one class, from its Rust type.
pub(super) fn class_module(handle: &str) -> String {
    snake(handle)
}

/// Operator applied to one operand, counting a receiver.
fn unary(s: &Signature) -> bool {
    s.parameters.len() + usize::from(s.class.is_some() && !s.is_static) == 1
}

fn copies(s: &Signature) -> bool {
    matches!(s.parameters.as_slice(), [Type::Pointer { to, reference: true, .. }]
        if matches!(&**to, Type::Named(_, path) if Some(path) == s.class.as_ref()))
}

/// Constructor name that tells overloads apart by their parameter types.
pub(super) fn overload(s: &Signature) -> String {
    let words: Vec<_> = s.parameters.iter().map(type_word).collect();
    let name = format!("new_with_{}", words.join("_and_"));
    if words.is_empty() || name.len() > 64 {
        "new".into()
    } else {
        name
    }
}

/// Drop the class name from the front of its own member.
pub(super) fn member_name<'a>(name: &'a str, module: &str) -> &'a str {
    name.strip_prefix(module)
        .and_then(|s| s.strip_prefix('_'))
        .filter(|s| {
            s.starts_with(|c: char| c.is_ascii_lowercase()) && identifier((*s).into()) == *s
        })
        .unwrap_or(name)
}

pub(super) fn function_name(s: &Signature) -> String {
    match &s.name {
        Name::Plain(name) => snake(name),
        Name::Constructor => "new".into(),
        Name::Destructor => "dispose".into(),
        Name::Conversion(ty) => format!("into_{}", type_word(ty)),
        Name::Helper(text) => match text.as_str() {
            "scalar deleting dtor" => "dispose_and_free".into(),
            "vector deleting dtor" => "dispose_all".into(),
            "vector ctor iterator" => "new_each".into(),
            "vector dtor iterator" => "dispose_each".into(),
            other => snake(other),
        },
        // Follow the method of the matching Rust trait.
        Name::Operator(text) => match text.as_str() {
            "=" if copies(s) => "clone_from",
            "=" => "assign",
            "==" => "eq",
            "!=" => "ne",
            "<" => "lt",
            ">" => "gt",
            "<=" => "le",
            ">=" => "ge",
            "[]" if s.constant => "index",
            "[]" => "index_mut",
            "()" => "call",
            "->" if s.constant => "deref",
            "->" => "deref_mut",
            "*" if unary(s) && s.constant => "deref",
            "*" if unary(s) => "deref_mut",
            "*" => "mul",
            "+" => "add",
            "-" if unary(s) => "neg",
            "-" => "sub",
            "/" => "div",
            "%" => "rem",
            "&" => "bitand",
            "|" => "bitor",
            "^" => "bitxor",
            "<<" => "shl",
            ">>" => "shr",
            "!" | "~" => "not",
            "+=" => "add_assign",
            "-=" => "sub_assign",
            "*=" => "mul_assign",
            "/=" => "div_assign",
            "%=" => "rem_assign",
            "&=" => "bitand_assign",
            "|=" => "bitor_assign",
            "^=" => "bitxor_assign",
            "<<=" => "shl_assign",
            ">>=" => "shr_assign",
            // Rust has no trait for the rest.
            "++" => "increment",
            "--" => "decrement",
            "new" => "alloc",
            "new[]" => "alloc_array",
            "delete" => "dealloc",
            "delete[]" => "dealloc_array",
            _ => "operator",
        }
        .into(),
    }
}

fn type_word(ty: &Type) -> String {
    match ty {
        Type::Bool => "bool".into(),
        Type::Float => "f32".into(),
        Type::Double => "f64".into(),
        Type::Integer { bits, signed, .. } => {
            format!("{}{bits}", if *signed { "i" } else { "u" })
        }
        Type::Named(_, path) => snake(&type_stem(path)),
        Type::Pointer { to, .. } => match &**to {
            Type::Named(..) => type_word(to),
            Type::Integer { wide: true, .. } => "wide_str".into(),
            Type::Integer {
                bits: 8,
                signed: true,
                ..
            } => "str".into(),
            Type::Void => "pointer".into(),
            _ => format!("{}_pointer", type_word(to)),
        },
        _ => "value".into(),
    }
}

/// Type names that would shadow one the generated Rust uses.
pub(crate) fn reserved_type(name: &str) -> bool {
    RESERVED.contains(&name)
}

/// Words a generated body already uses for itself.
fn reserved(name: &str) -> bool {
    matches!(
        name,
        "eax"
            | "ecx"
            | "edx"
            | "ebx"
            | "esp"
            | "ebp"
            | "esi"
            | "edi"
            | "stack"
            | "host"
            | "memory"
            | "read"
            | "frame"
            | "handle"
            | "fs_base"
            | "gs_base"
            | "this"
            | "result"
            | "output"
            | "at"
            | "w"
            | "a"
    ) || name.ends_with("_view")
        || name.starts_with("xmm")
}

/// Last word of a type name, such as `placement` for `PaintPlacement`.
fn last_word(name: &str) -> &str {
    let mut at = name.len();
    while let Some(i) = name[..at].rfind('_') {
        let word = &name[i + 1..];
        if word.len() > 2 && word.starts_with(|c: char| c.is_ascii_lowercase()) {
            return word;
        }
        at = i;
    }
    name
}

fn parameter_name(ty: &Type, taken: &mut BTreeSet<String>) -> String {
    let to = match ty {
        Type::Pointer { to, .. } => &**to,
        _ => ty,
    };
    let pointer = !std::ptr::eq(to, ty);
    let base = if let Type::Named(_, path) = to {
        let name = snake(&type_stem(scopes(path).pop().unwrap_or(path)));
        let word = identifier(last_word(&name).into());
        if !reserved(&word) && word.len() <= 40 {
            word
        } else if !reserved(&name) && name.len() <= 40 {
            name
        } else {
            "argument".into()
        }
    } else {
        match (to, pointer) {
            (
                Type::Integer { wide: true, .. }
                | Type::Integer {
                    bits: 8,
                    signed: true,
                    ..
                },
                true,
            ) => "text",
            (Type::Integer { bits: 8, .. }, true) => "bytes",
            (Type::Integer { .. }, true) => "values",
            (Type::Float | Type::Double, true) => "reals",
            (Type::Bool, true) => "flags",
            (Type::Function, _) => "callback",
            (_, true) => "pointer",
            (Type::Bool, _) => "flag",
            (Type::Float | Type::Double, _) => "real",
            (Type::Integer { .. }, _) => "value",
            _ => "argument",
        }
        .into()
    };
    let mut name = base.clone();
    let mut n = 2;
    while !taken.insert(name.clone()) {
        name = format!("{base}_{n}");
        n += 1;
    }
    name
}

/// Strings, code and untyped pointers are plain values.
fn access(ty: &Type, shape: &Shape) -> Access {
    match (ty, shape.nominal()) {
        (_, Some("GuestPointer" | "GuestCode")) => Access::Value,
        (Type::Pointer { constant: true, .. }, Some("GuestCStr" | "GuestWideStr")) => Access::Value,
        (Type::Pointer { constant: true, .. }, _) => Access::Shared,
        (Type::Pointer { .. }, _) => Access::Mutable,
        _ => Access::Value,
    }
}

/// The name as the undecorator spells it.
fn original(s: &Signature) -> String {
    let class = s.class.as_ref().or(s.namespace.as_ref());
    let class = class.map_or("", String::as_str);
    let last = scopes(class).pop().unwrap_or("");
    let name = match &s.name {
        Name::Plain(name) => name.clone(),
        Name::Constructor => last.to_owned(),
        Name::Destructor => format!("~{last}"),
        Name::Operator(op) => format!(
            "operator{}{op}",
            if op.starts_with(char::is_alphabetic) {
                " "
            } else {
                ""
            }
        ),
        Name::Conversion(ty) => format!("operator {}", type_word(ty)),
        Name::Helper(text) => format!("`{text}'"),
    };
    if class.is_empty() {
        name
    } else {
        format!("{class}::{name}")
    }
}

pub(super) fn contract(s: &Signature, types: &Types, unit: &str, text: &str) -> Contract {
    let class = s.class.as_ref().map(|path| types.names[path].clone());
    let mut taken = BTreeSet::new();
    let mut parameters = Vec::new();
    // Undecorated names leave out the implicit parameter of a member. Only
    // __thiscall places it in ECX, elsewhere it is the first stack word.
    if let Some(class) = &class
        && !s.is_static
        && !matches!(&s.name, Name::Operator(op) if op.starts_with("new") || op.starts_with("delete"))
    {
        parameters.push(Parameter {
            name: "this".into(),
            access: if s.constant {
                Access::Shared
            } else {
                Access::Mutable
            },
            shape: Shape::Handle(class.clone()),
            place: if s.convention == Convention::Thiscall {
                Place::Register(1)
            } else {
                Place::Stack(0)
            },
        });
    }
    let mut registers = if s.convention == Convention::Fastcall {
        vec![2, 1]
    } else {
        Vec::new()
    };
    for ty in &s.parameters {
        let shape = types.shape(ty);
        let word = matches!(
            shape,
            Shape::Bool | Shape::Integer { bits: ..=32, .. } | Shape::Handle(_) | Shape::Enum(_)
        );
        let place = if word && let Some(register) = registers.pop() {
            Place::Register(register)
        } else {
            Place::Stack(0)
        };
        parameters.push(Parameter {
            name: parameter_name(ty, &mut taken),
            access: access(ty, &shape),
            shape,
            place,
        });
    }
    let result = match (&s.result, &s.name) {
        (Some(ty), _) | (None, Name::Conversion(ty)) => types.shape(ty),
        (None, Name::Constructor) => {
            Shape::Handle(class.clone().unwrap_or_else(|| "GuestPointer".into()))
        }
        (None, _) => Shape::Unit,
    };
    Contract {
        module: match (&class, &s.namespace) {
            (Some(class), _) => class_module(class),
            (None, Some(namespace)) => snake(&namespace.replace("::", "_")),
            (None, None) => snake(unit),
        },
        name: function_name(s),
        unit: unit.to_owned(),
        is_static: s.is_static,
        constructs: s.name == Name::Constructor,
        original: original(s),
        class,
        text: text.to_owned(),
        parameters,
        placed: false,
        aggregate: matches!(result, Shape::Record(_)),
        result,
        convention: s.convention,
        variadic: s.variadic,
    }
}

#[cfg(test)]
mod tests {
    use super::super::parse;
    use super::*;

    fn make(text: &str) -> Contract {
        let s = parse(text).unwrap();
        let mut paths = BTreeMap::new();
        collect(&s, &mut paths);
        contract(&s, &Types::new(&paths), "sample_unit", text)
    }

    fn cleanup(bytes: u16) -> Evidence {
        Evidence {
            cleanup: Some(bytes),
            ..Evidence::default()
        }
    }

    #[test]
    fn members_take_this_in_ecx_and_name_the_rest_by_type() {
        let mut c = make(
            "public: void __thiscall c_paint_set::tint(struct s_paint_place const &, union rgb_value &, union rgb_value &, float) const",
        );
        c.check(&Evidence {
            registers: [1].into(),
            stack_words: 4,
            ..cleanup(16)
        })
        .unwrap();
        assert_eq!((c.module.as_str(), c.name.as_str()), ("paint_set", "tint"));
        assert_eq!(c.class.as_deref(), Some("PaintSet"));
        let names: Vec<_> = c
            .parameters
            .iter()
            .map(|p| (p.name.as_str(), p.shape.rust()))
            .collect();
        assert_eq!(
            names,
            [
                ("this", "PaintSet".into()),
                ("place", "PaintPlace".into()),
                ("value", "RgbValue".into()),
                ("value_2", "RgbValue".into()),
                ("real", "f32".into()),
            ]
        );
        assert_eq!(c.register(1).unwrap().name, "this");
        let access: Vec<_> = c.parameters.iter().map(|p| p.access).collect();
        use Access::*;
        assert_eq!(access, [Shared, Shared, Mutable, Mutable, Value]);
        assert_eq!(c.stack_word(4).unwrap().name, "real");
    }

    #[test]
    fn functions_in_a_namespace_have_no_receiver() {
        let c = make("void __fastcall Gfx::Raster::set_mode(class Gfx::c_device *, int)");
        assert_eq!(
            (c.module.as_str(), c.name.as_str()),
            ("gfx_raster", "set_mode")
        );
        assert_eq!(c.class, None);
        assert_eq!(c.original, "Gfx::Raster::set_mode");
        assert_eq!(c.parameters.len(), 2);
        assert_eq!(c.register(1).unwrap().shape.rust(), "GfxDevice");
        assert!(c.register(2).is_some());
        let method = make("public: void __stdcall Gfx::c_device::flush(void)");
        assert_eq!(method.parameters[0].name, "this");
    }

    #[test]
    fn code_overrules_the_symbol() {
        let text = "bool __stdcall probe(long, long)";
        assert!(make(text).check(&cleanup(8)).is_ok());
        // Unknown cleanup is no evidence either way.
        assert!(make(text).check(&Evidence::default()).is_ok());
        assert_eq!(
            make(text).check(&cleanup(4)).unwrap_err(),
            ("__stdcall pops 8 bytes".into(), "ret 4 (ret 4)".into())
        );
        let read = Evidence {
            stack_words: 3,
            ..Evidence::default()
        };
        assert!(make(text).check(&read).is_err());
        let register = Evidence {
            registers: [6].into(),
            ..cleanup(8)
        };
        assert_eq!(
            make(text).check(&register).unwrap_err().1,
            "dereferences incoming ESI (ret 8)"
        );
        // The stack words still hold, unless the returns disagree too.
        let kept = make(text).stack_only(&register).unwrap();
        assert!(kept.stack_word(2).is_some());
        assert!(make(text).stack_only(&cleanup(4)).is_none());
        let method = "public: void __thiscall c_cart::add(long)";
        let kept = make(method).stack_only(&cleanup(4)).unwrap();
        assert!(kept.register(1).is_none() && kept.stack_word(1).is_some());
        // Another register than the receiver's: the word can be the receiver.
        let moved = Evidence {
            used_registers: [0].into(),
            registers: [0].into(),
            ..cleanup(4)
        };
        assert!(make(method).stack_only(&moved).is_none());
        // The receiver is only passed on, and nothing looks behind it.
        let forwarded = Evidence {
            used_registers: [1, 3].into(),
            registers: [3].into(),
            ..cleanup(4)
        };
        assert!(make(method).stack_only(&forwarded).is_none());
        let float = Evidence {
            float_result: true,
            ..cleanup(8)
        };
        assert!(make(text).check(&float).is_err());
        assert!(make("float __cdecl ratio(void)").check(&float).is_err());
        assert!(
            make("float __cdecl ratio(void)")
                .check(&Evidence {
                    float_result: true,
                    ..cleanup(0)
                })
                .is_ok()
        );
    }

    #[test]
    fn one_consistent_placement_recovers_register_arguments() {
        // A single moved argument has only one possible home.
        let mut c = make("long __stdcall status_of(long)");
        let seen = Evidence {
            used_registers: [0].into(),
            ..cleanup(0)
        };
        assert!(c.check(&seen).is_err());
        assert_eq!(c.relocate(&seen).unwrap(), "value in EAX");
        assert_eq!(c.register(0).unwrap().name, "value");
        // Only the pointer can be the register that is dereferenced.
        let text = "void __stdcall locate(long, struct s_point *, bool)";
        let mut c = make(text);
        let seen = Evidence {
            registers: [6].into(),
            used_registers: [0, 6].into(),
            stack_words: 1,
            ..cleanup(4)
        };
        // Either integer could be in EAX.
        assert!(c.relocate(&seen).is_none());
        assert_eq!(c, make(text));
        let mut c = make("void __stdcall locate(long, struct s_point *)");
        assert_eq!(
            c.relocate(&Evidence {
                stack_words: 0,
                ..seen.clone()
            }),
            None
        );
        let seen = Evidence {
            stack_words: 0,
            ..seen
        };
        let seen = Evidence {
            cleanup: Some(0),
            ..seen
        };
        assert_eq!(c.relocate(&seen).unwrap(), "value in EAX, point in ESI");
    }

    #[test]
    fn a_parameter_that_nobody_reads_can_be_missing() {
        let method = "public: void __thiscall c_paint_set::tint(struct s_paint_place *, long)";
        let seen = Evidence {
            registers: [0].into(),
            used_registers: [0].into(),
            ..cleanup(4)
        };
        let ways = make(method).arrangements(&seen);
        // `this` or the place in EAX, and one of the others on the stack.
        assert_eq!(ways.len(), 4);
        // A word that is used as an address is not the number.
        let address = Evidence {
            stack_words: 1,
            addresses: [1].into(),
            ..seen
        };
        assert_eq!(make(method).arrangements(&address).len(), 2);
        assert!(make(method).arrangements(&cleanup(16)).is_empty());
    }

    #[test]
    fn a_long_list_that_never_fits_ends_early() {
        let list = |n| vec!["long"; n].join(", ");
        // More words than all the parameters together.
        let text = format!("void __stdcall fill({})", list(40));
        assert!(make(&text).arrangements(&cleanup(400)).is_empty());
        // Enough words, but the last one is an address.
        let seen = Evidence {
            addresses: [10].into(),
            stack_words: 10,
            ..cleanup(40)
        };
        assert!(make(&text).arrangements(&seen).is_empty());
        // Too many ways to count.
        assert!(make(&text).arrangements(&cleanup(40)).is_empty());
        let text = format!("void __stdcall fill({})", list(3));
        assert_eq!(make(&text).arrangements(&cleanup(8)).len(), 3);
    }

    #[test]
    fn cleanup_supplies_record_sizes_and_hidden_results() {
        let mut c = make("void __stdcall move_to(long, struct s_point, bool)");
        c.check(&cleanup(20)).unwrap();
        assert_eq!(c.parameters[1].shape, Shape::Record(Some(3)));
        assert_eq!(c.stack_word(5).unwrap().name, "flag");
        let mut c = make("struct s_point __stdcall origin(long)");
        c.check(&cleanup(8)).unwrap();
        assert_eq!(c.stack_word(1).unwrap().name, "output");
        assert_eq!(c.stack_word(2).unwrap().name, "value");
        let mut c = make("struct s_point __stdcall origin(struct s_ray_output *)");
        c.check(&cleanup(8)).unwrap();
        assert_eq!(c.stack_word(2).unwrap().name, "ray_output");
        // Without a size, later parameters have no known place.
        let mut c = make("void __cdecl move_to(long, struct s_point, bool)");
        c.check(&cleanup(0)).unwrap();
        assert_eq!(c.parameters.len(), 1);
    }

    #[test]
    fn fastcall_uses_two_registers_then_the_stack() {
        let mut c = make("long __fastcall mix(float, long, void *, bool)");
        c.check(&cleanup(8)).unwrap();
        let places: Vec<_> = c.parameters.iter().map(|p| p.place.clone()).collect();
        assert_eq!(
            places,
            [
                Place::Stack(1),
                Place::Register(1),
                Place::Register(2),
                Place::Stack(2)
            ]
        );
    }

    #[test]
    fn members_follow_rust_method_names() {
        let name = |text| make(text).name;
        assert_eq!(name("public: __thiscall c_kite::c_kite(void)"), "new");
        assert_eq!(name("public: __thiscall c_kite::~c_kite(void)"), "dispose");
        let compare = "public: bool __thiscall c_kite::operator==(class c_kite const &) const";
        assert_eq!(name(compare), "eq");
        assert_eq!(make(compare).original, "c_kite::operator==");
        let copy = "public: class c_kite & __thiscall c_kite::operator=(class c_kite const &)";
        assert_eq!(name(copy), "clone_from");
        assert_eq!(member_name("kite_fly", "kite"), "fly");
        assert_eq!(member_name("kite", "kite"), "kite");
        assert_eq!(member_name("kite_2", "kite"), "kite_2");
        let s = parse("public: __thiscall c_kite::c_kite(struct s_tail const &, char const *)");
        assert_eq!(overload(&s.unwrap()), "new_with_tail_and_str");
        let c = make("void __cdecl label(char const *, wchar_t const *, void *, unsigned char *)");
        let shown: Vec<_> = c
            .parameters
            .iter()
            .map(|p| (p.name.as_str(), p.shape.rust(), p.access))
            .collect();
        assert_eq!(
            shown,
            [
                ("text", "GuestCStr".into(), Access::Value),
                ("text_2", "GuestWideStr".into(), Access::Value),
                ("pointer", "GuestPointer".into(), Access::Value),
                ("bytes", "GuestBytes".into(), Access::Mutable),
            ]
        );
    }

    #[test]
    fn names_are_valid_and_unique_across_type_prefixes() {
        assert_eq!(snake("GlazePotUpdate"), "glaze_pot_update");
        assert_eq!(snake("getAABBImpl"), "get_aabb_impl");
        assert_eq!(snake("4tone_glaze"), "n4tone_glaze");
        assert_eq!(snake("async"), "async_");
        let paths = BTreeMap::from([
            ("c_box".into(), false),
            ("s_box".into(), false),
            ("e_result".into(), true),
            ("c_list<struct s_box,16>::s_node".into(), false),
            ("long __cdecl scan(int)::4::c_hit".into(), false),
            ("BRUSH_TRAY".into(), false),
        ]);
        let types = Types::new(&paths);
        assert_eq!(types.names["c_box"], "BoxC");
        assert_eq!(types.names["s_box"], "BoxS");
        assert_eq!(types.names["long __cdecl scan(int)::4::c_hit"], "ScanHit");
        assert_eq!(types.names["BRUSH_TRAY"], "BrushTray");
        assert_eq!(types.names["e_result"], "ResultE");
        assert_eq!(
            types.names["c_list<struct s_box,16>::s_node"],
            "ListBox16Node"
        );
    }
}
