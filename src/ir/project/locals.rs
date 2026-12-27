//! Name local variables after what the finished code says about them. The
//! evidence is a typed field they are read from or stored to, the parameter
//! they are passed as, the function that returned them, or a named value they
//! are computed from. A name without evidence stays as it was emitted.
//!
//! Every binding keeps its own scope. Afterwards both texts must resolve to
//! the same bindings, token by token, or the function keeps its old names.
mod rules;
use std::collections::{BTreeMap, BTreeSet};

/// Words that say what a value is, but not what it is for.
const GENERIC: [&str; 42] = [
    "arg",
    "byte",
    "callback",
    "condition",
    "counter",
    "data",
    "destination",
    "difference",
    "dot",
    "element",
    "entry",
    "entry_offset",
    "field",
    "flag",
    "flags",
    "float_bits",
    "handle",
    "halfword",
    "host",
    "index",
    "limit",
    "local",
    "memory",
    "pointer",
    "product",
    "quotient",
    "quotient_remainder",
    "read",
    "record",
    "remaining",
    "restart",
    "result",
    "selected",
    "source",
    "square",
    "stack",
    "state",
    "sum",
    "tag",
    "this",
    "value",
    "word",
];
const REGISTERS: [&str; 8] = ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"];

/// What names can be taken from outside a function.
#[derive(Default)]
pub(super) struct Interfaces {
    /// Parameter names of every function in the export, by its last path
    /// segment. A name with two different definitions says nothing.
    parameters: BTreeMap<String, Option<Vec<String>>>,
    /// Set to also use the rules that read whole bodies.
    pub rules: Option<rules::World>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Token<'a> {
    text: &'a str,
    at: usize,
    word: bool,
}

fn tokens(text: &str) -> Vec<Token<'_>> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        let c = bytes[at];
        let mut word = false;
        if c.is_ascii_whitespace() {
            at += 1;
            continue;
        } else if text[at..].starts_with("//") {
            at += text[at..].find('\n').unwrap_or(text.len() - at);
            continue;
        } else if c == b'"' {
            at += 1;
            while at < bytes.len() && bytes[at] != b'"' {
                at += if bytes[at] == b'\\' { 2 } else { 1 };
            }
            at += 1;
        } else if c.is_ascii_alphanumeric() || c == b'_' {
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
            word = !c.is_ascii_digit();
        } else if c == b'\'' && bytes.get(at + 1).is_some_and(|c| c.is_ascii_alphabetic()) {
            // A label or lifetime. Emitted code has no letter literals.
            at += 1;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
        } else {
            // Advance by whole characters, although code outside strings is ASCII.
            at += text[at..].chars().next().map_or(1, char::len_utf8);
        }
        at = at.min(text.len());
        out.push(Token {
            text: &text[start..at],
            at: start,
            word,
        });
    }
    out
}

/// Whether a word is part of a path or follows a dot, so it names no local.
fn qualified(tokens: &[Token<'_>], i: usize) -> bool {
    let is = |i: Option<usize>, s: &str| i.and_then(|i| tokens.get(i)).is_some_and(|t| t.text == s);
    let back = |n| i.checked_sub(n);
    is(back(1), ".") && !is(back(2), ".")
        || is(Some(i + 1), ":") && is(Some(i + 2), ":")
        || is(back(1), ":") && is(back(2), ":")
}

/// One `let` or parameter name, and every token that refers to it.
#[derive(Debug, Default, PartialEq, Eq)]
struct Binding {
    uses: Vec<usize>,
    /// Bound outside the body, so its name belongs to the interface.
    fixed: bool,
    /// Tokens between which the name is in scope.
    scope: std::ops::Range<usize>,
}

struct Function<'a> {
    tokens: Vec<Token<'a>>,
    bindings: Vec<Binding>,
    /// Binding of each token.
    of: Vec<Option<usize>>,
    /// Tokens that must keep their text whatever they mean.
    body: usize,
}

impl<'a> Function<'a> {
    fn read(text: &'a str) -> Option<Self> {
        let tokens = tokens(text);
        let mut bindings: Vec<Binding> = Vec::new();
        let mut of = vec![None; tokens.len()];
        let mut scopes: Vec<Vec<(&str, usize)>> = vec![Vec::new()];
        let is = |i: usize, s: &str| tokens.get(i).is_some_and(|t| t.text == s);
        let open = tokens.iter().position(|t| t.text == "(")?;
        let mut depth = 0;
        let mut i = open;
        // Parameters come first. `name:` directly inside the parentheses.
        loop {
            match tokens.get(i)?.text {
                "(" | "<" | "[" => depth += 1,
                ">" if is(i - 1, "-") => {}
                ")" | ">" | "]" => depth -= 1,
                name if depth == 1 && tokens[i].word && is(i + 1, ":") && !is(i + 2, ":") => {
                    let n = bindings.len();
                    bindings.push(Binding {
                        uses: vec![i],
                        fixed: true,
                        scope: 0..tokens.len(),
                    });
                    of[i] = Some(n);
                    scopes[0].push((name, n));
                }
                _ => {}
            }
            i += 1;
            if depth == 0 {
                break;
            }
        }
        while !is(i, "{") {
            i += 1;
            tokens.get(i)?;
        }
        let body = i;
        // Names of a `let` come into scope at the end of its statement.
        let mut pending: Vec<(usize, Vec<(&str, usize)>)> = Vec::new();
        let mut nesting = 0usize;
        while i < tokens.len() {
            let token = tokens[i];
            match token.text {
                "{" | "(" | "[" => {
                    nesting += 1;
                    scopes.push(Vec::new());
                }
                "}" | ")" | "]" => {
                    nesting = nesting.checked_sub(1)?;
                    for (_, n) in scopes.pop()? {
                        bindings[n].scope.end = i;
                    }
                }
                ";" => {
                    if pending.last().is_some_and(|p| p.0 == nesting) {
                        let names = pending.pop()?.1;
                        for (_, n) in &names {
                            bindings[*n].scope.start = i;
                        }
                        scopes.last_mut()?.extend(names);
                    }
                }
                "let" => {
                    let mut names = Vec::new();
                    i += 1;
                    while !is(i, "=") && !is(i, ";") {
                        let token = *tokens.get(i)?;
                        if token.text == ":" {
                            // A type can follow, up to the equals sign.
                            while !is(i, "=") && !is(i, ";") {
                                i += 1;
                                tokens.get(i)?;
                            }
                            break;
                        }
                        if token.word && !matches!(token.text, "mut" | "_") {
                            if token.text.starts_with(char::is_uppercase) {
                                return None;
                            }
                            let n = bindings.len();
                            bindings.push(Binding {
                                uses: vec![i],
                                fixed: false,
                                scope: i..tokens.len(),
                            });
                            of[i] = Some(n);
                            names.push((token.text, n));
                        }
                        i += 1;
                    }
                    if is(i, ";") {
                        scopes.last_mut()?.extend(names);
                    } else {
                        pending.push((nesting, names));
                    }
                }
                // Neither form is emitted with names that need a scope here.
                "|" | "for" | "fn" if token.word && token.text != "|" => return None,
                name if token.word => {
                    if !qualified(&tokens, i) {
                        let found = scopes.iter().rev().find_map(|scope| {
                            scope
                                .iter()
                                .rev()
                                .find(|(n, _)| *n == name)
                                .map(|(_, n)| *n)
                        });
                        if let Some(n) = found {
                            bindings[n].uses.push(i);
                            of[i] = Some(n);
                        }
                    }
                }
                _ => {}
            }
            i += 1;
        }
        Some(Self {
            tokens,
            bindings,
            of,
            body,
        })
    }

    fn qualified(&self, i: usize) -> bool {
        qualified(&self.tokens, i)
    }

    fn text(&self, i: usize) -> &'a str {
        self.tokens.get(i).map_or("", |t| t.text)
    }

    fn name(&self, binding: usize) -> &'a str {
        self.text(self.bindings[binding].uses[0])
    }

    /// The arguments of the call whose parenthesis is at `open`.
    fn arguments(&self, open: usize) -> Vec<std::ops::Range<usize>> {
        let mut out = Vec::new();
        let (mut depth, mut start) = (0, open + 1);
        for i in open..self.tokens.len() {
            match self.text(i) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth -= 1;
                    if depth == 0 {
                        if start < i {
                            out.push(start..i);
                        }
                        break;
                    }
                }
                "," if depth == 1 => {
                    out.push(start..i);
                    start = i + 1;
                }
                _ => {}
            }
        }
        out
    }
}

/// The name without a number that only keeps it apart from others.
fn stem(name: &str) -> &str {
    let base = name.trim_end_matches(|c: char| c.is_ascii_digit());
    if base.len() == name.len() {
        name
    } else {
        base.strip_suffix('_').unwrap_or(base)
    }
}

/// Whether a name tells the reader nothing beyond the value's shape.
fn generic(name: &str) -> bool {
    let stem = stem(name);
    GENERIC.contains(&stem) || REGISTERS.contains(&stem) || stem.starts_with("xmm") || {
        let hex = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_hexdigit());
        ["field_", "unknown_0x", "sub_"]
            .iter()
            .any(|p| name.strip_prefix(p).is_some_and(hex))
    }
}

/// Whether a local still has a name that was only counted up.
fn numbered(name: &str) -> bool {
    generic(name) && stem(name).len() != name.len()
}

impl Interfaces {
    /// Add every function of one emitted file.
    pub fn read(&mut self, text: &str) {
        for (_, function) in functions(text) {
            let Some(at) = function.find("fn ") else {
                continue;
            };
            let name: String = function[at + 3..]
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let head = &function[..function.find("{\n").unwrap_or(function.len())];
            let head = format!("{head}{{}}");
            let Some(f) = Function::read(&head) else {
                continue;
            };
            let names = (0..f.bindings.len())
                .map(|n| f.name(n).to_owned())
                .collect();
            self.parameters
                .entry(name)
                .and_modify(|old| {
                    if old.as_ref() != Some(&names) {
                        *old = None;
                    }
                })
                .or_insert(Some(names));
        }
    }

    fn parameter(&self, function: &str, index: usize) -> Option<&str> {
        self.parameters
            .get(function)?
            .as_ref()?
            .get(index)
            .map(String::as_str)
    }
}

/// Byte ranges of the functions at the margin of a file.
fn functions(text: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start = None;
    let mut at = 0;
    for line in text.split_inclusive('\n') {
        let head = line.starts_with("pub fn ")
            || line.starts_with("fn ")
            || line.starts_with("pub(crate) fn ")
            || line.starts_with("pub(super) fn ");
        if start.is_none() && head {
            start = Some(at);
        }
        at += line.len();
        if line.trim_end() == "}"
            && let Some(from) = start.take()
        {
            out.push((from, &text[from..at]));
        }
    }
    out
}

/// What a function returns, going by its name.
fn returned(function: &str) -> Option<String> {
    if generic(function) || function.starts_with("sub_") {
        return None;
    }
    let noun = ["get_", "compute_", "calculate_", "find_", "read_", "load_"]
        .iter()
        .find_map(|verb| function.strip_prefix(verb));
    if let Some(noun) = noun {
        return usable(noun).then(|| noun.to_owned());
    }
    let asks = ["is_", "has_", "can_", "should_"]
        .iter()
        .any(|v| function.starts_with(v));
    Some(if asks {
        function.to_owned()
    } else {
        format!("{function}_result")
    })
}

fn usable(name: &str) -> bool {
    const KEYWORDS: [&str; 20] = [
        "as", "box", "break", "const", "continue", "crate", "dyn", "else", "enum", "fn", "for",
        "if", "impl", "in", "loop", "match", "move", "ref", "type", "use",
    ];
    name.len() > 1
        && name.len() <= 40
        && name.starts_with(|c: char| c.is_ascii_lowercase())
        && name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
        && !name.ends_with('_')
        && !KEYWORDS.contains(&name)
        && !generic(name)
}

/// Evidence for one binding, strongest first.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Clue {
    /// Read from or stored to a named field.
    Field(String),
    /// Stored to a named field, which says where it goes and not what it is.
    Stored(String),
    Parameter(String),
    Returned(String),
    /// Wrapped as this record, whole or as the address that the wrapper holds.
    Record(String),
    RecordAddress(String),
    /// Read from a field whose own name is generic, with its record in front.
    Member(String),
    /// Computed from another binding.
    From(usize, &'static str),
}

/// The snake-case name of a record type from its constructor. Types that only
/// count views or wrap plain words name nothing.
fn record(constructor: &str) -> Option<String> {
    let counted = ["RecordFields", "RecordView", "View"].iter().any(|p| {
        (constructor.strip_prefix(p))
            .is_some_and(|rest| rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_digit()))
    });
    let plain = matches!(constructor, "Ok" | "Err" | "Some" | "Frame" | "Extended")
        || constructor.starts_with("Guest");
    if counted || plain || !constructor.starts_with(|c: char| c.is_ascii_uppercase()) {
        return None;
    }
    Some(crate::signatures::snake(constructor)).filter(|name| usable(name))
}

/// Whether the constructor at token `i` stands alone, so not `Kind::Variant(`.
fn constructor(f: &Function<'_>, i: usize) -> Option<String> {
    (f.text(i + 1) == "(" && f.of[i].is_none() && !f.qualified(i))
        .then(|| record(f.text(i)))
        .flatten()
}

fn clues(f: &Function<'_>, interfaces: &Interfaces) -> BTreeMap<usize, BTreeSet<Clue>> {
    let mut out = BTreeMap::<usize, BTreeSet<Clue>>::new();
    let mut add = |binding: Option<usize>, clue: Clue| {
        if let Some(n) = binding.filter(|&n| !f.bindings[n].fixed) {
            out.entry(n).or_default().insert(clue);
        }
    };
    let bare = |range: &std::ops::Range<usize>| (range.len() == 1).then(|| f.of[range.start])?;
    let field = |name: &str| (usable(name)).then(|| name.to_owned());
    let changes = |n: usize| f.text(f.bindings[n].uses[0].saturating_sub(1)) == "mut";
    let mut records = BTreeMap::new();
    for i in f.body..f.tokens.len() {
        if f.text(i) == "(" && i > 0 && f.tokens[i - 1].word {
            let callee = f.text(i - 1);
            let arguments = f.arguments(i);
            if f.text(i.saturating_sub(2)) == "." {
                // view.set_health(memory, value)
                if let [_, value] = arguments.as_slice()
                    && let Some(name) = callee.strip_prefix("set_").and_then(field)
                {
                    add(bare(value), Clue::Stored(name));
                }
            } else {
                for (n, argument) in arguments.iter().enumerate() {
                    if let Some(name) = interfaces.parameter(callee, n).and_then(field) {
                        add(bare(argument), Clue::Parameter(name));
                    }
                }
            }
        }
        if let Some(name) = constructor(f, i)
            && let [address] = f.arguments(i + 1).as_slice()
            && let Some(n) = bare(address).filter(|&n| !changes(n))
        {
            add(Some(n), Clue::RecordAddress(format!("{name}_ptr")));
        }
        if f.text(i) != "let" {
            continue;
        }
        let mut name = i + 1;
        if f.text(name) == "mut" {
            // Its value changes, so one definition does not describe it.
            continue;
        }
        let tuple = f.text(name) == "(";
        if tuple {
            name += 1;
        }
        let Some(binding) = f.of[name] else { continue };
        let Some(equals) = (name..f.tokens.len()).find(|&j| f.text(j) == "=") else {
            continue;
        };
        let from = equals + 1;
        let end = statement(f, from);
        // let result = super::module::function(...)?;
        let mut last = from;
        while f.text(last + 1) == ":" && f.text(last + 2) == ":" {
            last += 3;
        }
        let called = f.tokens.get(last).is_some_and(|t| t.word) && f.text(last + 1) == "(";
        if called && last > from {
            if let Some(name) = returned(f.text(last))
                && usable(&name)
            {
                add(Some(binding), Clue::Returned(name));
            }
            continue;
        }
        if tuple {
            continue;
        }
        // let actor = Actor(address);
        if let Some(name) = constructor(f, from) {
            let whole = (f.arguments(from + 1).last()).is_some_and(|a| a.end + 1 == end);
            if whole {
                add(Some(binding), Clue::Record(name.clone()));
                records.insert(binding, name);
            }
            continue;
        }
        // let value = view.health(memory)?;
        let source = f.of[from];
        if f.text(from + 1) == "." && f.text(from + 3) == "(" {
            let method = f.text(from + 2);
            let arguments = f.arguments(from + 3);
            let after = arguments.last().map_or(from + 5, |a| a.end + 1);
            let whole = after == end || f.text(after) == "?" && after + 1 == end;
            if whole
                && arguments.len() == 1
                && GENERIC.contains(&method)
                && let Some(record) = source.and_then(|n| records.get(&n))
            {
                add(Some(binding), Clue::Member(format!("{record}_{method}")));
                continue;
            }
            let view = source.is_some_and(|n| stem(f.name(n)).ends_with("_view"));
            if whole && view && arguments.len() == 1 {
                if let Some(name) = field(method) {
                    add(Some(binding), Clue::Field(name));
                }
                continue;
            }
            let one = |r: &std::ops::Range<usize>| r.len() == 1 && f.text(r.start) == "1";
            if whole
                && let Some(source) = source
                && let [argument] = arguments.as_slice()
                && one(argument)
            {
                match method {
                    "wrapping_add" => add(Some(binding), Clue::From(source, "next_")),
                    "wrapping_sub" => add(Some(binding), Clue::From(source, "previous_")),
                    _ => {}
                }
            }
        }
    }
    out
}

/// First token after the statement that starts at `from`.
fn statement(f: &Function<'_>, from: usize) -> usize {
    let mut depth = 0;
    for i in from..f.tokens.len() {
        match f.text(i) {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ";" if depth == 0 => return i,
            _ => {}
        }
    }
    f.tokens.len()
}

pub use rules::RULES;
pub(crate) use rules::World;

/// Names given and names that are still just numbered.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Names {
    pub locals: usize,
    pub named: usize,
    /// Locals whose name says no more than their shape and a number.
    pub numbered: usize,
    /// Functions that kept all their names.
    pub declined: usize,
    /// Locals named by each rule in [RULES].
    pub by_rule: [usize; RULES.len()],
}

impl Names {
    pub(super) fn add(&mut self, other: Self) {
        self.locals += other.locals;
        self.named += other.named;
        self.numbered += other.numbered;
        self.declined += other.declined;
        for (sum, n) in self.by_rule.iter_mut().zip(other.by_rule) {
            *sum += n;
        }
    }
}

fn rename(text: &str, interfaces: &Interfaces) -> Option<(String, Names)> {
    let f = Function::read(text)?;
    let clues = clues(&f, interfaces);
    if let Some(world) = &interfaces.rules {
        let (names, mut count) = rules::choose(&f, &clues, world, interfaces);
        count.numbered = left(&f, &names);
        return Some((written(text, &f, &names)?, count));
    }
    let mut names: Vec<String> = (0..f.bindings.len())
        .map(|n| f.name(n).to_owned())
        .collect();
    // A field or function of the same name is no conflict.
    let mut taken: BTreeSet<String> = (f.tokens.iter().enumerate())
        .filter(|&(i, t)| t.word && (f.of[i].is_some() || !f.qualified(i)))
        .map(|(_, t)| t.text.to_owned())
        .collect();
    let mut count = Names::default();
    for (n, binding) in f.bindings.iter().enumerate() {
        if binding.fixed {
            continue;
        }
        count.locals += 1;
        if !generic(&names[n]) {
            continue;
        }
        let Some(found) = clues.get(&n) else { continue };
        // Two fields or two parameters give no single answer.
        let stated = |pick: fn(&Clue) -> Option<&String>| {
            let mut all = found.iter().filter_map(pick);
            let first = all.next()?;
            all.all(|other| other == first).then(|| first.clone())
        };
        let stated = stated(|c| match c {
            Clue::Field(s) | Clue::Stored(s) => Some(s),
            _ => None,
        })
        .or_else(|| {
            stated(|c| match c {
                Clue::Parameter(s) => Some(s),
                _ => None,
            })
        })
        .or_else(|| {
            stated(|c| match c {
                Clue::Returned(s) => Some(s),
                _ => None,
            })
        });
        let name = stated.or_else(|| {
            found.iter().find_map(|c| match c {
                Clue::From(source, prefix) if usable(&names[*source]) => {
                    Some(format!("{prefix}{}", names[*source]))
                }
                _ => None,
            })
        });
        // Another value already has the name. A number would add nothing.
        if let Some(name) = name.filter(|name| usable(name) && !taken.contains(name)) {
            taken.insert(name.clone());
            names[n] = name;
            count.named += 1;
        }
    }
    count.numbered = left(&f, &names);
    Some((written(text, &f, &names)?, count))
}

fn left(f: &Function<'_>, names: &[String]) -> usize {
    (names.iter().zip(&f.bindings))
        .filter(|(name, binding)| !binding.fixed && numbered(name))
        .count()
}

/// The function with new names, if every name still means the same binding.
fn written(text: &str, f: &Function<'_>, names: &[String]) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for (token, binding) in f.tokens.iter().zip(&f.of) {
        if let Some(n) = binding {
            out.push_str(&text[at..token.at]);
            out.push_str(&names[*n]);
            at = token.at + token.text.len();
        }
    }
    out.push_str(&text[at..]);
    let new = Function::read(&out)?;
    let same = new.of == f.of
        && new.bindings == f.bindings
        && new.tokens.len() == f.tokens.len()
        && (new.tokens.iter().zip(&f.tokens).zip(&f.of))
            .all(|((a, b), of)| of.is_some() || a.text == b.text);
    same.then_some(out)
}

/// Rename the locals of every function in a file.
pub(super) fn apply(text: &str, interfaces: &Interfaces) -> (String, Names) {
    let mut out = String::with_capacity(text.len());
    let mut count = Names::default();
    let mut at = 0;
    for (start, function) in functions(text) {
        out.push_str(&text[at..start]);
        match rename(function, interfaces) {
            Some((renamed, found)) => {
                out.push_str(&renamed);
                count.add(found);
            }
            None => {
                out.push_str(function);
                count.declined += 1;
            }
        }
        at = start + function.len();
    }
    out.push_str(&text[at..]);
    (out, count)
}

/// Name the locals of every file. Interfaces come first, so a call can name
/// its arguments whichever file defines the callee.
pub(super) fn name_all(mut files: Vec<&mut String>, rules: Option<rules::World>) -> Names {
    let mut interfaces = Interfaces::default();
    for text in &files {
        interfaces.read(text);
    }
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let size = files.len().div_ceil(workers).max(1);
    if let Some(mut world) = rules {
        world.follow(&files, &interfaces, size);
        interfaces.rules = Some(world);
    }
    let mut names = Names::default();
    std::thread::scope(|scope| {
        let running: Vec<_> = (files.chunks_mut(size))
            .map(|part| {
                scope.spawn(|| {
                    let mut names = Names::default();
                    for text in part {
                        let (renamed, found) = apply(text, &interfaces);
                        **text = renamed;
                        names.add(found);
                    }
                    names
                })
            })
            .collect();
        for part in running {
            names.add(part.join().expect("naming worker"));
        }
    });
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(text: &str) -> String {
        let mut interfaces = Interfaces::default();
        interfaces.read("pub fn damage(target: u32, amount: u32) -> u32 {\n}\n");
        interfaces.read(text);
        apply(text, &interfaces).0
    }

    #[test]
    fn fields_parameters_and_callees_name_their_values() {
        let text = "\
pub fn sub_1000<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let value = eax_view.health(memory)?;
    let value_2 = value.wrapping_add(1);
    let word = memory.read(eax, 4)?;
    let result = super::units::damage(eax, word);
    let (result_2, _) = super::units::get_armour(result);
    let word_2 = memory.read(eax, 4)?;
    eax_view.set_shield(memory, word_2)?;
    Ok(result_2)
}
";
        // The receiver is not a local here, so its field says nothing.
        let text = text.replace(
            "    let value = ",
            "    let eax_view = Unit(eax);\n    let value = ",
        );
        assert_eq!(
            named(&text),
            "\
pub fn sub_1000<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let eax_view = Unit(eax);
    let health = eax_view.health(memory)?;
    let next_health = health.wrapping_add(1);
    let amount = memory.read(eax, 4)?;
    let damage_result = super::units::damage(eax, amount);
    let (armour, _) = super::units::get_armour(damage_result);
    let shield = memory.read(eax, 4)?;
    eax_view.set_shield(memory, shield)?;
    Ok(armour)
}
"
        );
    }

    #[test]
    fn conflicting_or_repeated_evidence_changes_nothing() {
        for body in [
            // Two different fields.
            "    let v = Unit(a);\n    let word = a;\n    v.set_shield(memory, word);\n    v.set_health(memory, word);\n",
            // The name is taken, and shadowing it would change what is read.
            "    let shield = a;\n    let v = Unit(a);\n    let word = a;\n    v.set_shield(memory, word);\n    f(shield);\n",
            // A variable that changes.
            "    let mut state = super::units::get_armour(a);\n    state = 2;\n",
        ] {
            let text = format!("pub fn sub_1(a: u32) {{\n{body}}}\n");
            assert_eq!(named(&text), text);
        }
    }

    #[test]
    fn each_scope_keeps_its_own_binding() {
        let text = "\
pub fn sub_1(a: u32) {
    let word = if a == 0 {
        let word = 5;
        damage(a, word)
    } else {
        a
    };
    g(word);
}
";
        let new = named(text);
        assert!(
            new.contains("let amount = 5;\n        damage(a, amount)"),
            "{new}"
        );
        assert!(new.contains("let word = if a"), "{new}");
        assert!(new.contains("g(word);"), "{new}");
    }
}

#[cfg(test)]
mod export {
    use super::*;

    /// OXIDISE_EXPORT=dir [OXIDISE_TARGETS=list] [OXIDISE_TO=dir] cargo test --release
    /// names_of_an_export -- --ignored --nocapture
    /// Rename an export that is already on disk and count what each rule named.
    #[test]
    #[ignore = "needs an export"]
    fn names_of_an_export() {
        let dir = std::path::PathBuf::from(std::env::var("OXIDISE_EXPORT").unwrap());
        let time = std::time::Instant::now();
        let index = std::fs::read_to_string(dir.join("index.tsv")).unwrap();
        let entries = std::fs::read_to_string(dir.join("entries.tsv")).unwrap();
        let extra: BTreeMap<&str, &str> = entries
            .lines()
            .skip(1)
            .map(|l| l.split('\t').collect::<Vec<_>>())
            .map(|r| (r[0], r[7]))
            .collect();
        let mut world = rules::World::default();
        let mut paths = BTreeSet::new();
        for line in index.lines().skip(1) {
            let row: Vec<_> = line.split('\t').collect();
            paths.insert(row[3]);
            let extra = extra.get(row[0]).copied().unwrap_or_default();
            let results = std::iter::once("eax").chain(extra.split(',').filter(|r| !r.is_empty()));
            let name = row[1].rsplit("::").next().unwrap();
            world
                .results
                .insert(name.to_owned(), results.map(str::to_owned).collect());
        }
        let mut texts: Vec<_> = (paths.iter())
            .map(|p| std::fs::read_to_string(dir.join(p)).unwrap())
            .collect();
        println!("read {:?}", time.elapsed());
        let names = name_all(texts.iter_mut().collect(), Some(world));
        println!(
            "named {:?} {} of {}, {} declined",
            time.elapsed(),
            names.named,
            names.locals,
            names.declined
        );
        for (rule, n) in RULES.iter().zip(names.by_rule) {
            println!("{n:8} {rule}");
        }
        if let Some(to) = std::env::var_os("OXIDISE_TO") {
            for (path, text) in paths.iter().zip(&texts) {
                let path = std::path::Path::new(&to).join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
        }
    }
}
