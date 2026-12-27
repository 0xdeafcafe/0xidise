//! Name what the plain evidence leaves: values read at a fixed address or an
//! offset, registers a call hands back, stored words read again, counters and
//! converted copies. Only the text decides. The name of the rule stays next to
//! the count, so a field's name never passes for proof of its type.
use super::{Clue, Function, GENERIC, Interfaces, Names, REGISTERS, statement, stem, usable};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

/// Every rule, strongest first.
pub const RULES: [&str; 21] = [
    "field",
    "parameter",
    "callee",
    "record",
    "typed argument",
    "global",
    "induction",
    "stack argument",
    "stored word",
    "kept register",
    "copy",
    "joined paths",
    "part",
    "step",
    "view field",
    "offset",
    "address",
    "vector lane",
    "changed register",
    "stack slot",
    "sum",
];

#[derive(Clone, Copy)]
enum Rule {
    Field,
    Parameter,
    Callee,
    Record,
    Typed,
    Global,
    Induction,
    Argument,
    Stored,
    Kept,
    Copy,
    Joined,
    Part,
    Step,
    View,
    Offset,
    Address,
    Lane,
    Register,
    Slot,
    Sum,
}

/// The words a host call takes and returns, in order.
const GIVEN: [&str; 8] = ["eax", "ecx", "edx", "ebx", "stack", "ebp", "esi", "edi"];
const RETURNED: [&str; 7] = ["eax", "ecx", "edx", "ebx", "ebp", "esi", "edi"];
const SAVED: [&str; 4] = ["ebx", "ebp", "esi", "edi"];
const LANES: usize = 32;
const SUMS: [&str; 2] = ["_plus_", "_less_"];

/// What the rest of the export says.
#[derive(Default)]
pub(crate) struct World {
    /// Names of words at fixed addresses.
    pub globals: BTreeMap<u32, String>,
    /// Register behind each result of a function, by its last path segment.
    pub results: BTreeMap<String, Vec<String>>,
    /// Names of stack arguments with a declared type, by function and word.
    pub arguments: BTreeMap<String, BTreeMap<u32, String>>,
    /// Results that a function returns as it received them.
    kept: BTreeMap<String, Vec<bool>>,
}

/// Where a binding's value comes from.
#[derive(Clone, Debug, PartialEq)]
enum Origin {
    Global(u32),
    /// Read through a view.
    View(String),
    /// Read this far from another binding.
    Offset(usize, u32),
    Address(usize, u32),
    /// Read this far below another binding.
    Below(usize, u32),
    BelowAddress(usize, u32),
    SlotAddress(u32),
    /// Words above the entry stack pointer, where the return address is first.
    Argument(u32),
    ArgumentAddress(u32),
    /// Read from the stack at a depth, with the value last written there.
    Slot(u32, Option<usize>),
    Call {
        callee: String,
        position: usize,
        register: String,
        given: Option<usize>,
    },
    Copy(usize),
    /// Computed from one value and constants.
    Part(usize, &'static str),
    /// One record of the table at this address.
    Entry(usize),
    Count(&'static str),
}

fn number(text: &str) -> Option<u32> {
    let digits = text
        .strip_suffix("u32")
        .unwrap_or(text)
        .trim_end_matches('_');
    match digits.strip_prefix("0x") {
        Some(hex) => u32::from_str_radix(&hex.replace('_', ""), 16).ok(),
        None => digits.parse().ok(),
    }
}

/// A word written to the stack at one place in the text.
struct Store {
    at: usize,
    depth: u32,
    value: Option<usize>,
}

struct Body<'f, 'a> {
    f: &'f Function<'a>,
    stack: Option<usize>,
    stores: Vec<Store>,
    /// The braces of every loop, and the block around each token that writes.
    loops: Vec<Range<usize>>,
    blocks: Vec<Range<usize>>,
    origins: Vec<Option<Origin>>,
    /// Every value that a variable or the result of a branch can take.
    joins: BTreeMap<usize, Vec<Range<usize>>>,
}

impl<'f, 'a> Body<'f, 'a> {
    fn new(f: &'f Function<'a>, world: &World, interfaces: &Interfaces) -> Self {
        let stack = (0..f.bindings.len()).find(|&n| f.bindings[n].fixed && f.name(n) == "stack");
        let mut body = Self {
            f,
            stack,
            stores: Vec::new(),
            loops: Vec::new(),
            blocks: Vec::new(),
            origins: vec![None; f.bindings.len()],
            joins: BTreeMap::new(),
        };
        body.braces();
        for i in f.body..f.tokens.len() {
            body.store(i);
        }
        for i in f.body..f.tokens.len() {
            if f.text(i) == "let" {
                body.define(i, world, interfaces);
            }
        }
        body.counters(world);
        body
    }

    fn braces(&mut self) {
        let mut open = Vec::new();
        for i in self.f.body..self.f.tokens.len() {
            match self.f.text(i) {
                "{" => {
                    let mut head = i;
                    while head > self.f.body
                        && !matches!(self.f.text(head - 1), "{" | "}" | ";" | "=")
                    {
                        head -= 1;
                    }
                    let looped = (head..i).any(|j| matches!(self.f.text(j), "loop" | "while"));
                    open.push((i, looped));
                }
                "}" => {
                    if let Some((from, looped)) = open.pop() {
                        self.blocks.push(from..i);
                        if looped {
                            self.loops.push(from..i);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// The name of a stack argument that the function declares a type for.
    fn declared<'w>(&self, world: &'w World, above: u32) -> Option<&'w String> {
        let at = (0..self.f.body).find(|&i| self.f.text(i) == "fn")?;
        let words = world.arguments.get(self.f.text(at + 1))?;
        words.get(&(above / 4)).filter(|_| above.is_multiple_of(4))
    }

    fn bare(&self, r: &Range<usize>) -> Option<usize> {
        (r.len() == 1).then(|| self.f.of[r.start])?
    }

    fn literal(&self, r: &Range<usize>) -> Option<u32> {
        (r.len() == 1).then(|| number(self.f.text(r.start)))?
    }

    fn is_stack(&self, r: &Range<usize>) -> bool {
        self.stack.is_some() && self.bare(r) == self.stack
    }

    fn store(&mut self, i: usize) {
        let method = self.f.text(i);
        if !matches!(method, "write_local" | "write_locals") || self.f.text(i + 1) != "(" {
            return;
        }
        let arguments = self.f.arguments(i + 1);
        let [stack, depth, value] = arguments.as_slice() else {
            return;
        };
        let Some(depth) = self.literal(depth).filter(|_| self.is_stack(stack)) else {
            return;
        };
        let values = if method == "write_local" {
            vec![value.clone()]
        } else {
            self.f.arguments(value.start)
        };
        for (n, value) in values.iter().enumerate() {
            self.stores.push(Store {
                at: i,
                depth: depth + 4 * n as u32,
                value: self.bare(value),
            });
        }
    }

    /// The value that a read of a slot must see, going by the stores in the
    /// text. A store on only some of the paths leaves it open.
    fn stored(&self, at: usize, depth: u32) -> Option<usize> {
        let here = || self.stores.iter().filter(|s| s.depth == depth);
        let last = here().rfind(|s| s.at < at)?;
        let holds = |r: &Range<usize>, i: usize| r.contains(&i);
        let around = self.blocks.iter().filter(|b| holds(b, last.at));
        if around.min_by_key(|b| b.len())?.end < at {
            return None;
        }
        let again = |l: &&Range<usize>| {
            holds(l, at) && !holds(l, last.at) && here().any(|s| holds(l, s.at))
        };
        if self.loops.iter().any(|l| again(&l)) {
            return None;
        }
        last.value
    }

    /// `base.wrapping_add(68)` or a bare name, as a binding and an offset.
    fn place(&self, r: &Range<usize>) -> Option<Origin> {
        let base = self.f.of[r.start];
        let (n, offset) = if let Some(n) = self.bare(r) {
            (n, 0)
        } else {
            let method = self.f.text(r.start + 2);
            if self.f.text(r.start + 1) != "." || self.f.text(r.start + 3) != "(" {
                return None;
            }
            let arguments = self.f.arguments(r.start + 3);
            let [amount] = arguments.as_slice() else {
                return None;
            };
            if amount.end + 1 != r.end {
                return None;
            }
            let amount = self.literal(amount)?;
            if base.is_some() && base == self.stack {
                return match method {
                    "wrapping_sub" => Some(Origin::SlotAddress(amount)),
                    "wrapping_add" => Some(Origin::ArgumentAddress(amount)),
                    _ => None,
                };
            }
            if method == "wrapping_sub" {
                return Some(Origin::BelowAddress(base?, amount));
            }
            if method != "wrapping_add" {
                return None;
            }
            (base?, amount)
        };
        if Some(n) == self.stack {
            return Some(Origin::ArgumentAddress(offset));
        }
        match &self.origins[n] {
            Some(Origin::ArgumentAddress(more)) => {
                Some(Origin::ArgumentAddress(more.wrapping_add(offset)))
            }
            Some(Origin::Address(base, more)) => {
                Some(Origin::Address(*base, more.wrapping_add(offset)))
            }
            Some(Origin::SlotAddress(depth)) => depth.checked_sub(offset).map(Origin::SlotAddress),
            _ => Some(Origin::Address(n, offset)),
        }
    }

    fn read(&self, at: usize, address: &Range<usize>) -> Option<Origin> {
        if let Some(address) = self.literal(address) {
            return (address >= 0x10000).then_some(Origin::Global(address));
        }
        match self.place(address)? {
            Origin::SlotAddress(depth) => Some(Origin::Slot(depth, self.stored(at, depth))),
            Origin::BelowAddress(base, offset) => Some(Origin::Below(base, offset)),
            Origin::ArgumentAddress(above) => Some(Origin::Argument(above)),
            Origin::Address(base, offset) => Some(Origin::Offset(base, offset)),
            _ => None,
        }
    }

    /// Collect what each name bound to an `if` or a `loop` can be.
    fn branch(&mut self, from: usize, to: usize, names: &[Option<usize>], grouped: bool) {
        let mut ends = Vec::new();
        if self.ends(from, to, &mut ends).is_none() {
            return;
        }
        for (n, name) in names.iter().enumerate() {
            let Some(name) = name else { continue };
            let values = ends.iter().map(|value| {
                if grouped {
                    self.f.arguments(value.start).get(n).cloned()
                } else {
                    Some(value.clone())
                }
            });
            if let Some(values) = values.collect() {
                self.joins.insert(*name, values);
            }
        }
    }

    /// The closing brace for an opening one.
    fn close(&self, open: usize) -> Option<usize> {
        self.blocks.iter().find(|b| b.start == open).map(|b| b.end)
    }

    /// The values that an `if` or a `loop` can end with.
    fn ends(&self, from: usize, to: usize, out: &mut Vec<Range<usize>>) -> Option<()> {
        let f = self.f;
        if f.text(from) == "loop" {
            let whole = from + 1..self.close(from + 1)?;
            let nested = |i: usize| {
                let inside = |l: &Range<usize>| l.start > whole.start && l.contains(&i);
                self.loops.iter().any(|l| l.end < whole.end && inside(l))
            };
            for i in whole.clone().filter(|&i| f.text(i) == "break") {
                // This loop has no label, so one leaves a block around it.
                if !nested(i) && !f.text(i + 1).starts_with('\'') {
                    out.push(i + 1..statement(f, i + 1));
                }
            }
            return Some(());
        }
        let first = (from..to).find(|&i| f.text(i) == "{")?;
        let end = self.close(first)?;
        if f.text(from).starts_with('\'') {
            // 'value: { ... break 'value x; ... y }
            if f.text(from + 2) != "{" {
                return None;
            }
            for i in first..end {
                if f.text(i) == "break" && f.text(i + 1) == f.text(from) {
                    out.push(i + 2..statement(f, i + 2));
                }
            }
            return self.tail(first + 1, end, out);
        }
        self.tail(first + 1, end, out)?;
        if f.text(from) != "if" || f.text(end + 1) != "else" {
            return None;
        }
        if f.text(end + 2) == "if" {
            return self.ends(end + 2, to, out);
        }
        self.tail(end + 3, self.close(end + 2)?, out)
    }

    /// The value at the end of a block, unless the block leaves some other way.
    fn tail(&self, from: usize, to: usize, out: &mut Vec<Range<usize>>) -> Option<()> {
        let f = self.f;
        let mut start = from;
        let mut depth = 0;
        for i in from..to {
            match f.text(i) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" => depth -= 1,
                "}" => {
                    depth -= 1;
                    let more = matches!(f.text(i + 1), "else" | "." | "?" | ";" | "," | ")");
                    if depth == 0 && !more && i + 1 != to {
                        start = i + 1;
                    }
                }
                ";" if depth == 0 => start = i + 1,
                _ => {}
            }
        }
        if start == to || matches!(f.text(start), "return" | "break" | "continue") {
            return Some(());
        }
        if f.text(start) == "if" {
            return self.ends(start, to, out);
        }
        out.push(start..to);
        Some(())
    }

    /// Whether a call hands this register back as it got it.
    fn kept(callee: &str, position: usize, register: &str, world: &World) -> bool {
        // A callee that is not in the export follows the usual convention.
        if world.results.contains_key(callee) {
            world.keeps(callee, position)
        } else {
            SAVED.contains(&register)
        }
    }

    /// The binding whose value this one still holds, past the calls that keep
    /// it and the slots it was stored in.
    fn root(&self, mut n: usize, world: &World) -> usize {
        loop {
            n = match &self.origins[n] {
                Some(Origin::Slot(_, Some(source))) => *source,
                Some(Origin::Call {
                    callee,
                    position,
                    register,
                    given: Some(given),
                }) if Self::kept(callee, *position, register, world) => *given,
                _ => return n,
            };
        }
    }

    /// The register that every new value of a variable comes from.
    fn register(&self, n: usize, world: &World) -> Option<String> {
        let mut shared = None;
        for value in self.joins.get(&n)? {
            if self.literal(value).is_some() {
                continue;
            }
            let source = self.bare(value)?;
            if self.root(source, world) == n {
                continue;
            }
            let register = match &self.origins[source] {
                Some(Origin::Call { register, .. }) => register.as_str(),
                _ if self.f.bindings[source].fixed => self.f.name(source),
                _ => return None,
            };
            if !RETURNED.contains(&register) || *shared.get_or_insert(register) != register {
                return None;
            }
        }
        shared.map(str::to_owned)
    }

    /// The one name that every value of a join goes by.
    fn joined(&self, n: usize, bases: &[Option<String>], world: &World) -> Option<String> {
        let plain = |name: &str| name.strip_prefix("next_").unwrap_or(name).to_owned();
        let mut shared = None;
        for value in self.joins.get(&n)? {
            let source = self.bare(value);
            // Unchanged on this path, or a constant.
            let same = source.is_some_and(|source| self.root(source, world) == n);
            if same || self.literal(value).is_some() {
                continue;
            }
            let name = plain(bases[source?].as_deref()?);
            // A sum names one value, and a variable goes on to hold others.
            if SUMS.iter().any(|s| name.contains(s)) {
                return None;
            }
            if *shared.get_or_insert_with(|| name.clone()) != name {
                return None;
            }
        }
        shared
    }

    /// Whether each use of a value is as an address.
    fn addresses(&self, n: usize) -> impl Iterator<Item = bool> {
        let f = self.f;
        f.bindings[n].uses[1..].iter().map(move |&i| {
            let method = f.text(i - 2);
            f.text(i - 1) == "("
                && (method.starts_with("read") || method.starts_with("write"))
                && (f.text(i + 1) == "," || f.text(i + 2) == "wrapping_add")
        })
    }

    /// Give every name bound by one `let` its origin.
    fn define(&mut self, at: usize, world: &World, interfaces: &Interfaces) {
        let f = self.f;
        if f.text(at + 1) == "mut" {
            return;
        }
        let Some(equals) = (at..f.tokens.len()).find(|&j| f.text(j) == "=") else {
            return;
        };
        let grouped = matches!(f.text(at + 1), "(" | "[");
        let names: Vec<Option<usize>> = if grouped {
            let members = f.arguments(at + 1);
            members.iter().map(|m| f.of[m.start]).collect()
        } else {
            vec![f.of[at + 1]]
        };
        let from = equals + 1;
        let mut end = statement(f, from);
        if matches!(f.text(from), "if" | "loop") || f.text(from).starts_with('\'') {
            self.branch(from, end, &names, grouped);
            return;
        }
        if let Some(call) = self.call(from, world, interfaces) {
            for (n, origin) in names.iter().zip(call) {
                if let Some(n) = n {
                    self.origins[*n] = origin;
                }
            }
            return;
        }
        if f.text(from + 1) == "." && f.text(from + 2) == "read_locals" {
            let Some(open) = (from..end).find(|&j| f.text(j) == "(") else {
                return;
            };
            let arguments = f.arguments(open);
            let [stack, depth] = arguments.as_slice() else {
                return;
            };
            if let Some(depth) = self.literal(depth).filter(|_| self.is_stack(stack)) {
                for (n, name) in names.iter().enumerate() {
                    if let (Some(name), Some(depth)) = (name, depth.checked_sub(4 * n as u32)) {
                        self.origins[*name] = Some(Origin::Slot(depth, self.stored(from, depth)));
                    }
                }
            }
            return;
        }
        if grouped {
            return;
        }
        let Some(name) = names[0] else { return };
        // A cast keeps what the value is.
        let mut cast = false;
        while end > from + 2 && f.text(end - 2) == "as" {
            end -= 2;
            cast = true;
        }
        if f.text(end - 1) == "?" {
            end -= 1;
        }
        let part = self.part(from..end).or_else(|| self.entry(from, end));
        if f.text(from + 1) == "." && f.text(from + 3) == "(" {
            let arguments = f.arguments(from + 3);
            let after = arguments.last().map_or(from + 5, |a| a.end + 1);
            let method = f.text(from + 2);
            let whole = after == end;
            let origin = match (method, arguments.as_slice()) {
                _ if !whole => None,
                ("read", [address, _]) => self.read(from, address),
                ("read_local", [stack, depth]) if self.is_stack(stack) => self
                    .literal(depth)
                    .map(|depth| Origin::Slot(depth, self.stored(from, depth))),
                ("read_arg", [stack, n]) if self.is_stack(stack) => {
                    let n = self.literal(n).and_then(|n| n.checked_mul(4));
                    n.map(Origin::Argument)
                }
                ("wrapping_add" | "wrapping_sub", _) if !cast => {
                    self.place(&(from..end)).or_else(|| part.clone())
                }
                (_, [memory])
                    if memory.len() == 1
                        && matches!(f.text(memory.start), "host" | "memory")
                        && f.of[from].is_some_and(|n| !f.bindings[n].fixed) =>
                {
                    Some(Origin::View(method.to_owned()))
                }
                _ => part,
            };
            self.origins[name] = origin;
        } else {
            self.origins[name] = part;
        }
    }

    /// Casts, masks, shifts and constant factors of a single value.
    fn part(&self, r: Range<usize>) -> Option<Origin> {
        let f = self.f;
        let mut source = None;
        let mut kind = "";
        let mut i = r.start;
        while i < r.end {
            match f.text(i) {
                "(" | ")" | "as" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" => {}
                ":" | "from" => {}
                "&" | ">" | "|" if kind != "_scaled" => kind = "_bits",
                "." if f.text(i + 1) == "wrapping_mul" && kind != "_bits" => {
                    kind = "_scaled";
                    i += 1;
                }
                "<" if kind != "_bits" => kind = "_scaled",
                text if number(text).is_some() || text.starts_with("0x") => {}
                text if text.starts_with(|c: char| c.is_ascii_digit()) => {}
                _ => {
                    let n = f.of[i]?;
                    if Some(n) == self.stack || source.replace(n).is_some_and(|m| m != n) {
                        return None;
                    }
                }
            }
            i += 1;
        }
        // A comparison is an answer about the value, not part of it.
        let compares = (r.start..r.end).any(|i| {
            matches!(f.text(i), "<" | ">")
                && f.text(i - 1) != f.text(i)
                && f.text(i + 1) != f.text(i)
        });
        let source = source.filter(|_| !compares)?;
        Some(match kind {
            "" => Origin::Copy(source),
            kind => Origin::Part(source, kind),
        })
    }

    /// `table.wrapping_add(offset)`, in either order.
    fn entry(&self, from: usize, end: usize) -> Option<Origin> {
        let f = self.f;
        if f.text(from + 1) != "." || f.text(from + 2) != "wrapping_add" {
            return None;
        }
        let arguments = f.arguments(from + 3);
        let [other] = arguments.as_slice() else {
            return None;
        };
        if other.end + 1 != end {
            return None;
        }
        let read = |n: &usize| {
            matches!(
                self.origins[*n],
                Some(Origin::Global(_) | Origin::View(_) | Origin::Offset(..))
            )
        };
        let tables = [f.of[from], self.bare(other)];
        let mut tables = tables.into_iter().flatten().filter(read);
        let table = tables.next()?;
        tables.next().is_none().then_some(Origin::Entry(table))
    }

    /// The origin of each result of the call at `from`.
    fn call(
        &self,
        from: usize,
        world: &World,
        interfaces: &Interfaces,
    ) -> Option<Vec<Option<Origin>>> {
        let f = self.f;
        let member = |callee: &str, position: usize, register: &str, given| Origin::Call {
            callee: callee.to_owned(),
            position,
            register: register.to_owned(),
            given,
        };
        if f.text(from + 1) == "." && f.text(from + 2) == "dispatch_words" {
            let count = number(f.text(from + 6))? as usize;
            let open = (from + 6..f.tokens.len()).find(|&j| f.text(j) == "(")?;
            let arguments = f.arguments(open);
            let [target, words] = arguments.as_slice() else {
                return None;
            };
            let words = f.arguments(words.start + 1);
            let callee = self
                .literal(target)
                .map_or_else(String::new, |id| format!("sub_{id:08x}"));
            let given = |register: &str| {
                let n = GIVEN.iter().position(|r| *r == register)?;
                self.bare(words.get(n)?)
            };
            let lanes = (count >= RETURNED.len() + LANES).then(|| count - LANES);
            let origin = |n: usize| {
                if let Some(register) = RETURNED.get(n) {
                    return Some(member(&callee, n, register, given(register)));
                }
                let lane = n - lanes.filter(|&first| n >= first)?;
                let register = format!("xmm{}_{}", lane / 4, lane % 4);
                Some(member(&callee, n, &register, None))
            };
            return Some((0..count).map(origin).collect());
        }
        let mut last = from;
        while f.text(last + 1) == ":" && f.text(last + 2) == ":" {
            last += 3;
        }
        if last == from || f.text(last + 1) != "(" {
            return None;
        }
        let callee = f.text(last);
        let registers = world.results.get(callee)?;
        let arguments = f.arguments(last + 1);
        let parameters = interfaces.parameters.get(callee)?.as_ref()?;
        let origin = |(n, register): (usize, &String)| {
            let given = parameters.iter().position(|p| p == register);
            let given = given.and_then(|p| self.bare(arguments.get(p)?));
            Some(member(callee, n, register, given))
        };
        Some(registers.iter().enumerate().map(origin).collect())
    }

    /// A variable whose every change is the same step.
    fn counters(&mut self, world: &World) {
        let f = self.f;
        for (n, binding) in f.bindings.iter().enumerate() {
            let first = binding.uses[0];
            if binding.fixed || f.text(first - 1) != "mut" {
                continue;
            }
            let mut steps = BTreeSet::new();
            let initial = first + 2..statement(f, first + 2);
            let mut values = vec![initial];
            let mut addressed = false;
            for &i in &binding.uses[1..] {
                if let Some(value) = assigned(f, i) {
                    // A path that leaves it alone is no step.
                    let same = self.bare(&value).is_some_and(|m| self.root(m, world) == n);
                    if !same {
                        steps.insert(self.step(n, &value, world));
                    }
                    values.push(value);
                }
                addressed |=
                    matches!(f.text(i.wrapping_sub(2)), "read" | "write") && f.text(i - 1) == "(";
            }
            let mut steps = steps.into_iter();
            if let (Some(Some(step)), None) = (steps.next(), steps.next()) {
                self.origins[n] = Some(Origin::Count(match step {
                    (_, true) if !addressed => "remaining",
                    (1, false) if !addressed => "index",
                    _ if addressed => "cursor",
                    _ => "offset",
                }));
            }
            self.joins.insert(n, values);
        }
    }

    /// How far a new value is from the variable, and whether it is below it.
    fn step(&self, variable: usize, value: &Range<usize>, world: &World) -> Option<(u32, bool)> {
        let f = self.f;
        // The step can have a name of its own.
        if let Some(n) = self.bare(value) {
            let n = self.root(n, world);
            let first = f.bindings[n].uses[0];
            if n == variable || f.bindings[n].fixed || f.text(first - 1) != "let" {
                return None;
            }
            let from = first + 2;
            return self.step(variable, &(from..statement(f, from)), world);
        }
        let base = f.of[value.start].map(|base| self.root(base, world));
        if base != Some(variable) || f.text(value.start + 1) != "." {
            return None;
        }
        let arguments = f.arguments(value.start + 3);
        let [amount] = arguments.as_slice() else {
            return None;
        };
        let amount = self
            .literal(amount)
            .filter(|_| amount.end + 1 == value.end)?;
        match f.text(value.start + 2) {
            "wrapping_add" => Some((amount, false)),
            "wrapping_sub" => Some((amount, true)),
            _ => None,
        }
    }

    /// The parameter that a value still is, if every call in between keeps it.
    fn parameter(&self, n: usize, calls: &mut Vec<(String, usize)>) -> Option<usize> {
        let mut shared = None;
        let mut seen = BTreeSet::from([n]);
        let mut work = vec![n];
        while let Some(n) = work.pop() {
            if self.f.bindings[n].fixed {
                if *shared.get_or_insert(n) != n {
                    return None;
                }
                continue;
            }
            let mut next = Vec::new();
            if let Some(values) = self.joins.get(&n) {
                for value in values {
                    next.push(self.bare(value)?);
                }
            } else {
                match self.origins[n].as_ref()? {
                    Origin::Slot(_, Some(source)) => next.push(*source),
                    Origin::Call {
                        callee,
                        position,
                        given: Some(given),
                        ..
                    } => {
                        calls.push((callee.clone(), *position));
                        next.push(*given);
                    }
                    _ => return None,
                }
            }
            work.extend(next.into_iter().filter(|n| seen.insert(*n)));
        }
        shared
    }
}

/// The value assigned to the name at token `i`, if that is what it is there for.
fn assigned(f: &Function<'_>, i: usize) -> Option<Range<usize>> {
    if f.text(i + 1) == "=" && f.text(i + 2) != "=" && matches!(f.text(i - 1), ";" | "{" | "}") {
        return Some(i + 2..statement(f, i + 2));
    }
    // (a, b) = (c, d);
    let mut open = i;
    let mut place = 0;
    while matches!(f.text(open - 1), ",") {
        open -= 2;
        place += 1;
    }
    open = open.checked_sub(1)?;
    if f.text(open) != "(" || !matches!(f.text(open - 1), ";" | "{" | "}") {
        return None;
    }
    let close = f.arguments(open).last()?.end;
    if f.text(close + 1) != "=" || f.text(close + 2) != "(" {
        return None;
    }
    f.arguments(close + 2).get(place).cloned()
}

type Kept = Option<Vec<(String, usize)>>;

/// For each result, the calls that must keep it so that the function does.
fn returns(
    f: &Function<'_>,
    name: &str,
    world: &World,
    interfaces: &Interfaces,
) -> Option<Vec<Kept>> {
    let registers = world.results.get(name)?;
    let body = Body::new(f, world, interfaces);
    let mut kept: Vec<Kept> = vec![Some(Vec::new()); registers.len()];
    let mut found = false;
    let last = f.tokens.len() - 1;
    for i in f.body..f.tokens.len() {
        let end = i + 1 < f.tokens.len() && f.text(i) == "Ok" && f.text(i + 1) == "(";
        // Other ways to finish pass a value on unseen.
        let leaves = f.text(i) == "return" && !matches!(f.text(i + 1), "Ok" | "Err");
        if leaves {
            return None;
        }
        if !end {
            continue;
        }
        let values = if registers.len() == 1 {
            f.arguments(i + 1)
        } else {
            f.arguments(i + 2)
        };
        if values.len() != registers.len() {
            return None;
        }
        found = true;
        for ((kept, value), register) in kept.iter_mut().zip(&values).zip(registers) {
            let mut calls = Vec::new();
            let same = body
                .bare(value)
                .and_then(|n| body.parameter(n, &mut calls))
                .is_some_and(|n| f.name(n) == register);
            match kept {
                Some(all) if same => all.extend(calls),
                kept => *kept = None,
            }
        }
    }
    // The text must end in one of those returns too.
    let ends = f.text(last - 1) == ")"
        && (f.body..last)
            .rev()
            .find(|&i| f.text(i) == "Ok")
            .is_some_and(|i| {
                let all = f.arguments(i + 1);
                all.last().is_some_and(|a| a.end == last - 1)
            });
    (found && ends).then_some(kept)
}

impl World {
    /// Find the results that functions hand back unchanged. A group that calls
    /// itself keeps one unless some member changes it.
    pub(super) fn follow(&mut self, texts: &[&mut String], interfaces: &Interfaces, size: usize) {
        let mut wanted = BTreeMap::new();
        let world = &*self;
        std::thread::scope(|scope| {
            let running: Vec<_> = (texts.chunks(size))
                .map(|part| scope.spawn(move || world.unchanged(part, interfaces)))
                .collect();
            for part in running {
                wanted.extend(part.join().expect("naming worker"));
            }
        });
        let mut kept: BTreeMap<String, Vec<bool>> = wanted
            .iter()
            .map(|(name, all)| (name.clone(), all.iter().map(Option::is_some).collect()))
            .collect();
        loop {
            let mut lost = Vec::new();
            for (name, all) in &wanted {
                for (n, calls) in all.iter().enumerate() {
                    let holds = calls.iter().flatten().all(|(callee, at)| {
                        kept.get(callee).is_some_and(|k| k.get(*at) == Some(&true))
                    });
                    if kept[name][n] && !holds {
                        lost.push((name.clone(), n));
                    }
                }
            }
            if lost.is_empty() {
                break;
            }
            for (name, n) in lost {
                kept.get_mut(&name).unwrap()[n] = false;
            }
        }
        self.kept = kept;
    }

    fn unchanged(
        &self,
        texts: &[&mut String],
        interfaces: &Interfaces,
    ) -> BTreeMap<String, Vec<Kept>> {
        let mut out = BTreeMap::new();
        for text in texts {
            for (_, function) in super::functions(text) {
                let Some(f) = Function::read(function) else {
                    continue;
                };
                let Some(at) = f.tokens.iter().position(|t| t.text == "fn") else {
                    continue;
                };
                let name = f.text(at + 1);
                if let Some(calls) = returns(&f, name, self, interfaces) {
                    out.insert(name.to_owned(), calls);
                }
            }
        }
        out
    }

    fn keeps(&self, callee: &str, position: usize) -> bool {
        self.kept
            .get(callee)
            .is_some_and(|all| all.get(position) == Some(&true))
    }
}

/// Names in the order they are bound, without two that could be confused.
struct Chosen<'f, 'a> {
    f: &'f Function<'a>,
    names: Vec<String>,
    /// The name before a number was added to it.
    bases: Vec<Option<String>>,
    by_name: BTreeMap<String, Vec<usize>>,
    /// Words that mean something other than a local.
    reserved: BTreeSet<&'a str>,
}

impl Chosen<'_, '_> {
    /// Whether giving `n` this name changes what some token refers to.
    fn clashes(&self, n: usize, name: &str) -> bool {
        self.reserved.contains(name)
            || self.by_name.get(name).is_some_and(|all| {
                all.iter().any(|&m| {
                    let (a, b) = (&self.f.bindings[n], &self.f.bindings[m]);
                    let hides = |outer: &super::Binding, inner: &super::Binding| {
                        outer.uses[1..].iter().any(|u| inner.scope.contains(u))
                    };
                    match a.scope.start.cmp(&b.scope.start) {
                        std::cmp::Ordering::Equal => true,
                        std::cmp::Ordering::Less => hides(a, b),
                        std::cmp::Ordering::Greater => hides(b, a),
                    }
                })
            })
    }

    fn give(&mut self, n: usize, base: String) {
        let mut name = base.clone();
        let mut number = 2;
        while name != self.names[n] && self.clashes(n, &name) {
            name = format!("{base}_{number}");
            number += 1;
        }
        if name != self.names[n] {
            self.by_name
                .get_mut(&self.names[n])
                .unwrap()
                .retain(|&m| m != n);
            self.by_name.entry(name.clone()).or_default().push(n);
            self.names[n] = name;
        }
        self.bases[n] = Some(base);
    }
}

/// Whether a value that came from this name can go by it as well.
fn carried(name: &str) -> bool {
    let shape =
        GENERIC.contains(&stem(name)) && !matches!(stem(name), "index" | "remaining" | "arg");
    !shape
}

pub(super) fn choose(
    f: &Function<'_>,
    clues: &BTreeMap<usize, BTreeSet<Clue>>,
    world: &World,
    interfaces: &Interfaces,
) -> (Vec<String>, Names) {
    let body = Body::new(f, world, interfaces);
    let names: Vec<String> = (0..f.bindings.len())
        .map(|n| f.name(n).to_owned())
        .collect();
    let mut by_name = BTreeMap::<String, Vec<usize>>::new();
    for (n, name) in names.iter().enumerate() {
        by_name.entry(name.clone()).or_default().push(n);
    }
    let fixed = |n: usize| f.bindings[n].fixed;
    let mut chosen = Chosen {
        f,
        bases: (names.iter().enumerate())
            .map(|(n, name)| (fixed(n) && carried(name)).then(|| name.clone()))
            .collect(),
        names,
        by_name,
        reserved: (f.tokens.iter().enumerate())
            .filter(|&(i, t)| t.word && f.of[i].is_none() && !f.qualified(i))
            .map(|(_, t)| t.text)
            .collect(),
    };
    let mut count = Names::default();
    // A variable is bound before the values it takes later. Look at them once
    // to know their names, then start again.
    let mut later = chosen.bases.clone();
    for n in (0..f.bindings.len()).filter(|&n| !fixed(n)) {
        let found = base(n, &body, clues.get(&n), &later, &later, world, interfaces);
        later[n] = found.map(|b| b.0);
    }
    for n in 0..f.bindings.len() {
        if fixed(n) {
            continue;
        }
        count.locals += 1;
        let clues = clues.get(&n);
        let found = base(n, &body, clues, &chosen.bases, &later, world, interfaces);
        let Some((base, rule)) = found else { continue };
        let Some(rule) = rule else {
            chosen.bases[n] = Some(base);
            continue;
        };
        chosen.give(n, base);
        count.named += 1;
        count.by_rule[rule as usize] += 1;
    }
    (chosen.names, count)
}

/// The name for a binding and the rule behind it. A name that emission already
/// found has no rule.
fn base(
    n: usize,
    body: &Body<'_, '_>,
    clues: Option<&BTreeSet<Clue>>,
    bases: &[Option<String>],
    later: &[Option<String>],
    world: &World,
    interfaces: &Interfaces,
) -> Option<(String, Option<Rule>)> {
    let name = body.f.name(n);
    // `value_view` is as generic as `value` once the record is known.
    let view = stem(name).strip_suffix("_view").is_some_and(super::generic)
        && clues.is_some_and(|c| c.iter().any(|c| matches!(c, Clue::Record(_))));
    if !super::generic(name) && !view {
        return Some((stem(name).to_owned(), None));
    }
    if let Some((name, rule)) = pick(n, body, clues, bases, later, world, interfaces) {
        return Some((name, Some(rule)));
    }
    let counts = matches!(stem(name), "index" | "remaining");
    counts.then(|| (stem(name).to_owned(), None))
}

fn pick(
    n: usize,
    body: &Body<'_, '_>,
    clues: Option<&BTreeSet<Clue>>,
    bases: &[Option<String>],
    later: &[Option<String>],
    world: &World,
    interfaces: &Interfaces,
) -> Option<(String, Rule)> {
    let from = |n: &usize| bases[*n].clone();
    let one = |pick: fn(&Clue) -> Option<&String>| {
        let mut all = clues.into_iter().flatten().filter_map(pick);
        let first = all.next()?;
        all.all(|other| other == first).then(|| first.clone())
    };
    let read = one(|c| match c {
        Clue::Field(s) => Some(s),
        _ => None,
    });
    if let Some(name) = read {
        return Some((name, Rule::Field));
    }
    // Only one type counts, whichever way it shows.
    let record = one(|c| match c {
        Clue::Record(s) | Clue::RecordAddress(s) | Clue::Member(s) => Some(s),
        _ => None,
    });
    let origin = body.origins[n].as_ref();
    if let Some(Origin::Global(address)) = origin {
        let name = world.globals.get(address).filter(|name| usable(name));
        if let Some(record) = record.as_ref().filter(|_| name.is_none()) {
            return Some((record.clone(), Rule::Record));
        }
        let name = name.map_or_else(|| format!("global_{address:x}"), Clone::clone);
        return Some((name, Rule::Global));
    }
    if let Some(Origin::View(field)) = origin
        && usable(field)
    {
        return Some((field.clone(), Rule::Field));
    }
    // Where a value goes only names it if it goes to one kind of place.
    let used = one(|c| match c {
        Clue::Stored(s) | Clue::Parameter(s) => Some(s),
        _ => None,
    });
    if let Some(name) = used {
        let stored = clues
            .into_iter()
            .flatten()
            .any(|c| matches!(c, Clue::Stored(_)));
        return Some((name, if stored { Rule::Field } else { Rule::Parameter }));
    }
    if let Some(name) = record {
        return Some((name, Rule::Record));
    }
    let returned = one(|c| match c {
        Clue::Returned(s) => Some(s),
        _ => None,
    });
    // Arithmetic helpers and recovered helpers are named after no value.
    let ours = |name: &String| {
        let callee = name.strip_suffix("_result").unwrap_or(name);
        let address = callee
            .rsplit('_')
            .next()
            .is_some_and(|s| s.len() == 8 && s.bytes().all(|c| c.is_ascii_hexdigit()));
        !address && (callee == name || interfaces.parameters.contains_key(callee))
    };
    if let Some(name) = returned.filter(ours) {
        return Some((name, Rule::Callee));
    }
    let own = match origin {
        Some(Origin::Count(name)) => Some(((*name).to_owned(), Rule::Induction)),
        Some(Origin::Slot(_, source)) => source
            .as_ref()
            .and_then(from)
            .map(|name| (name, Rule::Stored)),
        Some(Origin::Call {
            callee,
            position,
            register,
            given,
        }) => {
            let kept = Body::kept(callee, *position, register, world);
            if register.starts_with("xmm") {
                Some((register.clone(), Rule::Lane))
            } else {
                (given.as_ref().filter(|_| kept).and_then(from)).map(|name| (name, Rule::Kept))
            }
        }
        Some(Origin::Copy(source)) => from(source).map(|name| (name, Rule::Copy)),
        Some(Origin::Argument(above)) if let Some(name) = body.declared(world, *above) => {
            Some((name.clone(), Rule::Typed))
        }
        Some(Origin::Argument(0)) => Some(("return_address".to_owned(), Rule::Argument)),
        Some(Origin::Argument(above)) if above.is_multiple_of(4) && *above < 0x400 => {
            Some((format!("arg_{}", above / 4), Rule::Argument))
        }
        Some(Origin::Part(source, kind)) => from(source).map(|name| {
            let name = name.trim_end_matches("_bits").trim_end_matches("_scaled");
            (format!("{name}{kind}"), Rule::Part)
        }),
        Some(Origin::Entry(table)) if body.addresses(n).any(|a| a) => {
            from(table).map(|name| (format!("{name}_entry"), Rule::Part))
        }
        _ => None,
    };
    let step = || {
        clues.into_iter().flatten().find_map(|c| match c {
            Clue::From(source, prefix) => {
                let name = from(source).filter(|name| !REGISTERS.contains(&name.as_str()))?;
                let name = name.strip_prefix(*prefix).unwrap_or(&name).to_owned();
                Some((format!("{prefix}{name}"), Rule::Step))
            }
            _ => None,
        })
    };
    // Words below the frame pointer are the caller's or callee's own locals.
    let below = |base: usize, offset: u32| match bases[base].as_deref() {
        Some("ebp") => format!("frame_{offset}"),
        _ => format!("field_minus_{offset:02x}"),
    };
    // One sum says where a value comes from. A sum of sums is only long.
    let sum = |base: usize, sign: &str, offset: u32| {
        let name = bases[base].as_deref()?;
        let long = name.contains("_addr") || SUMS.iter().any(|s| name.contains(s));
        (!long && offset != 0 && offset < 0x10000)
            .then(|| (format!("{name}_{sign}_{offset}"), Rule::Sum))
    };
    let place = || match origin? {
        Origin::View(field) => {
            let name = match field.strip_prefix("float_bits_") {
                Some(offset) => format!("field_{offset}_bits"),
                None => field.clone(),
            };
            Some((name, Rule::View))
        }
        Origin::Slot(depth, _) => Some((format!("local_{depth}"), Rule::Slot)),
        Origin::Below(base, offset) if *offset < 0x10000 => {
            Some((below(*base, *offset), Rule::Offset))
        }
        Origin::BelowAddress(base, offset) if *offset < 0x10000 && body.addresses(n).all(|a| a) => {
            Some((format!("{}_addr", below(*base, *offset)), Rule::Address))
        }
        Origin::Offset(_, offset) if *offset < 0x10000 => {
            Some((format!("field_{offset:02x}"), Rule::Offset))
        }
        Origin::Address(_, offset)
            if *offset < 0x10000 && *offset != 0 && body.addresses(n).all(|a| a) =>
        {
            Some((format!("field_{offset:02x}_addr"), Rule::Address))
        }
        Origin::Address(base, offset) => sum(*base, "plus", *offset),
        Origin::BelowAddress(base, offset) => sum(*base, "less", *offset),
        Origin::SlotAddress(depth) => Some((format!("local_{depth}_addr"), Rule::Address)),
        Origin::ArgumentAddress(above) if above.is_multiple_of(4) && *above < 0x400 => {
            Some((format!("arg_{}_addr", above / 4), Rule::Address))
        }
        // The first result is what the callee is for.
        Origin::Call { register, .. } if register != "eax" => {
            Some((register.clone(), Rule::Register))
        }
        _ => None,
    };
    let joined = || (body.joined(n, later, world)).map(|name| (name, Rule::Joined));
    let register = || body.register(n, world).map(|name| (name, Rule::Register));
    own.or_else(joined)
        .or_else(step)
        .or_else(place)
        .or_else(register)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(text: &str, results: &[(&str, &str)]) -> String {
        let mut world = World::default();
        world.globals.insert(0x4e0300, "game_time".into());
        for (name, registers) in results {
            let registers = registers.split(' ').map(str::to_owned).collect();
            world.results.insert((*name).into(), registers);
        }
        let mut text = text.to_owned();
        super::super::name_all(vec![&mut text], Some(world));
        text
    }

    #[test]
    fn values_are_named_after_where_they_come_from() {
        let text = "\
pub fn sub_1<E>(stack: u32, esi: u32, host: &mut impl WordHost<Error = E>) -> Result<u32, E> {
    let word = host.read(0x4e0300_u32, 4)?;
    let word_2 = host.read(0x4e0304_u32, 4)?;
    let value = word.wrapping_add(68);
    let word_3 = host.read(value, 4)?;
    let byte = host.read(word_3, 1)? as u8;
    let value_2 = u32::from(byte);
    let value_3 = word_2 & 31u32;
    let word_4 = host.read(stack.wrapping_add(8), 4)?;
    host.write_locals(stack, 8, [esi, word_2])?;
    let local_12 = host.read_local(stack, 12)?;
    let mut state = 0u32;
    loop {
        if state == word_4 {
            break;
        }
        state = state.wrapping_add(1);
    }
    host.write(value, 4, value_2)?;
    Ok(value_3 | local_12)
}
";
        assert_eq!(
            named(text, &[]),
            "\
pub fn sub_1<E>(stack: u32, esi: u32, host: &mut impl WordHost<Error = E>) -> Result<u32, E> {
    let game_time = host.read(0x4e0300_u32, 4)?;
    let global_4e0304 = host.read(0x4e0304_u32, 4)?;
    let field_44_addr = game_time.wrapping_add(68);
    let field_44 = host.read(field_44_addr, 4)?;
    let field_00 = host.read(field_44, 1)? as u8;
    let field_00_2 = u32::from(field_00);
    let global_4e0304_bits = global_4e0304 & 31u32;
    let arg_2 = host.read(stack.wrapping_add(8), 4)?;
    host.write_locals(stack, 8, [esi, global_4e0304])?;
    let global_4e0304 = host.read_local(stack, 12)?;
    let mut index = 0u32;
    loop {
        if index == arg_2 {
            break;
        }
        index = index.wrapping_add(1);
    }
    host.write(field_44_addr, 4, field_00_2)?;
    Ok(global_4e0304_bits | global_4e0304)
}
"
            .replace("field_00_2", "field_00")
        );
    }

    const SAVES: &str = "\
pub fn sub_2<E>(stack: u32, ebx: u32, esi: u32, memory: &mut impl Memory<Error = E>) -> Result<(u32, u32, u32), E> {
    memory.write_locals(stack, 4, [ebx, esi])?;
    if ebx == 0u32 {
        memory.write_local(stack, 4, 5u32)?;
    }
    let [local_8, local_4] = memory.read_locals(stack, 8)?;
    return Ok((1u32, local_4, local_8));
}
";

    /// Only the register that comes back as it went in carries its name. The
    /// other slot is overwritten on one path.
    #[test]
    fn a_register_keeps_its_name_through_a_callee_that_restores_it() {
        let text = format!(
            "{}\
pub fn sub_3<E>(stack: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
    let word = memory.read(0x4e0300_u32, 4)?;
    let word_2 = memory.read(0x4e0304_u32, 4)?;
    let (_, result, result_2) = self::sub_2(stack, word_2, word, memory)?;
    Ok(result.wrapping_add(result_2))
}}
",
            SAVES.replace(
                "    return Ok((1u32, local_4, local_8));",
                "    Ok((1u32, local_4, local_8))"
            )
        );
        let new = named(&text, &[("sub_2", "eax ebx esi"), ("sub_3", "eax")]);
        assert!(
            new.contains("let (_, ebx, game_time) = self::sub_2(stack, global_4e0304, game_time"),
            "{new}"
        );
        assert!(new.contains("Ok(ebx.wrapping_add(game_time))"), "{new}");
    }

    #[test]
    fn a_value_with_no_other_name_says_where_it_was() {
        let text = named(
            "\
pub fn sub_7<E>(stack: u32, ebp: u32, esi: u32, host: &mut impl WordHost<Error = E>) -> Result<u32, E> {
    let float_bits_2 = host.read_local(stack, 12)?;
    let word_2 = host.read(ebp.wrapping_sub(8), 4)?;
    let word_3 = host.read(esi.wrapping_sub(8), 4)?;
    let value_2 = esi.wrapping_add(20);
    let value_3 = value_2.wrapping_mul(value_2);
    let mut state_2 = 0u32;
    if word_2 == 0 {
        state_2 = value_2;
    }
    Ok(Float32::add(float_bits_2, word_3 ^ value_3 ^ state_2))
}
",
            &[],
        );
        assert!(
            text.contains("let local_12 = host.read_local(stack, 12)?;"),
            "{text}"
        );
        assert!(
            text.contains("let frame_8 = host.read(ebp.wrapping_sub(8), 4)?;"),
            "{text}"
        );
        assert!(
            text.contains("let field_minus_08 = host.read(esi"),
            "{text}"
        );
        assert!(
            text.contains("let esi_plus_20 = esi.wrapping_add(20);"),
            "{text}"
        );
        assert!(text.contains("state_2 = esi_plus_20;"), "{text}");
    }

    #[test]
    fn a_loop_variable_is_followed_through_calls_that_keep_it() {
        let text = named(
            "\
pub fn sub_8<E>(eax: u32, ecx: u32, edx: u32, ebx: u32, stack: u32, ebp: u32, host: &mut impl WordHost<Error = E>) -> Result<u32, E> {
    let mut state_3 = 0u32;
    let mut state_4 = ecx;
    let mut state_5 = ebx;
    loop {
        let [result_2, _, _, ebx_2, _, esi, edi] = host.dispatch_words::<7>(eax, &[eax, ecx, edx, eax, stack, ebp, state_3, state_4])?;
        let value_2 = esi.wrapping_add(1);
        if value_2 == result_2 {
            return Ok(state_5);
        }
        (state_3, state_4, state_5) = (value_2, edi, ebx_2);
    }
}
",
            &[],
        );
        assert!(text.contains("let mut index = 0u32;"), "{text}");
        assert!(text.contains("let mut ecx_2 = ecx;"), "{text}");
        assert!(text.contains("let mut ebx = ebx;"), "{text}");
    }

    #[test]
    fn a_labelled_block_goes_by_the_name_of_its_answers() {
        let text = "\
pub fn sub_6<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let word = memory.read(0x4e0300_u32, 4)?;
    let result = 'value: {
        if eax == 0u32 {
            break 'value word;
        }
        if eax == 1u32 {
            break 'value 7u32;
        }
        word
    };
    Ok(result.wrapping_add(eax))
}
";
        let new = named(text, &[]);
        assert!(new.contains("let game_time = 'value: {"), "{new}");
        assert!(new.contains("break 'value game_time;"), "{new}");
    }

    /// A name that is still read further down is never hidden.
    #[test]
    fn an_outer_value_in_use_keeps_its_name_to_itself() {
        let text = "\
pub fn sub_4<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let word = memory.read(0x4e0300_u32, 4)?;
    let word_2 = memory.read(0x4e0300_u32, 4)?;
    let word_3 = memory.read(0x4e0300_u32, 4)?;
    Ok(word.wrapping_add(word_3))
}
";
        let new = named(text, &[]);
        assert!(new.contains("let game_time_2 = memory"), "{new}");
        assert!(
            new.contains("Ok(game_time.wrapping_add(game_time_2))"),
            "{new}"
        );
    }

    /// Stored to one field and passed as another thing: it is neither.
    #[test]
    fn a_value_with_several_purposes_is_not_named_after_one() {
        let text = "\
pub fn damage(target: u32, amount: u32) -> u32 {
    target
}
pub fn sub_5(eax: u32, memory: &mut impl Memory) {
    let v = Unit(eax);
    let value = eax ^ v.0;
    v.set_shield(memory, value);
    self::damage(eax, value);
}
";
        assert!(named(text, &[]).contains("let value = eax"));
    }

    #[test]
    fn records_name_their_wrappers_and_addresses() {
        let text = "\
pub fn sub_9<E>(eax: u32, stack: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let record = DataArray(memory.read(0x4f55f0_u32, 4)?);
    let data = record.data(memory)?;
    let word = memory.read(eax, 4)?;
    let word_view = ActorDatum(word);
    let flags = word_view.flags(memory)?;
    let word_2 = memory.read(eax, 4)?;
    let word_2_view = ActorDatum(word_2);
    let other = PropDatum(word_2);
    let mut cursor = 0u32;
    let state = ActorDatum(cursor);
    let value = View0001258fBase0(word);
    let value_2 = RecordFields12(word_2);
    let result = GuestPointer(data);
    Ok(flags)
}
";
        assert_eq!(
            named(text, &[]),
            "\
pub fn sub_9<E>(eax: u32, stack: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let data_array = DataArray(memory.read(0x4f55f0_u32, 4)?);
    let data_array_data = data_array.data(memory)?;
    let actor_datum_ptr = memory.read(eax, 4)?;
    let actor_datum = ActorDatum(actor_datum_ptr);
    let actor_datum_flags = actor_datum.flags(memory)?;
    let field_00 = memory.read(eax, 4)?;
    let actor_datum = ActorDatum(field_00);
    let other = PropDatum(field_00);
    let mut cursor = 0u32;
    let actor_datum = ActorDatum(cursor);
    let value = View0001258fBase0(actor_datum_ptr);
    let value_2 = RecordFields12(field_00);
    let result = GuestPointer(data_array_data);
    Ok(actor_datum_flags)
}
"
        );
    }

    #[test]
    fn declared_types_name_stack_arguments() {
        let mut world = World::default();
        let words = BTreeMap::from([(2, "unit_datum_ptr".to_owned())]);
        world.arguments.insert("damage_unit".into(), words);
        let text = "\
pub fn damage_unit<E>(stack: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let word = memory.read(stack.wrapping_add(4), 4)?;
    let word_2 = memory.read(stack.wrapping_add(8), 4)?;
    Ok(word | word_2)
}
";
        let mut named = text.to_owned();
        super::super::name_all(vec![&mut named], Some(world));
        assert!(
            named.contains("let arg_1 = memory.read(stack.wrapping_add(4), 4)?;"),
            "{named}"
        );
        assert!(
            named.contains("let unit_datum_ptr = memory.read(stack.wrapping_add(8), 4)?;"),
            "{named}"
        );
    }
}
