//! Hand-written owner types. A table names a guest object, its size and its
//! fields. A pass then rewrites every access through that object into a method
//! on the named type. The table never guesses: an access outside a declared
//! field, or of another width, is refused with a [Reject].
use crate::ir::Type;
use crate::signatures::Place as Argument;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Nested owners deeper than this are taken to be a cycle.
const DEPTH: usize = 16;

const OWNERS: [&str; 6] = ["type", "original", "size", "crate", "side", "source"];
const FIELDS: [&str; 7] = [
    "type",
    "field",
    "offset",
    "width",
    "rust_type",
    "pointee",
    "source",
];

/// Observations before a tag reference counts as evidence.
const SEEN: u32 = 10;

const GLOBALS: [&str; 9] = [
    "address",
    "bytes",
    "owner",
    "field",
    "kind",
    "stride",
    "count",
    "rust_type",
    "source",
];

/// What a field holds. Floats are stored as their bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A blank type. Only an access of the declared width is accepted.
    Unknown,
    Scalar(String),
    Array(Box<Kind>, u32),
    Owner(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub offset: u32,
    pub width: u32,
    pub kind: Kind,
    /// Owner reached by following this word.
    pub pointee: Option<String>,
    union: bool,
    /// Storage that holds something else for each state of its owner. Any part
    /// of it can be read at any width, and none of them is a field.
    opaque: bool,
}

/// Elements at the end of a record, as many as something else says. Nothing
/// follows them, so a step over them needs no bound.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Tail {
    offset: u32,
    stride: u32,
    element: Kind,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Owner {
    pub size: Option<u32>,
    pub krate: String,
    pub side: String,
    pub fields: Vec<Field>,
    /// Registers of a device, where a read or a write does something.
    pub device: bool,
    /// A package outside the program gives some fields larger types.
    pub extended: bool,
    tail: Option<Tail>,
}

/// One accepted access.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    /// Accessor stem, such as `position_2` for the third element.
    pub name: String,
    pub pointee: Option<String>,
}

/// Why an access stays a plain guest read or write.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reject {
    OutsideOwner,
    Undeclared,
    Width,
    /// Two union members fit equally well.
    Ambiguous,
    /// Another union member at this place is used more.
    Union,
    /// An access has an effect outside memory, so it is no field.
    Device,
    /// Inside storage whose meaning depends on the state of its owner.
    Opaque,
    /// Reads or writes several whole fields at once.
    Packed,
}

/// Object accesses in one function, by what the pass made of them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sites {
    /// Now methods on a declared owner.
    pub typed: u32,
    /// The owner is known but the table refused the access.
    pub rejected: u32,
    /// The owner is known and has no declared fields yet.
    pub undeclared: u32,
    /// The address comes from a known word that no owner reaches.
    pub untyped: u32,
    /// The address could not be followed to any word.
    pub unknown: u32,
    /// The address is inside an owner, at a part without a type of its own.
    pub interior: u32,
    /// Now methods on a field that its uses declare.
    pub used: u32,
    /// Plain reads and writes of device registers.
    pub device: u32,
    /// Plain reads and writes inside storage that depends on a state.
    pub opaque: u32,
    /// Plain reads and writes of several whole fields at once.
    pub packed: u32,
}

/// A part of a record that the table does not declare but the program uses.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    pub reads: u32,
    pub writes: u32,
    pub functions: BTreeSet<u32>,
    /// Record that every word read from here points to, if they agree.
    pub pointee: Option<String>,
    /// Why it cannot be a field.
    pub declined: Option<&'static str>,
}

/// Why an access of several whole fields is no field of its own.
pub(crate) const PACKED: &str = "packed access";

/// Whether whole parts cover a range exactly, two or more of them.
fn tiled(parts: impl Iterator<Item = (u32, u32)> + Clone, (start, width): (u32, u32)) -> bool {
    let end = u64::from(start) + u64::from(width);
    let mut reached = BTreeSet::from([u64::from(start)]);
    while let Some(at) = reached.pop_first() {
        if at == end {
            return true;
        }
        for (offset, bytes) in parts.clone() {
            let next = u64::from(offset) + u64::from(bytes);
            if u64::from(offset) == at && bytes < width && next > at && next <= end {
                reached.insert(next);
            }
        }
    }
    false
}

/// Name of a field that only its use declares.
pub fn usage_name(offset: u32) -> String {
    format!("unknown_{offset:#x}")
}

/// Name of the way to a record, its type, and an offset in it.
pub(crate) type Vacant<'a> = (String, &'a str, u32);

/// Types that stand for a pointer to anything have no fields of their own.
pub(crate) fn placeholder(ty: &str) -> bool {
    ty.starts_with("Guest") || ty == "TagPayload"
}

/// One access through a known word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Access {
    pub function: u32,
    pub ty: Option<String>,
    pub offset: u32,
    pub width: u32,
    pub store: bool,
    /// What gave the address its type, or why it has none.
    pub rule: &'static str,
}

/// One access in a function's body, to match with the instruction it is from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Visit {
    pub width: u32,
    pub store: bool,
    pub ty: Option<String>,
    pub offset: u32,
    /// How it fits its type, or what an untyped address was made from.
    pub outcome: &'static str,
    /// Nearest place whose type would give an untyped address one.
    pub source: Option<String>,
    /// What gave a typed address its type.
    pub rule: &'static str,
    /// Offset in the record that an address without a type moves through.
    pub stepped: Option<u32>,
}

/// What the pass did with each access and each row of the table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub sites: BTreeMap<u32, Sites>,
    /// Type, offset, width and reason to loads, stores and functions.
    pub rejects: BTreeMap<(String, u32, u32, Reject), (usize, usize, BTreeSet<u32>)>,
    /// Original name, owner and reason.
    pub unmatched: Vec<(String, String, &'static str)>,
    /// In the order each function makes them.
    pub accesses: Vec<Access>,
    /// A value, then two types that reach it, each with its way back. The
    /// flag says whether an access gets its address from the value.
    pub conflicts: Vec<([String; 3], bool)>,
    /// Undeclared parts of each type by offset and width.
    pub usage: BTreeMap<String, BTreeMap<(u32, u32), Usage>>,
    /// Every access of each function, in body order.
    pub(crate) visits: BTreeMap<u32, Vec<Visit>>,
    pub(crate) extended: crate::ir::Widened,
    /// Type, listed name and used name.
    pub(crate) renames: Vec<[String; 3]>,
    /// Records behind fields that no source gives a type.
    pub unnamed: Vec<Unnamed>,
    /// Parameters that point to the start of a named record.
    pub inputs: Vec<Input>,
}

/// A parameter and the record it points to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub function: u32,
    /// A register, or `arg_` and a stack word counted from one.
    pub input: String,
    pub ty: String,
    /// What gave it the type.
    pub rule: &'static str,
}

impl Report {
    /// The parameters with a type, as `clean` reads them from `params.tsv`.
    pub fn inputs_tsv(&self) -> String {
        let mut out = String::from("entry\tinput\ttype\trule\n");
        let mut rows: Vec<_> = self.inputs.iter().collect();
        rows.sort_by_key(|i| (i.function, &i.input));
        for i in rows {
            out += &format!("{:08x}\t{}\t{}\t{}\n", i.function, i.input, i.ty, i.rule);
        }
        out
    }

    /// Records without a name, one row for each field that points to one.
    pub fn unnamed_tsv(&self) -> String {
        let mut out = String::from(
            "owner\toffset\trecord\tkind\tunclear\taccesses\tfunctions\tparts\tcandidates\texample\n",
        );
        for r in &self.unnamed {
            let parts: Vec<_> = r.parts.iter().map(|(at, w)| format!("{at}:{w}")).collect();
            let candidates: Vec<_> = r.candidates.iter().map(String::as_str).collect();
            for (owner, offset) in &r.origins {
                let (owner, offset) = match owner.as_str() {
                    "" => ("global", format!("{offset:08x}")),
                    owner => (owner, offset.to_string()),
                };
                out += &format!(
                    "{owner}\t{offset}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                    r.name,
                    r.kind,
                    r.unclear.unwrap_or_default(),
                    r.accesses,
                    r.functions.len(),
                    parts.join(" "),
                    candidates.join(" "),
                    (r.functions.first()).map_or(String::new(), |id| format!("{id:08x}")),
                );
            }
        }
        out
    }

    /// Declared fields that go by another name than the table gives them.
    pub fn renames_tsv(&self) -> String {
        let mut out = String::from("type\tfield\trenamed\n");
        for row in &self.renames {
            out += &row.join("\t");
            out.push('\n');
        }
        out
    }

    pub(crate) fn reject(
        &mut self,
        ty: &str,
        offset: u32,
        access: Type,
        why: Reject,
        store: bool,
        function: u32,
    ) {
        let key = (ty.to_owned(), offset, access.bits() / 8, why);
        let row = self.rejects.entry(key).or_default();
        *if store { &mut row.1 } else { &mut row.0 } += 1;
        row.2.insert(function);
    }

    /// Refused accesses, most used first, then rows that matched nothing.
    pub fn rejects_tsv(&self) -> String {
        let mut out =
            String::from("type\toriginal\toffset\twidth\treads\twrites\treason\tfunctions\n");
        let mut rows: Vec<_> = self.rejects.iter().collect();
        rows.sort_by_key(|(_, r)| std::cmp::Reverse(r.0 + r.1));
        for ((ty, offset, width, why), (reads, writes, functions)) in rows {
            let ids: Vec<_> = functions.iter().map(|id| format!("{id:08x}")).collect();
            let ids = ids.join(",");
            out += &format!("{ty}\t\t{offset}\t{width}\t{reads}\t{writes}\t{why}\t{ids}\n");
        }
        for (original, ty, why) in &self.unmatched {
            out += &format!("{ty}\t{original}\t\t\t\t\t{why}\t\n");
        }
        out
    }

    pub fn conflicts_tsv(&self) -> String {
        let mut out = String::from("value\tfirst\tsecond\taddress\n");
        for (row, address) in &self.conflicts {
            out += &format!("{}\t{}\n", row.join("\t"), u8::from(*address));
        }
        out
    }

    pub fn accesses_tsv(&self) -> String {
        let mut out = String::from("entry\ttype\toffset\twidth\taccess\trule\n");
        for a in &self.accesses {
            let ty = a.ty.as_deref().unwrap_or_default();
            let access = if a.store { "w" } else { "r" };
            out += &format!(
                "{:08x}\t{ty}\t{}\t{}\t{access}\t{}\n",
                a.function, a.offset as i32, a.width, a.rule
            );
        }
        out
    }

    /// One row per function, to add up over any set of entries.
    pub fn sites_tsv(&self) -> String {
        let mut out = String::from(
            "entry\ttyped\trejected\tundeclared\tuntyped\tunknown\tinterior\tused\tdevice\tunion_range\tpacked\n",
        );
        for (id, s) in &self.sites {
            out += &format!(
                "{id:08x}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                s.typed,
                s.rejected,
                s.undeclared,
                s.untyped,
                s.unknown,
                s.interior,
                s.used,
                s.device,
                s.opaque,
                s.packed
            );
        }
        out
    }

    /// Fields declared from usage, and the parts that could not be one.
    pub fn usage_tsv(&self) -> String {
        let mut out =
            String::from("type\tfield\toffset\twidth\treads\twrites\tpointee\tstatus\tfunctions\n");
        for (ty, fields) in &self.usage {
            for (&(offset, width), u) in fields {
                out += &format!(
                    "{ty}\t{}\t{offset}\t{width}\t{}\t{}\t{}\t{}\t{}\n",
                    usage_name(offset),
                    u.reads,
                    u.writes,
                    u.pointee.as_deref().unwrap_or_default(),
                    u.declined.unwrap_or("declared from usage"),
                    u.functions.len(),
                );
            }
        }
        out
    }
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutsideOwner => "past base: derived or interior",
            Self::Undeclared => "no declared field",
            Self::Device => "device memory",
            Self::Opaque => "union range",
            Self::Packed => PACKED,
            Self::Width => "width disagrees",
            Self::Ambiguous => "several union fields fit",
            Self::Union => "another union field is used here",
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Table {
    pub types: BTreeMap<String, Owner>,
    /// Symbol type or recovered view name to owner type.
    pub originals: BTreeMap<String, String>,
    /// Owner behind the word at an offset, where no declared field says so.
    pointers: BTreeMap<(String, u32), String>,
    /// Fields that a package outside the program makes larger.
    pub(crate) extended: Vec<(String, crate::facts::Field)>,
    /// Records at fixed addresses, and words there that point to one.
    globals: BTreeMap<u32, Global>,
    /// Element of the array that a global points to the header of.
    arrays: BTreeMap<u32, String>,
    /// Group of the tag that a word refers to. None if it varies.
    references: BTreeMap<(String, u32), Option<String>>,
    /// Record that a field holds the offset of, from the start of its own.
    parts: BTreeMap<(String, u32), String>,
    /// Records that parameters point to, where no symbol says so.
    parameters: BTreeMap<(u32, Argument), String>,
    /// Tag group to the type at the start of such a tag.
    groups: BTreeMap<String, String>,
    /// Type, listed name and used name of each field whose name reads as one
    /// of the generated accessors.
    pub(crate) renames: Vec<[String; 3]>,
    /// Field names of single words at fixed addresses.
    pub(crate) words: BTreeMap<u32, String>,
    /// Records that no source names. Only what the program does with a word
    /// that points to one describes it.
    unnamed: BTreeSet<String>,
}

/// What a word points to, by the accesses that go through it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// One record, or as many bytes apart as there are.
    Record(Option<u32>),
    /// Numbers of this many bytes in a row.
    Row(u32),
}

/// A record without a name of its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unnamed {
    pub name: String,
    /// Fields that point to it, or fixed addresses without a record.
    pub origins: BTreeSet<(String, u32)>,
    pub kind: String,
    /// Why the accesses do not agree on one shape.
    pub unclear: Option<&'static str>,
    /// Offset and width of each access that does not move by a step.
    pub parts: BTreeSet<(u32, u32)>,
    pub accesses: u32,
    pub functions: BTreeSet<u32>,
    /// Types that reach a place this one reaches too.
    pub candidates: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Global {
    ty: String,
    /// Bytes of the whole array and of one element. A pointer has neither.
    array: Option<(u32, u32)>,
}

fn identifier(name: &str, upper: bool) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| {
        if upper {
            c.is_ascii_uppercase()
        } else {
            c.is_ascii_lowercase()
        }
    }) && chars.all(|c| c.is_ascii_digit() || c.is_ascii_alphabetic() || c == '_')
}

fn rows<'a, const N: usize>(
    file: &'static str,
    text: &'a str,
    header: [&str; N],
) -> Result<Vec<(usize, [&'a str; N])>, String> {
    let mut lines = text.lines().enumerate();
    let first: Vec<_> = lines.next().map_or(vec![], |l| l.1.split('\t').collect());
    // Other tools may add columns after these.
    if !first.starts_with(&header) {
        return Err(format!("{file}: expected columns {}", header.join(", ")));
    }
    lines
        .filter(|(_, line)| !line.trim().is_empty())
        .map(|(n, line)| {
            let cells: Vec<_> = line.split('\t').collect();
            if cells.len() != first.len() {
                let (have, need) = (cells.len(), first.len());
                return Err(format!(
                    "{file} line {}: {have} columns, expected {need}",
                    n + 1
                ));
            }
            Ok((n + 1, std::array::from_fn(|i| cells[i])))
        })
        .collect()
}

/// Where an optional column is.
fn header_column(text: &str, name: &str) -> Option<usize> {
    text.lines().next()?.split('\t').position(|c| c == name)
}

fn scalar(name: &str) -> Option<u32> {
    Some(match name {
        "bool" | "u8" | "i8" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" | "f32" => 4,
        "u64" | "i64" | "f64" => 8,
        _ => return None,
    })
}

fn kind(text: &str) -> Option<Kind> {
    if text.is_empty() {
        return Some(Kind::Unknown);
    }
    if scalar(text).is_some() {
        return Some(Kind::Scalar(text.into()));
    }
    if let Some(inner) = text.strip_prefix('[') {
        let (element, count) = inner.strip_suffix(']')?.rsplit_once(';')?;
        let element = kind(element.trim())?;
        let count = count.trim().parse().ok().filter(|&n| n > 0)?;
        return (element != Kind::Unknown).then(|| Kind::Array(Box::new(element), count));
    }
    identifier(text, true).then(|| Kind::Owner(text.into()))
}

/// A field as the program stores it, when a package outside gives it a larger
/// type. The width in the table is always the original one.
fn stored(wide: Kind, width: u32) -> Kind {
    let scalar = |bytes| match bytes {
        1 | 2 | 4 => Kind::Scalar(format!("u{}", 8 * bytes)),
        _ => Kind::Unknown,
    };
    match wide {
        Kind::Array(_, count) if width.is_multiple_of(count) => match scalar(width / count) {
            Kind::Unknown => Kind::Unknown,
            element => Kind::Array(Box::new(element), count),
        },
        _ => scalar(width),
    }
}

/// What another source says a field holds. Only plain numbers are taken.
fn learned(field: &crate::facts::Field) -> Kind {
    let kind = match field.rust_type.as_str() {
        "pointer" => Kind::Scalar("u32".into()),
        text => kind(text).unwrap_or(Kind::Unknown),
    };
    if field.source.starts_with("override:widen") {
        return stored(kind, field.width);
    }
    let bytes = |kind: &Kind| match kind {
        Kind::Scalar(name) => scalar(name),
        _ => None,
    };
    let width = match &kind {
        Kind::Array(element, count) => bytes(element).and_then(|n| n.checked_mul(*count)),
        kind => bytes(kind),
    };
    if width == Some(field.width) {
        kind
    } else {
        Kind::Unknown
    }
}

impl Owner {
    /// Whether a new field fits, with a name and bytes nothing else has.
    fn takes(&self, new: &Field) -> bool {
        let Some(end) = new.offset.checked_add(new.width) else {
            return false;
        };
        if self.tail.as_ref().is_some_and(|t| end > t.offset) {
            return false;
        }
        let apart = |f: &Field| f.offset >= end || f.offset + f.width <= new.offset;
        end <= self.size.unwrap_or(i32::MAX as u32)
            && self.fields.iter().all(|f| f.name != new.name && apart(f))
    }
}

impl Table {
    /// Read `owners.tsv` and `fields.tsv` from a directory.
    pub fn load(dir: &std::path::Path) -> Result<Self, String> {
        let read = |name| {
            let path = dir.join(name);
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
        };
        let mut table = Self::from_tsv(&read("owners.tsv")?, &read("fields.tsv")?)?;
        if dir.join("globals.tsv").exists() {
            table.add_globals(&read("globals.tsv")?)?;
        }
        if dir.join("arrays.tsv").exists() {
            table.add_arrays(&read("arrays.tsv")?)?;
        }
        if dir.join("ref-groups.tsv").exists() && dir.join("tag-groups.tsv").exists() {
            table.add_groups(&read("ref-groups.tsv")?, &read("tag-groups.tsv")?)?;
        }
        if dir.join("parameter-types.tsv").exists() {
            table.add_parameters(&read("parameter-types.tsv")?)?;
        }
        if dir.join("self-offsets.tsv").exists() {
            table.add_parts(&read("self-offsets.tsv")?)?;
        }
        Ok(table)
    }

    /// Read `self-offsets.tsv`: fields that hold the offset of another part of
    /// the same record, with the type there and its size if it repeats.
    pub fn add_parts(&mut self, text: &str) -> Result<(), String> {
        let header = ["type", "field_offset", "target", "stride"];
        for (n, [ty, offset, target, stride]) in rows("self-offsets.tsv", text, header)? {
            let fail = |why: String| format!("self-offsets.tsv line {n}: {why}");
            let number = |text: &str| {
                let number = text.parse::<u32>();
                number.map_err(|_| fail(format!("invalid number {text:?}")))
            };
            for ty in [ty, target] {
                if !self.types.contains_key(ty) {
                    return Err(fail(format!("unknown type {ty:?}")));
                }
            }
            if !stride.is_empty() && self.types[target].size != Some(number(stride)?) {
                return Err(fail(format!("{target} is not {stride} bytes")));
            }
            let place = (ty.to_owned(), number(offset)?);
            if self.parts.insert(place, target.to_owned()).is_some() {
                return Err(fail(format!("{ty}+{offset} is there twice")));
            }
        }
        Ok(())
    }

    /// Read `parameter-types.tsv`: the record that a parameter points to. A
    /// parameter is a register, or a stack word counted from one.
    pub fn add_parameters(&mut self, text: &str) -> Result<(), String> {
        let header = ["entry", "argument", "type"];
        for (n, [entry, argument, ty]) in rows("parameter-types.tsv", text, header)? {
            let fail = |why: String| format!("parameter-types.tsv line {n}: {why}");
            let id = u32::from_str_radix(entry, 16)
                .map_err(|_| fail(format!("invalid entry {entry:?}")))?;
            let register = (crate::signatures::REGISTERS.iter())
                .position(|name| name.eq_ignore_ascii_case(argument))
                .map(Argument::Register);
            let word = argument
                .parse()
                .ok()
                .filter(|&n| n > 0)
                .map(Argument::Stack);
            let place = register
                .or(word)
                .ok_or_else(|| fail(format!("invalid argument {argument:?}")))?;
            if !self.types.contains_key(ty) {
                return Err(fail(format!("unknown type {ty:?}")));
            }
            if self.parameters.insert((id, place), ty.to_owned()).is_some() {
                return Err(fail(format!("{entry} {argument} is there twice")));
            }
        }
        Ok(())
    }

    pub(crate) fn parameters(&self) -> impl Iterator<Item = (u32, Argument, &str)> {
        let rows = self.parameters.iter();
        rows.map(|((id, place), ty)| (*id, *place, ty.as_str()))
    }

    /// Type of the part whose offset a field holds.
    pub(crate) fn part(&self, ty: &str, offset: u32) -> Option<&str> {
        self.parts.get(&(ty.to_owned(), offset)).map(String::as_str)
    }

    /// Read `arrays.tsv`: globals that point to an array header, with the size
    /// and type of an element. A type that is not declared yet has no fields.
    pub fn add_arrays(&mut self, text: &str) -> Result<(), String> {
        for (n, [address, stride, ty]) in rows("arrays.tsv", text, ["address", "stride", "type"])? {
            let fail = |why: String| format!("arrays.tsv line {n}: {why}");
            let at = u32::from_str_radix(address, 16)
                .map_err(|_| fail(format!("invalid address {address:?}")))?;
            let stride = stride.parse::<u32>().ok().filter(|&n| n > 0);
            let stride = stride.ok_or_else(|| fail("invalid stride".into()))?;
            // The table can know the element under another name.
            let original = self
                .originals
                .get(ty)
                .filter(|_| !self.types.contains_key(ty));
            let ty = original.cloned().unwrap_or_else(|| ty.to_owned());
            if !identifier(&ty, true) {
                return Err(fail(format!("invalid type {ty:?}")));
            }
            let owner = self.types.entry(ty.clone()).or_default();
            if *owner.size.get_or_insert(stride) != stride {
                return Err(fail(format!("{ty} is not {stride} bytes")));
            }
            self.arrays.insert(at, ty);
        }
        self.check()
    }

    /// Globals that point to an array header, with the type of an element.
    pub fn arrays(&self) -> &BTreeMap<u32, String> {
        &self.arrays
    }

    /// Globals that hold an array header and have no declared type.
    pub(crate) fn array_headers(&self) -> impl Iterator<Item = u32> {
        let declared: BTreeSet<u32> = self.global_pointers().map(|(at, _)| at).collect();
        let known = self.types.contains_key("DataArray");
        (self.arrays.keys().copied()).filter(move |at| known && !declared.contains(at))
    }

    /// Offset of the pointer to the elements in the header of an array.
    pub fn array_data(&self) -> Option<u32> {
        self.array_field("data")
    }

    /// Offset of the size of an element in the header of an array.
    pub(crate) fn array_step(&self) -> Option<u32> {
        self.array_field("element_size")
    }

    fn array_field(&self, name: &str) -> Option<u32> {
        let fields = &self.types.get("DataArray")?.fields;
        fields.iter().find(|f| f.name == name).map(|f| f.offset)
    }

    /// Read `ref-groups.tsv` and `tag-groups.tsv`: which tag group the data
    /// puts at each reference, and the type each group starts with. The first
    /// is only an observation, so a rare or mixed one says nothing.
    pub fn add_groups(&mut self, references: &str, groups: &str) -> Result<(), String> {
        for (_, [group, ty]) in rows("tag-groups.tsv", groups, ["group", "type"])? {
            self.groups.insert(group.into(), ty.into());
        }
        let header = ["type", "field_offset", "group", "seen"];
        for (n, [ty, offset, group, seen]) in rows("ref-groups.tsv", references, header)? {
            let number = |text: &str| {
                let fail = |_| format!("ref-groups.tsv line {n}: invalid number {text:?}");
                text.parse::<u32>().map_err(fail)
            };
            let (offset, seen) = (number(offset)?, number(seen)?);
            let group = (seen >= SEEN).then(|| group.to_owned());
            self.references
                .entry((ty.into(), offset))
                .and_modify(|g| *g = None)
                .or_insert(group);
        }
        Ok(())
    }

    /// Tag group that the word at an offset refers to.
    pub fn reference(&self, ty: &str, offset: u32) -> Option<&str> {
        self.references.get(&(ty.to_owned(), offset))?.as_deref()
    }

    /// Type at the start of a tag of a group.
    pub fn group(&self, group: &str) -> Option<&str> {
        let name = self.groups.get(group)?;
        let (ty, _) = (self.types.get_key_value(name))
            .or_else(|| self.types.get_key_value(self.originals.get(name)?))?;
        Some(ty)
    }

    /// Read `globals.tsv`. Only pointers to owners and arrays of them say
    /// anything about types. The other rows still have to be well formed.
    pub fn add_globals(&mut self, text: &str) -> Result<(), String> {
        let mut last: Option<(u32, String)> = None;
        let mut all = rows("globals.tsv", text, GLOBALS)?;
        all.sort_by_key(|(_, row)| row[0]);
        for (n, [address, bytes, _, field, kind, stride, count, rust, _]) in all {
            let fail = |why: String| format!("globals.tsv line {n}: {why}");
            let number = |text: &str| {
                let n = text.parse::<u32>().ok().filter(|&n| n > 0);
                n.ok_or_else(|| fail(format!("invalid number {text:?}")))
            };
            let hex = address.len() == 8 && address.bytes().all(|b| b.is_ascii_hexdigit());
            let address = u32::from_str_radix(address, 16).ok().filter(|_| hex);
            let address = address.ok_or_else(|| fail("invalid address".into()))?;
            let bytes = number(bytes)?;
            let end = address.checked_add(bytes);
            let end = end.ok_or_else(|| fail("does not fit in memory".into()))?;
            if let Some((_, other)) = last.filter(|(end, _)| *end > address) {
                return Err(fail(format!("overlaps {other}")));
            }
            last = Some((end, field.into()));
            if matches!(kind, "scalar" | "pointer") {
                self.words.insert(address, field.to_owned());
            }
            let array = match kind {
                "scalar" => None,
                "pointer" if bytes == 4 => None,
                "array" | "header_array" => {
                    let (stride, count) = (number(stride)?, number(count)?);
                    if stride.checked_mul(count) != Some(bytes) {
                        return Err(fail(format!("{count} times {stride} is not {bytes}")));
                    }
                    Some((bytes, stride))
                }
                _ => return Err(fail(format!("invalid kind {kind:?} of {bytes} bytes"))),
            };
            if kind == "scalar" || scalar(rust).is_some() {
                continue;
            }
            let owner = self.types.get(rust);
            let owner = owner.ok_or_else(|| fail(format!("{rust:?} is not in owners.tsv")))?;
            if let (Some((_, stride)), Some(size)) = (array, owner.size)
                && stride != size
            {
                return Err(fail(format!("{rust} has {size} bytes, not {stride}")));
            }
            let ty = rust.to_owned();
            self.globals.insert(address, Global { ty, array });
        }
        Ok(())
    }

    /// Words at fixed addresses that point to an owner.
    pub(crate) fn global_pointers(&self) -> impl Iterator<Item = (u32, &str)> {
        let pointers = self.globals.iter().filter(|(_, g)| g.array.is_none());
        pointers.map(|(&at, g)| (at, g.ty.as_str()))
    }

    /// Owner at a fixed address plus a multiple of `step`, and how far into
    /// the owner that is.
    pub(crate) fn global_element(&self, address: u32, step: u32) -> Option<(&str, u32)> {
        let (&start, global) = self.globals.range(..=address).next_back()?;
        let (bytes, stride) = global.array?;
        let at = address - start;
        (at < bytes && step.is_multiple_of(stride)).then_some((global.ty.as_str(), at % stride))
    }

    pub fn from_tsv(owners: &str, fields: &str) -> Result<Self, String> {
        let mut table = Table::default();
        for (n, [name, original, size, krate, side, _]) in rows("owners.tsv", owners, OWNERS)? {
            let fail = |why: String| format!("owners.tsv line {n}: {why}");
            if !identifier(name, true) || name.starts_with("View") {
                return Err(fail(format!("invalid type name {name:?}")));
            }
            let size = match size {
                "" => None,
                size => Some(
                    size.parse::<u32>()
                        .ok()
                        .filter(|&n| n > 0 && n <= i32::MAX as u32)
                        .ok_or_else(|| fail(format!("invalid size {size:?}")))?,
                ),
            };
            let owner = table.types.entry(name.into()).or_default();
            // Several views can be one object, and may leave cells blank.
            if let (Some(a), Some(b)) = (owner.size, size)
                && a != b
            {
                return Err(fail(format!("{name} is both {a} and {b} bytes")));
            }
            owner.size = owner.size.or(size);
            for (held, given) in [(&mut owner.krate, krate), (&mut owner.side, side)] {
                if held.is_empty() {
                    *held = given.into();
                } else if !given.is_empty() && held != given {
                    return Err(fail(format!("{name} is in both {held} and {given}")));
                }
            }
            if !original.is_empty()
                && let Some(prior) = table.originals.insert(original.into(), name.into())
                && prior != name
            {
                return Err(fail(format!("{original} is both {prior} and {name}")));
            }
        }
        // An optional column says where the objects of a type live.
        let cells = |line: &str, at| line.split('\t').nth(at).unwrap_or_default().to_owned();
        let header = owners.lines().next().unwrap_or_default();
        if let Some(at) = header.split('\t').position(|c| c == "storage") {
            for line in owners.lines().skip(1).filter(|l| cells(l, at) == "device") {
                if let Some(owner) = table.types.get_mut(&cells(line, 0)) {
                    owner.device = true;
                }
            }
        }
        let text = fields;
        let fields = rows("fields.tsv", text, FIELDS)?;
        // Another says how many elements an array without a count has.
        let counts = header_column(text, "count");
        let lines: Vec<_> = text.lines().collect();
        let listed: BTreeSet<_> = (fields.iter())
            .map(|(_, [ty, name, ..])| (*ty, *name))
            .collect();
        let mut taken: BTreeSet<_> = (fields.iter())
            .map(|(_, [ty, name, ..])| (*ty, name.to_string()))
            .collect();
        for (n, [ty, name, offset, width, rust, pointee, source]) in fields {
            let fail = |why: String| format!("fields.tsv line {n}: {why}");
            let number = |text: &str| {
                text.parse::<u32>()
                    .map_err(|_| fail(format!("invalid number {text:?}")))
            };
            let count = counts.and_then(|at| lines[n - 1].split('\t').nth(at));
            let count = count.unwrap_or_default();
            if let Some(element) = rust.strip_prefix('[').and_then(|r| r.strip_suffix(']'))
                && !element.contains(';')
            {
                let element = kind(element).filter(|k| *k != Kind::Unknown);
                let element = element.ok_or_else(|| fail(format!("invalid type {rust:?}")))?;
                let place = count.split_once('.').unwrap_or((ty, count));
                if count != "external" && !listed.contains(&place) {
                    return Err(fail(format!("no field {count:?} counts the elements")));
                }
                let tail = Tail {
                    offset: number(offset)?,
                    stride: number(width)?,
                    element,
                };
                let owner = (table.types.get_mut(ty))
                    .ok_or_else(|| fail(format!("{ty:?} is not in owners.tsv")))?;
                if owner.tail.replace(tail).is_some() {
                    return Err(fail(format!("{ty} has two arrays without a count")));
                }
                continue;
            }
            if !count.is_empty() {
                return Err(fail(format!("{rust:?} has a count of its own")));
            }
            // `set_index` can be a noun, but would read as the setter of `index`.
            let mut safe = name.to_owned();
            if name.starts_with("set_") || name.starts_with("read_") {
                while !taken.insert((ty, safe.clone())) {
                    safe.insert_str(0, "field_");
                }
                table.renames.push([ty.into(), name.into(), safe.clone()]);
            }
            let name = safe.as_str();
            if !crate::ir::accessor_name(name) {
                return Err(fail(format!("invalid field name {name:?}")));
            }
            let mut field = Field {
                name: name.into(),
                offset: number(offset)?,
                width: number(width)?,
                kind: kind(rust).ok_or_else(|| fail(format!("invalid type {rust:?}")))?,
                pointee: (!pointee.is_empty()).then(|| pointee.into()),
                union: !source.starts_with("union:")
                    && source
                        .split(|c: char| !c.is_ascii_alphanumeric())
                        .any(|w| w == "union"),
                opaque: source.starts_with("union:"),
            };
            if source.starts_with("override:widen") {
                field.kind = stored(field.kind, field.width);
            }
            let owner = table
                .types
                .get_mut(ty)
                .ok_or_else(|| fail(format!("{ty:?} is not in owners.tsv")))?;
            owner.extended |= source.starts_with("override:widen");
            owner.fields.push(field);
        }
        table.check()?;
        Ok(table)
    }

    fn width(&self, kind: &Kind, depth: usize) -> Result<Option<u32>, String> {
        Ok(match kind {
            Kind::Unknown => None,
            Kind::Scalar(name) => scalar(name),
            Kind::Array(element, count) => self
                .width(element, depth)?
                .map(|n| n.checked_mul(*count).ok_or("array is too large"))
                .transpose()?,
            Kind::Owner(name) => {
                let owner = self
                    .types
                    .get(name)
                    .ok_or_else(|| format!("{name} is not in owners.tsv"))?;
                if depth == DEPTH {
                    return Err(format!("{name} contains itself"));
                }
                for f in &owner.fields {
                    self.width(&f.kind, depth + 1)?;
                }
                owner.size
            }
        })
    }

    fn check(&mut self) -> Result<(), String> {
        for owner in self.types.values_mut() {
            owner.fields.sort_by_key(|f| (f.offset, f.width));
        }
        for (name, owner) in &self.types {
            if let Some(tail) = &owner.tail {
                let fail = |why: String| format!("fields.tsv: {name}+{}: {why}", tail.offset);
                let width = self.width(&tail.element, 0).map_err(&fail)?;
                if tail.stride == 0 || width.is_some_and(|w| w != tail.stride) {
                    return Err(fail(format!("an element is not {} bytes", tail.stride)));
                }
                let last = owner
                    .fields
                    .iter()
                    .map(|f| f.offset.saturating_add(f.width));
                let last = last.max().unwrap_or(0);
                if last > tail.offset || owner.size.is_some_and(|size| size != tail.offset) {
                    return Err(fail("something follows an array without a count".into()));
                }
            }
            let mut names = BTreeSet::new();
            for (i, f) in owner.fields.iter().enumerate() {
                let fail = |why: String| format!("fields.tsv: {name}.{}: {why}", f.name);
                if !names.insert(&f.name) {
                    return Err(fail("repeated name".into()));
                }
                let end = f.offset.checked_add(f.width).filter(|_| f.width > 0);
                let Some(end) = end.filter(|&end| end <= owner.size.unwrap_or(i32::MAX as u32))
                else {
                    return Err(fail("does not fit in the owner".into()));
                };
                if let Some(width) = self.width(&f.kind, 0).map_err(&fail)?
                    && width != f.width
                {
                    return Err(fail(format!("type has {width} bytes, not {}", f.width)));
                }
                if let Some(pointee) = &f.pointee {
                    if !self.types.contains_key(pointee) {
                        return Err(fail(format!("{pointee} is not in owners.tsv")));
                    }
                    if f.width != 4 {
                        return Err(fail("a pointer has four bytes".into()));
                    }
                }
                if let Some(other) = owner.fields[i + 1..]
                    .iter()
                    .find(|o| o.offset < end && !(f.union && o.union))
                {
                    return Err(fail(format!("overlaps {}", other.name)));
                }
            }
        }
        Ok(())
    }

    /// Whether the table lists any field of this type.
    pub fn declares(&self, ty: &str) -> bool {
        self.types.get(ty).is_some_and(|o| !o.fields.is_empty())
    }

    fn rename(&mut self, from: &str, to: &str) {
        fn inner(kind: &mut Kind) -> Option<&mut String> {
            match kind {
                Kind::Owner(name) => Some(name),
                Kind::Array(element, _) => inner(element),
                Kind::Unknown | Kind::Scalar(_) => None,
            }
        }
        if let Some(owner) = self.types.remove(from) {
            self.types.insert(to.into(), owner);
        }
        let tails = (self.types.values_mut()).filter_map(|o| inner(&mut o.tail.as_mut()?.element));
        for name in tails.filter(|name| *name == from) {
            *name = to.into();
        }
        let fields = self.types.values_mut().flat_map(|o| &mut o.fields);
        let used = fields.flat_map(|f| f.pointee.as_mut().into_iter().chain(inner(&mut f.kind)));
        let learned = self.extended.iter_mut().map(|e| &mut e.0);
        let used = used.chain(self.originals.values_mut()).chain(learned);
        let globals = self.globals.values_mut().map(|g| &mut g.ty);
        let globals = globals.chain(self.arrays.values_mut());
        for name in used.chain(self.pointers.values_mut()).chain(globals) {
            if name == from {
                *name = to.into();
            }
        }
        let moved = |((ty, at), to_type)| ((if ty == from { to.into() } else { ty }, at), to_type);
        self.pointers = std::mem::take(&mut self.pointers)
            .into_iter()
            .map(moved)
            .collect();
        self.references = std::mem::take(&mut self.references)
            .into_iter()
            .map(|((ty, at), group)| ((if ty == from { to.into() } else { ty }, at), group))
            .collect();
    }

    /// Add what other sources say about sizes, fields and pointers. Rows of
    /// this table win. A record that two of its types claim, or whose size is
    /// disputed, is left alone.
    pub fn learn(&mut self, layouts: &crate::facts::Layouts, symbols: &crate::signatures::Table) {
        let named: BTreeMap<_, _> = (symbols.types.iter())
            .map(|(name, origin)| (origin.path.as_str(), name))
            .collect();
        let records = layouts.records();
        let mut types = BTreeMap::new();
        for (&root, record) in &records {
            let names = || record.names.iter().map(String::as_str).chain([root]);
            let held: BTreeSet<_> = names()
                .filter_map(|n| match self.types.get_key_value(n) {
                    Some((ty, _)) => Some(ty),
                    None => self.originals.get(n),
                })
                .cloned()
                .collect();
            let ty = match held.len() {
                0 => {
                    let known: BTreeSet<_> = names().filter_map(|n| named.get(n)).collect();
                    let own = || names().filter(|n| identifier(n, true)).min();
                    let own = || own().filter(|_| record.widened.is_empty());
                    let name = match known.len() {
                        0 => own()
                            .map(str::to_owned)
                            .or_else(|| crate::facts::program_name(names())),
                        1 => known.first().map(|n| (**n).clone()),
                        _ => None,
                    };
                    let free = |n: &String| {
                        identifier(n, true)
                            && !n.starts_with("View")
                            && !crate::signatures::reserved_type(n)
                            && !self.types.contains_key(n)
                            && (!known.is_empty() || !symbols.types.contains_key(n))
                    };
                    let Some(name) = name.filter(free) else {
                        continue;
                    };
                    name
                }
                1 => held.into_iter().next().unwrap(),
                _ => continue,
            };
            let owner = self.types.entry(ty.clone()).or_default();
            if owner.size.is_some() && record.size.is_some() && owner.size != record.size {
                continue;
            }
            owner.size = owner.size.or(record.size);
            for name in names().filter(|n| **n != *ty) {
                let prior = self.originals.entry(name.to_owned());
                prior.or_insert_with(|| ty.clone());
            }
            types.insert(root, ty);
        }
        for (root, at, inner, name) in layouts.embedded() {
            let (Some(ty), Some(inner)) = (types.get(root), types.get(inner)) else {
                continue;
            };
            let Some(width) = self.types[inner].size.filter(|_| ty != inner) else {
                continue;
            };
            let owner = self.types.get_mut(ty).expect("just added");
            let field = Field {
                name: crate::signatures::snake(&name),
                offset: at,
                width,
                kind: Kind::Owner(inner.clone()),
                pointee: None,
                union: false,
                opaque: false,
            };
            if crate::ir::accessor_name(&field.name) && owner.takes(&field) {
                owner.fields.push(field);
            }
        }
        for (root, ty) in &types {
            let record = &records[root];
            let owner = self.types.get_mut(ty).expect("just added");
            for field in record.widened.values() {
                owner.extended = true;
                self.extended.push((ty.clone(), field.clone()));
            }
            for field in record.widened.values().chain(record.fields.values()) {
                let pointee = field.pointee.as_deref();
                let pointee = pointee.and_then(|p| types.get(layouts.root(p)));
                if let Some(to) = pointee {
                    let key = (ty.clone(), field.offset);
                    self.pointers.entry(key).or_insert(to.clone());
                }
                let mut name = crate::signatures::snake(&field.name);
                // Sources give a list and its length one name.
                let next = record.fields.get(&(field.offset + field.width));
                if next.is_some_and(|next| next.name == field.name && next.pointee.is_some()) {
                    name += "_count";
                }
                if owner.fields.iter().any(|f| f.name == name) {
                    name += &format!("_{:02x}", field.offset);
                }
                let field = Field {
                    name,
                    offset: field.offset,
                    width: field.width,
                    kind: learned(field),
                    pointee: pointee.cloned(),
                    union: false,
                    opaque: false,
                };
                if crate::ir::accessor_name(&field.name) && owner.takes(&field) {
                    owner.fields.push(field);
                }
            }
            owner.fields.sort_by_key(|f| (f.offset, f.width));
        }
    }

    /// Whether only its use describes this record.
    pub(crate) fn unnamed(&self, ty: &str) -> bool {
        self.unnamed.contains(ty)
    }

    /// Whether a word at an offset can point to a record without a name.
    pub(crate) fn can_point(&self, ty: &str, offset: u32) -> bool {
        if ty.is_empty() {
            let array = self.globals.range(..=offset).next_back();
            let array = array.and_then(|(at, g)| Some(at + g.array?.0));
            return !self.globals.contains_key(&offset)
                && !self.arrays.contains_key(&offset)
                && array.is_none_or(|end| offset >= end);
        }
        let free = match self.resolve_bytes(ty, offset, 4) {
            Ok(_) => true,
            Err(Reject::Undeclared) => self.vacant(ty, offset, 4).is_some(),
            Err(_) => false,
        };
        free && offset <= i32::MAX as u32
            && !placeholder(ty)
            && self.reference(ty, offset).is_none()
    }

    /// Add a record without a name, and the fields that point to it.
    pub(crate) fn add_unnamed(
        &mut self,
        name: &str,
        shape: Shape,
        origins: &BTreeSet<(String, u32)>,
    ) {
        let mut owner = Owner::default();
        match shape {
            Shape::Record(size) => owner.size = size,
            Shape::Row(width) => {
                owner.tail = Some(Tail {
                    offset: 0,
                    stride: width,
                    element: Kind::Scalar(format!("u{}", width * 8)),
                });
            }
        }
        self.types.insert(name.to_owned(), owner);
        self.unnamed.insert(name.to_owned());
        for origin in origins {
            if origin.0.is_empty() {
                let ty = name.to_owned();
                self.globals.insert(origin.1, Global { ty, array: None });
            } else {
                self.pointers.insert(origin.clone(), name.to_owned());
            }
        }
    }

    /// Owner behind the word at an offset.
    pub fn pointee(&self, ty: &str, offset: u32) -> Option<String> {
        let declared = self.resolve(ty, offset, Type::U32).ok();
        declared.and_then(|place| place.pointee).or_else(|| {
            let key = (ty.to_owned(), offset);
            self.pointers.get(&key).cloned()
        })
    }

    /// Let signatures and this table share one set of types. An owner of a
    /// symbol type must use the name that the signatures gave it. An extended
    /// owner takes that name, since the program never names its extensions.
    pub fn register(&mut self, symbols: &mut crate::signatures::Table) -> Result<(), String> {
        let names: BTreeMap<_, _> = symbols
            .types
            .iter()
            .map(|(name, origin)| (origin.path.clone(), name.clone()))
            .collect();
        for (original, ty) in self.originals.clone() {
            // An earlier original of the same owner may have renamed it.
            if let Some(name) = names.get(&original)
                && self.originals[&original] != *name
            {
                if self.types.get(&ty).is_some_and(|o| o.extended) && !self.types.contains_key(name)
                {
                    self.rename(&ty, name);
                    continue;
                }
                return Err(format!("owners.tsv: {original} is {name} here, not {ty}"));
            }
        }
        let extended = self.types.iter().filter(|(_, o)| o.extended);
        for ty in extended.map(|(ty, _)| ty.clone()).collect::<Vec<_>>() {
            let known = self.originals.iter().filter(|(_, to)| **to == ty);
            let known: Vec<_> = known.map(|(original, _)| original.as_str()).collect();
            if known.iter().any(|original| names.contains_key(*original)) {
                continue;
            }
            if let Some(name) = crate::facts::program_name(known.into_iter())
                && identifier(&name, true)
                && !self.types.contains_key(&name)
                && !symbols.types.contains_key(&name)
            {
                self.rename(&ty, &name);
            }
        }
        for ty in self.types.keys() {
            if crate::signatures::reserved_type(ty) {
                return Err(format!("owners.tsv: {ty} is reserved"));
            }
            symbols
                .types
                .entry(ty.clone())
                .or_insert_with(|| crate::signatures::Origin {
                    path: ty.clone(),
                    enumeration: false,
                });
        }
        Ok(())
    }

    /// Declared field holding exactly this access.
    pub fn resolve(&self, ty: &str, offset: u32, access: Type) -> Result<Place, Reject> {
        self.resolve_bytes(ty, offset, access.bits() / 8)
    }

    /// Innermost record around an undeclared part: the name of the way there,
    /// its type and the offset in it.
    pub(crate) fn vacant(&self, ty: &str, offset: u32, bytes: u32) -> Option<Vacant<'_>> {
        let (ty, owner) = self.types.get_key_value(ty)?;
        let around = |f: &&Field| f.offset <= offset && offset - f.offset < f.width;
        let mut fields = owner.fields.iter().filter(around);
        let Some(f) = fields.next() else {
            return Some((String::new(), ty, offset));
        };
        // Union members can each hold a record here.
        if fields.next().is_some() {
            return None;
        }
        let (mut kind, mut size, mut at) = (&f.kind, f.width, offset - f.offset);
        let mut path = f.name.clone();
        while let Kind::Array(element, count) = kind {
            size /= count;
            path += &format!("_{}", at / size);
            at %= size;
            kind = element;
        }
        let Kind::Owner(name) = kind else { return None };
        if u64::from(at) + u64::from(bytes) > size.into() {
            return None;
        }
        let (inner, ty, at) = self.vacant(name, at, bytes)?;
        Some((format!("{path}_{inner}"), ty, at))
    }

    /// Say which undeclared parts can be fields: no two may share a byte.
    pub(crate) fn settle_usage(&self, ty: &str, parts: &mut BTreeMap<(u32, u32), Usage>) {
        let used: Vec<_> = (parts.iter())
            .map(|(&span, part)| (span, part.reads + part.writes))
            .collect();
        let meet = |a: (u32, u32), b: (u32, u32)| {
            let end = |s: (u32, u32)| u64::from(s.0) + u64::from(s.1);
            u64::from(a.0) < end(b) && u64::from(b.0) < end(a)
        };
        let fields = self.types.get(ty).map_or(&[][..], |o| &o.fields);
        let tail = self.types.get(ty).and_then(|o| o.tail.as_ref());
        // Copying a word byte by byte does not make it four fields, so the
        // narrow accesses have to be the usual ones.
        let packed = |span: (u32, u32), uses: u32| {
            let end = |s: (u32, u32)| u64::from(s.0) + u64::from(s.1);
            let within = |s: (u32, u32)| s.0 >= span.0 && end(s) <= end(span);
            let narrow = used.iter().filter(|(s, _)| s.1 < span.1 && within(*s));
            let narrow_uses: u32 = narrow.clone().map(|(_, n)| n).sum();
            let known = fields.iter().map(|f| (f.offset, f.width));
            narrow_uses >= uses && tiled(narrow.map(|(s, _)| *s).chain(known), span)
        };
        let spans: Vec<_> = (used.iter())
            .filter(|&&(span, uses)| span.0 > i32::MAX as u32 || !packed(span, uses))
            .map(|(span, _)| *span)
            .collect();
        for (&span, part) in parts.iter_mut() {
            part.declined = if span.0 > i32::MAX as u32 {
                Some("negative offset")
            } else if tail.is_some_and(|t| span.0 + span.1 > t.offset) {
                Some("in an array without a count")
            } else if !spans.contains(&span) {
                Some(PACKED)
            } else if fields.iter().any(|f| meet(span, (f.offset, f.width))) {
                Some("overlaps a declared field")
            } else if spans.iter().any(|&s| s != span && meet(span, s)) {
                Some("conflicting widths")
            } else {
                None
            };
        }
    }

    pub(crate) fn resolve_bytes(&self, ty: &str, offset: u32, bytes: u32) -> Result<Place, Reject> {
        let Some(owner) = self.types.get(ty) else {
            return Err(Reject::Undeclared);
        };
        if owner.device {
            return Err(Reject::Device);
        }
        // A pointer to a number can move along a row of them.
        let offset = match (&owner.fields[..], owner.size) {
            ([only], Some(size))
                if (only.offset, only.width) == (0, size)
                    && only.pointee.is_none()
                    && matches!(only.kind, Kind::Scalar(_))
                    && offset <= i32::MAX as u32 =>
            {
                offset % size
            }
            _ => offset,
        };
        if owner
            .size
            .is_some_and(|size| u64::from(offset) + u64::from(bytes) > size.into())
        {
            return Err(Reject::OutsideOwner);
        }
        self.within(owner, offset, bytes)
    }

    /// The one record embedded at an offset, and how far into it that is.
    pub(crate) fn child(&self, ty: &str, offset: u32) -> Option<(&str, u32)> {
        let mut fields = (self.types.get(ty)?.fields.iter())
            .filter(|f| f.offset <= offset && offset - f.offset < f.width);
        let f = fields.next()?;
        // Union members can each hold a record here.
        if fields.next().is_some() {
            return None;
        }
        let (mut kind, mut size, mut at) = (&f.kind, f.width, offset - f.offset);
        while let Kind::Array(element, count) = kind {
            size /= count;
            at %= size;
            kind = element;
        }
        match kind {
            Kind::Owner(name) => Some((name, at)),
            _ => None,
        }
    }

    /// Owner starting at a constant offset plus a multiple of `step`, if the
    /// address moves by whole objects. A step of zero is a constant offset.
    pub fn inside(&self, ty: &str, offset: u32, step: u32) -> Option<&str> {
        let (ty, owner) = self.types.get_key_value(ty)?;
        if let Some(size) = owner.size
            && owner.tail.is_none()
            && (offset as i32).unsigned_abs().is_multiple_of(size)
            && step.is_multiple_of(size)
        {
            return Some(ty);
        }
        let mut found = None;
        for f in &owner.fields {
            if f.offset > offset || offset - f.offset >= f.width {
                continue;
            }
            let at = offset - f.offset;
            let (kind, stride) = match &f.kind {
                Kind::Array(element, count) => (&**element, f.width / count),
                kind => (kind, 0),
            };
            let Kind::Owner(name) = kind else { continue };
            let (inner, step) = if stride != 0 && step.is_multiple_of(stride) {
                (at % stride, 0)
            } else {
                (at, step)
            };
            let name = if inner == 0 && step == 0 {
                Some(name.as_str())
            } else {
                self.inside(name, inner, step)
            };
            // Two union members can start here.
            if found.is_some() && found != name {
                return None;
            }
            found = name;
        }
        found
    }

    /// Array element at `offset` of the first one, for an address that moves
    /// by `step`. Gives the element's record, if it is one, and the offset in
    /// the element. Two arrays that share the bytes decide nothing.
    pub(crate) fn stepped(&self, ty: &str, offset: u32, step: u32) -> Option<(Option<&str>, u32)> {
        if let Some(found) = self.beyond(ty, offset, step) {
            return Some(found);
        }
        let mut found = None;
        for f in &self.types.get(ty)?.fields {
            let Kind::Array(element, count) = &f.kind else {
                continue;
            };
            let stride = f.width / count;
            if offset < f.offset || offset - f.offset >= f.width || !step.is_multiple_of(stride) {
                continue;
            }
            if found.is_some() {
                return None;
            }
            let element = match &**element {
                Kind::Owner(name) => Some(name.as_str()),
                _ => None,
            };
            found = Some((element, (offset - f.offset) % stride));
        }
        found
    }

    /// The same for the elements at the end of a record. A step of zero is a
    /// constant offset.
    pub(crate) fn beyond(&self, ty: &str, offset: u32, step: u32) -> Option<(Option<&str>, u32)> {
        let tail = self.types.get(ty)?.tail.as_ref()?;
        let at = (offset as i32).checked_sub(tail.offset as i32)?;
        if at < 0 || !step.is_multiple_of(tail.stride) {
            return None;
        }
        let element = match &tail.element {
            Kind::Owner(name) => Some(name.as_str()),
            _ => None,
        };
        Some((element, at as u32 % tail.stride))
    }

    /// Bytes from one record of this type to the next, if they can be in a row.
    pub(crate) fn apart(&self, ty: &str) -> Option<u32> {
        let owner = self.types.get(ty)?;
        owner.size.filter(|_| owner.tail.is_none())
    }

    /// Records that another one holds after its start.
    pub(crate) fn members(&self) -> BTreeSet<&str> {
        let fields = self.types.values().flat_map(|owner| &owner.fields);
        let inner = fields.filter_map(|f| match &f.kind {
            Kind::Owner(name) => Some((f, name)),
            Kind::Array(element, _) => match &**element {
                Kind::Owner(name) => Some((f, name)),
                _ => None,
            },
            _ => None,
        });
        inner
            .filter(|(f, _)| f.offset != 0)
            .map(|(_, name)| name.as_str())
            .collect()
    }

    fn within(&self, owner: &Owner, offset: u32, width: u32) -> Result<Place, Reject> {
        let mut found = Err(Reject::Undeclared);
        for f in owner
            .fields
            .iter()
            .filter(|f| f.offset <= offset && offset - f.offset < f.width)
        {
            if f.opaque && offset - f.offset + width <= f.width {
                return Err(Reject::Opaque);
            }
            match self.leaf(&f.kind, f.width, offset - f.offset, width) {
                Ok((suffix, inner)) => {
                    if found.is_ok() {
                        return Err(Reject::Ambiguous);
                    }
                    found = Ok(Place {
                        name: format!("{}{suffix}", f.name),
                        pointee: inner.or_else(|| f.pointee.clone()),
                    });
                }
                Err(e) if found.is_err() => found = Err(e),
                Err(_) => {}
            }
        }
        let plain = owner.fields.iter().filter(|f| !f.union && !f.opaque);
        let plain = plain.map(|f| (f.offset, f.width));
        if found == Err(Reject::Width) && tiled(plain, (offset, width)) {
            return Err(Reject::Packed);
        }
        found
    }

    fn leaf(
        &self,
        kind: &Kind,
        size: u32,
        offset: u32,
        width: u32,
    ) -> Result<(String, Option<String>), Reject> {
        match kind {
            Kind::Unknown | Kind::Scalar(_) => (offset == 0 && width == size)
                .then(Default::default)
                .ok_or(Reject::Width),
            Kind::Array(element, count) => {
                let stride = size / count;
                let whole = offset.is_multiple_of(stride) && width.is_multiple_of(stride);
                if whole && width > stride && offset + width <= size {
                    return Err(Reject::Packed);
                }
                let (suffix, pointee) = self.leaf(element, stride, offset % stride, width)?;
                Ok((format!("_{}{suffix}", offset / stride), pointee))
            }
            Kind::Owner(name) => {
                let place = self.within(&self.types[name], offset, width)?;
                Ok((format!("_{}", place.name), place.pointee))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWNER: &str = "type\toriginal\tsize\tcrate\tside\tsource\n";
    const FIELD: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n";

    fn table(owners: &str, fields: &str) -> Result<Table, String> {
        Table::from_tsv(&format!("{OWNER}{owners}"), &format!("{FIELD}{fields}"))
    }

    const CRATE: &str = "Crate\tc_crate\t32\tstore\tshared\tsymbol\nCrate\tView00001000Base2\t\t\t\tview\n\
         Lid\ts_lid\t8\tstore\tshared\tsymbol\n";

    #[test]
    fn an_array_without_a_count_ends_its_record_and_names_what_counts_it() {
        let read = |rows: &str| {
            let owners = "Shelf\t\t\tstore\tshared\ttest\nLid\t\t8\tstore\tshared\ttest\n";
            let head = FIELD.trim_end();
            Table::from_tsv(
                &format!("{OWNER}{owners}"),
                &format!("{head}\tcount\n{rows}"),
            )
        };
        let many = "Shelf\tmany\t0\t2\tu16\t\ttest\t\n";
        let t = read(&format!("{many}Shelf\tlids\t4\t8\t[Lid]\t\ttest\tmany\n")).unwrap();
        assert_eq!(t.stepped("Shelf", 4, 8), Some((Some("Lid"), 0)));
        assert_eq!(t.stepped("Shelf", 1006, 16), Some((Some("Lid"), 2)));
        assert_eq!(t.stepped("Shelf", 4, 4), None);
        assert_eq!(t.stepped("Shelf", 0, 8), None);
        for count in ["external", "Shelf.many"] {
            let row = format!("{many}Shelf\tlids\t4\t8\t[Lid]\t\ttest\t{count}\n");
            assert!(read(&row).is_ok(), "{count}");
        }
        for (rows, why) in [
            (
                "Shelf\tlids\t4\t8\t[Lid]\t\ttest\t\n",
                "counts the elements",
            ),
            (
                "Shelf\tlids\t4\t8\t[Lid]\t\ttest\tmany\n",
                "counts the elements",
            ),
            (
                "Shelf\tlids\t4\t4\t[Lid]\t\ttest\texternal\n",
                "not 4 bytes",
            ),
            (
                "Shelf\tlids\t4\t8\t[Lid; 1]\t\ttest\texternal\n",
                "of its own",
            ),
            (
                "Shelf\tlast\t12\t4\tu32\t\ttest\t\nShelf\tlids\t4\t8\t[Lid]\t\ttest\texternal\n",
                "something follows",
            ),
        ] {
            let error = read(rows).unwrap_err();
            assert!(error.contains(why), "{error}");
        }
    }

    #[test]
    fn a_pointer_to_a_number_can_move_along_a_row() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource\n\
                      Command\t\t4\tshop\tshared\ttest\nRoot\t\t4\tshop\tshared\ttest\n\
                      Pair\t\t8\tshop\tshared\ttest\n";
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n\
                      Command\tword\t0\t4\tu32\t\ttest\nRoot\tpair\t0\t4\tu32\tPair\ttest\n\
                      Pair\tfirst\t0\t4\tu32\t\ttest\n";
        let t = Table::from_tsv(owners, fields).unwrap();
        assert_eq!(t.resolve("Command", 12, Type::U32).unwrap().name, "word");
        assert_eq!(
            t.resolve("Command", 6, Type::U32),
            Err(Reject::OutsideOwner)
        );
        // A word that holds a pointer stands alone, and so does a record.
        assert_eq!(t.resolve("Root", 4, Type::U32), Err(Reject::OutsideOwner));
        assert_eq!(t.resolve("Pair", 8, Type::U32), Err(Reject::OutsideOwner));
    }

    #[test]
    fn resolves_scalars_elements_nested_owners_and_pointers() {
        let t = table(
            CRATE,
            "Crate\tnext\t0\t4\tu32\tCrate\ta\nCrate\tcorner\t4\t12\t[f32; 3]\t\ta\n\
             Crate\tlids\t16\t16\t[Lid; 2]\t\ta\nLid\thinge\t4\t2\ti16\t\ta\n",
        )
        .unwrap();
        assert_eq!(t.originals["View00001000Base2"], "Crate");
        assert_eq!(t.types["Crate"].size, Some(32));
        let get = |offset, ty| t.resolve("Crate", offset, ty);
        assert_eq!(get(0, Type::U32).unwrap().pointee.as_deref(), Some("Crate"));
        assert_eq!(get(12, Type::U32).unwrap().name, "corner_2");
        assert_eq!(get(28, Type::U16).unwrap().name, "lids_1_hinge");
        assert_eq!(get(28, Type::U8), Err(Reject::Width));
        assert_eq!(get(6, Type::U16), Err(Reject::Width));
        assert_eq!(get(16, Type::U32), Err(Reject::Undeclared));
        assert_eq!(get(30, Type::U32), Err(Reject::OutsideOwner));
    }

    #[test]
    fn parts_that_share_a_byte_are_no_fields_of_their_own() {
        let t = table(CRATE, "Crate\tcorner\t4\t12\t[f32; 3]\t\ta\n").unwrap();
        let spans = [(14, 4), (17, 1), (18, 4), (20, 2), (u32::MAX - 3, 4)];
        let mut parts: BTreeMap<_, _> = spans.map(|s| (s, Usage::default())).into();
        t.settle_usage("Crate", &mut parts);
        let why = |span| parts[&span].declined;
        assert_eq!(why((14, 4)), Some("overlaps a declared field"));
        assert_eq!(why((18, 4)), Some("conflicting widths"));
        assert_eq!(why((20, 2)), Some("conflicting widths"));
        assert_eq!(why((u32::MAX - 3, 4)), Some("negative offset"));
        // The access at 14 is declined, but it still reads this byte.
        assert_eq!(why((17, 1)), Some("conflicting widths"));
        assert_eq!(usage_name(104), "unknown_0x68");
    }

    #[test]
    fn a_wide_access_of_whole_fields_leaves_them_alone() {
        let rows = "Crate\tcount\t4\t2\tu16\t\ta\nCrate\tspare\t6\t2\tu16\t\ta\n\
             Crate\tpairs\t8\t8\t[u16; 4]\t\ta\n";
        let t = table(CRATE, rows).unwrap();
        let get = |offset, ty| t.resolve("Crate", offset, ty);
        assert_eq!(get(4, Type::U32), Err(Reject::Packed));
        assert_eq!(get(8, Type::U32), Err(Reject::Packed));
        assert_eq!(get(6, Type::U32), Err(Reject::Width));
        assert!(get(6, Type::U16).is_ok());
        // The same between parts that only their use declares.
        let part = |reads| Usage {
            reads,
            ..Usage::default()
        };
        let settle = |wide, narrow| {
            let spans = [((16, 4), wide), ((16, 2), narrow), ((18, 2), narrow)];
            let mut parts = spans.map(|(s, n)| (s, part(n))).into();
            t.settle_usage("Crate", &mut parts);
            [(16, 4), (16, 2), (18, 2)].map(|s| parts[&s].declined)
        };
        assert_eq!(settle(1, 9), [Some(PACKED), None, None]);
        assert_eq!(settle(90, 1), [Some("conflicting widths"); 3]);
    }

    #[test]
    fn storage_that_depends_on_a_state_has_no_fields() {
        let rows =
            "Crate\thead\t8\t4\tu32\t\ta\nCrate\tpayload\t12\t16\t[u8; 16]\t\tunion:per-state, a\n";
        let t = table(CRATE, rows).unwrap();
        let get = |offset, ty| t.resolve("Crate", offset, ty);
        for (offset, ty) in [(12, Type::U32), (12, Type::U16), (27, Type::U8)] {
            assert_eq!(get(offset, ty), Err(Reject::Opaque));
        }
        assert!(get(8, Type::U32).is_ok());
        // One that starts inside and ends outside is no part of it.
        assert_eq!(get(26, Type::U32), Err(Reject::Width));
        assert_eq!(t.vacant("Crate", 12, 2), None);
    }

    #[test]
    fn device_registers_are_no_fields() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource\tstorage\n\
             Port\t\t8\tstore\tshared\ta\tdevice\nLid\t\t8\tstore\tshared\ta\tpool\n";
        let fields = format!("{FIELD}Port\tput\t0\t4\tu32\t\ta\nLid\tput\t0\t4\tu32\t\ta\n");
        let t = Table::from_tsv(owners, &fields).unwrap();
        assert_eq!(t.resolve("Port", 0, Type::U32), Err(Reject::Device));
        assert_eq!(t.resolve("Port", 4, Type::U32), Err(Reject::Device));
        assert!(t.resolve("Lid", 0, Type::U32).is_ok());
    }

    #[test]
    fn a_part_of_a_nested_record_belongs_to_that_record() {
        let rows = "Crate\tlids\t16\t16\t[Lid; 2]\t\ta\nLid\thinge\t4\t2\ti16\t\ta\n";
        let t = table(CRATE, rows).unwrap();
        let at = |offset, bytes| t.vacant("Crate", offset, bytes);
        assert_eq!(at(8, 4), Some((String::new(), "Crate", 8)));
        assert_eq!(at(24, 4), Some(("lids_1_".into(), "Lid", 0)));
        assert_eq!(at(28, 2), None);
        assert_eq!(at(22, 4), None);
    }

    #[test]
    fn an_extended_field_keeps_its_original_width() {
        let t = table(
            CRATE,
            "Lid\tindex\t0\t2\tu32\t\toverride:widen a\n\
             Crate\tedge\t4\t4\t[u32; 2]\t\toverride:widen a\n\
             Crate\tpair\t8\t6\t[u32; 2]\t\toverride:widen a\n",
        )
        .unwrap();
        assert!(t.resolve("Lid", 0, Type::U16).is_ok());
        assert_eq!(t.resolve("Lid", 0, Type::U32), Err(Reject::Width));
        assert_eq!(t.resolve("Crate", 6, Type::U16).unwrap().name, "edge_1");
        // Two 24-bit numbers have no type of their own.
        assert_eq!(t.resolve("Crate", 8, Type::U16), Err(Reject::Width));
        assert!(table(CRATE, "Lid\tindex\t0\t2\tu32\t\ta\n").is_err());
    }

    #[test]
    fn an_extended_owner_takes_the_name_of_its_symbol() {
        let rows = "00001000\tm\t?a\tpublic: void __thiscall Tile::go(class Row *)\n";
        let symbols = || crate::signatures::Table::from_tsv(rows).unwrap();
        let owners = "BigTile\tTile\t8\t\t\ta\nBigTile\tfile_tile\t8\t\t\ta\nShelf\t\t16\t\t\ta\n";
        let fields = |source: &str| {
            format!(
                "BigTile\tindex\t0\t2\t{source}\nShelf\tfirst\t0\t4\tu32\tBigTile\ta\n\
                 Shelf\tpair\t8\t8\t[BigTile; 1]\t\ta\n"
            )
        };
        let mut t = table(owners, &fields("u32\t\toverride:widen a")).unwrap();
        t.register(&mut symbols()).unwrap();
        assert!(!t.types.contains_key("BigTile"));
        assert_eq!(t.originals["file_tile"], "Tile");
        let first = t.resolve("Shelf", 0, Type::U32).unwrap();
        assert_eq!(first.pointee.as_deref(), Some("Tile"));
        assert!(t.resolve("Shelf", 8, Type::U16).is_ok());
        // Without a symbol, its own original name serves.
        let mut t = table(
            &owners.replace("\tTile", "\t"),
            &fields("u32\t\toverride:widen a"),
        )
        .unwrap();
        t.register(&mut symbols()).unwrap();
        assert!(t.types.contains_key("FileTile") && !t.types.contains_key("BigTile"));
        // Any other owner has to agree with its symbol, and so do two symbols.
        let mut t = table(owners, &fields("u16\t\ta")).unwrap();
        assert!(t.register(&mut symbols()).is_err());
        let both = owners.replace("file_tile", "Row");
        let mut t = table(&both, &fields("u32\t\toverride:widen a")).unwrap();
        assert!(t.register(&mut symbols()).is_err());
    }

    #[test]
    fn learned_fields_give_way_to_declared_ones() {
        let mut facts = crate::facts::Facts::default();
        facts
            .add("type\toriginal\tsize\tsource\nCrate\t\t32\tb\nbox_lid\t\t8\tb\n")
            .unwrap();
        facts
            .add(&format!(
                "{FIELD}Crate\tlids\t0\t4\tu32\t\tb\nCrate\tlids\t4\t4\tpointer\tbox_lid\tb\n\
                 Crate\tother\t8\t4\tu32\t\tb\nCrate\tedge\t30\t4\tu32\t\tb\n"
            ))
            .unwrap();
        let mut t = table(CRATE, "Crate\tmine\t8\t4\tu32\t\ta\n").unwrap();
        t.learn(&facts.layouts, &crate::signatures::Table::default());
        t.check().unwrap();
        let get = |offset| t.resolve("Crate", offset, Type::U32);
        assert_eq!(get(0).unwrap().name, "lids_count");
        assert_eq!(get(4).unwrap().name, "lids");
        assert_eq!(get(8).unwrap().name, "mine");
        assert_eq!(t.pointee("Crate", 4).as_deref(), Some("BoxLid"));
        // It would end after the crate does.
        assert!(!t.types["Crate"].fields.iter().any(|f| f.name == "edge"));
    }

    #[test]
    fn globals_give_pointers_and_elements() {
        let row = |rows: &str| {
            let mut t = table(CRATE, "").unwrap();
            t.add_globals(&format!("{}\n{rows}", GLOBALS.join("\t")))
                .map(|()| t)
        };
        let t = row("00401000\t4\tShop\tfirst\tpointer\t\t\tCrate\ta\n\
             00402000\t24\tShop\tlids\tarray\t8\t3\tLid\ta\n\
             00403000\t8\tShop\tscale\tarray\t4\t2\tf32\ta\n")
        .unwrap();
        assert_eq!(
            t.global_pointers().collect::<Vec<_>>(),
            [(0x401000, "Crate")]
        );
        assert_eq!(t.global_element(0x40200c, 16), Some(("Lid", 4)));
        // Part of an element, past the end, and a plain number.
        assert_eq!(t.global_element(0x402000, 4), None);
        assert_eq!(t.global_element(0x402018, 8), None);
        assert_eq!(t.global_element(0x403000, 4), None);
        for bad in [
            "401000\t4\tShop\tfirst\tpointer\t\t\tCrate\ta\n",
            "00401000\t4\tShop\tfirst\tpointer\t\t\tBarrel\ta\n",
            "00401000\t25\tShop\tlids\tarray\t8\t3\tLid\ta\n",
            "00401000\t12\tShop\tlids\tarray\t4\t3\tLid\ta\n",
            "00401000\t8\tA\ta\tscalar\t\t\tf64\ta\n00401004\t4\tA\tb\tscalar\t\t\tu32\ta\n",
        ] {
            assert!(row(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn later_columns_are_ignored() {
        let owners = "type\toriginal\tsize\tcrate\tside\tsource\tstorage\nCrate\t\t8\t\t\t\tpool\n";
        assert!(
            Table::from_tsv(owners, FIELD)
                .unwrap()
                .types
                .contains_key("Crate")
        );
        assert!(Table::from_tsv(&owners.replace("\tpool", ""), FIELD).is_err());
    }

    #[test]
    fn a_field_named_like_an_accessor_is_renamed_and_listed() {
        let t = table(
            CRATE,
            "Crate\tset_index\t0\t2\ti16\t\tx\n\
             Crate\tread_only\t2\t2\ti16\t\tx\n\
             Crate\tfield_read_only\t4\t2\ti16\t\tx\n",
        )
        .unwrap();
        let names: Vec<_> = t.types["Crate"].fields.iter().map(|f| &f.name).collect();
        assert_eq!(
            names,
            [
                "field_set_index",
                "field_field_read_only",
                "field_read_only"
            ]
        );
        let report = Report {
            renames: t.renames,
            ..Report::default()
        };
        assert_eq!(
            report.renames_tsv(),
            "type\tfield\trenamed\n\
             Crate\tset_index\tfield_set_index\n\
             Crate\tread_only\tfield_field_read_only\n"
        );
    }

    #[test]
    fn unions_need_one_member_of_the_accessed_width() {
        let t = table(
            CRATE,
            "Crate\tword\t0\t4\tu32\t\tunion a\nCrate\tbyte\t0\t1\tu8\t\tunion a\n\
             Crate\tangle\t8\t4\tf32\t\tunion b\nCrate\tcount\t8\t4\tu32\t\tunion b\n",
        )
        .unwrap();
        assert_eq!(t.resolve("Crate", 0, Type::U8).unwrap().name, "byte");
        assert_eq!(t.resolve("Crate", 8, Type::U32), Err(Reject::Ambiguous));
    }

    #[test]
    fn refuses_tables_that_contradict_themselves() {
        for (owners, fields, why) in [
            (
                CRATE,
                "Crate\ta\t0\t4\tu32\t\t\nCrate\tb\t2\t2\tu16\t\t\n",
                "overlaps b",
            ),
            (CRATE, "Crate\ta\t30\t4\tu32\t\t\n", "does not fit"),
            (CRATE, "Crate\ta\t0\t2\tu32\t\t\n", "type has 4 bytes"),
            (CRATE, "Crate\ta\t0\t4\tu32\tPallet\t\n", "Pallet is not in"),
            (CRATE, "Crate\ta\t0\t32\tCrate\t\t\n", "contains itself"),
            (CRATE, "Pallet\ta\t0\t4\tu32\t\t\n", "not in owners.tsv"),
            ("Crate\ta\t8\t\t\t\nCrate\tb\t9\t\t\t\n", "", "both 8 and 9"),
            (
                "Crate\ta\t\t\t\t\nLid\ta\t\t\t\t\n",
                "",
                "both Crate and Lid",
            ),
            ("crate\ta\t\t\t\t\n", "", "invalid type name"),
        ] {
            let error = table(owners, fields).unwrap_err();
            assert!(error.contains(why), "{error}");
        }
    }
}
