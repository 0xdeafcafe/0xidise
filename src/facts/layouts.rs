//! Sizes and fields of the program's records. One record can go by several
//! names, such as its C++ type, a file format and the Rust type replacing it.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(super) const TYPES: &str = "type\toriginal\tsize\tsource";
pub(super) const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource";
/// The same, for fields that a package outside the program extends.
pub(super) const EXTENDED: &str =
    "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam";
/// The same, with what counts the elements of an array at the end of a record.
pub(super) const COUNTED: &str =
    "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\tcount";

/// Part of a record, in bytes of the original program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub offset: u32,
    pub width: u32,
    /// `pointer` marks the address of a record.
    pub rust_type: String,
    pub pointee: Option<String>,
    pub source: String,
    /// Associated type that stands for this field, such as `Limits::Index`.
    pub parameter: Option<String>,
}

impl Field {
    /// Why the field cannot simply take its parameter's type. The source of
    /// an extended field ends in a note when its bits mean more than a number.
    pub fn held(&self) -> Option<String> {
        if !matches!(self.element(), 1 | 2 | 4 | 8) {
            return Some(format!("{}-byte number", self.element()));
        }
        let mut words = self.source.split_whitespace().skip(2);
        if self.source.contains(" decoder:") {
            return None;
        }
        words
            .find(|w| w.starts_with(|c: char| c.is_ascii_lowercase()))
            .map(str::to_owned)
    }

    /// Original bytes of one element, for `[u32; 2]` and the like.
    pub fn element(&self) -> u32 {
        let count = self.rust_type.strip_suffix(']').and_then(|ty| {
            let count = ty.rsplit(';').next()?.trim().parse::<u32>().ok()?;
            (count > 0 && self.width % count == 0).then_some(count)
        });
        self.width / count.unwrap_or(1)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Record {
    /// Every name given to it, in order.
    pub names: Vec<String>,
    pub size: Option<u32>,
    pub fields: BTreeMap<u32, Field>,
    /// Fields that a package outside the program makes larger. The record
    /// itself keeps its original types.
    pub widened: BTreeMap<u32, Field>,
}

/// Records by any of their names.
#[derive(Clone, Debug, Default)]
pub struct Layouts {
    parents: BTreeMap<String, String>,
    sizes: Vec<(String, u32)>,
    fields: Vec<(String, Field)>,
    widened: Vec<(String, Field)>,
}

fn name_like(text: &str) -> bool {
    text.starts_with(char::is_uppercase) && syn::parse_str::<syn::Ident>(text).is_ok()
}

fn number(text: &str) -> Option<u32> {
    match text.strip_prefix("0x") {
        Some(hex) => u32::from_str_radix(hex, 16).ok(),
        None => text.parse().ok(),
    }
}

impl Layouts {
    pub fn is_empty(&self) -> bool {
        self.sizes.is_empty() && self.fields.is_empty()
    }

    /// The first name of the record that goes by this one.
    pub fn root<'a>(&'a self, mut name: &'a str) -> &'a str {
        while let Some(parent) = self.parents.get(name) {
            name = parent;
        }
        name
    }

    /// Two names for one record.
    pub fn join(&mut self, a: &str, b: &str) {
        let (a, b) = (self.root(a).to_owned(), self.root(b).to_owned());
        if a != b {
            let (low, high) = if a < b { (a, b) } else { (b, a) };
            self.parents.insert(high, low);
        }
    }

    pub(super) fn add_type(&mut self, row: &[&str]) -> Result<(), &'static str> {
        let [ty, original, size, _] = row[..] else {
            return Err("expected four columns");
        };
        if ty.is_empty() {
            return Err("expected a type");
        }
        if !original.is_empty() {
            self.join(ty, original);
        }
        if !size.is_empty() {
            let size = number(size).filter(|n| *n > 0).ok_or("invalid size")?;
            self.sizes.push((ty.to_owned(), size));
        }
        Ok(())
    }

    pub(super) fn add_field(&mut self, row: &[&str]) -> Result<(), &'static str> {
        let (row, parameter) = row.split_at(row.len().min(7));
        let [ty, name, offset, width, rust_type, pointee, source] = row[..] else {
            return Err("expected seven columns");
        };
        // The owner table reads those. They have no size of their own here.
        if parameter.get(2).is_some_and(|count| !count.is_empty()) {
            return Ok(());
        }
        let parameter = parameter.get(1).filter(|p| !p.is_empty());
        if parameter.is_some_and(|p| {
            let mut parts = p.split("::");
            let pair = (parts.next(), parts.next(), parts.next());
            !matches!(pair, (Some(a), Some(b), None) if name_like(a) && name_like(b))
        }) {
            return Err("expected a parameter such as `Limits::Index`");
        }
        let offset = number(offset).ok_or("invalid offset")?;
        let width = number(width).filter(|n| *n > 0).ok_or("invalid width")?;
        let field = Field {
            name: name.to_owned(),
            offset,
            width,
            rust_type: rust_type.to_owned(),
            pointee: (!pointee.is_empty()).then(|| pointee.to_owned()),
            source: source.to_owned(),
            parameter: parameter.map(|p| (*p).to_owned()),
        };
        let list = if source.starts_with("override:widen ") {
            &mut self.widened
        } else {
            &mut self.fields
        };
        list.push((ty.to_owned(), field));
        Ok(())
    }

    /// Every record by its first name. A size that sources disagree on is
    /// left out, and the first source to describe an offset wins.
    pub fn records(&self) -> BTreeMap<&str, Record> {
        let mut records = BTreeMap::<&str, Record>::new();
        let mut sizes = BTreeMap::<&str, Vec<u32>>::new();
        for (name, size) in &self.sizes {
            sizes.entry(self.root(name)).or_default().push(*size);
            records.entry(self.root(name)).or_default();
        }
        for (root, found) in sizes {
            let agreed = found.iter().all(|n| *n == found[0]).then_some(found[0]);
            records.get_mut(root).unwrap().size = agreed;
        }
        for (name, field) in &self.fields {
            let record = records.entry(self.root(name)).or_default();
            record.fields.entry(field.offset).or_insert(field.clone());
        }
        for (name, field) in &self.widened {
            let record = records.entry(self.root(name)).or_default();
            record.widened.entry(field.offset).or_insert(field.clone());
        }
        for name in self.parents.keys() {
            if let Some(record) = records.get_mut(self.root(name)) {
                record.names.push(name.clone());
            }
        }
        records
    }
}
/// Name of an extended record in the program itself: `TileRow` when one of
/// its original names is `tile_row`.
pub(crate) fn program_name<'a>(names: impl Iterator<Item = &'a str>) -> Option<String> {
    let original = names.filter(|n| !n.starts_with(char::is_uppercase));
    original.min_by_key(|n| (n.len(), *n)).map(camel)
}

/// `tile_row` as `TileRow`.
fn camel(name: &str) -> String {
    let words = name.split('_').filter(|w| !w.is_empty());
    words
        .map(|w| w[..1].to_uppercase() + &w[1..])
        .collect::<String>()
}

/// Original type of a field. Anything but plain numbers stays as bytes.
fn plain(field: &Field) -> String {
    let element = field.element();
    let scalar = field.rust_type.trim_start_matches('[').split(';').next();
    let scalar = scalar.unwrap_or_default().trim();
    let size = match scalar {
        "u8" | "i8" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" | "f32" => 4,
        _ => 0,
    };
    if size != element {
        format!("[u8; {}]", field.width)
    } else if element == field.width {
        scalar.to_owned()
    } else {
        format!("[{scalar}; {}]", field.width / element)
    }
}

impl Layouts {
    /// Records with an extended field, as the program itself knows them:
    /// generic over the parameter, with the original type as the default. An
    /// extension supplies its own implementation and is never named here.
    pub fn generic_source(&self) -> String {
        let mut traits = BTreeMap::<&str, BTreeMap<&str, u32>>::new();
        let mut body = String::new();
        let records = self.records();
        // One parameter has one original size. Fields of another size wait.
        for field in records.values().flat_map(|r| r.widened.values()) {
            if let Some((owner, item)) = field.parameter.as_deref().and_then(|p| p.split_once("::"))
                && field.held().is_none()
            {
                let size = traits.entry(owner).or_default().entry(item).or_insert(8);
                *size = field.element().min(*size);
            }
        }
        for (root, record) in &records {
            if record.widened.is_empty() {
                continue;
            }
            let names = || record.names.iter().map(String::as_str).chain([*root]);
            let name = program_name(names()).unwrap_or_else(|| camel(root));
            let mut owner = None;
            // Offset, bytes, name and type of each field.
            let mut fields = Vec::new();
            for field in record.widened.values() {
                let count = field.width / field.element();
                let part = field.parameter.as_deref().and_then(|p| p.split_once("::"));
                let part =
                    part.filter(|(t, i)| field.held().is_none() && traits[t][i] == field.element());
                let (ty, note) = match part {
                    Some((of, item)) => {
                        owner = Some(of);
                        let ty = format!("L::{item}");
                        let ty = if count == 1 {
                            ty
                        } else {
                            format!("[{ty}; {count}]")
                        };
                        (ty, String::new())
                    }
                    None => {
                        let why = field.held().unwrap_or("no matching parameter".into());
                        let ty = match field.width {
                            n @ (1 | 2 | 4) => format!("u{}", 8 * n),
                            n => format!("[u8; {n}]"),
                        };
                        (ty, format!("    /// Kept as stored: {why}.\n"))
                    }
                };
                fields.push((field.offset, field.width, field.name.clone(), ty, note));
            }
            for field in record.fields.values() {
                let end = field.offset + field.width;
                if fields
                    .iter()
                    .all(|f| f.0 >= end || field.offset >= f.0 + f.1)
                {
                    let row = (field.offset, field.width, field.name.clone(), plain(field));
                    fields.push((row.0, row.1, row.2, row.3, String::new()));
                }
            }
            fields.sort();
            let known = names()
                .filter(|n| *n != name)
                .collect::<Vec<_>>()
                .join("`, `");
            let generic = owner.map_or(String::new(), |t| format!("<L: {t} = Retail>"));
            writeln!(
                body,
                "\n/// Known as `{known}`.\npub struct {name}{generic} {{"
            )
            .unwrap();
            let mut taken = BTreeSet::new();
            let mut at = 0;
            let gap = |from: u32, to: u32, body: &mut String| {
                if to > from {
                    let n = to - from;
                    writeln!(body, "    pub unknown_{from:02x}: [u8; {n}],").unwrap();
                }
            };
            for (offset, width, field, ty, note) in fields {
                gap(at, offset, &mut body);
                let mut field = crate::signatures::snake(&field);
                if syn::parse_str::<syn::Ident>(&field).is_err() || !taken.insert(field.clone()) {
                    field = format!("{field}_{offset:02x}");
                    taken.insert(field.clone());
                }
                writeln!(body, "{note}    pub {field}: {ty},").unwrap();
                at = offset + width;
            }
            gap(at, record.size.unwrap_or(at), &mut body);
            body.push_str("}\n");
        }
        let mut out = String::from(
            "//! Records that an extension can enlarge. `Retail` is the original program.\n",
        );
        for (name, items) in &traits {
            writeln!(out, "\npub trait {name} {{").unwrap();
            for item in items.keys() {
                writeln!(
                    out,
                    "    type {item}: Copy + Eq + Into<u32> + TryFrom<u32>;"
                )
                .unwrap();
            }
            out.push_str("}\n");
        }
        out.push_str("\npub struct Retail;\n");
        for (name, items) in &traits {
            writeln!(out, "\nimpl {name} for Retail {{").unwrap();
            for (item, size) in items {
                writeln!(out, "    type {item} = u{};", 8 * size.min(&4)).unwrap();
            }
            out.push_str("}\n");
        }
        out + &body
    }
}

/// Fewer matching fields than this could be chance.
const ALIKE: usize = 4;

impl Layouts {
    /// Records stored whole inside another: record, offset, inner record and
    /// the name of the part. Sources often list the inner fields one by one
    /// under a prefix, so `lid_size` and `lid_color` at 8 and 12 are a record
    /// with `size` at 0 and `color` at 4. All of its fields have to match, and
    /// one must be a pointer. Where two records match alike, neither is used.
    pub fn embedded(&self) -> Vec<(&str, u32, &str, String)> {
        let records = self.records();
        let mut starts = BTreeMap::<(&str, u32), Vec<(&str, &Record)>>::new();
        for (&root, record) in &records {
            let mut fields = record.fields.values();
            if let Some(first) = fields.next()
                && record.size.is_some()
                && record.fields.len() >= ALIKE
                && record.fields.values().any(|f| f.pointee.is_some())
            {
                let key = (first.name.as_str(), first.width);
                starts.entry(key).or_default().push((root, record));
            }
        }
        let alike = |a: &Field, prefix: &str, b: &Field| {
            a.name.strip_prefix(prefix) == Some(&b.name)
                && (a.width, a.pointee.is_some()) == (b.width, b.pointee.is_some())
        };
        let mut out = Vec::new();
        for (&root, record) in &records {
            for field in record.fields.values() {
                let cuts = field.name.match_indices('_').map(|(at, _)| at + 1);
                let mut found = Vec::new();
                for cut in cuts {
                    let (prefix, rest) = field.name.split_at(cut);
                    for &(inner, part) in starts.get(&(rest, field.width)).into_iter().flatten() {
                        let first = *part.fields.keys().next().expect("has fields");
                        let Some(at) = field.offset.checked_sub(first) else {
                            continue;
                        };
                        let whole = part.fields.values().all(|b| {
                            let a = record.fields.get(&(at + b.offset));
                            a.is_some_and(|a| alike(a, prefix, b))
                        });
                        if whole && inner != root {
                            found.push((root, at, inner, prefix.trim_end_matches('_').to_owned()));
                        }
                    }
                }
                if found.len() == 1 {
                    out.append(&mut found);
                }
            }
        }
        out
    }
}
