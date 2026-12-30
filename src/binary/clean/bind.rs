//! Accesses to the guest's own objects become fields of owned types.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// One field of a storage global, at its address in the image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub address: u32,
    pub bytes: u32,
    pub owner: String,
    pub field: String,
    pub kind: String,
    /// Size and number of elements for an array.
    pub array: Option<(u32, u32)>,
    pub rust_type: String,
}

/// Columns `address bytes owner field kind stride count rust_type source`.
pub fn globals(text: &str) -> Result<Vec<Global>, String> {
    let mut out: Vec<Global> = Vec::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = |why: &str| format!("globals.tsv line {}: {why}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [address, bytes, owner, field, kind, stride, count, rust, ..] = f[..] else {
            return Err(bad("too few columns"));
        };
        let number = |s: &str| s.parse::<u32>().map_err(|_| bad("not a number"));
        let array = match (stride, count) {
            ("", "") => None,
            (s, c) => Some((number(s)?, number(c)?)),
        };
        let g = Global {
            address: u32::from_str_radix(address, 16).map_err(|_| bad("not an address"))?,
            bytes: number(bytes)?,
            owner: owner.into(),
            field: field.into(),
            kind: kind.into(),
            array,
            rust_type: rust.into(),
        };
        if array.is_some_and(|(s, c)| s == 0 || u64::from(s) * u64::from(c) != g.bytes.into()) {
            return Err(bad("stride and count do not give its size"));
        }
        let end = |g: &Global| u64::from(g.address) + u64::from(g.bytes);
        if out
            .iter()
            .any(|o| u64::from(o.address) < end(&g) && u64::from(g.address) < end(o))
        {
            return Err(bad("overlaps another row"));
        }
        out.push(g);
    }
    Ok(out)
}

/// What owns the object that a field leads back from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parent {
    pub owner: String,
    /// The field of the owner that holds the object.
    pub through: String,
}

/// Columns `type field owner through source`.
pub fn parents(text: &str) -> Result<BTreeMap<(String, String), Parent>, String> {
    let line = |(n, line): (usize, &str)| {
        let f: Vec<_> = line.split('\t').collect();
        let [ty, field, owner, through, ..] = f[..] else {
            return Err(format!("parents.tsv line {}: too few columns", n + 2));
        };
        let parent = Parent {
            owner: owner.into(),
            through: through.into(),
        };
        Ok(((ty.into(), field.into()), parent))
    };
    text.lines().skip(1).enumerate().map(line).collect()
}

/// What a pointer field owns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Buffer {
    /// The number or type it is a row of.
    pub element: String,
    /// How many there are, as an expression on the fields beside it.
    pub length: String,
}

/// Columns `type field element length source`.
pub fn buffers(text: &str) -> Result<BTreeMap<(String, String), Buffer>, String> {
    let mut out = BTreeMap::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = |why: &str| format!("buffers.tsv line {}: {why}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [ty, field, element, length, ..] = f[..] else {
            return Err(bad("too few columns"));
        };
        if [ty, field, element, length].contains(&"") {
            return Err(bad("empty column"));
        }
        let buffer = Buffer {
            element: element.into(),
            length: length.into(),
        };
        if out.insert((ty.into(), field.into()), buffer).is_some() {
            return Err(bad("repeated field"));
        }
    }
    Ok(out)
}

/// The rows that `arrays.tsv` stands for: `owners.tsv`, `fields.tsv` and
/// `globals.tsv` without a header.
///
/// Each global there points to the header of an array. That header is one type
/// for all of them in the original, with an untyped pointer to the elements.
/// Here every array gets a header of its own that knows its element.
#[derive(Default, Debug)]
struct Arrays {
    /// Generated header type to the template whose fields it copies.
    templates: BTreeMap<String, String>,
    owners: String,
    fields: String,
    globals: String,
    /// The size of an element, which each header has too.
    constants: BTreeMap<(String, String), u32>,
}

/// The type in the original that every array header has.
const HEADER: &str = "DataArray";

impl Arrays {
    fn new(arrays: &str, owners: &str, fields: &str, globals: &str) -> Result<Self, String> {
        let (types, globals) = (columns(owners), columns(globals));
        let header: Vec<_> = columns(fields)
            .into_iter()
            .filter(|f| f[0] == HEADER && f.len() >= 7)
            .collect();
        let size = types.iter().find(|t| t[0] == HEADER);
        let size = size.and_then(|t| t.get(2)).map_or("", String::as_str);
        let mut out = Self::default();
        let mut named: BTreeSet<_> = types.iter().map(|t| t[0].clone()).collect();
        if header.is_empty() {
            return Ok(out);
        }
        for (n, row) in columns(arrays).iter().enumerate() {
            let [address, stride, element, ..] = &row[..] else {
                return Err(format!("arrays.tsv line {}: too few columns", n + 2));
            };
            // A row of its own says more.
            if globals.iter().any(|g| g[0] == *address) {
                continue;
            }
            // The table can know the element under another name.
            let own = types.iter().find(|t| t[0] == *element);
            let own = own.or_else(|| types.iter().find(|t| t.get(1) == Some(element)));
            let element = own.map_or(element, |t| &t[0]);
            if named.insert(element.clone()) {
                _ = writeln!(out.owners, "{element}\t{element}\t{stride}\t\t\tarrays.tsv");
            }
            let short = element.strip_suffix("Datum").unwrap_or(element);
            let mut array = format!("{short}Array");
            // Two arrays can hold the same type.
            if !named.insert(array.clone()) {
                array = format!("{array}{address}");
                named.insert(array.clone());
            }
            _ = writeln!(out.owners, "{array}\t{array}\t{size}\t\t\tarrays.tsv");
            out.templates.insert(array.clone(), HEADER.to_owned());
            _ = writeln!(out.owners, "{array}Root\t{array}Root\t4\t\t\tarrays.tsv");
            let size_of_one = stride
                .parse()
                .map_err(|_| format!("arrays.tsv line {}: invalid stride", n + 2))?;
            out.constants
                .insert((array.clone(), "element_size".into()), size_of_one);
            for f in &header {
                let to = if f[1] == "data" { element } else { &f[5] };
                _ = writeln!(
                    out.fields,
                    "{array}\t{}\t{}\t{}\t{}\t{to}\tarrays.tsv",
                    f[1], f[2], f[3], f[4]
                );
            }
            _ = writeln!(
                out.fields,
                "{array}Root\tvalue\t0\t4\tu32\t{array}\tarrays.tsv"
            );
            _ = writeln!(
                out.globals,
                "{address}\t4\t{array}Root\tvalue\tpointer\t\t\t{array}\tarrays.tsv"
            );
        }
        Ok(out)
    }
}

impl Global {
    /// Whether an address lies in it.
    pub fn holds(&self, address: u32) -> bool {
        address.wrapping_sub(self.address) < self.bytes
    }
}

impl super::Binding {
    /// How much an input points to, for the types where that is certain. An
    /// object with methods can be of a larger type that has the same start,
    /// and one of several types has the size of none.
    pub(super) fn extents(&self) -> BTreeMap<(u32, String), u32> {
        let mut out = BTreeMap::new();
        for (input, ty) in &self.inputs {
            let methods = self.methods.values().any(|m| m.owner == *ty);
            if methods || self.closed.has_table(ty) || self.variants.contains_key(ty) {
                continue;
            }
            if let Some(size) = self.owners.types.get(ty).and_then(|o| o.extent()) {
                out.insert(input.clone(), size);
            }
        }
        out
    }

    /// `owners.tsv`, `fields.tsv`, `globals.tsv` and `methods.tsv` in `dir`,
    /// and the optional tables beside them.
    pub fn load(dir: &std::path::Path) -> Result<Self, String> {
        Self::load_with_cache(dir, None)
    }

    /// Record each table's original bytes as it is read.
    pub fn load_with_cache(
        dir: &std::path::Path,
        cache: Option<&super::LiftCache>,
    ) -> Result<Self, String> {
        let read = |name: &str| {
            let path = dir.join(name);
            let text =
                std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            if let Some(cache) = cache {
                cache.input(name, text.as_bytes());
            }
            Ok::<_, String>(text)
        };
        let optional = |name: &str| match dir.join(name).exists() {
            true => read(name),
            false => Ok(String::new()),
        };
        let text = ends(read("globals.tsv")?);
        let mut arrays = Arrays::new(
            &optional("arrays.tsv")?,
            &read("owners.tsv")?,
            &read("fields.tsv")?,
            &text,
        )?;
        let externals = optional("externals.toml")?;
        let declared = match externals.is_empty() {
            true => crate::binary::Externals::default(),
            false => crate::binary::Externals::from_toml(&externals)?,
        };
        let callable = || declared.fixed().filter(|(_, sig)| !sig.uses_memory());
        if callable().next().is_some() {
            // External calls are methods of one object that the caller supplies.
            let (owner, at) = (super::methods::IMPORTS_OWNER, super::methods::IMPORTS);
            let note = "externals.toml";
            arrays.owners += &format!(
                "{owner}\t{owner}\t4\tkernel\tplatform\t{note}\tembedded\t\n\
                 {owner}Root\t{owner}Root\t4\tkernel\tplatform\t{note}\tglobal\t\n"
            );
            arrays.fields += &format!("{owner}Root\tkernel\t0\t4\t{owner}\t\t{note}\t\t\n");
            arrays.globals +=
                &format!("{at:08x}\t4\t{owner}Root\tkernel\tscalar\t\t\t{owner}\t{note}\n");
        }
        let dispatch = super::methods::held::tables(&optional("dispatch.tsv")?)?;
        if !dispatch.is_empty() {
            // So are the tables of functions that the program can write.
            let owner = super::methods::held::TABLES_OWNER;
            let (at, note) = (super::methods::held::TABLES, "dispatch.tsv");
            arrays.owners += &format!(
                "{owner}\t{owner}\t4\tdispatch\tplatform\t{note}\tembedded\t\n\
                 {owner}Root\t{owner}Root\t4\tdispatch\tplatform\t{note}\tglobal\t\n"
            );
            arrays.fields += &format!("{owner}Root\tdispatch\t0\t4\t{owner}\t\t{note}\t\t\n");
            arrays.globals +=
                &format!("{at:08x}\t4\t{owner}Root\tdispatch\tscalar\t\t\t{owner}\t{note}\n");
        }
        let table = crate::owners::Table::load_with(
            dir,
            [&arrays.owners, &arrays.fields, &arrays.globals],
            &read,
        )?;
        let globals = globals(&(text + &arrays.globals))?;
        let mut methods = super::methods::from_tsv(&read("methods.tsv")?)?;
        let mut imports = BTreeMap::new();
        let mut external_entries = BTreeMap::new();
        let mut opaque_external_args = BTreeMap::new();
        for (n, (address, sig)) in callable().enumerate() {
            let n = n as u32;
            let method = super::methods::Method {
                owner: super::methods::IMPORTS_OWNER.into(),
                name: sig.name.clone(),
                arguments: sig.argc() as u32,
                result: Some("u32".into()),
                parameters: Vec::new(),
            };
            if methods
                .insert((n, method.owner.clone()), method)
                .is_some() {
                return Err(format!("methods.tsv has slot {n}, which an import needs"));
            }
            if sig.entry.is_some() {
                external_entries.insert(address, n);
            } else {
                imports.insert(address, n);
            }
            let opaque: BTreeSet<_> = sig.opaque_arguments().collect();
            if !opaque.is_empty() {
                opaque_external_args.insert(n, opaque);
            }
        }
        for (n, t) in dispatch.iter().enumerate() {
            if let Some(g) = (globals.iter()).find(|g| t.holds(g.address) || g.holds(t.address)) {
                let (owner, field) = (&g.owner, &g.field);
                return Err(format!("dispatch.tsv: {} overlaps {owner}.{field}", t.name));
            }
            let method = super::methods::Method {
                owner: super::methods::held::TABLES_OWNER.into(),
                name: t.name.clone(),
                // The index comes first.
                arguments: 1 + t.signature.words(),
                result: t.signature.result.then(|| "u32".into()),
                parameters: Vec::new(),
            };
            let slot = super::methods::held::slot(n);
            if methods
                .insert((slot, method.owner.clone()), method)
                .is_some()
            {
                return Err(format!("methods.tsv has slot {slot}, which a table needs"));
            }
        }
        let callbacks =
            super::callbacks::Callbacks::from_tsv(&optional("callbacks.tsv")?, &table, &globals)?;
        let held = super::methods::held::Held {
            fields: callbacks.places(&table, &globals),
            tables: dispatch,
        };
        let closed = super::closed::Closed::from_tsv(
            &optional("implementations.tsv")?,
            &optional("loans.tsv")?,
            &optional("payloads.tsv")?,
            &mut methods,
        )?;
        let mut out = Self {
            owners: table,
            globals,
            constants: arrays.constants,
            templates: arrays.templates,
            methods,
            closed,
            callbacks,
            held,
            inputs: inputs("params.tsv", &optional("params.tsv")?)?,
            names: inputs("names.tsv", &optional("names.tsv")?)?,
            results: results(&optional("door-returns.tsv")?)?,
            buffers: buffers(&optional("buffers.tsv")?)?,
            parents: parents(&optional("parents.tsv")?)?,
            positions: rows(&optional("positions.tsv")?)
                .map(|(ty, field, buffer)| ((ty.into(), field.into()), buffer.into()))
                .collect(),
            tree: super::tree::Tree::from_tsv(
                &optional("places.tsv")?,
                &optional("views.tsv")?,
                &optional("types.tsv")?,
                &optional("bundles.tsv")?,
            )?,
            enums: super::states::from_tsv(&optional("enums.tsv")?)?,
            imports,
            external_entries,
            opaque_external_args,
            externals,
            modules: optional("modules.tsv")?,
            all: false,
            unnamed: Default::default(),
            outside: (optional("outside.tsv")?.lines().skip(1))
                .filter_map(|l| u32::from_str_radix(l.split('\t').next()?, 16).ok())
                .collect(),
            variants: {
                let mut out = BTreeMap::<String, Vec<String>>::new();
                for (union, variant, _) in rows(&optional("variants.tsv")?) {
                    out.entry(union.into()).or_default().push(variant.into());
                }
                out
            },
        };
        out.mark();
        Ok(out)
    }
}

/// Columns `entry result source`, with the register that holds the result.
fn results(text: &str) -> Result<BTreeMap<u32, u8>, String> {
    rows(text)
        .map(|(entry, register, _)| {
            let bits = match register {
                "eax" => 32,
                "ax" => 16,
                "al" => 8,
                _ => return Err(format!("door-returns.tsv: {entry} returns {register:?}")),
            };
            let entry = u32::from_str_radix(entry, 16)
                .map_err(|_| format!("door-returns.tsv: {entry} is not an entry"))?;
            Ok((entry, bits))
        })
        .collect()
}

/// More lines can follow.
fn ends(mut text: String) -> String {
    if !text.is_empty() && !text.ends_with('\n') {
        text.push('\n');
    }
    text
}

/// Columns `entry input`, then a type or name.
fn inputs(
    file: &str,
    text: &str,
) -> Result<std::collections::BTreeMap<(u32, String), String>, String> {
    let mut out = std::collections::BTreeMap::new();
    for (entry, input, value) in rows(text) {
        let entry = u32::from_str_radix(entry, 16)
            .map_err(|_| format!("{file}: {entry} is not an entry"))?;
        out.insert((entry, input.to_owned()), value.to_owned());
    }
    Ok(out)
}

/// All columns of each line below the header.
pub(super) fn columns(text: &str) -> Vec<Vec<String>> {
    let lines = text.lines().skip(1);
    lines
        .map(|line| line.split('\t').map(str::to_owned).collect())
        .collect()
}

/// The first three columns below the header.
fn rows(text: &str) -> impl Iterator<Item = (&str, &str, &str)> {
    text.lines().skip(1).map(|line| {
        let mut f = line.split('\t');
        let mut next = || f.next().unwrap_or_default();
        (next(), next(), next())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource\nDataArray\ts_data_array\t76\t\t\t\nUnit\tUnitDatum\t12\t\t\t\n";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\nDataArray\tcount\t56\t4\ti32\t\t\nDataArray\tdata\t68\t4\tu32\t\t\n";
    const GLOBALS: &str = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00000300\t4\tOther\tvalue\tpointer\t\t\tUnit\t\n";

    #[test]
    fn each_array_gets_a_header_that_knows_its_element() {
        let rows = "address\tstride\ttype\n00000100\t12\tUnitDatum\n00000200\t8\tDoorDatum\n00000300\t12\tUnitDatum\n00000400\t12\tUnitDatum\n";
        let out = Arrays::new(rows, OWNERS, FIELDS, GLOBALS).unwrap();
        // The element goes by the name that the table has for it.
        assert!(out.fields.contains("UnitArray\tdata\t68\t4\tu32\tUnit\t"));
        assert!(out.fields.contains("UnitArray\tcount\t56\t4\ti32\t\t"));
        assert!(out.owners.contains("UnitArray\tUnitArray\t76\t"));
        // One that the table lacks is declared with its size only.
        assert!(out.owners.contains("DoorDatum\tDoorDatum\t8\t"));
        assert!(
            out.fields
                .contains("DoorArray\tdata\t68\t4\tu32\tDoorDatum\t")
        );
        // A global with a row of its own keeps it. A second array has its own name.
        assert!(!out.globals.contains("00000300"));
        assert!(out.globals.contains("00000400\t4\tUnitArray00000400Root\t"));
        let table = crate::owners::Table::from_tsv(
            &(OWNERS.to_owned() + &out.owners),
            &(FIELDS.to_owned() + &out.fields),
        )
        .unwrap();
        assert!(table.types.contains_key("DoorArray"));
        assert_eq!(
            globals(&(GLOBALS.to_owned() + &out.globals)).unwrap().len(),
            4
        );
    }

    #[test]
    fn a_result_names_a_register() {
        let text = "entry\tresult\tsource\n00000100\teax\ta\n00000200\tal\tb\n";
        assert_eq!(results(text).unwrap(), [(0x100, 32), (0x200, 8)].into());
        // An unknown result is no result.
        assert!(results("entry\tresult\tsource\n00000100\t\ta\n").is_err());
    }

    #[test]
    fn without_a_header_type_nothing_is_added() {
        let rows = "address\tstride\ttype\n00000100\t12\tUnitDatum\n";
        let none = FIELDS.replace("DataArray", "Other");
        let out = Arrays::new(rows, OWNERS, &none, GLOBALS).unwrap();
        assert!(out.globals.is_empty() && out.owners.is_empty());
    }
}
