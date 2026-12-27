//! Optional knowledge about one program from outside its image. Every source
//! is converted to the same tables first, so no pass knows where a fact came
//! from. Facts name things. They never change what a body does, and nothing
//! here reaches a bundled network.
mod layouts;
pub(crate) use layouts::program_name;
use layouts::{COUNTED, EXTENDED, FIELDS, TYPES};
pub use layouts::{Field, Layouts, Record};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const NAMES: &str = "address\tkind\tname\tsource";
const ENDPOINTS: &str = "entry\treason\tevidence";
const PARAMETERS: &str = "entry\tplace\tname\ttype\tsource";

/// What an address holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Function,
    Data,
    /// Object file or class the function belongs to.
    Module,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fact {
    pub name: String,
    pub source: String,
}

/// One parameter or result of a function, by register name or `stack_1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub name: String,
    /// Type the value points to, if known.
    pub ty: Option<String>,
    pub source: String,
}

#[derive(Clone, Debug, Default)]
pub struct Facts {
    pub names: BTreeMap<(Kind, u32), Fact>,
    pub parameters: BTreeMap<(u32, String), Parameter>,
    /// Rows that disagree with an earlier source, which is kept.
    pub conflicts: Vec<(u32, Fact, Fact)>,
    pub layouts: Layouts,
    /// Functions that handwritten Rust calls.
    pub endpoints: BTreeSet<u32>,
}

fn address(text: &str) -> Option<u32> {
    u32::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

/// A Rust name, without the address some tools append to repeats.
fn tidy(name: &str) -> Option<String> {
    let mut name = crate::signatures::snake(name);
    if let Some((stem, tail)) = name.rsplit_once('_')
        && (6..=8).contains(&tail.len())
        && tail.bytes().all(|b| b.is_ascii_hexdigit())
        && tail.bytes().any(|b| b.is_ascii_digit())
    {
        name = stem.to_owned();
    }
    let placeholder = ["fun", "sub", "lab", "dat", "thunk", "loc", "unk"].contains(&name.as_str());
    let valid = name.starts_with(|c: char| c.is_ascii_lowercase())
        && name
            .bytes()
            .all(|b| b == b'_' || b.is_ascii_lowercase() || b.is_ascii_digit());
    (valid && !placeholder && syn::parse_str::<syn::Ident>(&name).is_ok()).then_some(name)
}

fn rows<'a>(
    text: &'a str,
    header: &'a str,
) -> impl Iterator<Item = Result<(usize, Vec<&'a str>), String>> {
    let count = header.split('\t').count();
    text.lines()
        .enumerate()
        .skip(1)
        .filter(|(_, line)| !line.trim().is_empty())
        .map(move |(n, line)| {
            let fields: Vec<_> = line.split('\t').collect();
            if fields.len() == count {
                Ok((n + 1, fields))
            } else {
                Err(format!("line {}: expected {count} columns", n + 1))
            }
        })
}

impl Facts {
    /// Add one table, told apart by its header. Earlier rows win.
    pub fn add(&mut self, text: &str) -> Result<(), String> {
        match text.lines().next().unwrap_or_default() {
            NAMES => {
                for row in rows(text, NAMES) {
                    let (n, row) = row?;
                    let at = address(row[0]).ok_or(format!("line {n}: invalid address"))?;
                    let kind = match row[1] {
                        "function" => Kind::Function,
                        "data" => Kind::Data,
                        "module" => Kind::Module,
                        kind => return Err(format!("line {n}: unknown kind {kind}")),
                    };
                    let Some(name) = tidy(row[2]) else { continue };
                    let fact = Fact {
                        name,
                        source: row[3].to_owned(),
                    };
                    match self.names.get(&(kind, at)) {
                        Some(old) if old.name != fact.name => {
                            self.conflicts.push((at, old.clone(), fact));
                        }
                        Some(_) => {}
                        None => {
                            self.names.insert((kind, at), fact);
                        }
                    }
                }
            }
            PARAMETERS => {
                for row in rows(text, PARAMETERS) {
                    let (n, row) = row?;
                    let at = address(row[0]).ok_or(format!("line {n}: invalid entry"))?;
                    let Some(name) = tidy(row[2]) else { continue };
                    let key = (at, row[1].to_owned());
                    self.parameters.entry(key).or_insert(Parameter {
                        name,
                        ty: (!row[3].is_empty()).then(|| row[3].to_owned()),
                        source: row[4].to_owned(),
                    });
                }
            }
            ENDPOINTS => {
                for row in rows(text, ENDPOINTS) {
                    let (n, row) = row?;
                    let at = address(row[0]).ok_or(format!("line {n}: invalid entry"))?;
                    self.endpoints.insert(at);
                }
            }
            TYPES => {
                for row in rows(text, TYPES) {
                    let (n, row) = row?;
                    let added = self.layouts.add_type(&row);
                    added.map_err(|e| format!("line {n}: {e}"))?;
                }
            }
            header @ (FIELDS | EXTENDED | COUNTED) => {
                for row in rows(text, header) {
                    let (n, row) = row?;
                    let added = self.layouts.add_field(&row);
                    added.map_err(|e| format!("line {n}: {e}"))?;
                }
            }
            _ => return Err("not a table of names, parameters, types or fields".into()),
        }
        Ok(())
    }

    pub(crate) fn all(&self, wanted: Kind) -> BTreeMap<u32, String> {
        let names = self.names.iter();
        names
            .filter(|((kind, _), _)| *kind == wanted)
            .map(|((_, at), fact)| (*at, fact.name.clone()))
            .collect()
    }

    /// How each source fared, and every name two sources disagree on.
    pub fn report(&self, used: &BTreeSet<u32>) -> String {
        let mut out = String::from("address\tkind\tname\tsource\tstatus\tother\n");
        for ((kind, at), fact) in &self.names {
            let status = if *kind != Kind::Data && used.contains(at) {
                "used"
            } else {
                "unused"
            };
            let kind = match kind {
                Kind::Function => "function",
                Kind::Data => "data",
                Kind::Module => "module",
            };
            let Fact { name, source } = fact;
            writeln!(out, "{at:08x}\t{kind}\t{name}\t{source}\t{status}\t").unwrap();
        }
        for (at, kept, other) in &self.conflicts {
            let (name, source) = (&kept.name, &kept.source);
            let other = format!("{} from {}", other.name, other.source);
            writeln!(out, "{at:08x}\t\t{name}\t{source}\tconflict\t{other}").unwrap();
        }
        out
    }
}

/// Fields of one line of comma-separated values.
fn split(line: &str) -> Vec<String> {
    let mut fields = vec![String::new()];
    let mut quoted = false;
    for c in line.chars() {
        match c {
            // A doubled quote closes and opens again, which drops one of them.
            '"' => quoted = !quoted,
            ',' if !quoted => fields.push(String::new()),
            c => fields.last_mut().unwrap().push(c),
        }
    }
    fields
}

/// Convert a list of annotations with the columns `address`, `name` and
/// `kind`, separated by commas or tabs. A `module` column says which object
/// file each function comes from. Lines before the header are ignored.
pub fn annotations(text: &str, source: &str) -> Result<String, String> {
    let mut lines = text.lines();
    let (tabs, header) = lines
        .by_ref()
        .find_map(|line| {
            let tabs = line.contains('\t');
            let header = columns(line, tabs);
            let entry = ["address", "entry"].contains(&header[0].as_str());
            entry.then_some((tabs, header))
        })
        .ok_or("no header with an address")?;
    let column = |name| header.iter().position(|c| c == name);
    let name = column("name").ok_or("no column called `name`")?;
    let (kind, module) = (column("kind"), column("module"));
    let mut out = format!("{NAMES}\n");
    for line in lines {
        let fields = columns(line, tabs);
        let Some(at) = address(&fields[0]) else {
            continue;
        };
        let get = |column: Option<usize>| fields.get(column?).filter(|n| !n.is_empty());
        let kind = match get(kind).map(String::as_str) {
            None | Some("function") => "function",
            Some(_) => "data",
        };
        if let Some(name) = get(Some(name)) {
            writeln!(out, "{at:08x}\t{kind}\t{name}\t{source}").unwrap();
        }
        if let Some(module) = get(module).filter(|_| kind == "function") {
            writeln!(out, "{at:08x}\tmodule\t{module}\t{source}").unwrap();
        }
    }
    Ok(out)
}

fn columns(line: &str, tabs: bool) -> Vec<String> {
    if tabs {
        line.split('\t').map(str::to_owned).collect()
    } else {
        split(line)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sources_share_one_table_and_the_first_wins() {
        let csv = "# made by hand\naddress,name,comment,kind\n\
                   0x1000,\"Kiln_Open\",\"first, then heat\",function\n\
                   0x1010,sub_00001010,,function\n0x1020,,,function\n\
                   0x1030,glaze_mix_00001030,,function\n0x5000,KILN_COUNT,,global\n";
        let first = annotations(csv, "notes").unwrap();
        let second = annotations(
            "entry\tmodule\tname\n1000\tKilnDoor\toven_open\n1050\tkiln\t\n",
            "list",
        );
        let mut facts = Facts::default();
        facts.add(&first).unwrap();
        facts.add(&second.unwrap()).unwrap();
        let name = |kind, at| facts.names.get(&(kind, at)).map(|f| f.name.as_str());
        assert_eq!(name(Kind::Function, 0x1000), Some("kiln_open"));
        assert_eq!(name(Kind::Function, 0x1010), None);
        assert_eq!(name(Kind::Function, 0x1020), None);
        assert_eq!(name(Kind::Function, 0x1030), Some("glaze_mix"));
        assert_eq!(name(Kind::Data, 0x5000), Some("kiln_count"));
        assert_eq!(name(Kind::Module, 0x1000), Some("kiln_door"));
        assert_eq!(name(Kind::Module, 0x1050), Some("kiln"));
        assert_eq!(facts.conflicts.len(), 1);
        let report = facts.report(&BTreeSet::from([0x1000]));
        assert!(report.contains("00001000\tfunction\tkiln_open\tnotes\tused\t\n"));
        assert!(report.contains("\tconflict\toven_open from list\n"));
    }

    #[test]
    fn records_share_fields_across_names_and_keep_widening_apart() {
        let mut facts = Facts::default();
        let types = format!("{TYPES}\nBigTile\ttile\t8\tnotes\nBigTile\tfile_tile\t8\tnotes\n");
        facts.add(&types).unwrap();
        let fields = format!(
            "{FIELDS}\nfile_tile\tglaze\t0\t4\tu32\t\tfile\n\
             BigTile\tindex\t2\t2\tu32\t\toverride:widen tile.rs:1\n\
             BigTile\tpair\t4\t4\t[u32; 2]\t\toverride:widen tile.rs:2\n\
             tile\tnext\t8\t4\tpointer\ttile\tfile\n"
        );
        facts.add(&fields).unwrap();
        let records = facts.layouts.records();
        assert_eq!(records.len(), 1);
        let record = &records[facts.layouts.root("tile")];
        assert_eq!(record.size, Some(8));
        let offsets = |fields: &BTreeMap<u32, Field>| fields.keys().copied().collect::<Vec<_>>();
        assert_eq!(offsets(&record.fields), [0, 8]);
        assert_eq!(record.fields[&0].rust_type, "u32");
        assert_eq!(offsets(&record.widened), [2, 4]);
        assert_eq!(record.widened[&4].element(), 2);
        assert!(
            facts
                .add(&format!("{FIELDS}\ntile\tglaze\tx\t4\tu32\t\tfile\n"))
                .is_err()
        );
    }

    #[test]
    fn extended_fields_are_generic_unless_their_bits_mean_more() {
        let mut facts = Facts::default();
        facts
            .add(&format!("{TYPES}\nBigTile\tfile_tile\t16\tnotes\n"))
            .unwrap();
        let wide = "u32\t\toverride:widen tile.rs:1";
        facts
            .add(&format!(
                "{EXTENDED}\nBigTile\tindex\t0\t2\t{wide}\ttiles\tLimits::Index\n\
                 BigTile\tedge\t2\t4\t[u32; 2]\t\toverride:widen tile.rs:2 EdgeId\ttiles\tLimits::Index\n\
                 BigTile\tplane\t6\t2\t{wide} flagged15\ttiles\tLimits::Index\n\
                 BigTile\tchild\t8\t3\t{wide}\ttiles\tLimits::Index\n\
                 file_tile\told_index\t0\t2\ti16\t\tfile\t\t\n\
                 file_tile\theat\t12\t4\tf32\t\tfile\t\t\n"
            ))
            .unwrap();
        let source = facts.layouts.generic_source();
        syn::parse_file(&source).unwrap();
        let text = "impl Limits for Retail {\n    type Index = u16;\n}\n\n\
                    /// Known as `file_tile`, `BigTile`.\n\
                    pub struct FileTile<L: Limits = Retail> {\n    \
                    pub index: L::Index,\n    pub edge: [L::Index; 2],\n    \
                    /// Kept as stored: flagged15.\n    pub plane: u16,\n    \
                    /// Kept as stored: 3-byte number.\n    pub child: [u8; 3],\n    \
                    pub unknown_0b: [u8; 1],\n    pub heat: f32,\n}\n";
        assert!(source.ends_with(text), "{source}");
        let bad = format!("{EXTENDED}\nBigTile\tindex\t0\t2\t{wide}\ttiles\tIndex\n");
        assert!(facts.add(&bad).is_err());
    }

    #[test]
    fn an_array_that_the_program_counts_has_no_field_of_a_known_size() {
        let mut facts = Facts::default();
        let rows = "tile\tglaze\t0\t4\tu32\t\tfile\t\t\t\n\
                    tile\tchips\t4\t0\t[u16]\t\tfile\t\t\tglaze\n";
        facts.add(&format!("{COUNTED}\n{rows}")).unwrap();
        let records = facts.layouts.records();
        assert_eq!(records["tile"].fields.keys().collect::<Vec<_>>(), [&0]);
    }

    #[test]
    fn a_record_listed_field_by_field_inside_another_is_found() {
        let part = "part\tsize\t0\t4\tu32\t\tb\npart\tcolor\t4\t2\tu16\t\tb\n\
                    part\tkind\t6\t2\tu16\t\tb\npart\tnext\t8\t4\tpointer\tpart\tb\n";
        let whole = "crate\tid\t0\t4\tu32\t\tb\ncrate\tlid_size\t8\t4\tu32\t\tb\n\
                     crate\tlid_color\t12\t2\tu16\t\tb\ncrate\tlid_kind\t14\t2\tu16\t\tb\n\
                     crate\tlid_next\t16\t4\tpointer\tpart\tb\n";
        let read = |whole: &str| {
            let mut facts = Facts::default();
            facts
                .add(&format!("{TYPES}\npart\t\t12\tb\ncrate\t\t32\tb\n"))
                .unwrap();
            facts.add(&format!("{FIELDS}\n{part}{whole}")).unwrap();
            let found = facts.layouts.embedded().into_iter();
            found
                .map(|(a, at, b, name)| format!("{a} {at} {b} {name}"))
                .collect::<Vec<_>>()
        };
        assert_eq!(read(whole), ["crate 8 part lid"]);
        assert!(read(&whole.replace("lid_kind\t14", "lid_kind\t20")).is_empty());
        assert!(read(&whole.replace("lid_color", "color")).is_empty());
    }

    #[test]
    fn malformed_tables_are_rejected() {
        let mut facts = Facts::default();
        assert!(facts.add("something else\n").is_err());
        assert!(
            facts
                .add(&format!("{NAMES}\nzz\tfunction\ta\tb\n"))
                .is_err()
        );
        assert!(facts.add(&format!("{NAMES}\n1000\tshape\ta\tb\n")).is_err());
        assert!(facts.add(&format!("{PARAMETERS}\n1000\teax\n")).is_err());
        assert!(annotations("nothing here", "x").is_err());
    }
}
