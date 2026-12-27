//! Static C++ symbol information. Signatures name functions, parameters and
//! types. They never change what a body does, and the lifter's own evidence
//! always wins over a symbol. See [Table].
mod contract;
mod parse;
pub(crate) use contract::reserved_type;
pub use contract::{
    Access, Arrangement, Contract, Evidence, PRIMITIVES, Parameter, Place, REGISTERS, Shape, snake,
};
pub use parse::{Convention, Kind, Name, Signature, Type, parse};
use std::collections::{BTreeMap, BTreeSet};

/// The guest type behind one shared Rust type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    pub path: String,
    pub enumeration: bool,
}

/// Contracts by guest address, with names settled across the whole table.
#[derive(Clone, Debug, Default)]
pub struct Table {
    pub contracts: BTreeMap<u32, Contract>,
    pub types: BTreeMap<String, Origin>,
    /// Directory for each Rust module, from its original object file.
    pub subsystems: BTreeMap<String, String>,
    /// Crate chosen for each module by a layout file.
    pub crates: BTreeMap<String, String>,
    /// Side of each chosen crate, such as `renderer`.
    pub sides: BTreeMap<String, String>,
    /// Rows whose text could not be parsed, with the reason.
    pub rejected: BTreeMap<u32, String>,
}

impl Table {
    /// Read tab-separated rows of entry, object file, decorated name and
    /// demangled signature. A header row is optional.
    pub fn from_tsv(text: &str) -> Result<Self, String> {
        let mut table = Table::default();
        let mut parsed = BTreeMap::new();
        let mut paths = BTreeMap::new();
        for (n, line) in text.lines().enumerate() {
            let fields: Vec<_> = line.split('\t').collect();
            if n == 0 && fields.first() == Some(&"entry") || line.trim().is_empty() {
                continue;
            }
            let [entry, unit, _, signature] = fields[..] else {
                return Err(format!("signature line {}: expected four columns", n + 1));
            };
            let id = u32::from_str_radix(entry.trim_start_matches("0x"), 16)
                .map_err(|_| format!("signature line {}: invalid entry", n + 1))?;
            match parse(signature) {
                Ok(s) => {
                    contract::collect(&s, &mut paths);
                    // Archive members can carry their library's name.
                    let unit = unit.rsplit(':').next().unwrap_or(unit);
                    if parsed.insert(id, (s, unit, signature)).is_some() {
                        return Err(format!("signature line {}: repeated entry", n + 1));
                    }
                }
                Err(e) => {
                    table.rejected.insert(id, e);
                }
            }
        }
        let types = contract::Types::new(&paths);
        for (path, &enumeration) in &paths {
            table.types.insert(
                types.get(path).unwrap().clone(),
                Origin {
                    path: path.clone(),
                    enumeration,
                },
            );
        }
        // A lone constructor is `new`. Overloads name their parameter types.
        let mut constructors = BTreeMap::<String, usize>::new();
        for (s, ..) in parsed.values().filter(|p| p.0.name == Name::Constructor) {
            *constructors
                .entry(s.class.clone().unwrap_or_default())
                .or_default() += 1;
        }
        let mut taken = BTreeSet::new();
        for (id, (s, unit, text)) in parsed {
            let mut c = contract::contract(&s, &types, unit, text);
            if c.class.is_some() {
                let short = contract::member_name(&c.name, &c.module);
                if !taken.contains(&(c.module.clone(), short.to_owned())) {
                    c.name = short.to_owned();
                }
            }
            if c.constructs && constructors[s.class.as_deref().unwrap_or_default()] > 1 {
                c.name = contract::overload(&s);
            }
            if !taken.insert((c.module.clone(), c.name.clone())) {
                c.name = format!("{}_{id:08x}", c.name);
                taken.insert((c.module.clone(), c.name.clone()));
            }
            table.contracts.insert(id, c);
        }
        table.subsystems = subsystems(&table.contracts);
        Ok(table)
    }

    /// Read tab-separated rows with the columns `module` and `crate`, and
    /// optionally `side` and `folder`. Other columns, such as the evidence for
    /// a choice, are ignored. A module without a crate stays unplaced.
    pub fn lay_out(&mut self, text: &str) -> Result<(), String> {
        let mut lines = text.lines();
        let header: Vec<_> = lines.next().unwrap_or("").split('\t').collect();
        let column = |name| header.iter().position(|c| *c == name);
        let (Some(module), Some(name)) = (column("module"), column("crate")) else {
            return Err("expected the columns `module` and `crate`".into());
        };
        let (side, folder) = (column("side"), column("folder"));
        // Folders come from the rows alone.
        self.subsystems.values_mut().for_each(String::clear);
        for (n, line) in lines.enumerate() {
            let fields: Vec<_> = line.split('\t').collect();
            let error = |what: &str| format!("line {}: {what}", n + 2);
            let get = |at: Option<usize>| at.and_then(|i| fields.get(i)).map_or("", |s| s.trim());
            if fields.len() <= module.max(name) {
                return Err(error("expected a module and a crate"));
            }
            let (module, name) = (get(Some(module)), get(Some(name)));
            if name.is_empty() {
                continue;
            }
            let name = snake(&name.replace('-', "_"));
            if matches!(name.as_str(), "runtime" | "unplaced") {
                return Err(error(&format!("the crate name {name} is reserved")));
            }
            if let Some(old) = self.crates.insert(module.to_owned(), name.clone())
                && old != name
            {
                return Err(error(&format!("{module} already has a crate")));
            }
            // A crate serving several sides counts as the highest.
            let height = |side: &str| match side {
                "renderer" => 2,
                "simulation" => 1,
                _ => 0,
            };
            let old = self.sides.entry(name).or_default();
            if height(get(side)) >= height(old) {
                *old = get(side).to_owned();
            }
            let path: Vec<_> = get(folder).split('/').filter(|s| !s.is_empty()).collect();
            let path = path.iter().map(|s| snake(&s.replace('-', "_")));
            let path = path.collect::<Vec<_>>().join("/");
            self.subsystems.insert(module.to_owned(), path);
        }
        // A class without a row goes with the object files that define it.
        let mut files = BTreeMap::<&str, BTreeSet<Option<&str>>>::new();
        for c in self.contracts.values() {
            if !self.crates.contains_key(&c.module) {
                let unit = self.crates.get_key_value(&snake(&c.unit));
                files
                    .entry(&c.module)
                    .or_default()
                    .insert(unit.map(|(unit, _)| unit.as_str()));
            }
        }
        let mut found = Vec::new();
        for (module, units) in files {
            let homes: BTreeSet<_> = units.iter().map(|u| self.crates.get((*u)?)).collect();
            let unit = units.iter().flatten().next();
            if let (1, Some(unit)) = (homes.len(), unit) {
                let folder = self.subsystems[*unit].clone();
                found.push((module.to_owned(), self.crates[*unit].clone(), folder));
            }
        }
        for (module, name, folder) in found {
            self.subsystems.insert(module.clone(), folder);
            self.crates.insert(module, name);
        }
        Ok(())
    }
}

/// `kilns` and `kiln_door` start with the same word.
fn stem(word: &str) -> &str {
    word.strip_suffix('s')
        .filter(|s| s.len() > 2 && !s.ends_with(['s', 'i', 'u']))
        .unwrap_or(word)
}

/// Object files share a subsystem when their names start with the same word.
/// Longer common stems are kept, such as `paint_shop`.
fn subsystems(contracts: &BTreeMap<u32, Contract>) -> BTreeMap<String, String> {
    let units: BTreeSet<_> = contracts.values().map(|c| snake(&c.unit)).collect();
    let mut words = BTreeMap::<&str, Vec<Vec<&str>>>::new();
    for unit in &units {
        let parts: Vec<_> = unit.split('_').collect();
        words.entry(stem(parts[0])).or_default().push(parts);
    }
    // Libraries without separators still share a short tag.
    let mut tags = BTreeMap::<&str, usize>::new();
    for (word, _) in words.iter().filter(|(w, u)| u.len() == 1 && w.len() > 4) {
        *tags.entry(&word[..2]).or_default() += 1;
    }
    let area = |unit: &str| {
        let first = stem(unit.split('_').next().unwrap());
        let group = &words[first];
        if group.len() == 1 {
            return match first.get(..2) {
                Some(tag) if first.len() > 4 && tags[tag] >= 16 => tag.to_owned(),
                _ => "misc".into(),
            };
        }
        let mut shared = group[0].clone();
        for other in group {
            let same = shared
                .iter()
                .zip(other)
                .take_while(|(a, b)| stem(a) == stem(b))
                .count();
            shared.truncate(same);
        }
        let at = shared.len() - 1;
        if group.iter().any(|other| other[at] != shared[at]) {
            shared[at] = stem(shared[at]);
        }
        shared.join("_")
    };
    // Inline members of one class can come from several object files.
    let mut votes = BTreeMap::<&str, BTreeMap<String, usize>>::new();
    for c in contracts.values() {
        *votes
            .entry(&c.module)
            .or_default()
            .entry(area(&snake(&c.unit)))
            .or_default() += 1;
    }
    votes
        .into_iter()
        .map(|(module, areas)| {
            let most = areas.values().max().copied();
            let area = areas.into_iter().find(|(_, n)| Some(*n) == most).unwrap().0;
            // `async` and friends need an escape as directories of modules.
            (module.to_owned(), snake(&area))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_settle_names_and_report_bad_rows() {
        let table = Table::from_tsv(
            "entry\tmodule\tmangled\tsignature\n\
             00001000\tpaint\t?a\tpublic: void __thiscall c_paint::mix(int)\n\
             00001010\tlib:paint\t?b\tpublic: void __thiscall c_paint::mix(float)\n\
             00001020\tlib:paint_tools\t?c\tvoid __cdecl mix(struct s_tone *, enum e_gloss)\n\
             00001030\tpaint\t?d\tnot a signature\n",
        )
        .unwrap();
        let symbol = |id| {
            let c: &Contract = &table.contracts[&id];
            format!("{}::{}", c.module, c.name)
        };
        assert_eq!(symbol(0x1000), "paint::mix");
        assert_eq!(symbol(0x1010), "paint::mix_00001010");
        assert_eq!(symbol(0x1020), "paint_tools::mix");
        assert_eq!(table.contracts[&0x1020].unit, "paint_tools");
        assert_eq!(table.subsystems["paint_tools"], "paint");
        assert!(table.rejected.contains_key(&0x1030));
        assert!(table.types["Gloss"].enumeration && !table.types["Tone"].enumeration);
        let mut table = table;
        table
            .lay_out("module\tcrate\tside\tfolder\npaint\twall-art\trenderer\twalls\npaint_tools\twall-art\tshared\t\nloose\t\t\n")
            .unwrap();
        assert_eq!(table.crates["paint"], "wall_art");
        assert_eq!(table.sides["wall_art"], "renderer");
        assert_eq!(table.subsystems["paint"], "walls");
        assert_eq!(table.subsystems["paint_tools"], "");
        assert!(table.lay_out("module\tcrate\nkiln\truntime\n").is_err());
        assert!(!table.crates.contains_key("loose"));
        assert!(table.lay_out("module\tcrate\npaint\tother\n").is_err());
        assert!(table.lay_out("paint\tother\n").is_err());
        assert!(Table::from_tsv("1000\tpaint\t?a\n").is_err());
        assert!(Table::from_tsv("zz\tpaint\t?a\tvoid __cdecl a(void)").is_err());
    }

    #[test]
    fn classes_without_a_row_follow_their_object_files() {
        let mut table = Table::from_tsv(
            "00000010\tpaint\t?a\tpublic: void __thiscall c_brush::dip(void)\n\
             00000020\tpaint\t?b\tpublic: void __thiscall c_cloth::wipe(void)\n\
             00000030\tkiln\t?c\tpublic: void __thiscall c_cloth::fold(void)\n\
             00000040\tpaint\t?d\tpublic: void __thiscall c_pan::rinse(void)\n\
             00000050\tsink\t?e\tpublic: void __thiscall c_pan::drain(void)\n",
        )
        .unwrap();
        let rows = "module\tcrate\tfolder\npaint\tart\twalls\nkiln\theat\t\n";
        table.lay_out(rows).unwrap();
        assert_eq!(table.crates["brush"], "art");
        assert_eq!(table.subsystems["brush"], "walls");
        // One has files in two crates, the other has a file without a row.
        assert!(!table.crates.contains_key("cloth"));
        assert!(!table.crates.contains_key("pan"));
    }
}
