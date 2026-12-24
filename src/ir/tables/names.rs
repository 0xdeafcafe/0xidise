//! Name descriptors by how their results are used. A name never changes
//! which lookups share a descriptor, or which reads they perform.
use super::{BTreeMap, BTreeSet, Function, Plan, RecoveredTable, Symbols};
use crate::ir::symbols;

#[derive(Default)]
struct Evidence {
    record: bool,
    roles: BTreeMap<&'static str, BTreeSet<u32>>,
}

fn observe(plan: &Plan, id: u32, evidence: &mut BTreeMap<RecoveredTable, Evidence>) {
    for (&index, lookup) in &plan.lookups {
        let Some(entry) = evidence.get_mut(&lookup.table) else {
            continue;
        };
        // These are the role network's labels for the result of the lookup,
        // never the name of the argument that happened to index the table.
        let role = match plan.locals.get(&index).copied() {
            Some("callback") => "CALLBACKS",
            Some("pointer") => "POINTERS",
            Some("index") => "INDICES",
            Some("counter") => "COUNTERS",
            Some("flags") => "FLAGS",
            Some("tag") => "TAGS",
            Some("limit") => "LIMITS",
            Some("shift") => "SHIFTS",
            _ => continue,
        };
        entry.roles.entry(role).or_default().insert(id);
    }
    for child in &plan.children {
        observe(child, id, evidence);
    }
}

// Transfer factoring already requires a family with identical field accesses.
// Trace its source back to the exact lookup, even across intervening stores.
fn transfer_source(f: &Function, p: &Plan) -> Option<RecoveredTable> {
    let source = p.fields.get(&p.transfer.as_ref()?.first)?.slot;
    let (index, _) = f
        .body
        .ops
        .iter()
        .enumerate()
        .filter(|(_, op)| op.produces_value())
        .nth(source.checked_sub(f.inputs.len())?)?;
    Some(p.lookups.get(&index)?.table)
}

fn topic<'a>(users: &BTreeSet<u32>, symbols: &'a Symbols) -> Option<&'a str> {
    let mut hints = users
        .iter()
        .filter_map(|id| symbols.modules.get(id))
        .map(String::as_str)
        .filter(|s| *s != "labels" && s.len() <= 32 && symbols::module_name(s));
    let first = hints.next()?;
    let mut support = 1;
    for hint in hints {
        if hint != first {
            return None;
        }
        support += 1;
    }
    (support >= 2 && support > users.len() / 2).then_some(first)
}

impl Evidence {
    fn name(&self, table: RecoveredTable, users: &BTreeSet<u32>, symbols: &Symbols) -> String {
        let kind = if self.record {
            Some("RECORDS")
        } else if self.roles.len() == 1
            && let Some((&role, votes)) = self.roles.first_key_value()
            && votes.len() >= 2
            && votes.len() > users.len() / 2
        {
            Some(role)
        } else {
            None
        };
        if let Some(module) = topic(users, symbols) {
            return format!(
                "{}_{}",
                module.to_ascii_uppercase(),
                kind.unwrap_or("TABLE")
            );
        }
        if let Some(kind) = kind {
            return kind.to_owned();
        }
        // Widely used tables can span unrelated modules. Describe the
        // addressing scheme without attributing ownership to one caller.
        if users.len() >= 10 {
            return if table.indirect.is_some() {
                "INDIRECT_HANDLE_TABLE".into()
            } else {
                "HANDLE_TABLE".into()
            };
        }
        format!("TABLE_{:08X}", table.root)
    }
}

pub(super) fn recover(
    bodies: &[(u32, Function, Plan)],
    symbols: &Symbols,
    counts: &BTreeMap<RecoveredTable, BTreeSet<u32>>,
) -> BTreeMap<RecoveredTable, String> {
    let mut evidence: BTreeMap<_, _> = counts
        .iter()
        .filter(|(t, ids)| ids.len() >= 2 && !symbols.globals.contains_key(&t.root))
        .map(|(&t, _)| (t, Evidence::default()))
        .collect();
    if evidence.is_empty() {
        return BTreeMap::new();
    }
    for (id, f, p) in bodies {
        observe(p, *id, &mut evidence);
        if let Some(table) = transfer_source(f, p)
            && let Some(entry) = evidence.get_mut(&table)
        {
            entry.record = true;
        }
    }
    assign(
        symbols,
        evidence
            .into_iter()
            .map(|(table, facts)| (table, facts.name(table, &counts[&table], symbols))),
    )
}

fn assign(
    symbols: &Symbols,
    candidates: impl IntoIterator<Item = (RecoveredTable, String)>,
) -> BTreeMap<RecoveredTable, String> {
    // Functions, modules and locals are validated lowercase. An explicit
    // tuple struct constructor can share the value namespace with a constant.
    let mut taken: BTreeSet<_> = symbols
        .records
        .values()
        .map(|r| r.name.to_owned())
        .collect();
    let mut next = BTreeMap::new();
    let mut names = BTreeMap::new();
    for (table, base) in candidates {
        let mut name = base.clone();
        let ordinal = next.entry(base.clone()).or_insert(1usize);
        while !taken.insert(name.clone()) {
            *ordinal += 1;
            name = format!("{base}_{ordinal}");
        }
        names.insert(table, name);
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Record, Type};

    const TABLE: RecoveredTable = RecoveredTable {
        root: 4096,
        indirect: None,
        mask: 255,
        stride: 12,
        offset: 4,
    };

    #[test]
    fn mixed_topics_keep_only_supported_uses() {
        let users = BTreeSet::from([1, 2, 3]);
        let mut s = Symbols::default();
        let mut e = Evidence::default();
        s.modules.insert(1, "audio".into());
        e.roles.insert("CALLBACKS", BTreeSet::from([1]));
        assert_eq!(e.name(TABLE, &users, &s), "TABLE_00001000");
        s.modules.insert(2, "audio".into());
        e.roles.get_mut("CALLBACKS").unwrap().insert(2);
        assert_eq!(e.name(TABLE, &users, &s), "AUDIO_CALLBACKS");
        s.modules.insert(3, "video".into());
        assert_eq!(e.name(TABLE, &users, &s), "CALLBACKS");
        e.roles.insert("POINTERS", BTreeSet::from([3]));
        assert_eq!(e.name(TABLE, &users, &s), "TABLE_00001000");
        let many = (1..=12).collect();
        assert_eq!(e.name(TABLE, &many, &s), "HANDLE_TABLE");
        let indirect = RecoveredTable {
            indirect: Some(0),
            ..TABLE
        };
        assert_eq!(e.name(indirect, &many, &s), "INDIRECT_HANDLE_TABLE");
        e.record = true;
        assert_eq!(e.name(TABLE, &users, &s), "RECORDS");
    }

    #[test]
    fn eligibility_and_collisions_are_per_descriptor() {
        let mut s = Symbols::default();
        s.globals.insert(8192, (Type::U32, "audio", "pool"));
        s.records.insert(
            (1, 0),
            Record {
                name: "FLAGS",
                fields: &[],
            },
        );
        let other = RecoveredTable { offset: 8, ..TABLE };
        let roles = assign(&s, [(TABLE, "FLAGS".into()), (other, "FLAGS".into())]);
        assert_eq!(roles[&TABLE], "FLAGS_2");
        assert_eq!(roles[&other], "FLAGS_3");
        let users = BTreeSet::from([1, 2]);
        let counts = BTreeMap::from([
            (TABLE, users.clone()),
            (other, users.clone()),
            (
                RecoveredTable {
                    root: 8192,
                    ..TABLE
                },
                users,
            ),
            (RecoveredTable { root: 16, ..TABLE }, BTreeSet::from([1])),
        ]);
        assert_eq!(
            recover(&[], &s, &counts),
            BTreeMap::from([
                (TABLE, "TABLE_00001000".into()),
                (other, "TABLE_00001000_2".into())
            ])
        );
    }
}
