//! Report direct references to fixed guest addresses. Aliasing, indirect
//! accesses and host effects prevent inferring Rust ownership from these.
use super::Files;
use crate::ir::StringIndex;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(super) fn write_fields(graph: &super::LinkedGraph, files: &mut Files, readme: &mut String) {
    if graph.structs.is_empty() && graph.types.is_empty() {
        return;
    }
    let ids = |set: &BTreeSet<u32>| {
        set.iter()
            .map(|id| format!("{id:08x}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let crates = |set: &BTreeSet<u32>| {
        set.iter()
            .map(|id| files.index[id].0.as_str())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut report = String::from(
        "record\toffset\tfield\tstorage\tpointee\tstatus\treader_ids\twriter_ids\treader_crates\twriter_crates\tread_sites\twrite_sites\n",
    );
    let records = graph
        .structs
        .iter()
        .map(|v| (&v.name, &v.fields))
        .chain(graph.types.iter().map(|(name, ty)| (name, &ty.fields)));
    for (name, fields) in records {
        for field in fields {
            let status = match field.writers.len() {
                0 => "read_only",
                1 => "one_writer",
                _ => "shared_writers",
            };
            writeln!(
                report,
                "{}\t{:#x}\t{}\t{}\t{}\t{status}\t{}\t{}\t{}\t{}\t{}\t{}",
                name,
                field.offset,
                field.name,
                field.ty.rust(),
                field.pointee.as_deref().unwrap_or(""),
                ids(&field.readers),
                ids(&field.writers),
                crates(&field.readers),
                crates(&field.writers),
                field.reads,
                field.writes
            )
            .unwrap();
        }
    }
    files.add("view_fields.tsv", report);
    readme.push_str("\n[Field access](view_fields.tsv) lists observed readers and writers by record and offset. Aliases, skipped functions and host calls may access the same bytes.\n");
}

const HEADER: &str = "address\tstatus\twriter_ids\tread_only_ids\twriter_crates\treader_crates\tunresolved_ids\texcluded_ids\n";

#[derive(Default)]
struct Role<'a> {
    ids: Vec<String>,
    links: BTreeMap<&'a str, Vec<String>>,
}

impl Role<'_> {
    fn crates(&self) -> String {
        self.links.keys().copied().collect::<Vec<_>>().join(",")
    }
}

pub(super) fn write(index: &StringIndex, files: &mut Files, readme: &mut String) {
    let mut report = HEADER.to_owned();
    let mut maps = BTreeMap::<String, String>::new();
    for (address, users) in index.global_users() {
        let (mut writers, mut readers) = (Role::default(), Role::default());
        let (mut unresolved, mut excluded) = (Vec::new(), Vec::new());
        for (&id, &writes) in users {
            let role = if writes { &mut writers } else { &mut readers };
            let entry = format!("{id:08x}");
            let uncertain = index.is_excluded(id);
            if uncertain {
                excluded.push(entry.clone());
            }
            role.ids.push(entry.clone());
            let Some((name, file, line)) = files.index.get(&id) else {
                unresolved.push(entry);
                continue;
            };
            let mark = if uncertain { " (excluded)" } else { "" };
            role.links
                .entry(name)
                .or_default()
                .push(format!("[`{entry}`](../../{file}#L{line}){mark}"));
        }
        if writers.links.is_empty() && readers.links.is_empty() {
            continue;
        }
        let status = if !unresolved.is_empty() || !excluded.is_empty() {
            "unknown"
        } else {
            match writers.links.len() {
                0 => "read_only",
                1 => "one_writer_crate",
                _ => "conflict",
            }
        };
        writeln!(
            report,
            "{address:08x}\t{status}\t{}\t{}\t{}\t{}\t{}\t{}",
            writers.ids.join(","),
            readers.ids.join(","),
            writers.crates(),
            readers.crates(),
            unresolved.join(","),
            excluded.join(",")
        )
        .unwrap();

        // A high-fanout address gets one link per emitted user overall.
        // Keep the full set of peers in the TSV instead of repeating it per crate.
        for (role, users) in [("write", writers.links), ("read only", readers.links)] {
            for (name, links) in users {
                let map = maps.entry(name.to_owned()).or_insert_with(|| format!(
                    "# ox_{name} fixed addresses\n\n[Functions](README.md) · [All users](../../ownership.tsv)\n\nAccess is per function. A write can include a read. Status covers all observed users.\n\n| Address | Access | Status | Local functions |\n|---|---|---|---|\n"
                ));
                writeln!(
                    map,
                    "| `{address:08x}` | {role} | `{status}` | {} |",
                    links.join(", ")
                )
                .unwrap();
            }
        }
    }

    files.add("ownership.tsv", report);
    for (name, map) in maps {
        files.add(&format!("crates/{name}/state.md"), map);
    }
    readme.push_str("\nThe [global access map](ownership.tsv) groups writers and read-only functions by fixed address. Multiple writer crates count as a conflict. Missing or excluded functions make the status unknown. Indirect or host writes can alias the same address, so a single observed writer crate cannot prove ownership.\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn emitted(files: &mut Files, id: u32, name: &str) {
        files.index.insert(
            id,
            (
                name.into(),
                format!("crates/{name}/src/lib.rs"),
                id as usize + 8,
            ),
        );
    }

    #[test]
    fn distinguishes_writers_from_crates_and_links_only_local_users() {
        let mut files = Files::default();
        for (id, name) in [(1, "z"), (2, "a"), (3, "z")] {
            emitted(&mut files, id, name);
        }
        let mut index = StringIndex::default();
        for (id, address, writes) in [
            (1, 3, true),
            (2, 3, true),
            (1, 1, false),
            (2, 2, false),
            (3, 2, true),
            (1, 2, false),
            (1, 2, true),
        ] {
            index.global_access(id, address, writes);
        }
        let mut readme = String::new();
        write(&index, &mut files, &mut readme);
        assert!(readme.contains("(ownership.tsv)"));
        assert_eq!(
            files.source["ownership.tsv"],
            format!(
                "{HEADER}00000001\tread_only\t\t00000001\t\tz\t\t\n\
            00000002\tone_writer_crate\t00000001,00000003\t00000002\tz\ta\t\t\n\
            00000003\tconflict\t00000001,00000002\t\ta,z\t\t\t\n"
            )
        );
        let state = &files.source["crates/a/state.md"];
        assert!(state.contains("(../../crates/a/src/lib.rs#L10)"));
        assert!(!state.contains("crates/z/"));
        assert!(state.contains("| read only |"));
        assert!(state.contains("| write |"));
        assert_eq!(state.matches("#L10").count(), 2);
    }

    #[test]
    fn incomplete_evidence_prevents_claims_and_absent_users_do_not_get_files() {
        let mut files = Files::default();
        emitted(&mut files, 1, "a");
        emitted(&mut files, 2, "b");
        let mut index = StringIndex::default();
        index.exclude_from_grouping(2);
        index.exclude_from_grouping(4);
        for (id, address, writes) in [
            (1, 1, false),
            (3, 1, true),
            (1, 2, true),
            (2, 2, true),
            (1, 3, true),
            (4, 3, false),
            (3, 4, true),
        ] {
            index.global_access(id, address, writes);
        }
        write(&index, &mut files, &mut String::new());
        assert_eq!(
            files.source["ownership.tsv"],
            format!(
                "{HEADER}00000001\tunknown\t00000003\t00000001\t\ta\t00000003\t\n\
            00000002\tunknown\t00000001,00000002\t\ta,b\t\t\t00000002\n\
            00000003\tunknown\t00000001\t00000004\ta\t\t00000004\t00000004\n"
            )
        );
        assert!(files.source["crates/b/state.md"].contains("(excluded)"));
        assert_eq!(files.source.len(), 3);
    }
}
