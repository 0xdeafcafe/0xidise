use oxidise::ir::{Block, Function, LinkedGraph, Linker, StringIndex, Symbols};
use std::fs;

fn functions(n: u32, names: &[(u32, &str)]) -> LinkedGraph {
    let mut symbols = Symbols::default();
    for &(id, name) in names {
        symbols
            .functions
            .insert(id, (name.into(), format!("read_{id}")));
    }
    Linker::default()
        .with_symbols(symbols)
        .link_named(1..=n, |id| {
            Ok(Some((
                Function {
                    inputs: vec![],
                    body: Block::returning(id.into()),
                },
                None,
            )))
        })
        .unwrap()
}

// No function in this batch calls any other. Even untranslated callers
// can give evidence about two of their callees.
fn associate(index: &mut StringIndex, ids: &[u32], base: u32) {
    for &id in ids {
        for key in base..base + 8 {
            index.call(key, id);
            index.global_access(id, key * 4, true);
            index.global_access(id, key * 4, false);
        }
    }
}

fn export(name: &str, graph: &LinkedGraph, index: &StringIndex) -> (String, String) {
    let path = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
    graph.write_project_with_index(&path, index).unwrap();
    let report = fs::read_to_string(path.join("islands.tsv")).unwrap();
    let files = fs::read_to_string(path.join("index.tsv")).unwrap();
    fs::remove_dir_all(path).unwrap();
    (report, files)
}

#[test]
fn grouping_is_repeatable_and_keeps_raw_dependencies_and_symbols() {
    let graph = functions(5, &[]);
    let mut forward = StringIndex::default();
    let mut reverse = StringIndex::default();
    associate(&mut forward, &[1, 2, 3, 4], 100);
    associate(&mut reverse, &[4, 3, 2, 1], 100);
    let first = export("affinity", &graph, &forward);
    assert_eq!(first, export("affinity-reversed", &graph, &reverse));
    assert_eq!(graph.islands().len(), 5);
    assert_eq!(first.0.lines().count(), 7, "{}", first.0);
    for row in first.0.lines().skip(1) {
        assert!(row.ends_with("\t8\t0\t0\t0\t8"));
    }
    assert_eq!(
        first
            .1
            .lines()
            .filter(|l| l.contains("\tgroup_00000001\t"))
            .count(),
        4
    );
    for (id, f) in &graph.functions {
        assert!(first.1.contains(&format!("{id:08x}\t{}\t", f.symbol)));
    }
}

#[test]
fn exclusions_count_all_users_and_deduplicate_repeated_observations() {
    let graph = functions(4, &[]);
    let mut index = StringIndex::default();
    for i in 0..20 {
        for id in 1..=4 {
            index.global_access(id, 100 + i, false);
        }
    }
    let empty =
        |index: &StringIndex| assert_eq!(export("empty", &graph, index).0.lines().count(), 1);
    empty(&index); // constant pool
    let mut index = StringIndex::default();
    for _ in 0..20 {
        index.callback_table(&[1, 2, 3, 4, 1]);
        index.callback_table(&[4, 3, 2, 1]);
    }
    empty(&index);
    let mut index = StringIndex::default();
    associate(&mut index, &(1..=17).collect::<Vec<_>>(), 100);
    empty(&index); // only four of seventeen users were emitted
    let mut index = StringIndex::default();
    for _ in 0..40 {
        for id in 1..=4 {
            index.call(90, id);
        }
    }
    empty(&index);
}

#[test]
fn strong_neighbours_do_not_override_distinct_topics_or_propagate_in_chains() {
    let graph = functions(6, &[(1, "archive"), (2, "renderer")]);
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 2], 100);
    let (report, files) = export("conflicting", &graph, &index);
    assert_eq!(report.lines().count(), 1);
    assert!(files.contains("\ttopic_archive\t") && files.contains("\ttopic_renderer\t"));
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 3], 100);
    associate(&mut index, &[3, 4], 200);
    let (report, files) = export("chain", &graph, &index);
    assert_eq!(report.lines().count(), 2);
    assert_eq!(
        files
            .lines()
            .filter(|l| l.contains("\ttopic_archive\t"))
            .count(),
        2
    );
    assert!(
        !files
            .lines()
            .find(|l| l.starts_with("00000004\t"))
            .unwrap()
            .contains("\ttopic_archive\t")
    );
}

#[test]
fn too_many_pairs_discard_the_partial_partition() {
    // All witnesses are below the fanout cutoff but there are too many
    // distinct pairs overall. No early subset should survive the fallback.
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 2, 3, 4], 100);
    // 520 functions densely covered by disjoint chunks of eight.
    // 65 * 64 / 2 pairs of chunks, each adding 64 cross-chunk pairs.
    let mut witness = 10000;
    for left in 0..65 {
        for right in 0..left {
            for group in [left, right] {
                for j in 1..=8 {
                    index.call(witness, group * 8 + j);
                }
            }
            witness += 1;
        }
    }
    let graph = functions(520, &[]);
    let (report, files) = export("budget", &graph, &index);
    assert_eq!(report.lines().count(), 1);
    assert_eq!(files.lines().count(), 521);
}

#[test]
fn small_groups_get_one_file_without_shifting_unrelated_pages_or_crates() {
    let graph = functions(1032, &[]);
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 34], 5000);
    associate(&mut index, &[33, 1025], 6000);
    let (_, plain) = export("pages-original", &graph, &StringIndex::default());
    let (report, grouped) = export("pages-related", &graph, &index);
    assert_eq!(report.lines().count(), 3);
    let files = |s: &str| {
        s.lines()
            .skip(1)
            .map(|row| {
                let fields = row.split('\t').collect::<Vec<_>>();
                (
                    u32::from_str_radix(fields[0], 16).unwrap(),
                    fields[3].to_owned(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let (before, after) = (files(&plain), files(&grouped));
    assert_eq!(after[&1], after[&34]);
    assert_eq!(after[&33], after[&1025]);
    assert_ne!(after[&1], after[&33]);
    assert!(after[&1].contains("/related/"));
    for (id, file) in before {
        if !matches!(id, 1 | 33 | 34 | 1025) {
            assert_eq!(after[&id], file);
        }
    }
}

#[test]
fn ambiguous_starts_neither_receive_nor_supply_group_evidence() {
    let graph = functions(4, &[]);
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 2], 100);
    index.exclude_from_grouping(1);
    for id in 100..112 {
        index.call(id, 3);
        index.call(id, 4);
        index.exclude_from_grouping(id);
    }
    let (report, files) = export("ambiguous", &graph, &index);
    assert_eq!(report.lines().count(), 1);
    assert!(!files.contains("/related/"));
    assert_eq!(files.lines().count(), 5);
}

#[test]
fn one_strong_pair_cannot_drag_a_large_unrelated_module_with_it() {
    let names: Vec<_> = (1..=12).map(|id| (id, "archive")).collect();
    let mut index = StringIndex::default();
    associate(&mut index, &[1, 13], 5000);
    // Control for the strength of the very same evidence in isolation.
    let (single, _) = export("two-singletons", &functions(13, &[]), &index);
    let row = single.lines().nth(1).expect("supported singleton pair");
    let cols: Vec<_> = row.split('\t').collect();
    assert_eq!(cols.len(), 10);
    assert!(cols[3].parse::<f32>().unwrap() >= 0.95);
    assert!(cols[4].parse::<f32>().unwrap() >= 0.90);
    let (report, files) = export("sparse-placement", &functions(13, &names), &index);
    assert_eq!(report.lines().count(), 1);
    assert_eq!(
        files
            .lines()
            .filter(|l| l.contains("\ttopic_archive\t"))
            .count(),
        12
    );
}
