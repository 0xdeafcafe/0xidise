mod common;
use oxidise::ir::{
    Binary::{Add, Eq},
    Block, Error, Exit, Function, HostBoundary, HostTarget, Linker, Op, Transfer,
    Type::{Bool, U32},
    Value::{self, Slot},
};

fn node(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("word".into(), U32)],
        body: Block { ops, exit },
    }
}

fn tail(target: impl Into<Value>) -> Exit {
    Exit::TailCall {
        target: target.into(),
        arguments: vec![Slot(0)],
        pointer: None,
    }
}

fn edge(target: u32) -> Function {
    node(vec![], tail(target))
}

#[test]
fn shared_callees_are_loaded_once_and_dead_edges_are_skipped() {
    let mut visited = vec![];
    let graph = Linker::default()
        .link_from([1, 1, 2], |id| {
            visited.push(id);
            let f = match id {
                1 => node(
                    vec![Op::Binary(Add, 1u32.into(), 2u32.into())],
                    tail(Slot(1)),
                ),
                2 => node(
                    vec![],
                    Exit::Branch {
                        condition: Value::Literal(Bool, 0),
                        yes: Box::new(edge(99).body),
                        no: Box::new(edge(3).body),
                    },
                ),
                3 => node(
                    vec![],
                    Exit::Call {
                        target: 4u32.into(),
                        arguments: vec![Slot(0)],
                        next: Box::new(Block {
                            ops: vec![Op::Binary(Add, Slot(1), 1u32.into())],
                            exit: Exit::Return(Slot(2)),
                        }),
                    },
                ),
                4 => node(
                    vec![Op::Load {
                        address: Slot(0),
                        ty: U32,
                    }],
                    Exit::Return(Slot(1)),
                ),
                _ => panic!("unreachable target {id}"),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    visited.sort();
    assert_eq!(visited, [1, 2, 3, 4]);
    assert!(graph.boundaries.is_empty());
    assert_eq!(graph.functions[&1].link_depth, 2);
    assert_eq!(graph.functions[&2].link_depth, 2);
    assert_eq!(graph.functions[&3].link_depth, 1);
    assert_eq!(graph.functions[&4].link_depth, 0);
    let mut src = String::new();
    for f in graph.functions.values() {
        assert!(!f.calls_host && f.reads_memory && !f.writes_memory);
        src.push_str(&f.source);
    }
    src.push_str(
        r#"
fn main(){
    let mut events=vec![];
    assert_eq!(sub_00000001(7,|a,w|{events.push((a,w));Ok::<_,u8>(41)}),Ok(42));
    assert_eq!(sub_00000002(8,|a,w|{events.push((a,w));Err(3)}),Err(3));
    assert_eq!(events,[(7,4),(8,4)]);
}"#,
    );
    common::compile_and_run("graph-shared", &src);
}

#[test]
fn distinguishes_recursion_indirection_and_missing_static_targets() {
    let mut misses = 0;
    let graph = Linker::default()
        .link_from([1], |id| {
            let f = match id {
                1 => node(
                    vec![],
                    Exit::Call {
                        target: 2u32.into(),
                        arguments: vec![Slot(0)],
                        next: Box::new(edge(9).body),
                    },
                ),
                2 => node(
                    vec![Op::Binary(Eq, Slot(0), 0u32.into())],
                    Exit::Branch {
                        condition: Slot(1),
                        yes: Box::new(edge(1).body),
                        no: Box::new(
                            node(
                                vec![],
                                Exit::Call {
                                    target: 9u32.into(),
                                    arguments: vec![Slot(0)],
                                    next: Box::new(node(vec![], tail(Slot(2))).body),
                                },
                            )
                            .body,
                        ),
                    },
                ),
                9 => {
                    misses += 1;
                    return Ok(None);
                }
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(misses, 1);
    assert_eq!(graph.functions[&1].linked_targets, [2]);
    assert!(graph.functions.values().all(|f| f.calls_host));
    assert_eq!(
        graph.boundaries,
        [
            HostBoundary {
                caller: 2,
                kind: Transfer::Tail,
                target: HostTarget::Recursive(1)
            },
            HostBoundary {
                caller: 2,
                kind: Transfer::Call,
                target: HostTarget::Missing(9)
            },
            HostBoundary {
                caller: 2,
                kind: Transfer::Tail,
                target: HostTarget::Indirect
            },
            HostBoundary {
                caller: 1,
                kind: Transfer::Tail,
                target: HostTarget::Missing(9)
            },
        ]
    );
}

#[test]
fn failed_graphs_leave_the_linker_unchanged_and_dependencies_are_reusable() {
    let mut linker = Linker::default();
    let leaf = node(vec![], Exit::Return(Slot(0)));
    linker.define(3, &leaf, None).unwrap();
    let err = linker
        .link_from([1, 2], |id| match id {
            1 => Ok(Some((edge(3), None))),
            2 => Err(Error {
                path: vec![],
                operation: None,
                message: "adapter rejected input",
            }),
            _ => panic!("already linked"),
        })
        .unwrap_err();
    assert_eq!((err.0, err.1.message), (2, "adapter rejected input"));
    assert!(linker.compile(&edge(1), None).unwrap().calls_host);
    assert_eq!(linker.link_from([4], |_| Ok(None)).unwrap_err().0, 4);
    let graph = linker
        .link_from([1], |id| {
            assert_eq!(id, 1);
            Ok(Some((edge(3), None)))
        })
        .unwrap();
    assert!(graph.boundaries.is_empty());
    assert_eq!(graph.functions.len(), 1);
    assert_eq!(linker.compile(&edge(1), None).unwrap().link_depth, 2);
    assert!(linker.link_from([1], |_| panic!("duplicate root")).is_err());
}

#[test]
fn nested_tuple_calls_require_every_definition_and_forward_the_flag() {
    let call = |id: u32, next: Block| {
        node(
            vec![],
            Exit::CallMany {
                target: id.into(),
                arguments: vec![Slot(0)],
                results: vec![U32, Bool],
                next: Box::new(next),
            },
        )
    };
    let pair = || Exit::ReturnMany {
        values: vec![Slot(1), Slot(2)],
        pointer: None,
    };
    let resolve = |id| match id {
        1 => call(
            2,
            Block {
                ops: vec![Op::Select {
                    condition: Slot(2),
                    yes: 7u32.into(),
                    no: Slot(1),
                }],
                exit: Exit::Return(Slot(3)),
            },
        ),
        2 => call(3, node(vec![], pair()).body),
        3 => node(
            vec![
                Op::Binary(Add, Slot(0), 1u32.into()),
                Op::Binary(Eq, Slot(1), 0u32.into()),
            ],
            pair(),
        ),
        _ => panic!(),
    };
    let mut linker = Linker::default();
    let (id, err) = linker
        .link_from([1], |id| Ok((id != 3).then(|| (resolve(id), None))))
        .unwrap_err();
    assert_eq!(
        (id, err.message),
        (2, "tuple call requires a linked target")
    );
    let graph = linker
        .link_from([1], |id| Ok(Some((resolve(id), None))))
        .unwrap();
    assert_eq!(graph.functions[&1].link_depth, 2);
    assert!(graph.boundaries.is_empty());
    let mut src = String::new();
    for f in graph.functions.values() {
        src.push_str(&f.source);
    }
    src.push_str(
        r#"
fn main() {
    assert_eq!(sub_00000001(41), 42);
    assert_eq!(sub_00000001(u32::MAX), 7);
}"#,
    );
    common::compile_and_run("graph-tuple", &src);
}

#[test]
fn deep_guest_graph_uses_an_iterative_walk() {
    let graph = Linker::default()
        .link_from([0], |id| {
            let f = if id < 4096 {
                edge(id + 1)
            } else {
                node(vec![], Exit::Return(Slot(0)))
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(graph.functions.len(), 4097);
    assert_eq!(graph.functions[&0].link_depth, 4096);
    assert!(graph.boundaries.is_empty());
}

#[test]
fn islands_keep_shared_helpers_and_report_external_dependencies() {
    let mut linker = Linker::default();
    let leaf = node(vec![], Exit::Return(Slot(0)));
    linker.define(90, &leaf, None).unwrap();
    let graph = linker
        .link_from([50, 40, 30, 20, 10], |id| {
            let f = match id {
                10 | 20 => edge(11),
                11 | 30 => edge(90),
                40 | 50 => edge(99),
                99 => return Ok(None),
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let groups = graph.islands();
    let ids = |i: usize| groups[i].functions.keys().copied().collect::<Vec<_>>();
    assert_eq!(groups.len(), 4);
    assert_eq!(ids(0), [10, 11, 20]);
    assert_eq!(ids(1), [30]);
    for g in &groups[..2] {
        assert_eq!(g.imports, [90].into());
        assert!(g.boundaries.is_empty());
    }
    for (i, caller) in [(2, 40), (3, 50)] {
        assert_eq!(ids(i), [caller]);
        assert!(groups[i].imports.is_empty());
        assert_eq!(
            groups[i].boundaries,
            [HostBoundary {
                caller,
                kind: Transfer::Tail,
                target: HostTarget::Missing(99)
            }]
        );
    }
}

#[test]
fn each_closed_island_compiles_on_its_own_with_its_views() {
    let graph = Linker::default()
        .link_named([4, 1], |id| {
            let f = match id {
                1 => edge(2),
                2 => node(
                    vec![
                        Op::Load {
                            address: Slot(0),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(0), 4u32.into()),
                        Op::Load {
                            address: Slot(2),
                            ty: U32,
                        },
                    ],
                    Exit::Return(Slot(3)),
                ),
                4 => node(vec![], Exit::Return(Slot(0))),
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let groups = graph.islands();
    assert_eq!(groups.len(), 2);
    assert_eq!(groups[0].structs.len(), 1);
    assert!(groups[1].structs.is_empty());
    for group in groups {
        assert!(group.imports.is_empty() && group.boundaries.is_empty());
        let mut src = String::new();
        for view in group.structs {
            src.push_str(&view.source);
        }
        for f in group.functions.values() {
            src.push_str(&f.source);
        }
        let (&id, f) = group.functions.first_key_value().unwrap();
        let symbol = &f.symbol;
        if id == 1 {
            src.push_str(&format!(
                "fn main() {{ assert_eq!({symbol}(4, |a,_| Ok::<_, ()>(a)), Ok(8)); }}"
            ));
        } else {
            src.push_str(&format!("fn main() {{ assert_eq!({symbol}(4), 4); }}"));
        }
        common::compile_and_run(&format!("island-{id}"), &src);
    }
}

#[test]
fn cargo_workspace_runs_shared_calls_and_indexes_every_definition() {
    use std::{fs, process::Command};
    let mut symbols = oxidise::ir::Symbols::default();
    for (id, name) in [(2, "queue"), (3, "pool")] {
        symbols.functions.insert(id, (name.into(), "next".into()));
    }
    let mut graph = Linker::default()
        .with_symbols(symbols)
        .link_named([3, 2], |id| {
            let f = if id == 1 {
                node(
                    vec![Op::Binary(Add, Slot(0), 1u32.into())],
                    Exit::Return(Slot(1)),
                )
            } else {
                edge(1)
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-project-{}", std::process::id()));
    let stats = graph.write_project(&dir).unwrap();
    assert_eq!(
        (stats.functions, stats.crates, stats.cross_crate_calls),
        (3, 3, 2)
    );
    assert_eq!(
        graph.write_project(&dir).unwrap_err().kind(),
        std::io::ErrorKind::AlreadyExists
    );
    let read = |file: &str| fs::read_to_string(dir.join(file)).unwrap();
    assert!(read("crates/topic_queue/Cargo.toml").contains("path = \"../shared\""));
    assert!(read("crates/topic_queue/README.md").contains("../../crates/shared/src/"));
    let root = read("README.md");
    assert!(root.contains("](crates/shared/src/"));
    assert!(root.contains("| 2 | 2 |"));
    let shared = read("crates/shared/README.md");
    let (_, back_links) = shared.split_once("## Called from").unwrap();
    assert!(back_links.contains("../../crates/topic_queue/src/"));
    assert!(back_links.contains("../../crates/topic_pool/src/"));
    let index = read("index.tsv");
    assert_eq!(index.lines().count(), 4);
    for row in index.lines().skip(1) {
        let fields: Vec<_> = row.split('\t').collect();
        let symbol = fields[1].rsplit("::").next().unwrap();
        let line = fields[4].parse::<usize>().unwrap();
        assert!(
            read(fields[3])
                .lines()
                .nth(line - 1)
                .unwrap()
                .starts_with(&format!("pub fn {symbol}"))
        );
    }
    fs::create_dir(dir.join("examples")).unwrap();
    fs::write(
        dir.join("examples/check.rs"),
        r#"
fn main() {
    assert_eq!(oxidised::queue::next(41), 42);
    assert_eq!(oxidised::pool::next(u32::MAX), 0);
}"#,
    )
    .unwrap();
    assert!(
        Command::new(env!("CARGO"))
            .args(["run", "--quiet", "--offline", "--example", "check"])
            .env("CARGO_TARGET_DIR", dir.join("target"))
            .current_dir(&dir)
            .status()
            .unwrap()
            .success()
    );
    graph.functions.remove(&1);
    let broken = dir.join("incomplete");
    assert!(graph.write_project(&broken).is_err());
    assert!(!broken.exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn large_sets_of_independent_functions_roll_over_between_crates() {
    let graph = Linker::default()
        .link_from(1..=1025, |_| {
            Ok(Some((node(vec![], Exit::Return(Slot(0))), None)))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-pages-{}", std::process::id()));
    let project = graph.write_project(&dir).unwrap();
    assert_eq!((project.crates, project.functions), (2, 1025));
    let index = std::fs::read_to_string(dir.join("index.tsv")).unwrap();
    assert_eq!(index.lines().count(), 1026);
    assert!(index.lines().last().unwrap().contains("pure_00000401"));
    std::fs::remove_dir_all(dir).unwrap();
}
