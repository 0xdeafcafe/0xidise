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
fn acyclic_boundaries_and_colliding_names_follow_call_order() {
    let symbols = oxidise::ir::Symbols {
        names: [(2, "sample".into()), (3, "sample".into())].into(),
        ..Default::default()
    };
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named([1], |id| {
            let f = match id {
                1 => node(
                    vec![Op::Binary(Eq, Slot(0), 0u32.into())],
                    Exit::Branch {
                        condition: Slot(1),
                        yes: Box::new(edge(3).body),
                        no: Box::new(edge(2).body),
                    },
                ),
                2 => edge(8),
                3 => edge(9),
                _ => return Ok(None),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(graph.functions[&3].symbol, "sample");
    assert_eq!(graph.functions[&2].symbol, "sample_00000002");
    let callers: Vec<_> = graph.boundaries.iter().map(|edge| edge.caller).collect();
    assert_eq!(callers, [3, 2]);
}

#[test]
fn recursion_keeps_only_indirect_and_missing_calls_on_the_host() {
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
    assert_eq!(graph.functions[&2].linked_targets, [1]);
    assert!(graph.functions.values().all(|f| f.calls_host));
    assert_eq!(
        graph.boundaries,
        [
            HostBoundary {
                caller: 1,
                kind: Transfer::Tail,
                target: HostTarget::Missing(9)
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
        ]
    );
}

#[test]
fn recursive_readers_share_the_same_callback() {
    let graph = Linker::default()
        .link_from([1], |id| {
            let f = match id {
                1 => node(
                    vec![Op::Binary(Eq, Slot(0), 0u32.into())],
                    Exit::Branch {
                        condition: Slot(1),
                        yes: Box::new(Block {
                            ops: vec![Op::Load {
                                address: 16u32.into(),
                                ty: U32,
                            }],
                            exit: Exit::Return(Slot(2)),
                        }),
                        no: Box::new(Block {
                            ops: vec![Op::Binary(oxidise::ir::Binary::Sub, Slot(0), 1u32.into())],
                            exit: Exit::TailCall {
                                arguments: vec![Slot(2)],
                                target: 2u32.into(),
                                pointer: None,
                            },
                        }),
                    },
                ),
                2 => edge(1),
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert!(graph.boundaries.is_empty());
    assert!(
        graph
            .functions
            .values()
            .all(|f| f.reads_memory && !f.calls_host)
    );
    common::compile_and_run(
        "recursive-read",
        &(graph.source()
            + r#"
fn main() {
    let mut reads = 0;
    let mut reader = |address, width| {
        assert_eq!((address, width), (16, 4));
        reads += 1;
        Ok::<_, ()>(42)
    };
    assert_eq!(sub_00000002(5, &mut reader), Ok(42));
    assert_eq!(reads, 1);
}
"#),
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
fn a_topic_spread_over_crates_keeps_one_name() {
    use std::{fs, process::Command};
    let mut symbols = oxidise::ir::Symbols::default();
    for (id, topic, name) in [
        (1, "queue", "push"),
        (2, "queue", "next"),
        (3, "pool", "take"),
        (4, "pool", "give"),
    ] {
        let name = (topic.into(), name.into());
        symbols.functions.insert(id, name);
    }
    // push calls give and take calls next, so the topics need each other.
    let mut graph = Linker::default()
        .with_symbols(symbols)
        .link_named([1, 2, 3, 4], |id| {
            let f = match id {
                1 => edge(4),
                3 => edge(2),
                _ => node(
                    vec![Op::Binary(Add, Slot(0), id.into())],
                    Exit::Return(Slot(1)),
                ),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let write = |graph: &oxidise::ir::LinkedGraph, name: &str| {
        let dir = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
        {
            let index = oxidise::ir::StringIndex::default();
            (graph.write_project_with_index(&dir, &index).unwrap(), dir)
        }
    };
    let (whole, dir) = write(&graph, "topics-whole");
    assert_eq!(whole.crates, 1);
    fs::remove_dir_all(dir).unwrap();

    let lines = |id: u32| graph.functions[&id].source.lines().count();
    graph.crate_lines = Some((1..=4).map(lines).sum::<usize>() - 1);
    let (cut, dir) = write(&graph, "topics-cut");
    assert_eq!((cut.crates, cut.functions), (2, 4));
    let parts = fs::read_to_string(dir.join("crate-parts.tsv")).unwrap();
    assert_eq!(parts.lines().count(), 2, "{parts}");
    fs::create_dir(dir.join("examples")).unwrap();
    fs::write(
        dir.join("examples/check.rs"),
        r#"
fn main() {
    assert_eq!(oxidised::queue::push(40), 44);
    assert_eq!(oxidised::queue::next(40), 42);
    assert_eq!(oxidised::pool::take(40), 42);
    assert_eq!(oxidised::pool::give(40), 44);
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
    assert_eq!(oxidise::ir::check_project(&dir).unwrap().functions, 4);
    let root = fs::read_to_string(dir.join("src/lib.rs")).unwrap();
    let (before, _) = root.split_once("pub mod ").unwrap();
    fs::write(dir.join("src/lib.rs"), before).unwrap();
    assert!(oxidise::ir::check_project(&dir).is_err());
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

#[test]
fn packaging_only_merges_the_modules_in_a_dependency_cycle() {
    use oxidise::ir::{StringIndex, Symbols};
    use std::{fs, process::Command};
    // No function recurses. Folding by namespace introduces the two-way edge
    // between codec and stream, but leaves device and player independent.
    let mut symbols = Symbols::default();
    for (id, module, name) in [
        (1, "player", "tick"),
        (2, "codec", "decode"),
        (3, "stream", "fetch"),
        (4, "codec", "finish"),
        (5, "device", "write"),
    ] {
        symbols.functions.insert(id, (module.into(), name.into()));
    }
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named([1], |id| {
            let f = if id == 5 {
                node(
                    vec![Op::Binary(Add, Slot(0), 1u32.into())],
                    Exit::Return(Slot(1)),
                )
            } else {
                edge(id + 1)
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-domains-{}", std::process::id()));
    let project = graph
        .write_project_with_index(&dir, &StringIndex::default())
        .unwrap();
    assert_eq!((project.crates, project.cross_crate_calls), (3, 2));
    let read = |file: &str| fs::read_to_string(dir.join(file)).unwrap();
    let deps = read("dependencies.tsv");
    assert!(
        deps.contains("group_codec_stream\ttopic_codec\t2\t"),
        "{deps}"
    );
    assert!(
        deps.contains("group_codec_stream\ttopic_stream\t1\t"),
        "{deps}"
    );
    assert!(read("crates/topic_player/Cargo.toml").contains("../group_codec_stream"));
    assert!(read("crates/group_codec_stream/Cargo.toml").contains("../topic_device"));
    assert!(!read("crates/topic_device/Cargo.toml").contains("group_codec_stream"));
    fs::create_dir(dir.join("examples")).unwrap();
    fs::write(
        dir.join("examples/check.rs"),
        "fn main(){ assert_eq!(oxidised::player::tick(41),42); }",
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
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn private_views_live_with_their_domain_and_document_offsets() {
    use oxidise::ir::{StringIndex, Symbols};
    use std::fs;
    let mut symbols = Symbols::default();
    symbols.modules.insert(10, "audio_buffer".into());
    let index = StringIndex::default();
    let graph = Linker::default()
        .with_symbols(symbols)
        .with_structural_recovery(&index)
        .link_named([10], |_| {
            Ok(Some((
                node(
                    vec![
                        Op::Load {
                            address: Slot(0),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(0), 12u32.into()),
                        Op::Load {
                            address: Slot(2),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(1), Slot(3)),
                    ],
                    Exit::Return(Slot(4)),
                ),
                None,
            )))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-domain-view-{}", std::process::id()));
    graph.write_project_with_index(&dir, &index).unwrap();
    let read =
        |file: &str| fs::read_to_string(dir.join("crates/topic_audio_buffer").join(file)).unwrap();
    assert!(read("src/views/audio_buffer.rs").contains("struct AudioBufferFields"));
    assert!(read("src/modules/audio_buffer.rs").contains("AudioBufferFields("));
    let fields = fs::read_to_string(dir.join("view_fields.tsv")).unwrap();
    assert_eq!(fields.lines().count(), 3);
    assert!(fields.contains("AudioBufferFields\t0xc\t"));
    assert!(fields.contains("\tread_only\t0000000a\t\ttopic_audio_buffer\t\t1\t"));
    let map = read("memory.md");
    assert!(map.contains("| Readers | Writers |"));
    assert!(
        map.contains("src/views/audio_buffer.rs")
            && map.contains("`0xc`")
            && map.contains("audio_buffer::"),
        "{map}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unnamed_helpers_above_and_below_a_domain_do_not_force_a_cycle() {
    use oxidise::ir::{StringIndex, Symbols};
    use std::fs;

    // Two unnamed stretches in one connected component. Both midpoints are
    // beyond the one-hop placement hint. Pooling them would swallow codec.
    let mut symbols = Symbols::default();
    for (id, module) in [(1, "player"), (6, "codec"), (11, "device")] {
        symbols.functions.insert(id, (module.into(), "run".into()));
    }
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named([1], |id| {
            let f = if id == 11 {
                node(vec![], Exit::Return(Slot(0)))
            } else {
                edge(id + 1)
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-layers-{}", std::process::id()));
    let result = graph
        .write_project_with_index(&dir, &StringIndex::default())
        .unwrap();
    assert_eq!((result.crates, result.cross_crate_calls), (5, 4));
    let index = fs::read_to_string(dir.join("index.tsv")).unwrap();
    let owners = index
        .lines()
        .skip(1)
        .map(|row| row.split('\t').nth(2).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(owners[0], "topic_player");
    assert_eq!(owners[5], "topic_codec");
    assert_eq!(owners[10], "topic_device");
    assert_eq!(owners[2], owners[3]);
    assert_eq!(owners[7], owners[8]);
    assert_ne!(owners[2], owners[7]);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn state_clusters_keep_writers_inside_and_index_both_call_boundaries() {
    use oxidise::ir::{StringIndex, Symbols};
    use std::fs;
    let run = |case: &str, names: &[(u32, &str)], index: &StringIndex| {
        let mut symbols = Symbols::default();
        for &(id, module) in names {
            symbols
                .functions
                .insert(id, (module.into(), format!("step_{id}")));
        }
        let graph = Linker::default()
            .with_symbols(symbols)
            .link_named([1], |id| {
                Ok(Some((
                    if id == 6 {
                        node(vec![], Exit::Return(Slot(0)))
                    } else {
                        edge(id + 1)
                    },
                    None,
                )))
            })
            .unwrap();
        let dir = std::env::temp_dir().join(format!("oxidise-state-{case}-{}", std::process::id()));
        graph.write_project_with_index(&dir, index).unwrap();
        let clusters = fs::read_to_string(dir.join("clusters.tsv")).unwrap();
        let ownership = fs::read_to_string(dir.join("ownership.tsv")).unwrap();
        if case == "direct" {
            let home = dir.join("crates/state_00005000");
            assert!(home.join("src/sections/state_writers.rs").exists());
            assert!(home.join("src/sections/state_readers.rs").exists());
            let readme = fs::read_to_string(home.join("README.md")).unwrap();
            assert!(
                readme.contains("## Called from") && readme.contains("state.md"),
                "{readme}"
            );
        }
        fs::remove_dir_all(dir).unwrap();
        (clusters, ownership)
    };
    let mut index = StringIndex::default();
    index.global_access(2, 0x5000, true);
    index.global_access(3, 0x5000, false);
    index.global_access(6, 0x5000, false); // an unrelated reader
    let (clusters, map) = run("direct", &[], &index);
    assert_eq!(
        clusters.lines().nth(1),
        Some(
            "00000002\t\tstate_00005000\t00000002,00000003\t00000002\t00005000\t00000001\t00000004"
        )
    );
    assert!(
        map.contains("00005000\tone_writer_crate\t00000002\t00000003,00000006\tstate_00005000\t"),
        "{map}"
    );
    let (named, _) = run("domain", &[(2, "audio")], &index);
    assert!(named.contains("\taudio\ttopic_audio\t"), "{named}");
    let (conflict, _) = run("conflict", &[(2, "audio"), (3, "storage")], &index);
    assert_eq!(conflict.lines().count(), 1);
    let mut excluded = index.clone();
    excluded.exclude_from_grouping(3);
    assert_eq!(run("excluded", &[], &excluded).0.lines().count(), 1);
    let mut missed = index.clone();
    missed.global_access(42, 0x5000, true);
    let (unknown, map) = run("unresolved", &[], &missed);
    assert_eq!(unknown.lines().count(), 1);
    assert!(map.contains("00005000\tunknown\t"));
    index.global_access(6, 0x5000, true);
    assert_eq!(run("outside-writer", &[], &index).0.lines().count(), 1);
}
#[test]
fn the_export_checks_same_signature_miswires_and_repeated_calls() {
    use oxidise::ir::check_project;
    use std::fs;
    let mut graph = Linker::default()
        .link_from([1, 2, 3], |id| {
            let f = match id {
                1 => node(
                    vec![],
                    Exit::Call {
                        target: 2u32.into(),
                        arguments: vec![Slot(0)],
                        next: Box::new(edge(2).body),
                    },
                ),
                _ => node(
                    vec![Op::Binary(Add, Slot(0), id.into())],
                    Exit::Return(Slot(1)),
                ),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-wiring-{}", std::process::id()));
    graph.write_project(&dir).unwrap();
    let check = check_project(&dir).unwrap();
    assert_eq!((check.functions, check.calls), (3, 2));
    let index = fs::read_to_string(dir.join("index.tsv")).unwrap();
    let path = dir.join(index.lines().nth(1).unwrap().split('\t').nth(3).unwrap());
    let source = fs::read_to_string(&path).unwrap();
    let actual = format!("self::{}", graph.functions[&2].symbol);
    let wrong = format!("self::{}", graph.functions[&3].symbol);
    let edited = source.replacen(&actual, &wrong, 1);
    assert_ne!(source, edited);
    fs::write(&path, edited).unwrap();
    assert!(
        check_project(&dir)
            .unwrap_err()
            .to_string()
            .contains("wiring mismatch at 00000001")
    );
    fs::write(&path, &source).unwrap();
    // Even when a second export is internally consistent, comparing by
    // guest address must catch a call that moved to another definition.
    let caller = graph.functions.get_mut(&1).unwrap();
    caller.source = caller.source.replacen(&actual, &wrong, 1);
    caller.linked_targets[0] = 3;
    let other = dir.join("retargeted");
    graph.write_project(&other).unwrap();
    let changed = check_project(&other).unwrap();
    let diagnostic = changed.compare(&check).unwrap_err().to_string();
    assert!(diagnostic.contains("direct calls changed at 00000001 to 00000002 (2 -> 1)"));
    assert!(diagnostic.contains("direct calls changed at 00000001 to 00000003 (0 -> 1)"));
    assert!(check.compare(&check).is_ok());
    graph.functions.get_mut(&1).unwrap().linked_targets.pop();
    let broken = dir.join("broken");
    assert!(graph.write_project(&broken).is_err());
    assert!(!broken.exists());
    fs::remove_dir_all(dir).unwrap();
}

/// Both arms end in the same call. It is written once, listed once and linked.
#[test]
fn a_call_that_two_arms_end_in_is_listed_once() {
    let store = |value: u32| Op::Store {
        address: Slot(0),
        value: value.into(),
    };
    let ending = |ops: Vec<Op>| Block {
        ops,
        exit: tail(2u32),
    };
    let build = |mut linker: Linker| {
        linker
            .link_from([1], |id| {
                let f = match id {
                    1 => node(
                        vec![Op::Binary(Eq, Slot(0), 7u32.into())],
                        Exit::Branch {
                            condition: Slot(1),
                            yes: Box::new(ending(vec![store(1)])),
                            no: Box::new(ending(vec![store(2), store(3)])),
                        },
                    ),
                    _ => node(
                        vec![store(4), Op::Binary(Add, Slot(0), 1u32.into())],
                        Exit::Return(Slot(1)),
                    ),
                };
                Ok(Some((f, None)))
            })
            .unwrap()
    };
    let plain = build(Linker::default());
    assert_eq!(plain.functions[&1].linked_targets, [2, 2]);
    let graph = build(Linker::default().with_early_exits());
    let f = &graph.functions[&1];
    assert_eq!(f.linked_targets, [2], "{}", f.source);
    assert_eq!(f.source.matches("::sub_").count(), 1, "{}", f.source);
    let dir = std::env::temp_dir().join(format!("oxidise-one-call-{}", std::process::id()));
    graph.write_project(&dir).unwrap();
    assert_eq!(oxidise::ir::check_project(&dir).unwrap().functions, 2);
    std::fs::remove_dir_all(dir).unwrap();
}
