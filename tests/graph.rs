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
