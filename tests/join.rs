mod common;
use oxidise::ir::{
    Binary::{Add, Eq, Sub},
    Block, Exit, Function, MEMORY_SOURCE, Op,
    Type::{Bool, U32},
    Value::{self, Slot},
};

fn arm(ops: Vec<Op>, values: Vec<Value>) -> Box<Block> {
    Box::new(Block {
        ops,
        exit: Exit::Yield(values),
    })
}

fn read(address: u32) -> Op {
    Op::Load {
        address: address.into(),
        ty: U32,
    }
}

#[test]
fn unused_yields_keep_loads_but_drop_pure_inputs_and_share_the_next_read() {
    let code = Function {
        inputs: vec![("take".into(), Bool), ("unused".into(), U32)],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Slot(0),
                yes: arm(vec![read(4), read(8)], vec![Slot(2), Slot(3), Slot(1)]),
                no: arm(vec![read(12)], vec![0u32.into(), Slot(2), Slot(1)]),
                next: Box::new(Block {
                    ops: vec![read(40), Op::Binary(Add, Slot(3), Slot(5))],
                    exit: Exit::Return(Slot(6)),
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert_eq!(code.used_inputs, [0]);
    assert_eq!(
        code.source.matches("read(40u32, 4)").count(),
        1,
        "{}",
        code.source
    );
    assert!(!code.source.contains("let ("));
    common::compile_and_run(
        "join-reads",
        &(code.source
            + r#"
fn main() {
    for (take, path, result) in [(true, vec![4,8,40], 48), (false, vec![12,40], 52)] {
        for stop in 0..=path.len() {
            let mut trace = Vec::new();
            let got = candidate(take, |address, width| {
                assert_eq!(width, 4);
                trace.push(address);
                if trace.len() == stop {Err(stop)} else {Ok(address)}
            });
            assert_eq!(got, if stop == 0 {Ok(result)} else {Err(stop)});
            assert_eq!(trace, path[..if stop == 0 {path.len()} else {stop}]);
        }
    }
}
"#),
    );
}

#[test]
fn no_result_join_preserves_a_one_sided_store_and_its_fault() {
    let code = Function {
        inputs: vec![("skip".into(), Bool)],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Slot(0),
                yes: arm(vec![], vec![]),
                no: arm(
                    vec![Op::Store {
                        address: 16u32.into(),
                        value: 42u32.into(),
                    }],
                    vec![],
                ),
                next: Box::new(Block {
                    ops: vec![read(16)],
                    exit: Exit::Return(Slot(1)),
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert!(code.source.contains("if !skip"), "{}", code.source);
    assert!(!code.source.contains("else"));
    common::compile_and_run(
        "join-store",
        &(MEMORY_SOURCE.to_string()
            + &code.source
            + r#"
struct Bus { value: u32, stop: bool }
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        assert_eq!((a,w), (16,4));
        assert!(!self.stop);
        Ok(self.value)
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), ()> {
        assert_eq!((a,w,value), (16,4,42));
        if self.stop {return Err(())}
        self.value = value;
        Ok(())
    }
}
fn main() {
    let mut bus = Bus { value: 9, stop: false };
    assert_eq!(candidate(true, &mut bus), Ok(9));
    bus.stop = true;
    assert_eq!(candidate(false, &mut bus), Err(()));
    bus.stop = false;
    assert_eq!(candidate(false, &mut bus), Ok(42));
}
"#),
    );
}

#[test]
fn tuple_joins_in_a_loop_update_all_parameters_together() {
    // Loop slots 2 and 3 hold the count and total. Both arms update both.
    let step = |amount: u32| {
        arm(
            vec![
                Op::Binary(Sub, Slot(2), 1u32.into()),
                Op::Binary(Add, Slot(3), amount.into()),
            ],
            vec![Slot(6), Slot(7)],
        )
    };
    let code = Function {
        inputs: vec![("selected".into(), Bool), ("count".into(), U32)],
        body: Block {
            ops: vec![],
            exit: Exit::Loop {
                initial: vec![Slot(1), 0u32.into()],
                body: Box::new(Block {
                    ops: vec![Op::Binary(Eq, Slot(2), 0u32.into())],
                    exit: Exit::Branch {
                        condition: Slot(4),
                        yes: Box::new(Block::returning(Slot(3))),
                        no: Box::new(Block {
                            ops: vec![Op::Binary(Eq, Slot(0), Value::Literal(Bool, 1))],
                            exit: Exit::Join {
                                condition: Slot(5),
                                yes: step(3),
                                no: step(7),
                                next: Box::new(Block {
                                    ops: vec![],
                                    exit: Exit::Continue(vec![Slot(6), Slot(7)]),
                                }),
                            },
                        }),
                    },
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert!(
        code.source.contains("while ") && code.source.contains("let ("),
        "{}",
        code.source
    );
    common::compile_and_run(
        "join-loop",
        &(code.source
            + r#"
fn main() {
    for count in 0..32 {
        assert_eq!(candidate(true, count), count * 3);
        assert_eq!(candidate(false, count), count * 7);
    }
}
"#),
    );
}

#[test]
fn a_dead_join_drops_its_condition_without_renumbering_later_values() {
    let code = Function {
        inputs: vec![("unused".into(), U32)],
        body: Block {
            ops: vec![Op::Binary(Eq, Slot(0), 0u32.into())],
            exit: Exit::Join {
                condition: Slot(1),
                yes: arm(vec![Op::Binary(Add, Slot(0), 1u32.into())], vec![Slot(2)]),
                no: arm(vec![], vec![0u32.into()]),
                next: Box::new(Block {
                    ops: vec![read(12)],
                    exit: Exit::Return(Slot(3)),
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert!(code.used_inputs.is_empty(), "{}", code.source);
    assert!(!code.source.contains("if "));
    common::compile_and_run(
        "join-dead",
        &(code.source
            + r#"
fn main() {
    assert_eq!(candidate(|address,width| {
        assert_eq!((address,width), (12,4));
        Ok::<u32,()>(77)
    }), Ok(77));
}
"#),
    );
}

#[test]
fn nested_arm_forwards_only_live_values_and_keeps_faults_local() {
    let code = Function {
        inputs: vec![
            ("outer".into(), Bool),
            ("inner".into(), Bool),
            ("selected".into(), U32),
            ("unused".into(), U32),
        ],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Slot(0),
                yes: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Join {
                        condition: Slot(1),
                        yes: arm(vec![read(4), read(8)], vec![Slot(3), Slot(5)]),
                        no: arm(vec![read(12)], vec![Slot(3), Slot(4)]),
                        next: arm(vec![], vec![Slot(4), Slot(5)]),
                    },
                }),
                no: arm(vec![], vec![Slot(3), Slot(2)]),
                next: Box::new(Block {
                    ops: vec![read(16), Op::Binary(Add, Slot(5), Slot(6))],
                    exit: Exit::Return(Slot(7)),
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert_eq!(code.used_inputs, [0, 1, 2], "{}", code.source);
    assert_eq!(code.source.matches(" = if ").count(), 1, "{}", code.source);
    assert_eq!(code.source.matches("read(16u32, 4)").count(), 1);
    common::compile_and_run(
        "join-nested",
        &(code.source
            + r#"
fn main() {
    for (outer, inner, path, value) in [
        (false, true, vec![16], 115),
        (true, false, vec![12,16], 28),
        (true, true, vec![4,8,16], 24),
    ] {
        for stop in 0..=path.len() {
            let mut seen = Vec::new();
            let result = candidate(outer, inner, 99, |addr, width| {
                assert_eq!(width, 4);
                seen.push(addr);
                if seen.len() == stop {Err(stop)} else {Ok(addr)}
            });
            assert_eq!(result, if stop == 0 {Ok(value)} else {Err(stop)});
            assert_eq!(seen, path[..if stop == 0 {path.len()} else {stop}]);
        }
    }
}
"#),
    );
}

#[test]
fn nested_arm_reorders_and_repeats_results_without_shadowing_a_live_input() {
    let code = Function {
        inputs: vec![
            ("outer".into(), Bool),
            ("inner".into(), Bool),
            ("selected".into(), U32),
        ],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Slot(0),
                yes: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Join {
                        condition: Slot(1),
                        yes: arm(vec![], vec![8u32.into(), 7u32.into()]),
                        no: arm(vec![], vec![Slot(2), 3u32.into()]),
                        next: arm(vec![], vec![Slot(4), Slot(3), Slot(3)]),
                    },
                }),
                no: arm(vec![], vec![2u32.into(), 4u32.into(), 6u32.into()]),
                next: Box::new(Block {
                    ops: vec![],
                    exit: Exit::ReturnMany {
                        values: vec![Slot(3), Slot(4), Slot(5), Slot(2)],
                        pointer: None,
                    },
                }),
            },
        },
    }
    .compile()
    .unwrap();
    common::compile_and_run(
        "join-permuted",
        &(code.source
            + r#"
fn main() {
    assert_eq!(candidate(true, true, 42), (7,8,8,42));
    assert_eq!(candidate(true, false, 42), (3,42,42,42));
    assert_eq!(candidate(false, false, 42), (2,4,6,42));
}
"#),
    );
}

#[test]
fn a_nested_dead_result_only_keeps_the_conditions_that_guard_a_read() {
    for effect in [true, false] {
        let code = Function {
            inputs: vec![("outer".into(), Bool), ("inner".into(), Bool)],
            body: Block {
                ops: vec![],
                exit: Exit::Join {
                    condition: Slot(0),
                    yes: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Join {
                            condition: Slot(1),
                            yes: arm(
                                if effect { vec![read(8)] } else { vec![] },
                                vec![1u32.into()],
                            ),
                            no: arm(vec![], vec![2u32.into()]),
                            next: arm(vec![], vec![Slot(2)]),
                        },
                    }),
                    no: arm(vec![], vec![3u32.into()]),
                    next: Box::new(Block::returning(4u32.into())),
                },
            },
        }
        .compile()
        .unwrap();
        if effect {
            assert_eq!(code.used_inputs, [0, 1]);
            common::compile_and_run(
                "join-nested-effect",
                &(code.source
                    + r#"
fn main() {
    for (outer, inner) in [(false,true), (true,false), (true,true)] {
        let result = candidate(outer, inner, |addr,width| {
            assert_eq!((addr,width), (8,4));
            Err(1)
        });
        assert_eq!(result, if outer && inner {Err(1)} else {Ok(4)});
    }
}
"#),
            );
        } else {
            assert!(code.used_inputs.is_empty(), "{}", code.source);
            assert!(!code.source.contains("if "));
            common::compile_and_run(
                "join-nested-dead",
                &(code.source + "fn main(){ assert_eq!(candidate(),4); }"),
            );
        }
    }
}

#[test]
fn constant_joins_splice_only_live_effects_and_renumber_the_continuation() {
    for take in [false, true] {
        let f = Function {
            inputs: vec![("base".into(), U32)],
            body: Block {
                ops: vec![read(12)],
                exit: Exit::Join {
                    condition: Value::Literal(Bool, take as u64),
                    yes: arm(vec![read(16), read(20), read(24)], vec![Slot(4), Slot(2)]),
                    no: arm(vec![read(32)], vec![Slot(2), Slot(0)]),
                    next: Box::new(Block {
                        ops: vec![
                            read(48),
                            Op::Binary(Sub, Slot(2), Slot(3)),
                            Op::Binary(Add, Slot(4), Slot(5)),
                        ],
                        exit: Exit::Return(Slot(6)),
                    }),
                },
            },
        }
        .compile()
        .unwrap();
        assert!(!f.source.contains("if "), "{}", f.source);
        let (arg, trace, result) = if take {
            ("", "12,16,20,24,48", 56)
        } else {
            ("1,", "12,32,48", 79)
        };
        common::compile_and_run(
            "constant-join",
            &format!(
                r#"{}
fn main(){{
    let path=[{trace}];
    for stop in 0..=path.len() {{
        let mut seen=Vec::new();
        let value=candidate({arg}|a,_|{{seen.push(a);if seen.len()==stop{{Err(a)}}else{{Ok(a)}}}});
        assert_eq!(value,if stop==0{{Ok({result})}}else{{Err(path[stop-1])}});
        assert_eq!(seen, path[..if stop==0{{path.len()}}else{{stop}}]);
    }}
}}"#,
                f.source
            ),
        );
    }
}

#[test]
fn known_outer_arm_keeps_the_inner_choice_and_rebases_a_loop_after_it() {
    let code = Function {
        inputs: vec![("take".into(), Bool)],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Value::Literal(Bool, 0),
                yes: arm(vec![read(99)], vec![Slot(1)]),
                no: Box::new(Block {
                    ops: vec![read(4)],
                    exit: Exit::Join {
                        condition: Slot(0),
                        yes: arm(vec![read(8)], vec![Slot(2), Slot(1)]),
                        no: arm(vec![read(12)], vec![Slot(1), Slot(2)]),
                        next: arm(vec![Op::Binary(Add, Slot(2), Slot(3))], vec![Slot(4)]),
                    },
                }),
                next: Box::new(Block {
                    ops: vec![read(16)],
                    exit: Exit::Loop {
                        initial: vec![Slot(1)],
                        body: Box::new(Block {
                            ops: vec![Op::Binary(Add, Slot(3), Slot(2))],
                            exit: Exit::Return(Slot(4)),
                        }),
                    },
                }),
            },
        },
    }
    .compile()
    .unwrap();
    assert!(
        !code.source.contains("99u32") && !code.source.contains("if false"),
        "{}",
        code.source
    );
    common::compile_and_run(
        "join-constant-nested",
        &(code.source
            + r#"
fn main(){
    for (take,path,want) in [(true,[4,8,16],28),(false,[4,12,16],32)] {
        let mut reads=vec![];
        assert_eq!(candidate(take,|a,_|{reads.push(a);Ok::<_,()>(a)}),Ok(want));
        assert_eq!(reads,path);
    }
}"#),
    );
}

#[test]
fn splicing_two_deep_join_chains_never_exceeds_the_validation_limit() {
    let chain = |mut tail: Box<Block>| {
        for _ in 0..33 {
            tail = Box::new(Block {
                ops: vec![],
                exit: Exit::Join {
                    condition: Slot(0),
                    yes: arm(vec![read(4)], vec![]),
                    no: arm(vec![], vec![]),
                    next: tail,
                },
            });
        }
        tail
    };
    let code = Function {
        inputs: vec![("take".into(), Bool)],
        body: Block {
            ops: vec![],
            exit: Exit::Join {
                condition: Value::Literal(Bool, 1),
                yes: chain(arm(vec![], vec![])),
                no: arm(vec![], vec![]),
                next: chain(Box::new(Block::returning(7u32.into()))),
            },
        },
    }
    .compile()
    .unwrap();
    assert_eq!(code.source.matches("read(4u32, 4)").count(), 66);
}
