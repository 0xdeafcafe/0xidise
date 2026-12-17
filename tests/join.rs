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
