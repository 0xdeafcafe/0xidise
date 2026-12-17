use oxidise::ir::{
    Binary::{self, *},
    Block, Exit, Function, Linker, Op, Symbols,
    Type::U32,
    Value::{self, Slot},
};

fn load(address: impl Into<Value>) -> Op {
    Op::Load {
        address: address.into(),
        ty: U32,
    }
}

fn save(value: impl Into<Value>) -> Op {
    Op::Store {
        address: 0x4000u32.into(),
        value: value.into(),
    }
}

fn leaf(ops: Vec<Op>, value: Value) -> Function {
    Function {
        inputs: vec![("base".into(), U32)],
        body: Block {
            ops,
            exit: Exit::Return(value),
        },
    }
}

fn symbol(f: Function) -> String {
    Linker::default()
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap()
        .functions[&1]
        .symbol
        .clone()
}

#[test]
fn name_proven_data_flow_and_preserve_explicit_symbols() {
    let source = load(0x2000u32);
    let transfer = leaf(vec![source, save(Slot(1))], Slot(0));
    assert_eq!(symbol(transfer.clone()), "copy_u32_00000001");
    assert_eq!(symbol(leaf(vec![source], Slot(1))), "read_u32_00000001");
    assert_eq!(
        symbol(leaf(vec![save(Slot(0))], Slot(0))),
        "write_u32_00000001"
    );
    assert_eq!(
        symbol(leaf(vec![save(0u32)], Slot(0))),
        "clear_u32_00000001"
    );

    let mut hints = Symbols::default();
    hints
        .functions
        .insert(1, ("queue".into(), "publish".into()));
    hints.modules.insert(2, "queue".into());
    let graph = Linker::default()
        .with_symbols(hints)
        .link_named([1, 2], |_| Ok(Some((transfer.clone(), None))))
        .unwrap();
    assert_eq!(graph.functions[&1].symbol, "queue::publish");
    assert_eq!(graph.functions[&2].symbol, "queue::copy_u32_00000002");
    let raw = Linker::default()
        .link_with_views([1], |_| Ok(Some((transfer.clone(), None))))
        .unwrap();
    assert_eq!(
        graph.functions[&2]
            .source
            .replace("copy_u32_00000002", "sub_00000001"),
        raw.functions[&1].source
    );
}

#[test]
fn two_absolute_reads_must_both_feed_the_stored_float() {
    let combine = |op: Binary, rhs: Value| {
        leaf(
            vec![
                load(8u32),
                load(32u32),
                Op::Binary(op, Slot(1), rhs),
                save(Slot(3)),
            ],
            Slot(0),
        )
    };
    for (op, stem) in [
        (F32Add, "sum"),
        (F32QuietSub, "difference"),
        (F32Mul, "product"),
        (F32QuietDiv, "quotient"),
    ] {
        assert_eq!(
            symbol(combine(op, Slot(2))),
            format!("store_f32_{stem}_00000001")
        );
    }
    assert_eq!(symbol(combine(F32QuietSub, Slot(0))), "sub_00000001");
    assert_eq!(symbol(combine(Sub, Slot(2))), "sub_00000001");
}

#[test]
fn retain_anonymous_names_for_unrelated_writes_and_extra_effects() {
    let source = load(0x2000u32);
    for f in [
        leaf(vec![source, save(Slot(0))], Slot(0)),
        leaf(vec![source, Op::StoreFence, save(Slot(1))], Slot(0)),
        leaf(vec![source, save(Slot(1)), load(0x2004u32)], Slot(0)),
        leaf(
            vec![source, Op::Binary(Add, Slot(1), 1u32.into()), save(Slot(2))],
            Slot(0),
        ),
        leaf(vec![source], Slot(0)),
    ] {
        assert_eq!(symbol(f), "sub_00000001");
    }
}

#[test]
fn a_getter_can_share_the_counter_role_of_a_linked_writer() {
    let graph = Linker::default()
        .link_named([1], |id| {
            let address = Op::Binary(Add, Slot(0), 16u32.into());
            let mut f = match id {
                1 => leaf(vec![load(Slot(0))], Slot(0)),
                2 => leaf(
                    vec![
                        address,
                        load(Slot(1)),
                        Op::Binary(Sub, Slot(2), 1u32.into()),
                        Op::Store {
                            address: Slot(1),
                            value: Slot(3),
                        },
                    ],
                    Slot(0),
                ),
                3 => leaf(vec![address, load(Slot(1))], Slot(2)),
                _ => unreachable!(),
            };
            if id < 3 {
                f.body.exit = Exit::TailCall {
                    target: (id + 1).into(),
                    arguments: vec![Slot(0)],
                    pointer: None,
                };
            }
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(graph.functions[&2].symbol, "update_counter_00000002");
    assert_eq!(graph.functions[&3].symbol, "read_counter_00000003");
}
