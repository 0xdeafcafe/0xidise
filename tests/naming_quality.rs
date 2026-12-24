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

#[test]
fn compound_float_stores_require_all_three_sources() {
    let store = |inner, outer, third| {
        leaf(
            vec![
                load(4u32),
                load(8u32),
                Op::Binary(inner, Slot(1), Slot(2)),
                load(12u32),
                Op::Binary(outer, third, Slot(3)),
                save(Slot(5)),
            ],
            Slot(0),
        )
    };
    for (inner, outer, name) in [
        (F32QuietSub, F32Mul, "scaled_difference"),
        (F32Add, F32QuietMul, "scaled_sum"),
        (F32QuietMul, F32QuietAdd, "product_plus_term"),
        (F32Mul, F32QuietMul, "product"),
        (F32QuietMul, F32Sub, "term_minus_product"),
    ] {
        assert_eq!(
            symbol(store(inner, outer, Slot(4))),
            format!("store_f32_{name}_00000001")
        );
        assert_eq!(symbol(store(inner, outer, Slot(1))), "sub_00000001");
    }
    assert_eq!(symbol(store(Sub, F32QuietMul, Slot(4))), "sub_00000001");
    let mut reversed = store(F32QuietMul, F32Sub, Slot(4));
    reversed.body.ops[4] = Op::Binary(F32Sub, Slot(3), Slot(4));
    assert_eq!(symbol(reversed), "store_f32_product_minus_term_00000001");

    let mut shuffled = store(F32QuietMul, F32QuietMul, Slot(4));
    shuffled.body.ops[2] = Op::Binary(F32QuietMul, Slot(2), Slot(1));
    let graph = Linker::default()
        .link_named([1], |_| Ok(Some((shuffled.clone(), None))))
        .unwrap();
    let source = &graph.functions[&1].source;
    assert!(source.find("let factor_b =").unwrap() < source.find("let factor_a =").unwrap());
    assert!(
        source.contains("Float32::mul(factor_c, Float32::mul(factor_a, factor_b))"),
        "{source}"
    );
}

fn vector_difference(extended: bool, flip_y: bool) -> Function {
    use oxidise::ir::Unary::*;
    let mut ops = Vec::new();
    let mut emit = |op| {
        let v = Slot(3 + ops.len());
        ops.push(op);
        v
    };
    let mut stores = Vec::new();
    for axis in [2u32, 0, 1] {
        let j = (axis + 1) % 3;
        let k = (axis + 2) % 3;
        let address = emit(Op::Binary(Add, Slot(0), (axis * 4).into()));
        let mut multiply = |left: u32, right: u32| {
            let lhs = emit(Op::Binary(Add, Slot(1), (left * 4).into()));
            let rhs = emit(Op::Binary(Add, Slot(2), (right * 4).into()));
            let a = emit(load(lhs));
            let b = emit(load(rhs));
            if extended {
                let x = emit(Op::Unary(F32ToF80, a));
                let x = emit(Op::Unary(F80Quiet, x));
                let y = emit(Op::Unary(F32ToF80, b));
                emit(Op::Binary(F80Mul, x, y))
            } else {
                emit(Op::Binary(F32QuietMul, b, a))
            }
        };
        let mut a = multiply(j, k);
        let mut b = multiply(k, j);
        if axis == 1 && flip_y {
            std::mem::swap(&mut a, &mut b);
        }
        let value = if extended {
            let difference = emit(Op::Binary(F80ReverseSub, b, a));
            emit(Op::Unary(F80ToF32, difference))
        } else {
            emit(Op::Binary(F32QuietSub, a, b))
        };
        stores.push(Op::Store { address, value });
    }
    ops.extend(stores);
    Function {
        inputs: vec![("out".into(), U32), ("a".into(), U32), ("b".into(), U32)],
        body: Block {
            ops,
            exit: Exit::Return(Slot(0)),
        },
    }
}

#[test]
fn cross_product_requires_all_axes_in_the_same_orientation() {
    for extended in [false, true] {
        let f = vector_difference(extended, false);
        let graph = Linker::default()
            .link_named([1], |_| Ok(Some((f.clone(), None))))
            .unwrap();
        let code = &graph.functions[&1];
        assert_eq!(code.symbol, "cross_product_00000001");
        assert!(code.source.contains("let lhs_y = "), "{}", code.source);
        assert!(code.source.contains("let rhs_z = "), "{}", code.source);
        if extended {
            assert!(code.source.contains("let product = "), "{}", code.source);
            assert_eq!(code.source.matches(".reverse_minus(").count(), 3);
            assert_eq!(code.source.matches(".to_f32()").count(), 3);
        }
        assert_eq!(
            symbol(vector_difference(extended, true)),
            "write_fields_00000001"
        );
        let mut extra = f;
        extra.body.ops.push(load(12u32));
        assert_ne!(symbol(extra), "cross_product_00000001");
    }
}

fn stack_leaf(ops: Vec<Op>, value: Value) -> oxidise::ir::RustFunction {
    let mut f = leaf(ops, value);
    f.body.exit = Exit::ReturnWithStack {
        value,
        pointer: Slot(0),
    };
    let stack = oxidise::ir::StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    Linker::default()
        .link_named([1], |_| Ok(Some((f.clone(), Some(stack)))))
        .unwrap()
        .functions
        .remove(&1)
        .unwrap()
}

#[test]
fn name_output_pointers_from_actual_accesses_and_require_a_complete_transfer() {
    let compile = |mut ops: Vec<Op>, result| {
        let mut args = vec![
            Op::Binary(Add, Slot(0), 4u32.into()),
            load(Slot(1)),
            Op::Binary(Add, Slot(0), 8u32.into()),
            load(Slot(3)),
        ];
        args.append(&mut ops);
        stack_leaf(args, result)
    };
    let copy = Op::Store {
        address: Slot(2),
        value: Slot(6),
    };
    let transfer = [Op::Binary(Add, Slot(4), 12u32.into()), load(Slot(5)), copy];
    let named = compile(transfer.to_vec(), Slot(2));
    assert_eq!(named.symbol, "copy_u32_00000001");
    assert!(
        named
            .source
            .contains("let source = memory.read(arg_2_addr, 4)?"),
        "{}",
        named.source
    );
    assert!(
        named
            .source
            .contains("let destination = memory.read(arg_1_addr, 4)?"),
        "{}",
        named.source
    );
    assert!(named.source.contains("Ok(destination)"));
    let scalar = compile(
        vec![Op::Store {
            address: Slot(2),
            value: Slot(4),
        }],
        Slot(2),
    );
    assert_eq!(scalar.symbol, "write_u32_00000001");
    assert!(!scalar.source.contains("let source ="));
    let returns_source = compile(transfer.to_vec(), Slot(4));
    assert_eq!(returns_source.symbol, "copy_u32_00000001");
    assert!(returns_source.source.contains("Ok(source)"));
    assert_eq!(compile(transfer.to_vec(), Slot(0)).symbol, "sub_00000001");
    let mut extra = transfer.to_vec();
    extra.insert(2, load(4u32));
    assert_eq!(compile(extra, Slot(2)).symbol, "sub_00000001");
    let both = compile(
        vec![
            load(Slot(2)),
            Op::Store {
                address: Slot(2),
                value: Slot(5),
            },
        ],
        Slot(2),
    );
    assert!(both.source.contains("let pointer ="));
    assert_eq!(both.symbol, "sub_00000001");
    assert!(!both.source.contains("let source ="));
    for (op, mask) in [
        (And, !3u32),
        (And, !2u32),
        (And, 255u32),
        (Xor, 1u32),
        (Or, 2u32),
    ] {
        let masked = compile(
            vec![Op::Binary(op, Slot(2), mask.into()), load(Slot(5)), copy],
            Slot(2),
        );
        assert!(masked.source.contains("let pointer ="));
        assert!(!masked.source.contains("let destination ="));
        assert_eq!(masked.symbol, "sub_00000001");
    }
}

#[test]
fn name_a_pointer_getter_only_when_it_returns_the_second_load() {
    let compile = |value| {
        stack_leaf(
            vec![
                Op::Binary(Add, Slot(0), 4u32.into()),
                load(Slot(1)),
                Op::Binary(Add, Slot(2), 8u32.into()),
                load(Slot(3)),
            ],
            value,
        )
    };
    let getter = compile(Slot(4));
    assert_eq!(getter.symbol, "read_u32_00000001");
    assert!(
        getter.source.contains("read(source.wrapping_add(8), 4)"),
        "{}",
        getter.source
    );
    assert_eq!(compile(Slot(2)).symbol, "sub_00000001");
}

#[test]
fn trivial_return_names_require_the_entire_leaf_to_be_pure() {
    assert_eq!(symbol(leaf(vec![], Slot(0))), "return_input_00000001");
    assert_eq!(symbol(leaf(vec![], 0u32.into())), "return_zero_00000001");
    assert_eq!(
        symbol(leaf(vec![], 0x4100u32.into())),
        "return_constant_00000001"
    );
    assert_eq!(
        symbol(leaf(vec![Op::Binary(And, Slot(0), 255u32.into())], Slot(1))),
        "mask_u32_00000001"
    );
    for op in [load(Slot(0)), Op::StoreFence] {
        assert_eq!(symbol(leaf(vec![op], Slot(0))), "sub_00000001");
    }
}

#[test]
fn name_direct_and_indirect_reads_only_when_the_result_and_base_match() {
    let displaced = Op::Binary(Add, Slot(0), 12u32.into());
    assert_eq!(
        symbol(leaf(vec![displaced, load(Slot(1))], Slot(2))),
        "read_u32_00000001"
    );
    let pair = vec![
        load(Slot(0)),
        Op::Binary(Add, Slot(1), 4u32.into()),
        load(Slot(2)),
    ];
    assert_eq!(
        symbol(leaf(pair.clone(), Slot(3))),
        "read_indirect_u32_00000001"
    );
    assert!(!symbol(leaf(pair, Slot(1))).contains("read_indirect"));
    assert!(!symbol(leaf(vec![load(Slot(0)), load(32u32)], Slot(2))).contains("read_indirect"));
    assert_eq!(
        symbol(leaf(
            vec![
                displaced,
                Op::Store {
                    address: Slot(1),
                    value: 7u32.into()
                }
            ],
            Slot(0)
        )),
        "write_u32_00000001"
    );
}
