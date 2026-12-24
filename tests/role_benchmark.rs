//! Hand-labelled IR examples, separate from the synthetic training patterns.
//! Evaluate the complete naming path, including forwarding and abstention.
use oxidise::ir::{
    Binary::*,
    Block, Exit, Function, Linker, Op,
    Type::U32,
    Value::{self, Slot},
};

fn load(v: Value) -> Op {
    Op::Load {
        address: v,
        ty: U32,
    }
}
fn tail(to: Value, v: Value) -> Exit {
    Exit::TailCall {
        target: to,
        arguments: vec![v],
        pointer: None,
    }
}
fn node(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("base".into(), U32)],
        body: Block { ops, exit },
    }
}
fn branch(i: usize) -> Exit {
    Exit::Branch {
        condition: Slot(i),
        yes: Box::new(Block::returning(1u32.into())),
        no: Box::new(Block::returning(0u32.into())),
    }
}

// The first word comes from an unrelated address. Its usage changes by case.
// Forwarded cases consume the same word through two intervening tail calls.
fn case(kind: &str, forwarded: bool) -> String {
    let v = Slot(if forwarded { 0 } else { 1 });
    let next = if forwarded { 1 } else { 2 };
    let mut ops = if forwarded {
        vec![]
    } else {
        vec![load(0x4100u32.into())]
    };
    let mut expr = |op, k: u32| ops.push(Op::Binary(op, v, k.into()));
    let exit = match kind {
        "deref" => {
            ops.push(load(v));
            Exit::Return(Slot(next))
        }
        "displaced" => {
            expr(Add, 52);
            ops.push(load(Slot(next)));
            Exit::Return(Slot(next + 1))
        }
        "offset_arg" | "numeric_arg" | "ambiguous_arg" => {
            expr(Add, 24);
            tail(4u32.into(), Slot(next))
        }
        "aligned_arg" => {
            expr(And, 0xfffffff0);
            tail(4u32.into(), Slot(next))
        }
        "element_arg" => {
            expr(Mul, 12);
            ops.push(Op::Binary(Add, Slot(next), 0x4800u32.into()));
            tail(4u32.into(), Slot(next + 1))
        }
        "scaled" => {
            expr(Mul, 20);
            ops.push(Op::Binary(Add, Slot(next), 0x3800u32.into()));
            ops.push(load(Slot(next + 1)));
            Exit::Return(Slot(next + 2))
        }
        "aligned" => {
            expr(And, 0xfffffff8);
            ops.push(load(Slot(next)));
            Exit::Return(Slot(next + 1))
        }
        "bit" => {
            expr(And, 0x400);
            Exit::Return(Slot(next))
        }
        "bits" => {
            expr(And, 0x240);
            ops.push(Op::Binary(Ne, Slot(next), 0u32.into()));
            branch(next + 1)
        }
        "shift" => {
            ops.push(Op::Binary(Shr, 0x1234u32.into(), v));
            Exit::Return(Slot(next))
        }
        "dispatch" => tail(v, 17u32.into()),
        "bound" => {
            ops.push(load(0x2400u32.into()));
            ops.push(Op::Binary(Ult, Slot(next), v));
            branch(next + 1)
        }
        "one_check" => {
            expr(Eq, 77);
            branch(next)
        }
        "plain_math" => {
            expr(Mul, 17);
            Exit::Return(Slot(next))
        }
        "other_store" | "writeback" => {
            expr(Add, 1);
            ops.push(Op::Store {
                address: if kind == "writeback" {
                    0x4100u32.into()
                } else {
                    0x4200u32.into()
                },
                value: Slot(next),
            });
            Exit::Return(Slot(next))
        }
        "mixed" => {
            ops.push(load(v));
            ops.push(Op::Binary(Shr, Slot(next), v));
            Exit::Return(Slot(next + 1))
        }
        "low_byte" => {
            expr(And, 255);
            Exit::Return(Slot(next))
        }
        _ => unreachable!(),
    };
    let leaf = node(ops, exit);
    let g = Linker::default()
        .link_named([1], |id| {
            Ok(Some((
                match id {
                    1 if forwarded => {
                        node(vec![load(0x4100u32.into())], tail(2u32.into(), Slot(1)))
                    }
                    2 => node(vec![], tail(3u32.into(), Slot(0))),
                    // The computed argument only becomes an address here.
                    4 => match kind {
                        "numeric_arg" => node(
                            vec![Op::Binary(Shr, 0x1300u32.into(), Slot(0))],
                            Exit::Return(Slot(1)),
                        ),
                        "ambiguous_arg" => node(
                            vec![load(Slot(0)), Op::Binary(Shr, Slot(1), Slot(0))],
                            Exit::Return(Slot(2)),
                        ),
                        _ => node(vec![load(Slot(0))], Exit::Return(Slot(1))),
                    },
                    _ => leaf.clone(),
                },
                None,
            )))
        })
        .unwrap();
    let src = &g.functions[&1].source;
    let binding = src
        .lines()
        .find(|line| line.contains("0x4100_u32, 4"))
        .unwrap();
    binding.split_whitespace().nth(1).unwrap().to_string()
}

#[test]
fn role_benchmark() {
    let mut total = 0;
    let mut exact = 0;
    let mut wrong = 0;
    for (kind, label) in [
        ("deref", "pointer"),
        ("displaced", "pointer"),
        ("aligned", "pointer"),
        ("scaled", "index"),
        ("offset_arg", "pointer"),
        ("aligned_arg", "pointer"),
        ("element_arg", "index"),
        ("numeric_arg", "word"),
        ("ambiguous_arg", "word"),
        ("bit", "flags"),
        ("bits", "flags"),
        ("shift", "shift"),
        ("dispatch", "callback"),
        ("bound", "limit"),
        ("writeback", "counter"),
        ("one_check", "word"),
        ("plain_math", "word"),
        ("other_store", "word"),
        ("mixed", "word"),
        ("low_byte", "word"),
    ] {
        for forwarded in [false, true] {
            if forwarded && kind == "writeback" {
                continue;
            }
            let actual = case(kind, forwarded);
            total += 1;
            exact += usize::from(actual == label);
            wrong += usize::from(actual != label && actual != "word");
            println!("{kind} forwarded={forwarded} expected={label} got={actual}");
        }
    }
    println!("Role benchmark {exact}/{total}, {wrong} incorrect suggestions");
    assert_eq!((exact, total, wrong), (39, 39, 0));
}

#[test]
fn structural_roles_follow_operands_and_preserve_legacy_output() {
    use oxidise::ir::{StringIndex, Unary};
    let emit = |ops: Vec<Op>, result, structure| {
        let mut linker = Linker::default();
        if structure {
            linker = linker.with_structural_recovery(&StringIndex::default());
        }
        let f = node(ops, Exit::Return(Slot(result)));
        linker
            .link_named([1], |_| Ok(Some((f.clone(), None))))
            .unwrap()
            .functions[&1]
            .source
            .clone()
    };
    let root = vec![load(0x4100u32.into()), Op::Unary(Unary::F32Sqrt, Slot(1))];
    let legacy = emit(root.clone(), 2, false);
    assert!(!legacy.contains("let float_bits"), "{legacy}");
    let src = emit(root, 2, true);
    assert!(src.contains("let float_bits ="), "{src}");
    let mut copy = vec![
        load(0x4100u32.into()),
        load(0x4200u32.into()),
        load(Slot(1)),
        Op::Store {
            address: Slot(2),
            value: Slot(3),
        },
    ];
    let src = emit(copy.clone(), 3, true);
    assert!(
        src.contains("let source =") && src.contains("let destination ="),
        "{src}"
    );
    copy.push(load(Slot(2)));
    copy.push(Op::Store {
        address: Slot(1),
        value: Slot(4),
    });
    let src = emit(copy, 4, true);
    assert!(
        !src.contains("let source =") && !src.contains("let destination ="),
        "{src}"
    );
}
