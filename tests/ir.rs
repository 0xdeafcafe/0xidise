mod common;

use oxidise::ir::{
    Binary::*,
    Block,
    Cast::*,
    Exit, Function, Op,
    Type::*,
    Unary::*,
    Value::{self, Literal, Slot},
};

fn function(ops: Vec<Op>, result: Value) -> Function {
    Function {
        inputs: vec![("address".into(), U32), ("enabled".into(), Bool)],
        body: Block {
            ops,
            exit: Exit::Return(result),
        },
    }
}

#[test]
fn rejects_ill_typed_or_out_of_scope_values_even_when_unused() {
    for op in [
        Op::Binary(Add, Slot(0), Slot(2)),
        Op::Binary(Add, Slot(0), Slot(1)),
        Op::Binary(Shl, Slot(1), Slot(0)),
        Op::Load {
            address: Slot(1),
            ty: U8,
        },
        Op::Load {
            address: Slot(0),
            ty: U64,
        },
        Op::Cast(SignExtend, Slot(0), U16),
        Op::Unary(Not, Literal(U8, 256)),
        Op::Select {
            condition: Slot(0),
            yes: Slot(0),
            no: Slot(0),
        },
    ] {
        assert_eq!(
            function(vec![op], Slot(0)).compile().unwrap_err().operation,
            Some(0)
        );
    }
    let mut f = function(vec![], Slot(0));
    f.body.exit = Exit::Branch {
        condition: Slot(1),
        yes: Box::new(Block {
            ops: vec![Op::Unary(Not, Slot(0))],
            exit: Exit::Return(Slot(2)),
        }),
        no: Box::new(Block::returning(Slot(2))),
    };
    assert_eq!(f.compile().unwrap_err().path, [false]);
    if let Exit::Branch { no, .. } = &mut f.body.exit {
        no.exit = Exit::Return(Slot(1));
    }
    assert!(f.compile().unwrap_err().message.contains("return types"));
}

#[test]
fn rejects_source_in_input_names() {
    for name in [
        "",
        "fn",
        "read",
        "true",
        "a: u8) {} //",
        "enabled",
        "gen",
        "x\nlet",
    ] {
        let mut f = function(vec![], Slot(0));
        f.inputs[0].0 = name.into();
        assert!(f.compile().is_err(), "{name}");
    }
}

#[test]
fn removes_only_dead_pure_operations() {
    let f = function(
        vec![
            Op::Binary(Xor, Slot(1), Slot(1)),
            Op::Load {
                address: Slot(0),
                ty: U16,
            },
        ],
        0u32.into(),
    );
    let code = f.compile().unwrap();
    assert_eq!(code.used_inputs, [0]);
    assert!(code.reads_memory && code.source.contains("read(address, 2)?"));
    assert!(!code.source.contains("enabled"));
}

#[test]
fn folds_shifted_literals_in_the_width_of_the_selected_word() {
    let mut src = String::new();
    for (name, op, n) in [("left", Shl, 3), ("right", Shr, 4), ("lost", Shl, 7)] {
        let f = function(
            vec![
                Op::Select {
                    condition: Slot(1),
                    yes: Literal(U8, 0x81),
                    no: Literal(U8, 0x53),
                },
                Op::Binary(op, Slot(2), Literal(U64, n)),
            ],
            Slot(3),
        );
        let code = f.compile().unwrap();
        assert!(!code.source.contains("<<") && !code.source.contains(">>"));
        src.push_str(&code.source.replace("candidate", name));
    }
    src.push_str(
        r#"
fn main() {
    assert_eq!((left(true), left(false)), (8, 0x98));
    assert_eq!((right(true), right(false)), (8, 5));
    assert_eq!(lost(), 128);
}
"#,
    );
    common::compile_and_run("shifted-literals", &src);
}

#[test]
fn simplifies_only_after_checking_both_arms() {
    let mut f = function(vec![Op::Binary(Xor, Slot(1), Slot(1))], 0u32.into());
    f.body.exit = Exit::Branch {
        condition: Slot(2),
        yes: Box::new(Block {
            ops: vec![Op::Load {
                address: Slot(1),
                ty: U32,
            }],
            exit: Exit::Return(Slot(3)),
        }),
        no: Box::new(Block {
            ops: vec![Op::Binary(Add, Slot(0), 1u32.into())],
            exit: Exit::Return(Slot(3)),
        }),
    };
    assert_eq!(f.compile().unwrap_err().path, [true]);
    if let Exit::Branch { yes, .. } = &mut f.body.exit {
        yes.ops[0] = Op::Load {
            address: Slot(0),
            ty: U32,
        };
    }
    let code = f.compile().unwrap();
    assert!(!code.reads_memory);
    assert_eq!(code.used_inputs, [0]);
    assert!(code.source.contains("address.wrapping_add(1)"));
    assert!(!code.source.contains("if "));
}

#[test]
fn never_coalesces_reads_or_returns_before_a_later_read() {
    let read = Op::Load {
        address: Slot(0),
        ty: U32,
    };
    for result in [Slot(2), Slot(3), Slot(4)] {
        let code = function(vec![read, read, Op::Binary(Xor, Slot(2), Slot(3))], result)
            .compile()
            .unwrap();
        assert_eq!(code.source.matches("read(address, 4)").count(), 2);
        if result == Slot(2) {
            assert!(
                code.source
                    .ends_with("let _ = read(address, 4)?;\n    Ok(word)\n}")
            );
        } else if result == Slot(3) {
            assert!(code.source.ends_with("    read(address, 4)\n}"));
        } else {
            assert!(code.source.contains("word ^ word_2"));
        }
    }
}

#[test]
fn keeps_the_mask_when_only_some_low_bits_are_cleared() {
    let f = function(
        vec![
            Op::Binary(And, Slot(0), 0xffff_ff80u32.into()),
            Op::Cast(ZeroExtend, Slot(1), U32),
            Op::Binary(Or, Slot(2), Slot(3)),
            Op::Cast(Truncate, Slot(4), U8),
        ],
        Slot(5),
    );
    let code = f.compile().unwrap();
    assert_eq!(code.used_inputs, [0, 1]);
    assert!(code.source.contains("0xffffff80"));
}

#[test]
fn identical_sibling_expressions_use_branch_local_values() {
    let arm = |n: u32| {
        Box::new(Block {
            ops: vec![
                Op::Binary(Add, Slot(0), n.into()),
                Op::Binary(Mul, Slot(2), 3u32.into()),
            ],
            exit: Exit::Return(Slot(3)),
        })
    };
    let mut f = function(vec![], Slot(0));
    f.body.exit = Exit::Branch {
        condition: Slot(1),
        yes: arm(1),
        no: arm(2),
    };
    let code = f.compile().unwrap();
    assert_eq!(code.source.matches("wrapping_mul").count(), 2);
    assert!(code.source.contains("wrapping_add(1)"));
    assert!(code.source.contains("wrapping_add(2)"));
}

// Compile exactly what the public API emits. The driver uses its own
// arithmetic, checks lazy reads and injects a fault at the second read.
#[test]
fn compiled_rust_matches_typed_reference() {
    let mut f = function(
        vec![Op::Load {
            address: Slot(0),
            ty: U8,
        }],
        Slot(2),
    );
    f.body.exit = Exit::Branch {
        condition: Slot(1),
        yes: Box::new(Block {
            ops: vec![
                Op::Load {
                    address: Slot(0),
                    ty: U8,
                },
                Op::Binary(Add, Slot(2), Slot(3)),
                Op::Cast(SignExtend, Slot(4), U32),
            ],
            exit: Exit::Return(Slot(5)),
        }),
        no: Box::new(Block {
            ops: vec![Op::Cast(ZeroExtend, Slot(2), U32)],
            exit: Exit::Return(Slot(3)),
        }),
    };
    let mut src = f.compile().unwrap().source;
    let inputs = vec![("value".to_owned(), U8), ("count".to_owned(), U64)];
    for (name, op) in [
        ("left", Shl),
        ("right", Shr),
        ("signed", Sar),
        ("rotate", RotateLeft),
    ] {
        let f = Function {
            inputs: inputs.clone(),
            body: Block {
                ops: vec![Op::Binary(op, Slot(0), Slot(1))],
                exit: Exit::Return(Slot(2)),
            },
        };
        src.push_str(&f.compile().unwrap().source.replacen("candidate", name, 1));
    }
    let pair = |ops: Vec<Op>| {
        Function {
            inputs: vec![("x".into(), U8), ("y".into(), U8)],
            body: Block {
                exit: Exit::Return(Slot(ops.len() + 1)),
                ops,
            },
        }
        .compile()
        .unwrap()
        .source
    };
    let compare = pair(vec![
        Op::Binary(Sub, Slot(0), Slot(1)),
        Op::Binary(Eq, Slot(2), Literal(U8, 0)),
        Op::Unary(Not, Slot(3)),
    ]);
    assert!(compare.contains("x != y"));
    src.push_str(&compare.replace("candidate", "different"));
    let mut flags = vec![
        Op::Binary(Sub, Slot(0), Slot(1)), // 2 = difference
        Op::Binary(Xor, Slot(0), Slot(1)),
        Op::Binary(Xor, Slot(0), Slot(2)),
        Op::Binary(And, Slot(3), Slot(4)),
        Op::Binary(Shr, Slot(2), Literal(U8, 7)),
        Op::Cast(Truncate, Slot(6), Bool),
        Op::Binary(Shr, Slot(5), Literal(U8, 7)),
        Op::Cast(Truncate, Slot(8), Bool),
        Op::Binary(Xor, Slot(7), Slot(9)),
    ];
    let less = pair(flags.clone());
    assert!(less.contains("(x as i8) < (y as i8)"));
    src.push_str(&less.replace("candidate", "signed_less"));
    flags.push(Op::Binary(Eq, Slot(2), Literal(U8, 0)));
    flags.push(Op::Binary(Or, Slot(10), Slot(11)));
    let le = pair(flags.clone());
    assert!(le.contains("(x as i8) <= (y as i8)"));
    src.push_str(&le.replace("candidate", "signed_le"));
    // A similar-looking overflow calculation with the wrong operand must
    // keep the original bit operations, including the sign of the difference.
    flags[2] = Op::Binary(Xor, Slot(1), Slot(2));
    flags.truncate(9);
    let near_miss = pair(flags);
    assert!(near_miss.contains("wrapping_sub"));
    src.push_str(&near_miss.replace("candidate", "other_flags"));
    for (name, op, n) in [("below", Slt, 128), ("above", Sle, 255)] {
        let code = function(
            vec![
                Op::Cast(Truncate, Slot(0), U8),
                Op::Binary(op, Literal(U8, n), Slot(2)),
            ],
            Slot(3),
        )
        .compile()
        .unwrap()
        .source;
        src.push_str(&code.replace("candidate", name));
    }
    let narrow = pair(vec![
        Op::Cast(SignExtend, Slot(0), U64),
        Op::Cast(ZeroExtend, Slot(1), U64),
        Op::Binary(Mul, Slot(2), Slot(3)),
        Op::Cast(Truncate, Slot(4), U8),
    ]);
    assert!(narrow.contains("x.wrapping_mul(y)"));
    src.push_str(&narrow.replace("candidate", "product"));
    let low = pair(vec![
        Op::Cast(SignExtend, Slot(0), U32),
        Op::Binary(And, Slot(2), 0xffff_ff00u32.into()),
        Op::Cast(ZeroExtend, Slot(1), U32),
        Op::Binary(Or, Slot(3), Slot(4)),
        Op::Cast(Truncate, Slot(5), U8),
        Op::Cast(Truncate, Slot(5), U8),
        Op::Binary(And, Slot(6), Slot(7)),
    ]);
    assert!(low.contains("candidate(y: u8) -> u8 {\n    y\n}"));
    src.push_str(&low.replace("candidate", "low_byte"));
    src.push_str(r#"
fn main(){
    for x in 0..=u8::MAX {
        for n in [0u64,1,7,8,9,63,64,1<<32,u64::MAX] {
            assert_eq!(left(x,n),if n<8 {x<<n} else {0});
            assert_eq!(right(x,n),if n<8 {x>>n} else {0});
            assert_eq!(signed(x,n),((x as i8)>>n.min(7)) as u8);
            assert_eq!(rotate(x,n),x.rotate_left((n%8) as u32));
        }
        let mut n=0;
        assert_eq!(candidate(7,false,|a,w|{assert_eq!((a,w),(7,1)); n+=1;Ok::<_,u8>(x.into())}),Ok(u32::from(x)));
        assert_eq!(n,1);
        assert_eq!(candidate(7,true,|_,_|{n+=1;if n==3 {Err(77)}else{Ok(0)}}),Err(77));
        for y in 0..=u8::MAX {
            let d=x.wrapping_sub(y);
            let sign=d>>7;
            let overflow=((x^y)&(x^d))>>7;
            assert_eq!(signed_less(x,y),sign^overflow!=0);
            assert_eq!(signed_le(x,y),sign^overflow!=0 || d==0);
            assert_eq!(other_flags(x,y),sign^(((x^y)&(y^d))>>7)!=0);
            assert_eq!(below(u32::from(x)),i8::MIN < x as i8);
            assert_eq!(above(u32::from(x)),-1 <= x as i8);
            assert_eq!(different(x,y),x.wrapping_sub(y)!=0);
            assert_eq!(product(x,y),((x as i8 as i32)*i32::from(y)) as u8);
            assert_eq!(low_byte(y),(((x as i8 as u32)&0xffffff00)|u32::from(y)) as u8);
            let mut values=[x,y].into_iter();
            let result=candidate(7,true,|a,w|{assert_eq!((a,w),(7,1));Ok::<_,u8>(u32::from(values.next().unwrap()))});
            assert_eq!(result,Ok(x.wrapping_add(y) as i8 as u32));
            assert_eq!(values.len(),0);
        }
    }
}
"#);
    common::compile_and_run("ir", &src);
}
