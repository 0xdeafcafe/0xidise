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
            let mut values=[x,y].into_iter();
            let result=candidate(7,true,|a,w|{assert_eq!((a,w),(7,1));Ok::<_,u8>(u32::from(values.next().unwrap()))});
            assert_eq!(result,Ok(x.wrapping_add(y) as i8 as u32));
            assert_eq!(values.len(),0);
        }
    }
}
"#);
    let dir = std::env::temp_dir().join(format!("oxidise-ir-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let exe = dir.join("check");
    let file = dir.join("check.rs");
    std::fs::write(&file, src).unwrap();
    let status =
        std::process::Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .arg("--edition=2024")
            .arg(&file)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap();
    assert!(status.success());
    assert!(std::process::Command::new(&exe).status().unwrap().success());
    std::fs::remove_file(file).unwrap();
    std::fs::remove_file(exe).unwrap();
    std::fs::remove_dir(dir).unwrap();
}
