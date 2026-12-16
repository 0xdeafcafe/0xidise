//! Start at one guest address. The resolver supplies a definition only
//! when a reachable call site needs it.
use oxidise::ir::{Binary::Add, Block, Exit, Function, Linker, Op, Type::U32, Value::Slot};

fn lift(address: u32) -> Option<Function> {
    let body = match address {
        0x10 => Block {
            ops: vec![],
            exit: Exit::Call {
                target: 0x20u32.into(),
                arguments: vec![Slot(0)],
                next: Box::new(Block {
                    ops: vec![Op::Binary(Add, Slot(1), 1u32.into())],
                    exit: Exit::Return(Slot(2)),
                }),
            },
        },
        0x20 => Block {
            ops: vec![Op::Binary(Add, Slot(0), 4u32.into())],
            exit: Exit::TailCall {
                target: 0x30u32.into(),
                arguments: vec![Slot(1)],
                pointer: None,
            },
        },
        0x30 => Block {
            ops: vec![Op::Load {
                address: Slot(0),
                ty: U32,
            }],
            exit: Exit::Return(Slot(1)),
        },
        _ => return None,
    };
    Some(Function {
        inputs: vec![("address".into(), U32)],
        body,
    })
}

fn main() {
    let graph = Linker::default()
        .link_from([0x10], |id| Ok(lift(id).map(|f| (f, None))))
        .unwrap();
    assert!(graph.boundaries.is_empty());
    assert_eq!(graph.functions[&0x10].link_depth, 2);
    for f in graph.functions.values() {
        println!("{}", f.source);
    }
    println!("{CHECKS}");
}

const CHECKS: &str = r#"
fn main() {
    assert_eq!(sub_00000010(12, |address, width| {
        assert_eq!((address, width), (16, 4));
        Ok::<_, u32>(41)
    }), Ok(42));
    assert_eq!(sub_00000010(12, |_, _| Err(7)), Err(7));
}"#;
