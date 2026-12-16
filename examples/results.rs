//! Emit an addition helper returning both the low word and the carry flag.
//! Its caller uses the flag to saturate on overflow.
use oxidise::ir::{
    Binary::{Add, Ult},
    Block, Exit, Function, Linker, Op,
    Type::{Bool, U32},
    Value::Slot,
};
use std::collections::BTreeMap;

fn main() {
    let inputs = vec![("left".into(), U32), ("right".into(), U32)];
    let add = Function {
        inputs: inputs.clone(),
        body: Block {
            ops: vec![
                Op::Binary(Add, Slot(0), Slot(1)),
                Op::Binary(Ult, Slot(2), Slot(0)),
            ],
            exit: Exit::ReturnMany {
                values: vec![Slot(2), Slot(3)],
                pointer: None,
            },
        },
    };
    let saturate = Function {
        inputs,
        body: Block {
            ops: vec![],
            exit: Exit::CallMany {
                target: 0x20u32.into(),
                arguments: vec![Slot(0), Slot(1)],
                results: vec![U32, Bool],
                next: Box::new(Block {
                    ops: vec![Op::Select {
                        condition: Slot(3), // carry
                        yes: u32::MAX.into(),
                        no: Slot(2), // low word
                    }],
                    exit: Exit::Return(Slot(4)),
                }),
            },
        },
    };
    let batch = BTreeMap::from([(0x10, (saturate, None)), (0x20, (add, None))]);
    for function in Linker::default().define_all(&batch).unwrap().values() {
        println!("{}", function.source);
    }
    println!("{CHECKS}");
}

const CHECKS: &str = r#"
fn main() {
    for x in [0u32, 1, 41, u32::MAX - 1, u32::MAX] {
        for y in [0u32, 1, 2, u32::MAX] {
            assert_eq!(sub_00000020(x, y), x.overflowing_add(y));
            assert_eq!(sub_00000010(x, y), x.saturating_add(y));
        }
    }
}"#;
