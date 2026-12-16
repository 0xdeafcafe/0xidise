//! Emit two standalone Rust functions. A three-word machine context becomes
//! a one-word interface on both sides of the call.
use oxidise::ir::{Binary::Add, Block, Exit, Function, Linker, Op, Type::U32, Value::Slot};
use std::collections::BTreeMap;

fn main() {
    let inputs = vec![
        ("scratch".into(), U32),
        ("value".into(), U32),
        ("status".into(), U32),
    ];
    let increment = Function {
        inputs: inputs.clone(),
        body: Block {
            ops: vec![Op::Binary(Add, Slot(1), 1u32.into())],
            exit: Exit::Return(Slot(3)),
        },
    };
    let caller = Function {
        inputs,
        body: Block {
            ops: vec![],
            exit: Exit::Call {
                target: 0x20u32.into(),
                arguments: vec![Slot(0), Slot(1), Slot(2)],
                next: Box::new(Block::returning(Slot(3))),
            },
        },
    };
    let batch = BTreeMap::from([(0x10, (caller, None)), (0x20, (increment, None))]);
    let functions = Linker::default().define_all(&batch).unwrap();
    for function in functions.values() {
        assert_eq!(function.used_inputs, [1]);
        assert!(!function.calls_host);
        println!("{}", function.source);
    }
    println!("fn main() {{ assert_eq!(sub_00000010(41), 42); }}");
}
