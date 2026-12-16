//! Recover a fixed stack slot and the first stack argument. A write through
//! another pointer may alias the slot, so the final load stays observable.
use oxidise::ir::{
    Binary::{Add, Sub},
    Block, Exit, Function, MEMORY_SOURCE, Op, StackLayout,
    Type::U32,
    Value::Slot,
};

fn main() -> Result<(), oxidise::ir::Error> {
    let layout = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    let function = Function {
        inputs: vec![("sp".into(), U32), ("destination".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(0), 8u32.into()), // slot 2, adjusted pointer
                Op::Binary(Add, Slot(2), 4u32.into()), // slot 3, local address
                Op::Binary(Add, Slot(2), 12u32.into()), // slot 4, argument address
                Op::Load {
                    address: Slot(4),
                    ty: U32,
                },
                Op::Store {
                    address: Slot(3),
                    value: Slot(5),
                },
                Op::Store {
                    address: Slot(1),
                    value: 0u32.into(),
                },
                Op::Load {
                    address: Slot(3),
                    ty: U32,
                },
                Op::Binary(Add, Slot(2), 8u32.into()), // slot 7, restored pointer
            ],
            exit: Exit::ReturnWithStack {
                value: Slot(6),
                pointer: Slot(7),
            },
        },
    };
    let generated = function.compile_with_stack(layout)?;
    println!("{MEMORY_SOURCE}\n{}", generated.source);
    Ok(())
}
