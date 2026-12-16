//! Emit a standalone, non-atomic increment of a 32-bit memory location.
use oxidise::ir::{Binary, Block, Exit, Function, MEMORY_SOURCE, Op, Type, Value::Slot};

fn main() -> Result<(), oxidise::ir::Error> {
    let function = Function {
        inputs: vec![("address".into(), Type::U32)],
        body: Block {
            ops: vec![
                Op::Load {
                    address: Slot(0),
                    ty: Type::U32,
                },
                Op::Binary(Binary::Add, Slot(1), 1u32.into()),
                Op::Store {
                    address: Slot(0),
                    value: Slot(2),
                },
            ],
            exit: Exit::Return(Slot(2)),
        },
    };
    let generated = function.compile()?;
    println!("{MEMORY_SOURCE}\n{}", generated.source);
    Ok(())
}
