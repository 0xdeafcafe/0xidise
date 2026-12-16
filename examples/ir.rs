//! Emit a conditional, fallible read without a game or lifter dependency.
use oxidise::ir::{Block, Exit, Function, Op, Type, Unary, Value};

fn main() -> Result<(), oxidise::ir::Error> {
    use Value::{Literal, Slot};
    let function = Function {
        inputs: vec![("base".into(), Type::U32), ("enabled".into(), Type::Bool)],
        body: Block {
            ops: vec![],
            exit: Exit::Branch {
                condition: Slot(1),
                yes: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(0),
                            ty: Type::U16,
                        },
                        Op::Unary(Unary::SwapBytes, Slot(2)),
                    ],
                    exit: Exit::Return(Slot(3)),
                }),
                no: Box::new(Block::returning(Literal(Type::U16, 0))),
            },
        },
    };
    print!("{}", function.compile()?.source);
    Ok(())
}
