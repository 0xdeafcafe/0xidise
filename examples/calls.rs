//! Emit a standalone program with a direct call and an indirect tail transfer.
use oxidise::ir::{Block, Exit, Function, HOST_SOURCE, MEMORY_SOURCE, Type::U32, Value::Slot};

fn main() -> Result<(), oxidise::ir::Error> {
    let function = Function {
        inputs: vec![("value".into(), U32), ("destination".into(), U32)],
        body: Block {
            ops: vec![],
            exit: Exit::Call {
                target: 1u32.into(),
                arguments: vec![Slot(0)],
                next: Box::new(Block {
                    ops: vec![],
                    exit: Exit::TailCall {
                        target: Slot(1),
                        arguments: vec![Slot(2)], // result of the direct call
                        pointer: None,
                    },
                }),
            },
        },
    };
    println!(
        "{MEMORY_SOURCE}\n{HOST_SOURCE}\n{}",
        function.compile()?.source
    );
    println!("{}", DEMO);
    Ok(())
}

const DEMO: &str = r#"
struct Services;

impl Memory for Services {
    type Error = &'static str;

    fn read(&mut self, _: u32, _: u8) -> Result<u32, Self::Error> {
        Err("unmapped read")
    }

    fn write(&mut self, _: u32, _: u8, _: u32) -> Result<(), Self::Error> {
        Err("unmapped write")
    }
}

impl Host for Services {
    fn dispatch(&mut self, kind: Transfer, target: u32, args: &[u32]) -> Result<u32, Self::Error> {
        match (kind, target, args) {
            (Transfer::Call, 1, [x]) => Ok(x.wrapping_add(1)),
            (Transfer::Tail, 2, [x]) => Ok(x.swap_bytes()),
            _ => Err("unsupported transfer"),
        }
    }
}

fn main() {
    assert_eq!(candidate(41, 2, &mut Services), Ok(42u32.swap_bytes()));
    assert_eq!(candidate(41, 3, &mut Services), Err("unsupported transfer"));
}
"#;
