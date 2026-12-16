//! Emit two linked functions, including a field update and a pointer load.
//! Pass --plain to see the same graph with naming disabled.
use oxidise::ir::{
    Binary::Add, Block, Exit, Function, Linker, MEMORY_SOURCE, Op, Type::U32, Value::Slot,
};

fn main() {
    let resolve = |address| {
        let body = match address {
            0x10 => Block {
                ops: vec![
                    Op::Binary(Add, Slot(0), 12u32.into()),
                    Op::Load {
                        address: Slot(1),
                        ty: U32,
                    },
                    Op::Binary(Add, Slot(2), 1u32.into()),
                    Op::Store {
                        address: Slot(1),
                        value: Slot(3),
                    },
                ],
                exit: Exit::TailCall {
                    target: 0x20u32.into(),
                    arguments: vec![Slot(0)],
                    pointer: None,
                },
            },
            0x20 => Block {
                ops: vec![
                    Op::Load {
                        address: Slot(0),
                        ty: U32,
                    },
                    Op::Load {
                        address: Slot(1),
                        ty: U32,
                    },
                ],
                exit: Exit::Return(Slot(2)),
            },
            _ => return Ok(None),
        };
        Ok(Some((
            Function {
                inputs: vec![("record".into(), U32)],
                body,
            },
            None,
        )))
    };
    let mut linker = Linker::default();
    let graph = if std::env::args().any(|a| a == "--plain") {
        linker.link_with_views([0x10], resolve)
    } else {
        linker.link_named([0x10], resolve)
    }
    .unwrap();
    println!("{MEMORY_SOURCE}");
    for view in &graph.structs {
        println!("{}", view.source);
    }
    for f in graph.functions.values() {
        println!("{}", f.source);
    }
    let entry = &graph.functions[&0x10].symbol;
    println!(
        "{CHECKS}\nfn main() {{\n    let mut bus = Bus {{ count: u32::MAX, fail_last: false }};\n    assert_eq!({entry}(100, &mut bus), Ok(42));\n    assert_eq!(bus.count, 0);\n    bus.fail_last = true;\n    assert_eq!({entry}(100, &mut bus), Err(()));\n    assert_eq!(bus.count, 1);\n}}"
    );
}

const CHECKS: &str = r#"
struct Bus { count: u32, fail_last: bool }
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        match (a, w) {
            (100, 4) => Ok(200),
            (112, 4) => Ok(self.count),
            (200, 4) if !self.fail_last => Ok(42),
            _ => Err(()),
        }
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), ()> {
        if (a, w) != (112, 4) { return Err(()); }
        self.count = value;
        Ok(())
    }
}"#;
