//! Two functions access different fields of the same guest record.
use oxidise::ir::{
    Binary::Add,
    Block, Exit, Function, Linker, MEMORY_SOURCE, Op,
    Type::{U16, U32},
    Value::{Literal, Slot},
};

fn main() {
    let graph = Linker::default()
        .link_with_views([0x10], |id| {
            let body = match id {
                0x10 => Block {
                    ops: vec![
                        Op::Binary(Add, Slot(0), 4u32.into()),
                        Op::Load {
                            address: Slot(1),
                            ty: U16,
                        },
                        Op::Binary(Add, Slot(2), Literal(U16, 1)),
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
                    ops: vec![Op::Load {
                        address: Slot(0),
                        ty: U32,
                    }],
                    exit: Exit::Return(Slot(1)),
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
        })
        .unwrap();
    assert_eq!(graph.structs.len(), 1);
    assert_eq!(graph.structs[0].functions, [0x10, 0x20]);
    println!("{MEMORY_SOURCE}");
    for view in graph.structs {
        println!("{}", view.source);
    }
    for f in graph.functions.values() {
        println!("{}", f.source);
    }
    println!("{CHECKS}");
}

const CHECKS: &str = r#"
struct Record { id: u32, count: u16 }

impl Memory for Record {
    type Error = ();
    fn read(&mut self, address: u32, width: u8) -> Result<u32, ()> {
        match (address, width) {
            (100, 4) => Ok(self.id),
            (104, 2) => Ok(self.count.into()),
            _ => Err(()),
        }
    }
    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), ()> {
        if (address, width) != (104, 2) { return Err(()); }
        self.count = value.try_into().map_err(|_| ())?;
        Ok(())
    }
}

fn main() {
    let mut record = Record { id: 42, count: u16::MAX };
    assert_eq!(sub_00000010(100, &mut record), Ok(42));
    assert_eq!(record.count, 0);
    assert_eq!(sub_00000010(101, &mut record), Err(()));
}"#;
