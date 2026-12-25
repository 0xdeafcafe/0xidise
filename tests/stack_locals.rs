mod common;
use oxidise::ir::{
    Binary::Sub,
    Block, Exit, Function, Linker, MEMORY_SOURCE, Op, StackLayout, StringIndex, Symbols,
    Type::{U16, U32},
    Value::{self, Slot},
};

const STACK: StackLayout = StackLayout {
    pointer: 1,
    first_argument: 4,
    argument_stride: 4,
};

fn emit(ops: Vec<Op>, value: Value, layout: StackLayout, structure: bool) -> String {
    let mut symbols = Symbols::default();
    symbols
        .functions
        .insert(1, ("frame".into(), "spill".into()));
    let mut linker = Linker::default().with_symbols(symbols);
    if structure {
        linker = linker.with_structural_recovery(&StringIndex::default());
    }
    let body = Block {
        ops,
        exit: Exit::ReturnWithStack {
            value,
            pointer: Slot(1),
        },
    };
    linker
        .link_named([1], |_| {
            Ok(Some((
                Function {
                    inputs: vec![("other".into(), U32), ("sp".into(), U32)],
                    body: body.clone(),
                },
                Some(layout),
            )))
        })
        .unwrap()
        .source()
}

#[test]
fn spills_and_reloads_preserve_wrapping_addresses_aliases_and_first_fault() {
    let ops = vec![
        Op::Binary(Sub, Slot(1), 8u32.into()),
        Op::Store {
            address: Slot(2),
            value: 7u32.into(),
        },
        Op::Binary(Sub, Slot(1), 4u32.into()),
        Op::Store {
            address: Slot(3),
            value: 17u32.into(),
        },
        Op::Store {
            address: Slot(0),
            value: 29u32.into(),
        },
        Op::Load {
            address: Slot(3),
            ty: U32,
        },
    ];
    let raw = emit(ops.clone(), Slot(4), STACK, false);
    assert!(!raw.contains(".write_local(") && !raw.contains(".read_local("));
    let source = emit(ops, Slot(4), STACK, true);
    assert!(source.contains(".write_local(sp, 8, "), "{source}");
    assert!(source.contains(".write_local(sp, 4, "), "{source}");
    assert!(source.contains(".read_local(sp, 4)"), "{source}");
    assert!(!source.contains("sp.wrapping_sub("), "{source}");
    let driver = r#"
struct Ram {
    trace: Vec<(u32, Option<u32>)>,
    stop: usize,
    words: std::collections::BTreeMap<u32,u32>,
}
impl Memory for Ram {
    type Error = usize;
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        assert_eq!(w, 4);
        self.trace.push((a, Some(v)));
        if self.stop == self.trace.len() { return Err(self.stop); }
        self.words.insert(a, v);
        Ok(())
    }
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        assert_eq!(w, 4);
        self.trace.push((a, None));
        if self.stop == self.trace.len() { return Err(self.stop); }
        Ok(self.words[&a])
    }
}
fn main() {
    for sp in [0u32, 1, 4, 1024, u32::MAX] {
        let local = sp.wrapping_sub(4);
        for other in [local, sp.wrapping_add(4)] {
            let trace = [(sp.wrapping_sub(8), Some(7)), (local, Some(17)), (other, Some(29)), (local, None)];
            for stop in 1..=5 {
                let mut ram = Ram { trace: vec![], stop, words: Default::default() };
                let result = frame::spill(other, sp, &mut ram);
                assert_eq!(result, if stop <= 4 { Err(stop) } else { Ok(if other == local { 29 } else { 17 }) });
                assert_eq!(ram.trace, &trace[..stop.min(4)]);
            }
        }
    }
}
"#;
    common::compile_and_run(
        "stack-locals",
        &format!("#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{source}\n{driver}"),
    );
}

#[test]
fn keep_escaping_mixed_width_unaligned_and_nonstandard_addresses() {
    let spill = |depth: u32| {
        vec![
            Op::Binary(Sub, Slot(1), depth.into()),
            Op::Store {
                address: Slot(2),
                value: 17u32.into(),
            },
        ]
    };
    let mut mixed = spill(4);
    mixed.push(Op::Load {
        address: Slot(2),
        ty: U16,
    });
    mixed.push(Op::Cast(oxidise::ir::Cast::ZeroExtend, Slot(3), U32));
    for (ops, result, layout) in [
        (spill(4), Slot(2), STACK),
        (mixed, Slot(4), STACK),
        (spill(5), 0u32.into(), STACK),
        (
            spill(4),
            0u32.into(),
            StackLayout {
                first_argument: 8,
                ..STACK
            },
        ),
        (
            spill(4),
            0u32.into(),
            StackLayout {
                argument_stride: 8,
                ..STACK
            },
        ),
    ] {
        let source = emit(ops, result, layout, true);
        assert!(
            !source.contains(".write_local(") && !source.contains(".read_local("),
            "{source}"
        );
        assert!(source.contains("sp.wrapping_sub("), "{source}");
    }
}

#[test]
fn push_pop_runs_preserve_access_order_and_stop_at_every_fault() {
    let source = emit(
        vec![
            Op::Binary(Sub, Slot(1), 4u32.into()),
            Op::Store {
                address: Slot(2),
                value: Slot(0),
            },
            Op::Binary(Sub, Slot(1), 8u32.into()),
            Op::Store {
                address: Slot(3),
                value: 19u32.into(),
            },
            Op::Load {
                address: Slot(3),
                ty: U32,
            },
            Op::Binary(Sub, Slot(1), 4u32.into()),
            Op::Load {
                address: Slot(5),
                ty: U32,
            },
            Op::Binary(Sub, Slot(4), Slot(6)),
        ],
        Slot(7),
        STACK,
        true,
    );
    assert!(source.contains(".write_locals(sp, 4,"), "{source}");
    assert!(source.contains(".read_locals(sp, 8)"), "{source}");
    let driver = r#"
#[derive(Default)]
struct Ram { trace:Vec<(u32,Option<u32>)>, fail:usize }
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self, a:u32, width:u8)->Result<u32,usize>{
        assert_eq!(width,4);
        self.trace.push((a,None));
        if self.trace.len()==self.fail { return Err(self.fail); }
        Ok(a)
    }
    fn write(&mut self,a:u32,width:u8,v:u32)->Result<(),usize>{
        assert_eq!(width,4);
        self.trace.push((a,Some(v)));
        if self.trace.len()==self.fail { return Err(self.fail); }
        Ok(())
    }
}
fn main(){
    for sp in [0u32,3,7,8,u32::MAX] {
        let a=sp.wrapping_sub(4);
        let b=sp.wrapping_sub(8);
        let expected=[(a,Some(12)),(b,Some(19)),(b,None),(a,None)];
        for fail in 1..=5 {
            let mut ram=Ram{fail,..Default::default()};
            let result=frame::spill(12,sp,&mut ram);
            assert_eq!(result,if fail<=4{Err(fail)}else{Ok(b.wrapping_sub(a))});
            assert_eq!(ram.trace,&expected[..fail.min(4)]);
        }
    }
}"#;
    common::compile_and_run(
        "stack-order",
        &format!("{MEMORY_SOURCE}\n{source}\n{driver}"),
    );
}

#[test]
fn shared_address_keeps_narrow_reads_and_groups_only_words() {
    use oxidise::ir::{Binary::Eq, Cast::ZeroExtend};
    let read = |ty| {
        let mut ops = vec![Op::Load {
            address: Slot(2),
            ty,
        }];
        if ty == U16 {
            ops.push(Op::Cast(ZeroExtend, Slot(4), U32));
        }
        Box::new(Block {
            ops,
            exit: Exit::ReturnWithStack {
                value: Slot(if ty == U16 { 5 } else { 4 }),
                pointer: Slot(1),
            },
        })
    };
    let f = Function {
        inputs: vec![("flag".into(), U32), ("sp".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(2),
                    value: 17u32.into(),
                },
                Op::Binary(Eq, Slot(0), 0u32.into()),
            ],
            exit: Exit::Branch {
                condition: Slot(3),
                yes: read(U32),
                no: read(U16),
            },
        },
    };
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .link_named([1], |_| Ok(Some((f.clone(), Some(STACK)))))
        .unwrap();
    let source = graph.source();
    assert!(
        source.contains(".write_local(sp, 4, ")
            && source.contains(".read_local(sp, 4)")
            && source.contains("read(sp.wrapping_sub(4), 2)"),
        "{source}"
    );
}
