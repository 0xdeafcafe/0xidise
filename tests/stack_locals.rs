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
