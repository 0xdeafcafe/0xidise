mod common;
use oxidise::ir::{
    Binary::*,
    Block, Exit, Function, Linker, MEMORY_SOURCE, Op,
    Type::U32,
    Value::{self, Slot},
};

fn node(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("counter".into(), U32)],
        body: Block { ops, exit },
    }
}
fn load(i: usize) -> Op {
    Op::Load {
        address: Slot(i),
        ty: U32,
    }
}
fn tail(to: impl Into<Value>) -> Exit {
    Exit::TailCall {
        target: to.into(),
        arguments: vec![Slot(0)],
        pointer: None,
    }
}

#[test]
fn shared_role_is_consistent_across_calls_and_future_links() {
    let resolve = |id| {
        let f = match id {
            1 => node(vec![load(0)], tail(2u32)),
            2 => node(
                vec![
                    Op::Binary(Add, Slot(0), 16u32.into()),
                    load(1),
                    Op::Binary(Sub, Slot(2), 1u32.into()),
                    Op::Store {
                        address: Slot(1),
                        value: Slot(3),
                    },
                ],
                tail(3u32),
            ),
            3 => node(
                vec![Op::Binary(Add, Slot(0), 16u32.into()), load(1)],
                Exit::Return(Slot(2)),
            ),
            _ => panic!(),
        };
        Ok(Some((f, None)))
    };
    let mut linker = Linker::default();
    let raw = Linker::default().link_with_views([1], resolve).unwrap();
    let g = linker.link_named([1], resolve).unwrap();
    assert_eq!(g.structs.len(), 1);
    let view = &g.structs[0];
    assert_eq!(view.fields[0].name, "field_00");
    assert_eq!(view.fields[1].name, "counter");
    assert_eq!(view.fields[1].offset, 0x10);
    assert_eq!(raw.structs[0].fields[1].name, "field_10");
    assert!(view.source.contains("fn counter<E>"));
    assert!(view.source.contains("fn set_counter<E>"));
    assert!(view.source.contains("fn read_counter<E>"));
    assert_eq!(g.functions[&2].symbol, "update_counter_00000002");
    assert!(
        g.functions[&2]
            .source
            .contains("counter_view.decrement_counter(")
    );
    assert!(g.functions[&3].source.contains(".read_counter("));
    assert!(
        g.functions[&1]
            .source
            .contains("self::update_counter_00000002(")
    );
    let caller = linker.compile(&node(vec![], tail(2u32)), None).unwrap();
    assert!(caller.source.contains("self::update_counter_00000002("));
    let mut source = format!("{MEMORY_SOURCE}\n{}\n{}\n", view.source, caller.source);
    for (&id, code) in &g.functions {
        let old = &raw.functions[&id];
        assert_eq!(old.used_inputs, code.used_inputs);
        assert_eq!(old.linked_targets, code.linked_targets);
        assert_eq!(old.link_depth, code.link_depth);
        assert_eq!(old.symbol, format!("sub_{id:08x}"));
        source.push_str(&code.source);
    }
    source.push_str(
        r#"
struct Bus { count:u32, events:Vec<u32>, stop:usize }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!(w,4);self.events.push(a);
        if self.events.len()==self.stop {Err(self.stop)} else {Ok(self.count)}
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!((a,w),(20,4));self.events.push(a);
        if self.events.len()==self.stop{return Err(self.stop);}
        self.count=v;Ok(())
    }
}
fn main(){
    for stop in 1..=5 {
        let mut bus=Bus{count:0,events:vec![],stop};
        let answer=sub_00000001(4,&mut bus);
        assert_eq!(bus.events,&[4,20,20,20][..stop.min(4)]);
        assert_eq!(answer,if stop<=4{Err(stop)}else{Ok(u32::MAX)});
        assert_eq!(bus.count,if stop<=3{0}else{u32::MAX});
    }
}"#,
    );
    common::compile_and_run("named-counter", &source);
}

fn render(ops: Vec<Op>, exit: Exit) -> String {
    let f = node(ops, exit);
    Linker::default()
        .link_named([4], |_| Ok(Some((f.clone(), None))))
        .unwrap()
        .functions
        .remove(&4)
        .unwrap()
        .source
}

#[test]
fn learns_roles_from_uses_including_a_scaled_address() {
    let src = render(
        vec![
            load(0),
            Op::Binary(Add, Slot(0), 24u32.into()),
            load(2),
            Op::Binary(Mul, Slot(3), 12u32.into()),
            Op::Binary(Add, Slot(1), Slot(4)),
            load(5),
        ],
        Exit::Return(Slot(6)),
    );
    assert!(
        src.contains("let pointer = counter_view.pointer(")
            || src.contains("let pointer = counter_view.read_pointer("),
        "{src}"
    );
    assert!(
        src.contains("let index = counter_view.read_index("),
        "{src}"
    );
    let src = render(
        vec![load(0), Op::Binary(And, Slot(1), 128u32.into())],
        Exit::Return(Slot(2)),
    );
    assert!(src.contains("let flags ="), "{src}");
    let src = render(
        vec![load(0), Op::Binary(Shr, Slot(0), Slot(1))],
        Exit::Return(Slot(2)),
    );
    assert!(src.contains("let shift ="), "{src}");
    let src = render(vec![load(0)], tail(Slot(1)));
    assert!(
        src.contains("let callback =") && src.contains("dispatch(Transfer::Tail, callback"),
        "{src}"
    );
}

#[test]
fn ambiguous_and_weak_uses_keep_neutral_names() {
    for op in [Add, Sub, Mul] {
        let src = render(
            vec![load(0), Op::Binary(op, Slot(1), 1u32.into())],
            Exit::Return(Slot(2)),
        );
        assert!(src.contains("let word ="), "{src}");
    }
    let src = render(
        vec![load(0), load(1), Op::Binary(Shr, Slot(2), Slot(1))],
        Exit::Return(Slot(3)),
    );
    assert!(src.contains("let word ="), "{src}");
    // The branch uses the same slot number for two unrelated loads.
    let branch = |mask| {
        Box::new(Block {
            ops: vec![load(0), Op::Binary(And, Slot(2), Value::from(mask))],
            exit: Exit::Return(Slot(3)),
        })
    };
    let src = render(
        vec![Op::Binary(Eq, Slot(0), 0u32.into())],
        Exit::Branch {
            condition: Slot(1),
            yes: branch(16u32),
            no: branch(255u32),
        },
    );
    assert!(
        src.contains("let flags =") && src.contains("let word ="),
        "{src}"
    );
}

#[test]
fn displaced_views_keep_base_evidence_after_address_expressions_fold() {
    let src = render(
        vec![
            load(0),
            Op::Binary(Add, Slot(1), 4u32.into()),
            load(2),
            Op::Binary(Add, Slot(1), 8u32.into()),
            load(4),
        ],
        Exit::Return(Slot(5)),
    );
    assert!(src.contains("let pointer = read(counter, 4)?;"), "{src}");
    assert!(src.contains("pointer_view.read_field_08("), "{src}");
}

#[test]
fn equality_alternatives_and_bounds_aggregate_across_branches() {
    let src = render(
        vec![load(0), Op::Binary(Eq, Slot(1), 12u32.into())],
        Exit::Branch {
            condition: Slot(2),
            yes: Box::new(Block::returning(1u32.into())),
            no: Box::new(Block {
                ops: vec![Op::Binary(Eq, Slot(1), 34u32.into())],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: Box::new(Block::returning(2u32.into())),
                    no: Box::new(Block::returning(3u32.into())),
                },
            }),
        },
    );
    assert!(src.contains("let tag ="), "{src}");
    let src = render(
        vec![load(0), Op::Binary(Ult, Slot(0), Slot(1))],
        Exit::Branch {
            condition: Slot(2),
            yes: Box::new(Block::returning(2u32.into())),
            no: Box::new(Block::returning(3u32.into())),
        },
    );
    assert!(src.contains("let limit ="), "{src}");
}

#[test]
fn pooled_conflicts_do_not_rename_the_shared_field() {
    // Shared address, but the first function dereferences it and the
    // second uses the same value as a shift count.
    let g = Linker::default()
        .link_named([1], |id| {
            let f = if id == 1 {
                node(vec![load(0), load(1)], tail(2u32))
            } else {
                node(
                    vec![
                        load(0),
                        Op::Binary(Add, Slot(0), 4u32.into()),
                        load(2),
                        Op::Binary(Shr, Slot(3), Slot(1)),
                    ],
                    Exit::Return(Slot(4)),
                )
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(g.structs.len(), 1);
    assert_eq!(g.structs[0].fields[0].name, "field_00");
    for f in g.functions.values() {
        assert!(f.source.contains(".read_field_00("), "{}", f.source);
    }
}

#[test]
fn addition_written_somewhere_else_is_not_a_counter() {
    let src = render(
        vec![
            load(0),
            Op::Binary(Add, Slot(1), 1u32.into()),
            Op::Binary(Add, Slot(0), 4u32.into()),
            Op::Store {
                address: Slot(3),
                value: Slot(2),
            },
        ],
        Exit::Return(Slot(1)),
    );
    assert!(src.contains("let word = counter_view.field_00("), "{src}");
    assert!(src.contains(".set_field_04("), "{src}");
}

#[test]
fn a_fallible_store_separates_the_counter_read_and_write() {
    // The second address may alias the counter. Compute from the first
    // read, keep both writes, and do not roll back a successful write.
    let f = Function {
        inputs: vec![("record".into(), U32), ("other".into(), U32)],
        body: Block {
            ops: vec![
                load(0),
                Op::Binary(Add, Slot(0), 40u32.into()),
                load(3),
                Op::Binary(Add, Slot(4), 1u32.into()),
                Op::Store {
                    address: Slot(1),
                    value: 17u32.into(),
                },
                Op::Store {
                    address: Slot(3),
                    value: Slot(5),
                },
            ],
            exit: Exit::Return(Slot(5)),
        },
    };
    let g = Linker::default()
        .link_named([4], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    let code = &g.functions[&4];
    assert!(
        code.source.contains(".next_count(memory)?"),
        "{}",
        code.source
    );
    assert!(!code.source.contains(".increment_counter("));
    let src = format!(
        "{MEMORY_SOURCE}\n{}\n{}\nuse self::{} as entry;\n",
        g.structs[0].source, code.source, code.symbol
    );
    common::compile_and_run(
        "counter-split",
        &(src
            + r#"
struct Bus { count:u32, events:Vec<u32>, fail:usize }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self, a:u32, _:u8)->Result<u32,usize>{
        self.events.push(a);
        if self.events.len()==self.fail { return Err(self.fail); }
        Ok(self.count)
    }
    fn write(&mut self, a:u32, _:u8,v:u32)->Result<(),usize>{
        self.events.push(a);
        if self.events.len()==self.fail { return Err(self.fail); }
        self.count=v; Ok(())
    }
}
fn main(){
    for fail in 1..=5 {
        let mut bus=Bus{ count:u32::MAX, events:vec![], fail };
        let result=entry(100,140,&mut bus);
        assert_eq!(bus.events, [100,140,140,140][..fail.min(4)]);
        assert_eq!(result, if fail<=4{Err(fail)}else{Ok(0)});
        assert_eq!(bus.count, match fail { 4=>17,5=>0,_=>u32::MAX });
    }
}"#),
    );
}
