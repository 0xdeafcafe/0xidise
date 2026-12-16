mod common;
use oxidise::ir::{
    Binary::{Add, Sub},
    Block, Exit, Function, Linker, MEMORY_SOURCE, Op, StackLayout,
    Type::{self, Bool, U8, U16, U32},
    Value::{Literal, Slot},
};

fn node(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("base".into(), U32)],
        body: Block { ops, exit },
    }
}
fn load(i: usize, ty: Type) -> Op {
    Op::Load {
        address: Slot(i),
        ty,
    }
}
fn tail(target: u32, slot: usize) -> Exit {
    Exit::TailCall {
        target: target.into(),
        arguments: vec![Slot(slot)],
        pointer: None,
    }
}

#[test]
fn repeated_roles_keep_distinct_offsets_across_readers_and_writers() {
    let graph = Linker::default()
        .link_named([1], |id| {
            let f = match id {
                1 => node(
                    vec![
                        load(0, U32),
                        Op::Binary(Add, Slot(1), 1u32.into()),
                        Op::Store {
                            address: Slot(0),
                            value: Slot(2),
                        },
                        Op::Binary(Add, Slot(0), 40u32.into()),
                        load(3, U32),
                        Op::Binary(Sub, Slot(4), 1u32.into()),
                        Op::Store {
                            address: Slot(3),
                            value: Slot(5),
                        },
                    ],
                    tail(2, 0),
                ),
                2 => node(
                    vec![
                        load(0, U32),
                        Op::Binary(Add, Slot(0), 40u32.into()),
                        load(2, U32),
                        Op::Binary(Add, Slot(1), Slot(3)),
                    ],
                    Exit::Return(Slot(4)),
                ),
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    let view = &graph.structs[0];
    let fields = view
        .fields
        .iter()
        .map(|f| (f.offset, f.name.as_str()))
        .collect::<Vec<_>>();
    assert_eq!(fields, [(0, "counter_00"), (40, "counter_28")]);
    for (offset, field) in fields {
        assert!(view.source.contains(&format!("fn set_{field}<")));
        assert!(
            graph.functions[&2]
                .source
                .contains(&format!(".read_{field}(")),
            "{offset}"
        );
    }
    let mut source = format!(
        "{MEMORY_SOURCE}\n{}\nuse self::{} as entry;\n",
        view.source, graph.functions[&1].symbol
    );
    for f in graph.functions.values() {
        source.push_str(&f.source);
    }
    source.push_str(
        r#"
struct Bus([u32;2]);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()> {
        assert_eq!(w,4);
        assert!(matches!(a,0|40));
        Ok(self.0[a as usize / 40])
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()> {
        assert_eq!(w,4);
        assert!(matches!(a,0|40));
        self.0[a as usize / 40]=v;
        Ok(())
    }
}
fn main(){
    let mut bus=Bus([u32::MAX,0]);
    assert_eq!(entry(0,&mut bus), Ok(u32::MAX));
    assert_eq!(bus.0, [0,u32::MAX]);
}"#,
    );
    common::compile_and_run("duplicate-counter-fields", &source);
}

#[test]
fn joins_through_forwarders_and_preserves_every_fault_prefix() {
    let resolve = |id| {
        let f = match id {
            1 => node(
                vec![
                    Op::Binary(Add, 12u32.into(), Slot(0)),
                    Op::Binary(Sub, Slot(1), 8u32.into()),
                    load(2, U16),
                    Op::Store {
                        address: Slot(2),
                        value: Literal(U16, 0x1234),
                    },
                    load(2, U16),
                ],
                Exit::Call {
                    target: 2u32.into(),
                    arguments: vec![Slot(0)],
                    next: Box::new(Block::returning(Slot(5))),
                },
            ),
            2 => node(vec![], tail(3, 0)),
            3 => node(vec![load(0, U32)], Exit::Return(Slot(1))),
            _ => panic!(),
        };
        Ok(Some((f, None)))
    };
    let raw = Linker::default().link_from([1], resolve).unwrap();
    assert!(raw.structs.is_empty());
    let graph = Linker::default().link_with_views([1], resolve).unwrap();
    assert_eq!(graph.structs.len(), 1);
    let view = &graph.structs[0];
    assert_eq!(view.functions, [1, 3]);
    assert_eq!(
        view.fields
            .iter()
            .map(|f| (f.offset, f.ty, f.reads, f.writes))
            .collect::<Vec<_>>(),
        [(0, U32, 1, 0), (4, U16, 2, 1)]
    );
    let mut src = format!("{MEMORY_SOURCE}\n{}\n", view.source);
    for (id, f) in graph.functions {
        assert_eq!(f.used_inputs, raw.functions[&id].used_inputs);
        assert!(!f.source.contains("wrapping_"));
        src.push_str(&f.source);
    }
    src.push_str(
        r#"
struct Bus { stop: usize, events: Vec<(u32,u8,Option<u32>)> }
impl Bus {
    fn event(&mut self, a:u32, w:u8, v:Option<u32>) -> Result<(),usize> {
        let i=self.events.len();
        self.events.push((a,w,v));
        if i==self.stop {Err(i)} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{self.event(a,w,None)?; Ok(42)}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{self.event(a,w,Some(v))}
}
fn main(){
    let expected=[(2,2,None),(2,2,Some(0x1234)),(2,2,None),(u32::MAX-1,4,None)];
    for stop in 0..=4 {
        let mut bus=Bus{stop,events:vec![]};
        let r=sub_00000001(u32::MAX-1,&mut bus);
        assert_eq!(r,if stop<4{Err(stop)}else{Ok(42)});
        assert_eq!(bus.events,&expected[..(stop+1).min(4)]);
    }
}"#,
    );
    common::compile_and_run("views-forward", &src);
}

#[test]
fn conflicts_and_nonzero_argument_adjustments_do_not_invent_layouts() {
    for (offset, ty) in [(0, U8), (2, U16), (u32::MAX, U16)] {
        let f = node(
            vec![
                load(0, U32),
                Op::Binary(Add, Slot(0), offset.into()),
                load(2, ty),
                Op::Binary(Add, Slot(0), 8u32.into()),
                load(4, U32),
            ],
            Exit::Return(Slot(5)),
        );
        let graph = Linker::default()
            .link_with_views([1], |_| Ok(Some((f.clone(), None))))
            .unwrap();
        assert!(graph.structs.is_empty());
        assert_eq!(graph.functions[&1].source.matches("read(").count(), 3);
    }
    let g = Linker::default()
        .link_with_views([1], |id| {
            Ok(Some((
                if id == 1 {
                    node(
                        vec![load(0, U32), Op::Binary(Add, Slot(0), 8u32.into())],
                        tail(2, 2),
                    )
                } else {
                    node(
                        vec![Op::Binary(Add, Slot(0), 4u32.into()), load(1, U32)],
                        Exit::Return(Slot(2)),
                    )
                },
                None,
            )))
        })
        .unwrap();
    assert!(g.structs.is_empty());
}

#[test]
fn branch_local_loads_are_distinct_and_stack_accesses_stay_raw() {
    let branch = |at: u32, ty| {
        Box::new(Block {
            ops: vec![
                load(0, U32),
                load(2, ty),
                Op::Binary(Add, Slot(2), at.into()),
                load(4, U32),
            ],
            exit: Exit::ReturnWithStack {
                value: Slot(5),
                pointer: Slot(0),
            },
        })
    };
    let f = Function {
        inputs: vec![("sp".into(), U32), ("test".into(), Bool)],
        body: Block {
            ops: vec![],
            exit: Exit::Branch {
                condition: Slot(1),
                yes: branch(4, U8),
                no: branch(8, U16),
            },
        },
    };
    let stack = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    let graph = Linker::default()
        .link_with_views([1], |_| Ok(Some((f.clone(), Some(stack)))))
        .unwrap();
    assert_eq!(graph.structs.len(), 2);
    let mut src = String::new();
    for view in graph.structs {
        src.push_str(&view.source);
    }
    assert_eq!(graph.functions[&1].source.matches("read(sp, 4)").count(), 2);
    src.push_str(&graph.functions[&1].source);
    src.push_str(
        r#"
fn main() {
    for (side, width, end) in [(true,1,104),(false,2,108)] {
        let mut events=vec![];
        assert_eq!(sub_00000001(12,side,|a,w|{events.push((a,w));Ok::<_,u8>(100)}),Ok(100));
        assert_eq!(events,[(12,4),(100,width),(end,4)]);
    }
}"#,
    );
    common::compile_and_run("views-branches", &src);
}

#[test]
fn separate_views_can_alias_and_dynamic_accesses_still_use_memory() {
    // The second parameter also collides with the first view's preferred name.
    let f = Function {
        inputs: vec![
            ("base".into(), U32),
            ("base_view".into(), U32),
            ("index".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Add, Slot(0), 4u32.into()), // 3
                Op::Binary(Add, Slot(1), 4u32.into()), // 4
                Op::Store {
                    address: Slot(0),
                    value: 11u32.into(),
                },
                Op::Store {
                    address: Slot(3),
                    value: 31u32.into(),
                },
                load(1, U32),                      // 5
                Op::Binary(Add, Slot(0), Slot(2)), // 6
                Op::Store {
                    address: Slot(6),
                    value: 32u32.into(),
                },
                load(4, U32), // 7
                Op::Binary(Add, Slot(5), Slot(7)),
            ],
            exit: Exit::Return(Slot(8)),
        },
    };
    let g = Linker::default()
        .link_with_views([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    assert_eq!(g.structs.len(), 2);
    assert!(g.functions[&1].source.contains("base.wrapping_add(index)"));
    let mut src = MEMORY_SOURCE.to_string();
    for view in g.structs {
        src.push_str(&view.source);
    }
    src.push_str(&g.functions[&1].source);
    src.push_str(r#"
struct Bus([u32;2]);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()> {assert_eq!(w,4);Ok(self.0[a as usize/4])}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()> {assert_eq!(w,4); self.0[a as usize/4]=v;Ok(())}
}
fn main(){
    let mut bus=Bus([0,0]);
    assert_eq!(sub_00000001(0,0,4,&mut bus),Ok(43));
    assert_eq!(bus.0,[11,32]);
}"#);
    common::compile_and_run("views-alias", &src);
}

#[test]
fn shared_scalar_arguments_do_not_merge_unrelated_records() {
    // The common callee uses its argument as a number, never as an address.
    let g = Linker::default()
        .link_with_views([1, 2], |id| {
            let f = match id {
                1 | 2 => node(
                    vec![
                        load(0, U32),
                        Op::Binary(Add, Slot(0), (id * 4).into()),
                        load(2, U32),
                    ],
                    tail(3, 0),
                ),
                3 => node(vec![], Exit::Return(Slot(0))),
                _ => panic!(),
            };
            Ok(Some((f, None)))
        })
        .unwrap();
    assert_eq!(g.structs.len(), 2);
    for (view, id) in g.structs.iter().zip([1, 2]) {
        assert_eq!(view.functions, [id]);
        assert_eq!(view.fields[1].offset, id * 4);
    }
}

#[test]
fn host_boundaries_keep_order_and_do_not_supply_layout_evidence() {
    let f = node(
        vec![load(0, U32)],
        Exit::Call {
            target: 9u32.into(),
            arguments: vec![Slot(0)],
            next: Box::new(Block {
                ops: vec![Op::Binary(Add, Slot(0), 4u32.into()), load(3, U32)],
                exit: Exit::Return(Slot(4)),
            }),
        },
    );
    let g = Linker::default()
        .link_with_views([1], |id| Ok((id == 1).then(|| (f.clone(), None))))
        .unwrap();
    assert_eq!(g.boundaries.len(), 1);
    assert_eq!(g.structs.len(), 1);
    let src = format!(
        "{MEMORY_SOURCE}\n{}\n{}\n{}\n",
        oxidise::ir::HOST_SOURCE,
        g.structs[0].source,
        g.functions[&1].source
    );
    common::compile_and_run(
        "views-host",
        &(src
            + r#"
struct Bus(Vec<u32>);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()> {assert_eq!(w,4);self.0.push(a);Ok(a)}
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),()> {panic!()}
}
impl Host for Bus {
    fn dispatch(&mut self,kind:Transfer,target:u32,args:&[u32])->Result<u32,()> {
        assert_eq!(kind,Transfer::Call);
        assert_eq!(args,[12]);
        self.0.push(target);
        Ok(0)
    }
}
fn main(){
    let mut bus=Bus(vec![]);
    assert_eq!(sub_00000001(12,&mut bus),Ok(16));
    assert_eq!(bus.0,[12,9,16]);
}"#),
    );
}
