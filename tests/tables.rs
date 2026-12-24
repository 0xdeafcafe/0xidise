mod common;
use oxidise::ir::{
    Binary::{Add, And, Mul},
    Block, Exit, Function, LinkedGraph, Linker, MEMORY_SOURCE, Op, StringIndex, Symbols,
    Type::U32,
    Value::Slot,
};

fn table_functions(root: u32, stride: u32, fence: bool) -> LinkedGraph {
    let mut symbols = Symbols::default();
    for (id, name) in [(1, "fetch"), (2, "replace")] {
        symbols.functions.insert(id, ("pool".into(), name.into()));
    }
    Linker::default()
        .with_symbols(symbols)
        .with_structural_recovery(&StringIndex::default())
        .link_named([1, 2], |id| {
            let mut ops = vec![
                Op::Load {
                    address: root.into(),
                    ty: U32,
                },
                Op::Binary(Add, Slot(1), 16u32.into()),
                Op::Load {
                    address: Slot(2),
                    ty: U32,
                },
                Op::Binary(And, Slot(0), 0xffu32.into()),
                Op::Binary(Mul, Slot(4), stride.into()),
                Op::Binary(Add, Slot(3), Slot(5)),
                Op::Binary(Add, Slot(6), 4u32.into()),
                Op::Load {
                    address: Slot(7),
                    ty: U32,
                },
            ];
            if fence {
                ops.insert(2, Op::StoreFence);
            }
            if id == 2 {
                ops.push(Op::Store {
                    address: root.into(),
                    value: Slot(8),
                });
            }
            Ok(Some((
                Function {
                    inputs: vec![("handle".into(), U32)],
                    body: Block {
                        ops,
                        exit: Exit::Return(Slot(8)),
                    },
                },
                None,
            )))
        })
        .unwrap()
}

#[test]
fn lookup_reloads_root_base_and_entry_and_reports_every_fault() {
    let source = table_functions(0x1000, 12, false).source();
    assert!(
        source.contains(".lookup_with(&mut read, handle)"),
        "{source}"
    );
    assert!(source.contains(".lookup(memory, handle)"));
    let driver = r#"
struct Ram { root:u32, trace:Vec<u32>, stop:usize }
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,addr:u32,width:u8)->Result<u32,usize>{
        assert_eq!(width,4);
        self.trace.push(addr);
        if self.stop==self.trace.len(){return Err(self.stop);}
        Ok(if addr==0x1000{self.root}else{addr.wrapping_mul(3)})
    }
    fn write(&mut self,addr:u32,width:u8,v:u32)->Result<(),usize>{
        assert_eq!((addr,width),(0x1000,4));
        self.trace.push(addr);
        if self.stop==self.trace.len(){return Err(self.stop);}
        self.root=v;Ok(())
    }
}
fn main(){
    let mut m=Ram{root:u32::MAX-5,trace:vec![],stop:0};
    for _ in 0..4 {
        let header=m.root.wrapping_add(16);
        let entry=header.wrapping_mul(3).wrapping_add(2*12+4);
        let expect=entry.wrapping_mul(3);
        assert_eq!(pool::replace(0xbeef0002,&mut m),Ok(expect));
        assert_eq!(m.root,expect);
        assert_eq!(m.trace,[0x1000,header,entry,0x1000]);
        m.trace.clear();
    }
    for stop in 1..=4 {
        m.stop=stop;
        m.trace.clear();
        let root=m.root;
        assert_eq!(pool::replace(2,&mut m),Err(stop));
        assert_eq!(m.trace.len(),stop);
        assert_eq!(m.root,root);
    }
    for base in [0x8000,0x3000] {
        let mut seen=vec![];
        let result=pool::fetch(2,|addr,width|{
            assert_eq!(width,4);
            seen.push(addr);
            Ok::<_,()>(if addr==0x1000{0x2000}else if addr==0x2010{base}else{addr})
        });
        assert_eq!(seen,[0x1000,0x2010,base+28]);
        assert_eq!(result,Ok(base+28));
    }
}
"#;
    common::compile_and_run(
        "table-refresh",
        &format!("{MEMORY_SOURCE}\n{source}\n{driver}"),
    );
}

#[test]
fn same_function_ids_cannot_reuse_an_old_table_layout() {
    let old = table_functions(4096, 12, false);
    let revised = table_functions(4096, 16, false);
    let moved = table_functions(8192, 16, false);
    assert_eq!(old.functions[&1].tables["TABLE_00001000"].stride, 12);
    assert_eq!(revised.functions[&1].tables["TABLE_00001000"].stride, 16);
    assert!(!moved.source().contains("TABLE_00001000"));
    assert_eq!(moved.functions[&1].tables["TABLE_00002000"].stride, 16);
    assert!(
        table_functions(4096, 12, true)
            .functions
            .values()
            .all(|f| f.tables.is_empty())
    );
}

#[test]
fn repeated_clears_are_two_observable_passes() {
    let mut ops = vec![
        Op::Binary(Add, Slot(0), 4u32.into()),
        Op::Binary(Add, Slot(0), 8u32.into()),
    ];
    for i in [0, 1, 2, 0, 1, 2] {
        ops.push(Op::Store {
            address: Slot(i),
            value: 0u32.into(),
        });
    }
    let f = Function {
        inputs: vec![("offset".into(), U32)],
        body: Block {
            ops,
            exit: Exit::Return(Slot(0)),
        },
    };
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .link_from([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    let source = graph.source();
    assert!(source.contains("for _ in 0..2"), "{source}");
    let driver = r#"
struct Device { trace:Vec<u32>, stop:usize }
impl Memory for Device {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{panic!()}
    fn write(&mut self,address:u32,width:u8,value:u32)->Result<(),usize>{
        assert_eq!((width,value),(4,0));
        self.trace.push(address);
        if self.stop==self.trace.len(){Err(self.stop)}else{Ok(())}
    }
}
fn main(){
    let base=u32::MAX-3;
    for stop in 1..=7 {
        let mut m=Device{trace:vec![],stop};
        let result=sub_00000001(base,&mut m);
        assert_eq!(m.trace,[base,0,4,base,0,4][..stop.min(6)]);
        assert_eq!(result,if stop<=6{Err(stop)}else{Ok(base)});
    }
}
"#;
    common::compile_and_run(
        "repeat-clear",
        &format!("{MEMORY_SOURCE}\n{source}\n{driver}"),
    );
}

#[test]
fn shared_index_and_slot_keep_every_reload_and_any_other_live_use() {
    let mut symbols = Symbols::default();
    symbols.functions.insert(1, ("pool".into(), "entry".into()));
    symbols
        .functions
        .insert(2, ("pool".into(), "offset".into()));
    let graph = Linker::default()
        .with_symbols(symbols)
        .with_structural_recovery(&StringIndex::default())
        .link_named([1, 2], |id| {
            let load = |address| Op::Load { address, ty: U32 };
            let ops = vec![
                load(0x100u32.into()), // 1
                Op::Binary(Add, Slot(1), 16u32.into()),
                Op::Binary(And, Slot(0), 0xffu32.into()),
                Op::Binary(Mul, Slot(3), 12u32.into()), // 4
                load(Slot(2)),
                Op::Binary(Add, Slot(5), Slot(4)),
                load(Slot(6)),
                load(Slot(2)),
                Op::Binary(Add, Slot(8), Slot(4)),
                load(Slot(9)),
            ];
            Ok(Some((
                Function {
                    inputs: vec![("handle".into(), U32)],
                    body: Block {
                        ops,
                        exit: Exit::Return(Slot(if id == 1 { 10 } else { 4 })),
                    },
                },
                None,
            )))
        })
        .unwrap();
    let src = graph.source();
    assert_eq!(src.matches(".slot_address_with(").count(), 2, "{src}");
    assert_eq!(src.matches(".lookup_from_slot_with(").count(), 4, "{src}");
    assert!(!graph.functions[&1].source.contains("entry_offset"));
    assert!(graph.functions[&2].source.contains("entry_offset"));
    let driver = r#"
fn main() {
    for offset in [false,true] {
        let mut trace=vec![];
        let read=|addr,width|{
            assert_eq!(width,4);
            trace.push(addr);
            Ok::<u32,()>([0x200,0x300,17,0x400,42][trace.len()-1])
        };
        let result=if offset {pool::offset(0xff02,read)} else {pool::entry(0xff02,read)};
        assert_eq!(trace,[0x100,0x210,0x318,0x210,0x418]);
        assert_eq!(result,Ok(if offset {24} else {42}));
    }
}
"#;
    common::compile_and_run("slot-reload", &format!("{src}\n{driver}"));
}
