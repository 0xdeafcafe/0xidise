mod common;
use oxidise::ir::{
    Binary::Add,
    Block, Exit, Function, HOST_SOURCE, Linker, MEMORY_SOURCE, Op,
    Type::{Bool, U8, U32},
    Value::{self, Slot},
};
use std::collections::BTreeMap;

fn words(n: usize, ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: (0..n).map(|i| (format!("arg_{i}"), U32)).collect(),
        body: Block { ops, exit },
    }
}

fn tail(target: impl Into<Value>, arguments: Vec<Value>) -> Exit {
    Exit::TailCall {
        target: target.into(),
        arguments,
        pointer: None,
    }
}

fn call(target: u32, arguments: Vec<Value>, next: Block) -> Exit {
    Exit::Call {
        target: target.into(),
        arguments,
        next: Box::new(next),
    }
}

#[test]
fn batch_recovers_transitive_arguments_and_boolean_inputs() {
    let mut leaf = words(
        3,
        vec![Op::Select {
            condition: Slot(2),
            yes: Slot(1),
            no: 9u32.into(),
        }],
        Exit::Return(Slot(3)),
    );
    leaf.inputs[2].1 = Bool;
    let middle = words(
        3,
        vec![Op::Binary(Add, Slot(0), 11u32.into())],
        call(
            3,
            vec![Slot(3), Slot(2), Slot(1)],
            Block::returning(Slot(4)),
        ),
    );
    // The target becomes a constant only after simplification.
    let top = words(
        3,
        vec![Op::Binary(Add, 1u32.into(), 1u32.into())],
        tail(Slot(3), vec![Slot(2), Slot(0), Slot(1)]),
    );
    let batch = BTreeMap::from([(1, (top, None)), (2, (middle, None)), (3, (leaf, None))]);
    let code = Linker::default().define_all(&batch).unwrap();
    assert_eq!(code[&3].used_inputs, [1, 2]);
    assert_eq!(code[&2].used_inputs, [1, 2]);
    assert_eq!(code[&1].used_inputs, [0, 1]);
    assert_eq!(code[&1].linked_targets, [2]);
    assert_eq!(code[&2].linked_targets, [3]);
    let mut src = String::new();
    for f in code.values() {
        assert!(!f.calls_host && !f.reads_memory && !f.writes_memory);
        src.push_str(&f.source);
    }
    assert!(!src.contains("wrapping_add"));
    src.push_str(
        "fn main(){ assert_eq!(sub_00000001(0,42),9);assert_eq!(sub_00000001(99,42),42); }",
    );
    common::compile_and_run("links-pure", &src);
}

#[test]
fn bad_links_fail_atomically_and_unused_words_are_checked() {
    let mut linker = Linker::default();
    let leaf = words(1, vec![], Exit::Return(7u32.into()));
    let bad = words(0, vec![], tail(1u32, vec![]));
    let batch = BTreeMap::from([(1, (leaf.clone(), None)), (2, (bad, None))]);
    assert_eq!(linker.define_all(&batch).unwrap_err().0, 2);
    linker.define(1, &leaf, None).unwrap();
    assert!(linker.define(1, &leaf, None).is_err());
    let mut narrow = leaf.clone();
    narrow.inputs[0].1 = U8;
    assert!(linker.define(2, &narrow, None).is_err());
    narrow.body.exit = Exit::Return(Slot(0));
    narrow.inputs[0].1 = Bool;
    assert!(linker.define(2, &narrow, None).is_err());
    for v in [Slot(99), Value::Literal(Bool, 0)] {
        assert!(
            linker
                .compile(&words(0, vec![], tail(1u32, vec![v])), None)
                .is_err()
        );
    }
}

#[test]
fn linked_effects_keep_shared_memory_faults_and_discarded_loads() {
    let mut linker = Linker::default();
    let reader = words(
        2,
        vec![Op::Load {
            address: Slot(0),
            ty: U32,
        }],
        Exit::Return(Slot(2)),
    );
    let reader = linker.define(1, &reader, None).unwrap();
    let read_twice = words(
        1,
        vec![Op::Load {
            address: 3u32.into(),
            ty: U32,
        }],
        tail(1u32, vec![Slot(0), Slot(1)]),
    );
    let twice = linker.define(2, &read_twice, None).unwrap();
    assert!(twice.reads_memory && !twice.calls_host && !twice.writes_memory);
    let writer = words(
        2,
        vec![Op::Store {
            address: Slot(0),
            value: Slot(1),
        }],
        tail(2u32, vec![Slot(0)]),
    );
    let writer = linker.define(3, &writer, None).unwrap();
    let root = words(
        2,
        vec![],
        call(3, vec![Slot(0), Slot(1)], Block::returning(Slot(2))),
    );
    let root = linker.compile(&root, None).unwrap();
    assert!(root.reads_memory && root.writes_memory && !root.calls_host);
    let mut src = String::from(MEMORY_SOURCE);
    for f in [reader, twice, writer, root] {
        src.push_str(&f.source)
    }
    src.push_str(
        r#"
struct Bus { count:u8, fail:u8, value:u32 }
impl Memory for Bus {
    type Error=u8;
    fn read(&mut self,a:u32,w:u8)->Result<u32,u8>{
        self.count+=1;
        assert_eq!((a,w),(if self.count==2{3}else{7},4));
        if self.count==self.fail { Err(self.fail) } else {Ok(self.value)}
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),u8>{
        self.count+=1;
        assert_eq!((self.count,a,w),(1,7,4));
        if self.fail==1{return Err(1)}
        self.value=v;Ok(())
    }
}
fn main(){
    for fail in 1..=4 {
        let mut bus=Bus{count:0,fail,value:0};
        assert_eq!(candidate(7,42,&mut bus),if fail==4{Ok(42)}else{Err(fail)});
        assert_eq!(bus.count,fail.min(3));
        assert_eq!(bus.value,if fail==1{0}else{42});
    }
}
"#,
    );
    common::compile_and_run("links-memory", &src);
}

#[test]
fn cycles_dynamic_targets_and_missing_services_keep_dispatch() {
    let cycle = words(1, vec![], tail(2u32, vec![Slot(0)]));
    let back = words(1, vec![], tail(1u32, vec![Slot(0)]));
    let mut linker = Linker::default();
    let code = linker
        .define_all(&BTreeMap::from([(1, (cycle, None)), (2, (back, None))]))
        .unwrap();
    assert_eq!(code[&1].linked_targets, [2]);
    assert!(code[&2].linked_targets.is_empty());
    assert!(code.values().all(|f| f.calls_host));
    let root = words(
        2,
        vec![],
        call(
            1,
            vec![Slot(0)],
            Block {
                ops: vec![],
                exit: tail(Slot(1), vec![Slot(2)]),
            },
        ),
    );
    let root = linker.compile(&root, None).unwrap();
    assert!(root.calls_host);
    let mut src = format!(
        "{MEMORY_SOURCE}\n{HOST_SOURCE}\n{}\n{}\n{}",
        code[&1].source, code[&2].source, root.source
    );
    src.push_str(r#"
struct Services;
impl Memory for Services{
    type Error=u32;
    fn read(&mut self,_:u32,_:u8)->Result<u32,u32>{unreachable!()}
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),u32>{unreachable!()}
}
impl Host for Services{
    fn dispatch(&mut self,k:Transfer,t:u32,args:&[u32])->Result<u32,u32>{
        assert_eq!(k,Transfer::Tail);
        match (t,args){(1,[42])=>Ok(43),(2,[43])=>Ok(44),_=>Err(t)}
    }
}
fn main(){assert_eq!(candidate(42,2,&mut Services),Ok(44));assert_eq!(candidate(42,7,&mut Services),Err(7))}
"#);
    common::compile_and_run("links-host", &src);
}

#[test]
fn forwarding_a_result_preserves_a_later_fallible_load() {
    let mut linker = Linker::default();
    let leaf = linker
        .define(1, &words(0, vec![], Exit::Return(42u32.into())), None)
        .unwrap();
    let root = words(
        1,
        vec![],
        call(
            1,
            vec![],
            Block {
                ops: vec![Op::Load {
                    address: Slot(0),
                    ty: U32,
                }],
                exit: Exit::Return(Slot(1)),
            },
        ),
    );
    let root = linker.compile(&root, None).unwrap();
    assert!(root.reads_memory && !root.calls_host);
    let mut src = format!("{}\n{}", leaf.source, root.source);
    src.push_str(
        r#"
fn main() {
    assert_eq!(candidate(7, |a,w| {assert_eq!((a,w),(7,4));Err(8)}), Err(8));
    assert_eq!(candidate(7, |_,_| Ok::<u32,u32>(1)), Ok(42));
}
"#,
    );
    common::compile_and_run("links-forward", &src);
}
