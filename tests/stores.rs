mod common;

use oxidise::ir::{
    Binary::Add,
    Block,
    Cast::Truncate,
    Exit, Function, MEMORY_SOURCE, Op,
    Type::*,
    Value::{self, Literal, Slot},
};

fn store(address: Value, value: Value) -> Op {
    Op::Store { address, value }
}

fn writer(ops: Vec<Op>, result: Value) -> Function {
    Function {
        inputs: vec![("memory".into(), U32), ("enabled".into(), Bool)],
        body: Block {
            ops,
            exit: Exit::Return(result),
        },
    }
}

#[test]
fn rejects_bad_stores_even_in_an_unreachable_arm() {
    for bad in [
        store(Slot(1), Slot(0)),
        store(Slot(0), Slot(1)),
        store(Slot(0), Literal(U64, 0)),
        store(Slot(0), Literal(U8, 256)),
        store(Slot(0), Slot(2)),
    ] {
        let mut f = writer(vec![], Slot(0));
        f.body.exit = Exit::Branch {
            condition: Literal(Bool, 0),
            yes: Box::new(Block {
                ops: vec![bad],
                exit: Exit::Return(Slot(0)),
            }),
            no: Box::new(Block::returning(Slot(0))),
        };
        let error = f.compile().unwrap_err();
        assert_eq!(error.path, [true]);
        assert_eq!(error.operation, Some(0));
    }
}

#[test]
fn stores_do_not_allocate_slots_and_keep_their_dependencies_live() {
    let mut f = writer(
        vec![
            Op::Binary(Add, Slot(0), 4u32.into()),
            store(Slot(2), Literal(U16, 1)),
            Op::Cast(Truncate, Slot(0), U8),
            store(Slot(2), Slot(3)),
        ],
        0u32.into(),
    );
    let code = f.compile().unwrap();
    assert!(code.writes_memory && !code.reads_memory);
    assert_eq!(code.used_inputs, [0]);
    assert_eq!(code.source.matches("memory_.write(").count(), 2);
    f.body.exit = Exit::Return(Slot(4));
    assert!(f.compile().is_err());
    let literal = writer(vec![store(1u32.into(), 2u32.into())], 3u32.into())
        .compile()
        .unwrap();
    assert!(literal.used_inputs.is_empty() && literal.writes_memory);
}

#[test]
fn compiled_writes_preserve_overlaps_and_fault_prefixes() {
    let load = Op::Load {
        address: Slot(0),
        ty: U32,
    };
    let mut f = writer(vec![load], Slot(2));
    f.body.exit = Exit::Branch {
        condition: Slot(1),
        yes: Box::new(Block {
            ops: vec![
                Op::Binary(Add, Slot(0), 1u32.into()),
                store(Slot(3), Literal(U16, 0xabcd)),
                Op::Cast(Truncate, Slot(2), U8),
                store(Slot(3), Slot(4)),
                load,
            ],
            exit: Exit::Return(Slot(5)),
        }),
        no: Box::new(Block::returning(Slot(2))),
    };
    let mixed = f.compile().unwrap();
    assert!(mixed.reads_memory && mixed.writes_memory);
    let copy = writer(
        vec![load, store(Slot(0), Slot(2)), store(Slot(0), Slot(2))],
        Slot(2),
    )
    .compile()
    .unwrap();
    let mut source = String::from(MEMORY_SOURCE);
    source.push_str(&mixed.source);
    source.push_str(&copy.source.replace("candidate", "copy_twice"));
    source.push_str(
        r#"
#[derive(Default)]
struct Ram {
    bytes:[u8;4], attempts:usize, stop:usize,
}
impl Ram {
    fn check(&mut self) -> Result<(),usize>{
        self.attempts+=1;
        if self.attempts==self.stop {Err(self.stop)} else {Ok(())}
    }
}
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,addr:u32,width:u8)->Result<u32,usize>{
        assert_eq!((addr,width),(0,4));
        self.check()?;
        Ok(u32::from_le_bytes(self.bytes))
    }
    fn write(&mut self,addr:u32,width:u8,value:u32)->Result<(),usize>{
        assert_eq!((addr,width,value),match (self.attempts,width){
            (1,2)=>(1,2,0xabcd), (2,1)=>(1,1,1), (1|2,4)=>(0,4,0x04030201), _=>unreachable!()
        });
        self.check()?;
        self.bytes[addr as usize..addr as usize+width as usize]
            .copy_from_slice(&value.to_le_bytes()[..width as usize]);
        Ok(())
    }
}
fn main(){
    for stop in 1..=5 {
        let mut ram=Ram{bytes:[1,2,3,4],stop,..Ram::default()};
        let result=candidate(0,true,&mut ram);
        assert_eq!(result,if stop<=4{Err(stop)}else{Ok(0x04ab0101)});
        assert_eq!(ram.attempts,stop.min(4));
        assert_eq!(ram.bytes,match stop{1|2=>[1,2,3,4],3=>[1,0xcd,0xab,4],_=>[1,1,0xab,4]});
    }
    let mut ram=Ram{bytes:[1,2,3,4],..Ram::default()};
    assert_eq!(candidate(0,false,&mut ram),Ok(0x04030201));
    assert_eq!(ram.attempts,1);
    ram.attempts=0;
    ram.stop=3;
    assert_eq!(copy_twice(0,&mut ram),Err(3));
    assert_eq!(ram.attempts,3);
}
"#,
    );
    common::compile_and_run("stores", &source);
}

#[test]
fn unreachable_stores_keep_the_read_only_signature() {
    let mut f = writer(
        vec![Op::Load {
            address: Slot(0),
            ty: U32,
        }],
        Slot(2),
    );
    f.body.exit = Exit::Branch {
        condition: Literal(Bool, 0),
        yes: Box::new(Block {
            ops: vec![store(Slot(0), Slot(2))],
            exit: Exit::Return(Slot(2)),
        }),
        no: Box::new(Block::returning(Slot(2))),
    };
    let code = f.compile().unwrap();
    assert!(code.reads_memory && !code.writes_memory);
    assert!(code.source.contains("mut read: impl FnMut"));
    assert!(!code.source.contains("write("));
    assert_eq!(code.used_inputs, [0]);
}
