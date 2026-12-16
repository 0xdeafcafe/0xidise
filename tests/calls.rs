mod common;
use oxidise::ir::{
    Binary::{Add, Sub},
    Block, Exit, Function, HOST_SOURCE, MEMORY_SOURCE, Op, StackLayout,
    Type::{Bool, U32},
    Value::{self, Slot},
};

fn function(exit: Exit) -> Function {
    Function {
        inputs: vec![
            ("host".into(), U32),
            ("result".into(), U32),
            ("enabled".into(), Bool),
        ],
        body: Block { ops: vec![], exit },
    }
}

fn tail(target: Value, args: Vec<Value>, pointer: Option<Value>) -> Exit {
    Exit::TailCall {
        target,
        arguments: args,
        pointer,
    }
}

#[test]
fn rejects_bad_targets_arguments_and_continuation_slots() {
    for exit in [
        tail(Slot(2), vec![], None),
        tail(Slot(0), vec![Slot(3)], None),
        Exit::Call {
            target: Slot(3),
            arguments: vec![],
            next: Box::new(Block::returning(Slot(3))),
        },
        Exit::Call {
            target: Slot(0),
            arguments: vec![Slot(2)],
            next: Box::new(Block::returning(Slot(3))),
        },
        Exit::Call {
            target: Slot(0),
            arguments: vec![],
            next: Box::new(Block::returning(Slot(4))),
        },
    ] {
        assert!(function(exit).compile().is_err());
    }
}

#[test]
fn result_is_local_to_the_continuation_and_unreachable_calls_disappear() {
    let mut f = function(Exit::Branch {
        condition: Value::Literal(Bool, 0),
        yes: Box::new(Block {
            ops: vec![],
            exit: Exit::Call {
                target: Slot(1),
                arguments: vec![Slot(0)],
                next: Box::new(Block::returning(Slot(3))),
            },
        }),
        no: Box::new(Block::returning(Slot(3))),
    });
    assert_eq!(f.compile().unwrap_err().path, [false]);
    if let Exit::Branch { no, .. } = &mut f.body.exit {
        no.exit = Exit::Return(Slot(1))
    }
    let code = f.compile().unwrap();
    assert_eq!(code.used_inputs, [1]);
    assert!(!code.calls_host);
    assert!(!code.source.contains("dispatch"));
}

#[test]
fn tail_transfer_needs_a_restored_stack_and_call_results_are_unknown() {
    let layout = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    for pointer in [None, Some(Slot(3)), Some(Slot(4)), Some(Slot(0))] {
        let f = function(Exit::Call {
            target: Slot(1),
            arguments: vec![],
            next: Box::new(Block {
                ops: vec![
                    Op::Binary(Sub, Slot(0), 4u32.into()),
                    Op::Binary(Add, Slot(4), 4u32.into()),
                ],
                exit: tail(Slot(1), vec![Slot(3)], pointer),
            }),
        });
        assert_eq!(
            f.compile_with_stack(layout).is_ok(),
            pointer == Some(Slot(0))
        );
        assert!(
            f.compile_with_stack(StackLayout {
                pointer: 2,
                ..layout
            })
            .is_err()
        );
    }
}

#[test]
fn calls_with_unused_results_still_execute_in_order() {
    let f = function(Exit::Call {
        target: Slot(0),
        arguments: vec![Slot(1)],
        next: Box::new(Block {
            ops: vec![],
            exit: Exit::Call {
                target: Slot(0),
                arguments: vec![Slot(1)],
                next: Box::new(Block::returning(1u32.into())),
            },
        }),
    });
    let code = f.compile().unwrap();
    assert!(code.calls_host && !code.reads_memory && !code.writes_memory);
    assert_eq!(code.source.matches("let _ = host_.dispatch(").count(), 2);
    assert_eq!(code.used_inputs, [0, 1]);
}

#[test]
fn compiled_calls_share_state_short_circuit_errors_and_resume_once() {
    // A computed target is read before the store overwrites the same word.
    let mut f = function(Exit::Branch {
        condition: Slot(2),
        yes: Box::new(Block {
            ops: vec![
                Op::Load {
                    address: Slot(1),
                    ty: U32,
                },
                Op::Store {
                    address: Slot(1),
                    value: Slot(0),
                },
            ],
            exit: Exit::Call {
                target: Slot(3),
                arguments: vec![Slot(0), Slot(1)],
                next: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(1),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(4), Slot(5)),
                    ],
                    exit: tail(17u32.into(), vec![Slot(6)], None),
                }),
            },
        }),
        no: Box::new(Block::returning(Slot(0))),
    });
    let code = f.compile().unwrap();
    assert!(code.calls_host && code.reads_memory && code.writes_memory);
    assert_eq!(code.used_inputs, [0, 1, 2]);
    assert!(code.source.contains("let result_2 = host_.dispatch("));
    let mut src = format!("{MEMORY_SOURCE}\n{HOST_SOURCE}\n{}", code.source);
    f.body.exit = Exit::Call {
        target: 1u32.into(),
        arguments: vec![],
        next: Box::new(Block {
            ops: vec![],
            exit: Exit::Call {
                target: 2u32.into(),
                arguments: vec![Slot(3)],
                next: Box::new(Block::returning(Slot(4))),
            },
        }),
    };
    src.push_str(&f.compile().unwrap().source.replace("candidate", "sequence"));
    src.push_str(
        r#"
struct Bus { step:usize, stop:usize, word:u32 }
impl Bus {
    fn attempt(&mut self)->Result<(),usize>{
        self.step+=1;
        if self.stop==self.step {Err(self.step)} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((a,w),(90,4)); self.attempt()?; Ok(self.word)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!((a,w,v),(90,4,22)); self.attempt()?; self.word=v; Ok(())
    }
}
impl Host for Bus {
    fn dispatch(&mut self,k:Transfer,t:u32,args:&[u32])->Result<u32,usize>{
        self.attempt()?;
        match (k,t,args) {
            (Transfer::Call,7,[22,90])=>{assert_eq!(self.word,22);self.word=8;Ok(41)}
            (Transfer::Tail,17,[49])=>Ok(73),
            (Transfer::Call,1,[])=>Ok(101),
            (Transfer::Call,2,[101])=>Ok(102),
            _=>Err(99)
        }
    }
}
fn main(){
    for stop in 1..=6{
        let mut bus=Bus{step:0,stop,word:7};
        assert_eq!(candidate(22,90,false,&mut bus),Ok(22));
        assert_eq!(bus.step,0);
        let got=candidate(22,90,true,&mut bus);
        assert_eq!(got,if stop<6{Err(stop)}else{Ok(73)});
        assert_eq!(bus.step,stop.min(5));
        assert_eq!(bus.word,match stop{1|2=>7,3=>22,_=>8});
    }
    let mut bus=Bus{step:0,stop:0,word:55};
    assert_eq!(candidate(22,90,true,&mut bus),Err(99));
    assert_eq!(bus.step,3);
    assert_eq!(sequence(&mut bus),Ok(102));
    assert_eq!(bus.step,5);
}
"#,
    );
    common::compile_and_run("calls", &src);
}
