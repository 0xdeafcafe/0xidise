mod common;
use oxidise::ir::{
    Binary::{Add, Sub},
    Block, Exit, Function, MEMORY_SOURCE, Op, StackLayout,
    Type::{Bool, U32},
    Value::{self, Slot},
};

const LAYOUT: StackLayout = StackLayout {
    pointer: 0,
    first_argument: 4,
    argument_stride: 4,
};

fn leaf(ops: Vec<Op>, value: Value, pointer: Value) -> Block {
    Block {
        ops,
        exit: Exit::ReturnWithStack { value, pointer },
    }
}
fn function(body: Block) -> Function {
    Function {
        inputs: vec![
            ("sp".into(), U32),
            ("enabled".into(), Bool),
            ("other".into(), U32),
        ],
        body,
    }
}

#[test]
fn rejects_missing_layout_invalid_input_and_unchecked_returns() {
    let f = function(leaf(vec![], 7u32.into(), Slot(0)));
    assert!(f.compile().is_err());
    for layout in [
        StackLayout {
            pointer: 3,
            ..LAYOUT
        },
        StackLayout {
            pointer: 1,
            ..LAYOUT
        },
        StackLayout {
            argument_stride: 0,
            ..LAYOUT
        },
        StackLayout {
            first_argument: u32::MAX,
            ..LAYOUT
        },
    ] {
        assert!(f.compile_with_stack(layout).is_err());
    }
    let plain = function(Block::returning(Slot(0)));
    assert!(plain.compile_with_stack(LAYOUT).is_err());
    // Balance is a precondition. A pointer used only for the check drops out.
    let generated = f.compile_with_stack(LAYOUT).unwrap();
    assert!(generated.used_inputs.is_empty());
}

#[test]
fn validates_each_return_in_its_own_scope_before_removing_dead_arms() {
    for bad in [
        Op::Binary(Sub, Slot(3), 4u32.into()),
        Op::Binary(Add, Slot(3), Slot(2)),
        Op::Load {
            address: Slot(3),
            ty: U32,
        },
        Op::Select {
            condition: Slot(1),
            yes: Slot(0),
            no: Slot(3),
        },
    ] {
        let f = function(Block {
            ops: vec![Op::Binary(Sub, Slot(0), 4u32.into())],
            exit: Exit::Branch {
                condition: Value::Literal(Bool, 1),
                yes: Box::new(leaf(
                    vec![Op::Binary(Add, Slot(3), 4u32.into())],
                    1u32.into(),
                    Slot(4),
                )),
                no: Box::new(leaf(vec![bad], 0u32.into(), Slot(4))),
            },
        });
        let err = f.compile_with_stack(LAYOUT).unwrap_err();
        assert_eq!(err.path, [false]);
        assert!(err.message.contains("stack pointer"));
    }
}

#[test]
fn recovers_only_exact_addresses_with_adapter_supplied_spacing() {
    let mut f = function(leaf(
        vec![
            Op::Binary(Sub, Slot(0), 8u32.into()),
            Op::Binary(Add, 24u32.into(), Slot(3)),
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
            Op::Binary(Add, Slot(3), Slot(2)),
            Op::Load {
                address: Slot(6),
                ty: U32,
            },
            Op::Binary(Add, Slot(5), Slot(7)),
            Op::Binary(Add, Slot(3), 8u32.into()),
            Op::Select {
                condition: Slot(1),
                yes: Slot(0),
                no: Slot(9),
            },
        ],
        Slot(8),
        Slot(10),
    ));
    f.inputs[2].0 = "arg_2".into();
    let code = f
        .compile_with_stack(StackLayout {
            first_argument: 8,
            argument_stride: 8,
            ..LAYOUT
        })
        .unwrap();
    assert_eq!(code.used_inputs, [0, 2]);
    assert!(
        code.source
            .contains("let arg_2_addr = sp.wrapping_add(16u32)")
    );
    assert!(code.source.contains("let arg_2_2 = read(arg_2_addr, 4)?"));
    assert!(code.source.contains("wrapping_add(arg_2)"));
    assert!(code.source.contains("let word = read("));
}

#[test]
fn compiled_stack_accesses_preserve_aliases_wraparound_and_faults() {
    let f = function(leaf(
        vec![
            Op::Binary(Sub, Slot(0), 8u32.into()),  // 3
            Op::Binary(Add, Slot(3), 4u32.into()),  // 4
            Op::Binary(Add, Slot(3), 12u32.into()), // 5
            Op::Load {
                address: Slot(5),
                ty: U32,
            }, // 6
            Op::Store {
                address: Slot(4),
                value: Slot(6),
            },
            Op::Store {
                address: Slot(2),
                value: 9u32.into(),
            },
            Op::Load {
                address: Slot(4),
                ty: U32,
            }, // 7
            Op::Binary(Add, Slot(7), Slot(6)),     // 8
            Op::Binary(Add, Slot(4), 4u32.into()), // 9
        ],
        Slot(8),
        Slot(9),
    ));
    let code = f.compile_with_stack(LAYOUT).unwrap();
    assert!(
        code.source
            .contains("let local_4_addr = sp.wrapping_sub(4u32)")
    );
    assert!(
        code.source
            .contains("let arg_1 = memory.read(arg_1_addr, 4)?")
    );
    assert!(
        code.source
            .contains("let local_4 = memory.read(local_4_addr, 4)?")
    );
    assert!(!code.source.contains("wrapping_sub(8u32)"));
    let mut src = format!("{MEMORY_SOURCE}\n{}", code.source);
    src.push_str(
        r#"
struct Ram {
    initial:u32, other:u32, stop:usize, attempts:usize, local:Option<u32>,
}
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        self.attempts+=1;
        assert_eq!(w,4);
        let x=match self.attempts {
            1=>{assert_eq!(a,self.initial.wrapping_add(4)); 6}
            4=>{assert_eq!(a,self.initial.wrapping_sub(4));self.local.unwrap()}
            _=>unreachable!(),
        };
        if self.attempts==self.stop{Err(self.stop)}else{Ok(x)}
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        self.attempts+=1;
        let slot=self.initial.wrapping_sub(4);
        assert_eq!((a,w,v),match self.attempts{
            2=>(slot,4,6),3=>(self.other,4,9),_=>unreachable!()
        });
        if self.attempts==self.stop{return Err(self.stop)}
        if a==slot{self.local=Some(v);}
        Ok(())
    }
}
fn main(){
    for initial in [0u32,1,4,1024,u32::MAX] {
        for alias in [false,true] {
            let other=if alias{initial.wrapping_sub(4)}else{initial.wrapping_add(8)};
            for stop in 1..=5 {
                let mut m=Ram{initial,other,stop,attempts:0,local:None};
                let got=candidate(initial,other,&mut m);
                assert_eq!(got,if stop<5{Err(stop)}else{Ok(if alias{15}else{12})});
                assert_eq!(m.attempts,stop.min(4));
                assert_eq!(m.local,if stop<=2{None}else if alias && stop>3{Some(9)}else{Some(6)});
            }
        }
    }
}
"#,
    );
    common::compile_and_run("stack", &src);
}
