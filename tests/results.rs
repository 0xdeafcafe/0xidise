mod common;
use oxidise::ir::{
    Binary::{Add, Ult},
    Block, Exit, Function, Linker, Op, StackLayout,
    Type::{self, Bool, U32},
    Value::{self, Slot},
};
use std::collections::BTreeMap;

fn function(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("result".into(), U32), ("saved".into(), U32)],
        body: Block { ops, exit },
    }
}

fn tuple(values: Vec<Value>) -> Exit {
    Exit::ReturnMany {
        values,
        pointer: None,
    }
}

fn caller(target: Value, results: Vec<Type>, next: Block) -> Function {
    function(
        vec![],
        Exit::CallMany {
            target,
            arguments: vec![Slot(0), Slot(1)],
            results,
            next: Box::new(next),
        },
    )
}

fn leaf() -> Function {
    // One arm updates the second word. The other preserves its input.
    function(
        vec![
            Op::Binary(Add, Slot(0), 1u32.into()),
            Op::Binary(Ult, Slot(2), Slot(0)),
        ],
        Exit::Branch {
            condition: Slot(3),
            yes: Box::new(Block {
                ops: vec![],
                exit: tuple(vec![Slot(2), 9u32.into(), Slot(3)]),
            }),
            no: Box::new(Block {
                ops: vec![],
                exit: tuple(vec![Slot(2), Slot(1), Slot(3)]),
            }),
        },
    )
}

#[test]
fn branches_return_preserved_or_changed_words_and_a_flag() {
    let next = Block {
        ops: vec![
            Op::Binary(Add, Slot(2), Slot(3)),
            Op::Select {
                condition: Slot(4),
                yes: Slot(3),
                no: Slot(5),
            },
        ],
        exit: Exit::Return(Slot(6)),
    };
    let root = caller(2u32.into(), vec![U32, U32, Bool], next);
    let code = Linker::default()
        .define_all(&BTreeMap::from([(1, (root, None)), (2, (leaf(), None))]))
        .unwrap();
    assert_eq!(code[&2].additional_outputs, [U32, Bool]);
    assert!(code[&1].additional_outputs.is_empty());
    assert_eq!(code[&1].linked_targets, [2]);
    assert!(!code[&1].calls_host);
    let src = format!("{}\n{}\n", code[&2].source, code[&1].source)
        + r#"
fn main(){
    for x in [0,1,7,u32::MAX-1,u32::MAX] {
        for saved in [0,3,u32::MAX] {
            let (value,carry)=x.overflowing_add(1);
            let word=if carry{9}else{saved};
            assert_eq!(sub_00000002(x,saved),(value,word,carry));
            assert_eq!(sub_00000001(x,saved),if carry{9}else{value.wrapping_add(saved)});
        }
    }
}
"#;
    common::compile_and_run("tuple-branch", &src);
}

#[test]
fn errors_stop_before_continuation_and_scalar_links_project_once() {
    let read = function(
        vec![Op::Load {
            address: Slot(0),
            ty: U32,
        }],
        tuple(vec![Slot(2), Slot(1)]),
    );
    let mut linker = Linker::default();
    let mut src = linker.define(1, &read, None).unwrap().source;
    let root = caller(
        1u32.into(),
        vec![U32, U32],
        Block {
            ops: vec![Op::Load {
                address: Slot(3),
                ty: U32,
            }],
            exit: Exit::Return(Slot(4)),
        },
    );
    let code = linker.compile(&root, None).unwrap();
    assert!(code.source.contains("let (_, "));
    src.push_str(&code.source);
    let args = vec![Slot(0), Slot(1)];
    for (id, exit) in [
        (
            2,
            Exit::TailCall {
                target: 1u32.into(),
                arguments: args.clone(),
                pointer: None,
            },
        ),
        (
            3,
            Exit::Call {
                target: 1u32.into(),
                arguments: args,
                next: Box::new(Block::returning(Slot(2))),
            },
        ),
    ] {
        src.push_str(
            &linker
                .define(id, &function(vec![], exit), None)
                .unwrap()
                .source,
        );
    }
    src.push_str(
        r#"
fn main(){
    for fail in [0,1,2]{
        let mut count=0;
        let result=candidate(7,11,|addr,width|{
            count+=1;
            assert_eq!((addr,width),(if count==1{7}else{11},4));
            if count==fail{Err(fail)}else{Ok(33)}
        });
        assert_eq!(count,if fail==1{1}else{2});
        assert_eq!(result,if fail==0{Ok(33)}else{Err(fail)});
    }
    let mut count=0;
    let mut read=|a,w|{assert_eq!((a,w),(7,4));count+=1;Ok::<_,u32>(31)};
    assert_eq!(sub_00000002(7,11,&mut read),Ok(31));
    assert_eq!(sub_00000003(7,11,&mut read),Ok(31));
    assert_eq!(count,2);
    assert_eq!(sub_00000002(7,11,|_,_| Err(4)),Err(4));
}
"#,
    );
    common::compile_and_run("tuple-faults", &src);
}

#[test]
fn rejects_missing_dynamic_recursive_and_mismatched_tuple_definitions() {
    let mut linker = Linker::default();
    let root = caller(1u32.into(), vec![U32, U32, Bool], Block::returning(Slot(2)));
    assert!(root.compile().is_err());
    assert!(
        linker
            .define_all(&BTreeMap::from([(1, (root, None))]))
            .is_err()
    );
    linker.define(1, &leaf(), None).unwrap();
    for (target, results, slot) in [
        (Slot(0), vec![U32, U32, Bool], 2),
        (1u32.into(), vec![U32], 2),
        (1u32.into(), vec![U32, Bool, U32], 2),
        (1u32.into(), vec![U32, U32], 2),
        (1u32.into(), vec![U32, U32, Bool], 5),
    ] {
        assert!(
            linker
                .compile(&caller(target, results, Block::returning(Slot(slot))), None)
                .is_err()
        );
    }
    for values in [vec![], vec![Slot(0)], vec![Slot(0), Slot(2)]] {
        assert!(function(vec![], tuple(values)).compile().is_err());
    }
    let mut wrong = leaf();
    if let Exit::Branch { yes, .. } = &mut wrong.body.exit {
        yes.exit = tuple(vec![Slot(2), Slot(3), Slot(1)]);
    }
    assert!(wrong.compile().is_err());
}

#[test]
fn stack_balance_is_checked_before_and_after_a_tuple_call() {
    let layout = StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    let mut linker = Linker::default();
    let mut callee = function(
        vec![],
        Exit::ReturnMany {
            values: vec![Slot(1), Slot(0)],
            pointer: Some(Slot(1)),
        },
    );
    assert!(linker.define(1, &callee, Some(layout)).is_err());
    if let Exit::ReturnMany { pointer, .. } = &mut callee.body.exit {
        *pointer = Some(Slot(0));
    }
    linker.define(1, &callee, Some(layout)).unwrap();
    for pointer in [Slot(0), Slot(2), Slot(3)] {
        let root = caller(
            1u32.into(),
            vec![U32, U32],
            Block {
                ops: vec![],
                exit: Exit::ReturnWithStack {
                    value: Slot(3),
                    pointer,
                },
            },
        );
        assert_eq!(
            linker.compile(&root, Some(layout)).is_ok(),
            pointer == Slot(0)
        );
    }
}

#[test]
fn computed_target_and_result_slots_survive_branch_simplification() {
    let mut linker = Linker::default();
    let mut root = caller(Slot(2), vec![U32, U32, Bool], Block::returning(Slot(4)));
    root.body
        .ops
        .push(Op::Binary(Add, 1u32.into(), 1u32.into()));
    let code = linker
        .define_all(&BTreeMap::from([(1, (root, None)), (2, (leaf(), None))]))
        .unwrap();
    assert_eq!(code[&1].linked_targets, [2]);
    assert!(code[&1].source.contains("let (_, result_2, _)"));
    // A known mismatch is rejected even on a dead branch.
    let bad = caller(2u32.into(), vec![U32, Bool], Block::returning(Slot(2)));
    let dead = function(
        vec![],
        Exit::Branch {
            condition: Value::Literal(Bool, 0),
            yes: Box::new(bad.body),
            no: Box::new(Block::returning(0u32.into())),
        },
    );
    let error = linker.compile(&dead, None).unwrap_err();
    assert_eq!(error.path, [true]);
    assert_eq!(error.message, "linked result types differ from call");
}
