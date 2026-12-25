mod common;
use oxidise::ir::{
    Binary::*,
    Block, Exit, Function, Linker, Op,
    Type::U32,
    Value::{self, Slot},
};

fn function(body: Block) -> Function {
    Function {
        inputs: vec![("key".into(), U32)],
        body,
    }
}

// Each arm loads from a distinct address unless two cases share the same
// destination. Any intermediate read must still happen on exactly its path.
fn ladder(i: usize, effect: bool) -> Block {
    if i == 4 {
        return Block::returning(77u32.into());
    }
    let mut ops = vec![];
    if effect && i == 2 {
        ops.push(Op::Load {
            address: 88u32.into(),
            ty: U32,
        });
    }
    let test = 1 + i + usize::from(effect && i >= 2);
    let literal = [1, 3, 7, u32::MAX][i];
    let reversed = i % 2 == 1;
    ops.push(if reversed {
        Op::Binary(Ne, literal.into(), Slot(0))
    } else {
        Op::Binary(Eq, Slot(0), literal.into())
    });
    let hit = Box::new(Block {
        ops: vec![Op::Load {
            address: if i < 2 { 9u32.into() } else { literal.into() },
            ty: U32,
        }],
        exit: Exit::Return(Slot(test + 1)),
    });
    let rest = Box::new(ladder(i + 1, effect));
    let (yes, no) = if reversed { (rest, hit) } else { (hit, rest) };
    Block {
        ops,
        exit: Exit::Branch {
            condition: Slot(test),
            yes,
            no,
        },
    }
}

#[test]
fn matches_share_equal_arms_and_preserve_lazy_reads() {
    let f = function(ladder(0, false)).compile().unwrap();
    assert!(
        f.source.contains("match key") && f.source.contains("1u32 | 3u32"),
        "{}",
        f.source
    );
    assert!(!f.source.contains("if "));
    let checks = r#"
fn main(){
    for (key,addr) in [(1,9),(3,9),(7,7),(u32::MAX,u32::MAX)] {
        let mut events=vec![];
        assert_eq!(candidate(key,|a,w|{events.push((a,w));Ok::<_,u8>(a)}),Ok(addr));
        assert_eq!(events,[(addr,4)]);
        assert_eq!(candidate(key,|_,_| Err(42)),Err(42));
    }
    assert_eq!(candidate(5,|_,_|->Result<u32,u8>{panic!()}),Ok(77));
}"#;
    common::compile_and_run("case-reads", &(f.source + checks));
}

#[test]
fn guards_never_hoist_an_effect_between_tests() {
    let f = function(ladder(0, true)).compile().unwrap();
    assert!(
        !f.source.contains("match key") && f.source.contains("return read("),
        "{}",
        f.source
    );
    common::compile_and_run(
        "guard-read",
        &(f.source
            + r#"
fn main(){
    for (key,expected) in [(1,vec![9]),(3,vec![9]),(7,vec![88,7]),(5,vec![88])] {
        let mut events=vec![];
        let answer=candidate(key,|a,_|{events.push(a);Ok::<_,u8>(a)});
        assert_eq!(events,expected);
        assert_eq!(answer,Ok(if key==5{77}else{*expected.last().unwrap()}));
    }
    assert_eq!(candidate(7,|a,_|Err(a)),Err(88));
}"#),
    );
}

fn repeat() -> Function {
    Function {
        inputs: ["left", "right", "count"].map(|s| (s.into(), U32)).to_vec(),
        body: Block {
            ops: vec![Op::Binary(Eq, Slot(2), 0u32.into())],
            exit: Exit::Branch {
                condition: Slot(3),
                yes: Box::new(Block::returning(Slot(0))),
                no: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(1),
                            ty: U32,
                        },
                        Op::Binary(Sub, Slot(2), 1u32.into()),
                    ],
                    exit: Exit::TailCall {
                        target: 12u32.into(),
                        arguments: vec![Slot(1), Slot(0), Slot(5)],
                        pointer: None,
                    },
                }),
            },
        },
    }
}

#[test]
fn self_tail_loop_swaps_arguments_and_stops_on_faults() {
    let resolve = |_| Ok(Some((repeat(), None)));
    let raw = Linker::default().link_from([12], resolve).unwrap();
    assert!(raw.functions[&12].calls_host);
    assert_eq!(raw.boundaries.len(), 1);
    let g = Linker::default()
        .with_tail_loops()
        .link_named([12], resolve)
        .unwrap();
    assert!(g.boundaries.is_empty());
    let f = &g.functions[&12];
    assert!(f.source.contains("loop {") && !f.calls_host && f.reads_memory);
    assert_eq!(f.used_inputs, [0, 1, 2]);
    common::compile_and_run(
        "loop-read",
        &(f.source.clone()
            + r#"
fn main(){
    for n in [0,1,2,17,100_001] {
        let mut i=0;
        let result=sub_0000000c(11,22,n,|a,w|{
            assert_eq!(w,4);assert_eq!(a,if i%2==0{22}else{11});
            i+=1;Ok::<_,u32>(0)
        });
        assert_eq!(result,Ok(if n%2==0{11}else{22}));
        assert_eq!(i,n);
    }
    let mut count=0;
    assert_eq!(sub_0000000c(11,22,10,|_,_|{count+=1;if count==3{Err(7)}else{Ok(0)}}),Err(7));
    assert_eq!(count,3);
}"#),
    );
}

#[test]
fn malformed_reentry_rolls_back_and_indirect_tails_keep_the_host() {
    let mut linker = Linker::default().with_tail_loops();
    let tail = |target: Value| {
        function(Block {
            ops: vec![],
            exit: Exit::TailCall {
                target,
                arguments: vec![],
                pointer: None,
            },
        })
    };
    assert!(
        linker
            .link_from([1], |_| Ok(Some((tail(1u32.into()), None))))
            .is_err()
    );
    let g = linker
        .link_from([1], |_| Ok(Some((tail(Slot(0)), None))))
        .unwrap();
    assert!(g.functions[&1].calls_host);
    assert!(!g.functions[&1].source.contains("loop {"));
}

#[test]
fn repeated_guards_keep_intervening_reads_on_each_path() {
    // Recomputing a pure comparison yields the same flag in either arm.
    let arm = |address: u32| {
        Box::new(Block {
            ops: vec![
                Op::Load {
                    address: address.into(),
                    ty: U32,
                },
                Op::Binary(Eq, Slot(0), 0u32.into()),
            ],
            exit: Exit::Branch {
                condition: Slot(3),
                yes: Box::new(Block::returning(Slot(2))),
                no: Box::new(Block::returning(7u32.into())),
            },
        })
    };
    let f = function(Block {
        ops: vec![Op::Binary(Eq, Slot(0), 0u32.into())],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: arm(16),
            no: arm(32),
        },
    })
    .compile()
    .unwrap();
    assert_eq!(f.source.matches("if ").count(), 1, "{}", f.source);
    common::compile_and_run(
        "known-guard",
        &(f.source
            + r#"
fn main() {
    for (key, address, result) in [(0, 16, 16), (1, 32, 7)] {
        let mut events = vec![];
        assert_eq!(candidate(key, |a, w| { events.push((a,w)); Ok::<_, ()>(a) }), Ok(result));
        assert_eq!(events, [(address, 4)]);
        assert_eq!(candidate(key, |a, _| Err(a)), Err(address));
    }
}"#),
    );
}

#[test]
fn rereading_the_same_address_can_change_a_branch() {
    let test = |slot| {
        vec![
            Op::Load {
                address: Slot(0),
                ty: U32,
            },
            Op::Binary(Eq, Slot(slot), 0u32.into()),
        ]
    };
    let f = function(Block {
        ops: test(1),
        exit: Exit::Branch {
            condition: Slot(2),
            yes: Box::new(Block {
                ops: test(3),
                exit: Exit::Branch {
                    condition: Slot(4),
                    yes: Box::new(Block::returning(1u32.into())),
                    no: Box::new(Block::returning(2u32.into())),
                },
            }),
            no: Box::new(Block::returning(3u32.into())),
        },
    })
    .compile()
    .unwrap();
    common::compile_and_run(
        "fresh-guard",
        &(f.source
            + r#"
fn main() {
    for (reads, result) in [(vec![0, 0], 1), (vec![0, 1], 2), (vec![1], 3)] {
        let mut values = reads.into_iter();
        assert_eq!(candidate(16, |a, w| {
            assert_eq!((a, w), (16, 4));
            values.next().ok_or(())
        }), Ok(result));
        assert_eq!(values.next(), None);
    }
}"#),
    );
}

fn range_function(lower: Op, upper: Op, effect: bool) -> Function {
    let zero = || Box::new(Block::returning(0u32.into()));
    let mut ops = vec![upper];
    if effect {
        ops.push(Op::Load {
            address: 12u32.into(),
            ty: U32,
        });
    }
    function(Block {
        ops: vec![lower],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: zero(),
            no: Box::new(Block {
                ops,
                exit: Exit::Branch {
                    condition: Slot(2),
                    yes: Box::new(Block::returning(1u32.into())),
                    no: zero(),
                },
            }),
        },
    })
}

#[test]
fn signed_and_unsigned_ranges_use_the_original_comparison_width() {
    let signed = range_function(
        Op::Binary(Sle, Slot(0), (-3i32 as u32).into()),
        Op::Binary(Slt, Slot(0), 4u32.into()),
        false,
    )
    .compile()
    .unwrap()
    .source;
    assert!(signed.contains("(-2..=3).contains"), "{signed}");
    let unsigned = range_function(
        Op::Binary(Ult, Slot(0), 5u32.into()),
        Op::Binary(Ule, Slot(0), 7u32.into()),
        false,
    )
    .compile()
    .unwrap()
    .source;
    assert!(unsigned.contains("(5..=7).contains"), "{unsigned}");
    let src = signed.replace("candidate", "signed")
        + &unsigned
        + r#"
fn main(){
    for x in (0..256u32).chain(u32::MAX-255..=u32::MAX).chain([0x80000000,0x7fffffff]) {
        assert_eq!(signed(x), u32::from((x as i32) > -3 && (x as i32) < 4));
        assert_eq!(candidate(x), u32::from((5..=7).contains(&x)));
    }
}"#;
    common::compile_and_run("range-signed", &src);
}

#[test]
fn range_recovery_rejects_mixed_signs_and_preserves_a_fallible_read() {
    let lower = Op::Binary(Slt, Slot(0), 5u32.into());
    let mixed = range_function(lower, Op::Binary(Ule, Slot(0), 7u32.into()), false)
        .compile()
        .unwrap();
    assert!(!mixed.source.contains(".contains("));
    let f = range_function(lower, Op::Binary(Sle, Slot(0), 7u32.into()), true)
        .compile()
        .unwrap();
    assert!(!f.source.contains(".contains("));
    common::compile_and_run(
        "range-read",
        &(f.source
            + r#"
fn main(){
    assert_eq!(candidate(4, |_,_| Err(42)),Ok(0));
    assert_eq!(candidate(5, |a,_| Err(a)),Err(12));
    assert_eq!(candidate(9, |a,_| Err(a)),Err(12));
}"#),
    );
}

#[test]
fn portable_loop_updates_are_parallel_and_keep_the_outer_scope() {
    let make = |values| {
        function(Block {
            ops: vec![],
            exit: Exit::Loop {
                initial: vec![Slot(0), 11u32.into(), 29u32.into()],
                body: Box::new(Block {
                    ops: vec![Op::Binary(Ne, Slot(1), 0u32.into())],
                    exit: Exit::Branch {
                        condition: Slot(4),
                        yes: Box::new(Block {
                            ops: vec![Op::Binary(Sub, Slot(1), 1u32.into())],
                            exit: Exit::Continue(values),
                        }),
                        no: Box::new(Block {
                            ops: vec![Op::Binary(Add, Slot(2), Slot(0))],
                            exit: Exit::Return(Slot(5)),
                        }),
                    },
                }),
            },
        })
    };
    let compiled = make(vec![Slot(5), Slot(3), Slot(2)]).compile().unwrap();
    assert!(
        compiled.source.contains("while remaining != 0u32 {"),
        "{}",
        compiled.source
    );
    assert!(!compiled.source.contains("continue;"));
    common::compile_and_run(
        "portable-loop",
        &format!(
            r#"{}
fn main() {{
    assert_eq!(candidate(0),11);
    assert_eq!(candidate(1),30);
    assert_eq!(candidate(2),13);
    assert_eq!(candidate(101),130);
}}"#,
            compiled.source
        ),
    );
    assert!(make(vec![Slot(5)]).compile().is_err());
    assert!(make(vec![Slot(4), Slot(3), Slot(2)]).compile().is_err());
    assert!(
        function(Block {
            ops: vec![],
            exit: Exit::Continue(vec![])
        })
        .compile()
        .is_err()
    );
}

#[test]
fn loop_guards_drop_impossible_arms_and_preserve_every_read() {
    let read = |address: u32| Op::Load {
        address: address.into(),
        ty: U32,
    };
    // The first comparison is always false. The repeated comparison in
    // each arm is fixed for this iteration, but the next load may differ.
    let nonzero = Op::Binary(Ne, Slot(1), 0u32.into());
    let arm = |address, yes, no| {
        Box::new(Block {
            ops: vec![read(address), nonzero],
            exit: Exit::Branch {
                condition: Slot(5),
                yes: Box::new(Block {
                    ops: vec![],
                    exit: yes,
                }),
                no: Box::new(Block {
                    ops: vec![],
                    exit: no,
                }),
            },
        })
    };
    let f = function(Block {
        ops: vec![],
        exit: Exit::Loop {
            initial: vec![],
            body: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: Slot(0),
                        ty: U32,
                    },
                    Op::Binary(Ult, Slot(1), 0u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(2),
                    yes: Box::new(Block {
                        ops: vec![Op::StoreFence],
                        exit: Exit::Return(99u32.into()),
                    }),
                    no: Box::new(Block {
                        ops: vec![nonzero],
                        exit: Exit::Branch {
                            condition: Slot(3),
                            yes: arm(16, Exit::Continue(vec![]), Exit::Return(111u32.into())),
                            no: arm(32, Exit::Return(222u32.into()), Exit::Return(Slot(4))),
                        },
                    }),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert!(!f.writes_memory, "{}", f.source);
    for dead in ["< 0u32", "111u32", "222u32"] {
        assert!(!f.source.contains(dead), "{}", f.source);
    }
    common::compile_and_run(
        "loop-guards",
        &(f.source
            + r#"
fn main(){
    let reads=[(8,2),(16,7),(8,1),(16,8),(8,0),(32,9)];
    for fail in 0..=reads.len() {
        let mut i=0;
        let result=candidate(8,|a,w|{
            let (expected,value)=reads[i];
            assert_eq!((a,w),(expected,4));
            i+=1;
            if i==fail+1 { Err(fail) } else { Ok(value) }
        });
        assert_eq!(i,(fail+1).min(reads.len()));
        assert_eq!(result,if fail==reads.len() { Ok(9) } else { Err(fail) });
    }
}"#),
    );
}

#[test]
fn retaining_the_only_loop_exit_keeps_the_enclosing_guard_fact() {
    // A nonzero key means the inner loop can only leave via a fault.
    // Its untaken return still establishes the loop's result type. The
    // same flag remains true in the sibling after simplifying the loop.
    let spin = Block {
        ops: vec![],
        exit: Exit::Loop {
            initial: vec![],
            body: Box::new(Block {
                ops: vec![],
                exit: Exit::Branch {
                    condition: Slot(1),
                    yes: Box::new(Block {
                        ops: vec![Op::Load {
                            address: 16u32.into(),
                            ty: U32,
                        }],
                        exit: Exit::Continue(vec![]),
                    }),
                    no: Box::new(Block::returning(91u32.into())),
                },
            }),
        },
    };
    let f = function(Block {
        ops: vec![Op::Binary(Ne, Slot(0), 0u32.into())],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: 8u32.into(),
                        ty: U32,
                    },
                    Op::Binary(Ne, Slot(2), 0u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: Box::new(spin),
                    no: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Branch {
                            condition: Slot(1),
                            yes: Box::new(Block::returning(7u32.into())),
                            no: Box::new(Block {
                                ops: vec![Op::StoreFence],
                                exit: Exit::Return(88u32.into()),
                            }),
                        },
                    }),
                },
            }),
            no: Box::new(Block::returning(0u32.into())),
        },
    })
    .compile()
    .unwrap();
    assert!(!f.writes_memory, "{}", f.source);
    common::compile_and_run(
        "loop-only-exit",
        &(f.source
            + r#"
fn main(){
    assert_eq!(candidate(0,|_,_| Err(42)),Ok(0));
    assert_eq!(candidate(1,|a,_| { assert_eq!(a,8); Ok::<_,()>(0) }),Ok(7));
    let mut trace=vec![];
    assert_eq!(candidate(1,|a,_|{
        trace.push(a);
        if trace.len()==3 { Err(a) } else { Ok(1) }
    }),Err(16));
    assert_eq!(trace,[8,16,16]);
}"#),
    );
}

#[test]
fn an_optional_update_shares_loop_latches_and_faulting_suffixes() {
    let arm = |update: bool, address: u32| {
        let mut ops = vec![Op::Binary(Shr, Slot(1), 1u32.into())];
        if update {
            ops.push(Op::Binary(Xor, Slot(5), 0x82f63b78u32.into()));
        }
        let value = 5 + usize::from(update);
        ops.push(Op::Binary(Sub, Slot(2), 1u32.into()));
        ops.push(Op::Binary(Ne, Slot(2), 1u32.into()));
        Box::new(Block {
            ops,
            exit: Exit::Branch {
                condition: Slot(value + 2),
                yes: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Continue(vec![Slot(value), Slot(value + 1)]),
                }),
                no: Box::new(Block {
                    ops: vec![
                        Op::Store {
                            address: 12u32.into(),
                            value: Slot(value),
                        },
                        Op::StoreFence,
                        Op::Load {
                            address: address.into(),
                            ty: U32,
                        },
                        Op::Binary(Xor, Slot(value + 3), Slot(value)),
                    ],
                    exit: Exit::Return(Slot(value + 4)),
                }),
            },
        })
    };
    let make = |address| {
        function(Block {
            ops: vec![],
            exit: Exit::Loop {
                initial: vec![Slot(0), 8u32.into()],
                body: Box::new(Block {
                    ops: vec![
                        Op::Binary(And, Slot(1), 1u32.into()),
                        Op::Binary(Eq, Slot(3), 0u32.into()),
                    ],
                    exit: Exit::Branch {
                        condition: Slot(4),
                        yes: arm(false, 16),
                        no: arm(true, address),
                    },
                }),
            },
        })
        .compile()
        .unwrap()
        .source
    };
    let shared = make(16);
    for effect in [".write(", ".store_fence(", ".read("] {
        assert_eq!(shared.matches(effect).count(), 1, "{shared}");
    }
    // A single changed load deep in the exit path prevents the merge.
    let different = make(20);
    assert_eq!(different.matches(".write(").count(), 2, "{different}");
    common::compile_and_run(
        "shared-loop-suffix",
        &(oxidise::ir::MEMORY_SOURCE.to_owned()
            + &shared
            + r#"
struct Bus { fail:usize, events:Vec<u32>, expected:u32 }
impl Bus {
    fn event(&mut self, a:u32) -> Result<(),usize> {
        self.events.push(a);
        if self.events.len()==self.fail { Err(self.fail) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((w,x),(4,self.expected));
        self.event(a)
    }
    fn store_fence(&mut self)->Result<(),usize>{ self.event(0) }
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!(w,4);
        self.event(a)?;
        Ok(37)
    }
}
fn main(){
    for key in (0..256u32).chain([u32::MAX,0x80000000]) {
        let expected=(0..8).fold(key,|v,_| (v>>1) ^ (0u32.wrapping_sub(v&1)&0x82f63b78));
        for fail in 1..=4 {
            let mut bus=Bus{ fail,events:vec![],expected };
            assert_eq!(candidate(key,&mut bus),if fail<=3 { Err(fail) } else { Ok(expected^37) });
            assert_eq!(bus.events,[12,0,16][..fail.min(3)]);
        }
    }
}"#),
    );
}

#[test]
fn different_address_expressions_share_a_read_but_indirect_loads_stay_lazy() {
    let load = |address| Op::Load { address, ty: U32 };
    let arm = |base| {
        Box::new(Block {
            ops: vec![base, load(Slot(2))],
            exit: Exit::Return(Slot(3)),
        })
    };
    let make = |a, b| {
        function(Block {
            ops: vec![Op::Binary(Eq, Slot(0), 0u32.into())],
            exit: Exit::Branch {
                condition: Slot(1),
                yes: arm(a),
                no: arm(b),
            },
        })
        .compile()
        .unwrap()
        .source
    };
    let direct = make(
        Op::Binary(Add, Slot(0), 12u32.into()),
        Op::Binary(Sub, Slot(0), 4u32.into()),
    );
    assert_eq!(direct.matches("read(").count(), 1, "{direct}");
    let indirect = make(load(8u32.into()), load(16u32.into()));
    common::compile_and_run(
        "shared-read",
        &(direct.replace("candidate", "direct")
            + &indirect
            + r#"
fn main(){
    for (key,addr,base) in [(0,12,8),(2,u32::MAX-1,16),(40,36,16)] {
        assert_eq!(direct(key,|a,_| Err(a)),Err(addr));
        let mut events=vec![];
        assert_eq!(candidate(key,|a,_|{ events.push(a); Ok::<_,()>(a+4) }),Ok(base+8));
        assert_eq!(events,[base,base+4]);
        assert_eq!(candidate(key,|a,_| Err(a)),Err(base));
    }
}"#),
    );
}

#[test]
fn dead_loop_updates_drop_their_inputs_but_keep_faulting_loads() {
    // The accumulator and its seed are unobservable. The load feeding its
    // update must still execute once for every successful iteration.
    let f = Function {
        inputs: vec![("count".into(), U32), ("seed".into(), U32)],
        body: Block {
            ops: vec![],
            exit: Exit::Loop {
                initial: vec![Slot(0), Slot(1)],
                body: Box::new(Block {
                    ops: vec![Op::Binary(Ne, Slot(2), 0u32.into())],
                    exit: Exit::Branch {
                        condition: Slot(4),
                        yes: Box::new(Block {
                            ops: vec![
                                Op::Load {
                                    address: Slot(2),
                                    ty: U32,
                                },
                                Op::Binary(Add, Slot(3), Slot(5)),
                                Op::Binary(Sub, Slot(2), 1u32.into()),
                            ],
                            exit: Exit::Continue(vec![Slot(7), Slot(6)]),
                        }),
                        no: Box::new(Block {
                            ops: vec![],
                            exit: Exit::Return(Slot(0)),
                        }),
                    },
                }),
            },
        },
    };
    let compiled = f.compile().unwrap();
    assert!(!compiled.source.contains("seed"));
    assert!(!compiled.source.contains("wrapping_add"));
    common::compile_and_run(
        "dead-loop",
        &format!(
            r#"{}
fn main() {{
    let mut trace=vec![];
    assert_eq!(candidate(3,|a,w|{{trace.push((a,w)); if a==2 {{Err(())}} else {{Ok(99)}}}}),Err(()));
    assert_eq!(trace,[(3,4),(2,4)]);
}}"#,
            compiled.source
        ),
    );
}

#[test]
fn inverted_scan_checks_each_word_once_and_preserves_early_return() {
    // Exit at a zero sentinel. The body also exits before wrapping at MAX.
    let f = function(Block {
        ops: vec![],
        exit: Exit::Loop {
            initial: vec![Slot(0)],
            body: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: Slot(1),
                        ty: U32,
                    },
                    Op::Binary(Eq, Slot(2), 0u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: Box::new(Block::returning(Slot(1))),
                    no: Box::new(Block {
                        ops: vec![Op::Binary(Eq, Slot(1), u32::MAX.into())],
                        exit: Exit::Branch {
                            condition: Slot(4),
                            yes: Box::new(Block::returning(99u32.into())),
                            no: Box::new(Block {
                                ops: vec![Op::Binary(Add, Slot(1), 4u32.into())],
                                exit: Exit::Continue(vec![Slot(5)]),
                            }),
                        },
                    }),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert!(
        f.source.contains("while read(source, 4)? != 0u32 {"),
        "{}",
        f.source
    );
    common::compile_and_run(
        "while-scan",
        &(f.source
            + r#"
fn main() {
    for start in [0,8] {
        let mut reads = Vec::new();
        let result = candidate(start,|a,w| {
            assert_eq!(w,4);
            reads.push(a);
            Ok::<_,()>(u32::from(a != 8))
        });
        assert_eq!(result,Ok(8));
        assert_eq!(reads,(start..=8).step_by(4).collect::<Vec<_>>());
    }
    for fault in [0,4,8] {
        let mut trace=vec![];
        assert_eq!(candidate(0,|a,_|{trace.push(a); if a==fault {Err(a)} else {Ok(1)}}),Err(fault));
        assert_eq!(trace,(0..=fault).step_by(4).collect::<Vec<_>>());
    }
    assert_eq!(candidate(u32::MAX,|a,_| {assert_eq!(a,u32::MAX); Ok::<_,()>(1)}),Ok(99));
}"#),
    );
}

#[test]
fn a_header_value_used_after_exit_stays_in_scope() {
    let f = function(Block {
        ops: vec![],
        exit: Exit::Loop {
            initial: vec![Slot(0)],
            body: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: Slot(1),
                        ty: U32,
                    },
                    Op::Binary(Ult, Slot(2), 9u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: Box::new(Block {
                        ops: vec![Op::Binary(Add, Slot(1), 4u32.into())],
                        exit: Exit::Continue(vec![Slot(4)]),
                    }),
                    no: Box::new(Block::returning(Slot(2))),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert!(f.source.contains("loop {"), "{}", f.source);
    common::compile_and_run(
        "loop-last-read",
        &(f.source
            + r#"
fn main(){
    let mut trace=vec![];
    let result=candidate(0,|a,_|{trace.push(a);Ok::<_,()>(a)});
    assert_eq!(result,Ok(12));
    assert_eq!(trace,[0,4,8,12]);
}"#),
    );
}

#[test]
fn pretest_keeps_the_continue_that_skips_a_second_update() {
    let f = function(Block {
        ops: vec![],
        exit: Exit::Loop {
            initial: vec![Slot(0), 0u32.into()],
            body: Box::new(Block {
                ops: vec![Op::Binary(Ne, Slot(1), 0u32.into())],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: Box::new(Block {
                        ops: vec![
                            Op::Binary(Sub, Slot(1), 1u32.into()),
                            Op::Binary(Eq, Slot(1), 2u32.into()),
                        ],
                        exit: Exit::Branch {
                            condition: Slot(5),
                            yes: Box::new(Block {
                                ops: vec![],
                                exit: Exit::Continue(vec![Slot(4), Slot(2)]),
                            }),
                            no: Box::new(Block {
                                ops: vec![Op::Binary(Add, Slot(2), Slot(1))],
                                exit: Exit::Continue(vec![Slot(4), Slot(6)]),
                            }),
                        },
                    }),
                    no: Box::new(Block::returning(Slot(2))),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert!(f.source.contains("while "), "{}", f.source);
    assert_eq!(f.source.matches("continue;").count(), 1, "{}", f.source);
    common::compile_and_run(
        "while-skip",
        &(f.source
            + r#"
fn main(){
    for n in 0..100 {
        assert_eq!(candidate(n),(1..=n).filter(|&v|v!=2).sum::<u32>());
    }
}"#),
    );
}

#[test]
fn predicate_guards_short_circuit_in_original_read_order() {
    // The second read of the same address may change or fault.
    let reject = || Box::new(Block::returning(0u32.into()));
    let f = function(Block {
        ops: vec![Op::Binary(Ne, Slot(0), 0u32.into())],
        exit: Exit::Branch {
            condition: Slot(1),
            no: reject(),
            yes: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: Slot(0),
                        ty: U32,
                    },
                    Op::Binary(Eq, Slot(2), 0u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(3),
                    yes: reject(),
                    no: Box::new(Block {
                        ops: vec![
                            Op::Load {
                                address: Slot(0),
                                ty: U32,
                            },
                            Op::Binary(Eq, Slot(4), 7u32.into()),
                        ],
                        exit: Exit::Branch {
                            condition: Slot(5),
                            yes: Box::new(Block::returning(1u32.into())),
                            no: reject(),
                        },
                    }),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert_eq!(f.source.matches(" && ").count(), 2, "{}", f.source);
    assert!(f.source.contains("u32::from("));
    common::compile_and_run(
        "chain-predicate",
        &(f.source
            + r#"
fn main(){
    assert_eq!(candidate(0,|_,_|->Result<u32,()>{panic!()}), Ok(0));
    for (values,want) in [
        (vec![0],Ok(0)),(vec![3,7],Ok(1)),(vec![7,2],Ok(0)),
        (vec![],Err(1)),(vec![7],Err(2))
    ] {
        let mut values=values.into_iter();
        let mut n=0;
        assert_eq!(candidate(16,|a,w|{
            assert_eq!((a,w),(16,4));
            n+=1;
            values.next().ok_or(n)
        }),want);
        assert!(values.next().is_none());
    }
}"#),
    );
}

#[test]
fn repeated_early_return_keeps_the_fallthrough_lazy() {
    let stop = || Box::new(Block::returning(Slot(0)));
    let f = function(Block {
        ops: vec![Op::Binary(Eq, Slot(0), 0u32.into())],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: stop(),
            no: Box::new(Block {
                ops: vec![
                    Op::Load {
                        address: Slot(0),
                        ty: U32,
                    },
                    Op::Binary(Ne, Slot(2), 0u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Slot(3),
                    no: stop(),
                    yes: Box::new(Block {
                        ops: vec![Op::Load {
                            address: 40u32.into(),
                            ty: U32,
                        }],
                        exit: Exit::Return(Slot(4)),
                    }),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    assert!(
        f.source.contains(" || read(key, 4)? == 0u32"),
        "{}",
        f.source
    );
    assert_eq!(f.source.matches("return Ok(key)").count(), 1);
    common::compile_and_run(
        "chain-early-return",
        &(f.source
            + r#"
fn main(){
    assert_eq!(candidate(0,|_,_|->Result<u32,()>{panic!()}),Ok(0));
    for (v,want,addresses) in [(0,8,vec![8]), (1,42,vec![8,40])] {
        let mut log=vec![];
        assert_eq!(candidate(8,|a,_|{log.push(a);Ok::<_,()>(if a==8{v}else{42})}),Ok(want));
        assert_eq!(log,addresses);
    }
    for fault in [8,40] {
        assert_eq!(candidate(8,|a,_|if a==fault {Err(a)} else {Ok(1)}),Err(fault));
    }
}"#),
    );
}

#[test]
fn guard_recovery_keeps_live_loads_and_effectful_returns() {
    for effect in [true, false] {
        let stop = || Box::new(Block::returning(0u32.into()));
        let f = function(Block {
            ops: vec![Op::Binary(Eq, Slot(0), 0u32.into())],
            exit: Exit::Branch {
                condition: Slot(1),
                yes: stop(),
                no: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(0),
                            ty: U32,
                        },
                        Op::Binary(Eq, Slot(2), 0u32.into()),
                    ],
                    exit: Exit::Branch {
                        condition: Slot(3),
                        yes: if effect {
                            Box::new(Block {
                                ops: vec![Op::Load {
                                    address: 99u32.into(),
                                    ty: U32,
                                }],
                                exit: Exit::Return(0u32.into()),
                            })
                        } else {
                            stop()
                        },
                        no: Box::new(Block::returning(if effect { 1u32.into() } else { Slot(2) })),
                    },
                }),
            },
        })
        .compile()
        .unwrap();
        assert!(
            !f.source.contains(" || ") && !f.source.contains(" && "),
            "{}",
            f.source
        );
        common::compile_and_run(
            "chain-effects",
            &format!(
                r#"{}
fn main(){{
    let mut trace=vec![];
    let result=candidate(8,|a,_|{{trace.push(a); if a==99 {{Err(99)}} else {{Ok(0)}}}});
    if {effect} {{
        assert_eq!(trace,[8,99]);
        assert_eq!(result,Err(99));
    }} else {{
        assert_eq!(trace,[8]);
        assert_eq!(result,Ok(0));
    }}
    let mut n=0;
    assert_eq!(candidate(8,|_,_|{{n+=1;Ok::<_,()>(42)}}),Ok(if {effect} {{1}} else {{42}}));
    assert_eq!(n,1);
}}"#,
                f.source
            ),
        );
    }
}

#[test]
fn sibling_slot_numbers_are_not_shared_values() {
    let local = |value: u32| {
        Box::new(Block {
            ops: vec![Op::Binary(Add, Slot(0), value.into())],
            exit: Exit::Return(Slot(3)),
        })
    };
    let f = function(Block {
        ops: vec![
            Op::Binary(Eq, Slot(0), 0u32.into()),
            Op::Binary(Eq, Slot(0), 1u32.into()),
        ],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: local(4),
            no: Box::new(Block {
                ops: vec![],
                exit: Exit::Branch {
                    condition: Slot(2),
                    yes: local(8),
                    no: Box::new(Block::returning(99u32.into())),
                },
            }),
        },
    })
    .compile()
    .unwrap();
    common::compile_and_run(
        "chain-disjoint",
        &(f.source
            + r#"
fn main(){
    assert_eq!(candidate(0),4);
    assert_eq!(candidate(1),9);
    assert_eq!(candidate(2),99);
}"#),
    );
}
#[test]
fn balanced_switch_preserves_partition_defaults_and_coalesces_adjacent_labels() {
    fn leaf(labels: &[u32], slot: usize, fallback: u32) -> Block {
        let Some((&n, rest)) = labels.split_first() else {
            return Block::returning(fallback.into());
        };
        Block {
            ops: vec![Op::Binary(Eq, Slot(0), n.into())],
            exit: Exit::Branch {
                condition: Slot(slot),
                yes: Box::new(Block {
                    ops: vec![Op::Load {
                        address: 9u32.into(),
                        ty: U32,
                    }],
                    exit: Exit::Return(Slot(slot + 1)),
                }),
                no: Box::new(leaf(rest, slot + 1, fallback)),
            },
        }
    }
    let body = Block {
        ops: vec![Op::Binary(Ult, Slot(0), 8u32.into())],
        exit: Exit::Branch {
            condition: Slot(1),
            yes: Box::new(leaf(&[4, 2, 3], 2, 71)),
            no: Box::new(leaf(&[8, 13, u32::MAX], 2, 72)),
        },
    };
    let f = function(body).compile().unwrap();
    assert_eq!(f.source.matches("match key").count(), 1, "{}", f.source);
    assert!(f.source.contains("2u32..=4u32"), "{}", f.source);
    common::compile_and_run(
        "balanced-ranges",
        &(f.source
            + r#"
fn main() {
    for k in (0u32..=16).chain([u32::MAX-1,u32::MAX]) {
        let selected=matches!(k,2..=4|8|13|u32::MAX);
        let mut accesses=vec![];
        let result=candidate(k,|a,w|{accesses.push((a,w));Err::<u32,_>(3)});
        assert_eq!(result,if selected {Err(3)} else if k<8 {Ok(71)} else {Ok(72)});
        assert_eq!(accesses,if selected {vec![(9,4)]} else {vec![]});
    }
}
"#),
    );
}

#[test]
fn equal_branches_drop_the_jump_but_keep_the_faulting_test() {
    let same = Block {
        ops: vec![Op::Load {
            address: 44u32.into(),
            ty: U32,
        }],
        exit: Exit::Return(Slot(3)),
    };
    let f = function(Block {
        ops: vec![
            Op::Load {
                address: Slot(0),
                ty: U32,
            },
            Op::Binary(Eq, Slot(1), 5u32.into()),
        ],
        exit: Exit::Branch {
            condition: Slot(2),
            yes: Box::new(same.clone()),
            no: Box::new(same),
        },
    })
    .compile()
    .unwrap();
    assert!(!f.source.contains("if "), "{}", f.source);
    common::compile_and_run(
        "converged-reads",
        &(f.source
            + r#"
fn main(){
    for stop in 1..=3{
        let mut trace=vec![];
        let got=candidate(7,|a,_|{trace.push(a);if trace.len()==stop {Err(a)} else {Ok(a)}});
        assert_eq!(trace,if stop==1 {vec![7]} else {vec![7,44]});
        assert_eq!(got,match stop {1=>Err(7),2=>Err(44),_=>Ok(44)});
    }
}
"#),
    );
}

#[test]
fn ordered_float_guards_share_a_tuple_without_speculative_reads() {
    use oxidise::ir::{StringIndex, Symbols};
    let done = |n: u32| {
        Box::new(Block {
            ops: vec![],
            exit: Exit::ReturnMany {
                values: vec![n.into(), Slot(0)],
                pointer: None,
            },
        })
    };
    let f = Function {
        inputs: vec![("left".into(), U32), ("right".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(F32Lt, Slot(0), Slot(1)),
                Op::Binary(F32Eq, Slot(1), Slot(0)),
                Op::Binary(Or, Slot(3), Slot(2)),
            ],
            exit: Exit::Branch {
                condition: Slot(4),
                yes: done(42),
                no: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: 88u32.into(),
                            ty: U32,
                        },
                        Op::Binary(Eq, Slot(5), 1u32.into()),
                    ],
                    exit: Exit::Branch {
                        condition: Slot(6),
                        yes: done(42),
                        no: done(17),
                    },
                }),
            },
        },
    };
    let mut symbols = Symbols::default();
    symbols
        .functions
        .insert(1, ("range".into(), "check".into()));
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .with_symbols(symbols)
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    let source = graph.source();
    assert!(
        source.contains(" <= ") && source.contains("||") && source.matches("Ok((").count() == 1,
        "{source}"
    );
    let driver = r#"
fn main() {
    for x in [0.,-0.,1.,-1.,f32::INFINITY,f32::NAN,f32::from_bits(0x7f800001)] {
        for y in [0.,-0.,2.,-3.,f32::INFINITY,f32::NAN] {
            for word in [Ok(0u32),Ok(1),Err(9u32)] {
                let mut reads=0;
                let got=range::check(x.to_bits(),y.to_bits(),|address,width|{
                    assert_eq!((address,width),(88,4));reads+=1;word
                });
                let expected=if (x<y)|(y==x) {Ok((42,x.to_bits()))}
                    else {word.map(|v|(if v==1 {42}else{17},x.to_bits()))};
                assert_eq!(got,expected);
                assert_eq!(reads,usize::from(!(x<=y)));
            }
        }
    }
}"#;
    common::compile_and_run("float-guard", &(source + driver));
}

#[test]
fn counted_clear_keeps_end_pointer_zero_trips_wrap_and_faults() {
    use oxidise::ir::{StringIndex, Symbols};
    let build = |stride: u32| {
        let f = Function {
            inputs: vec![("base".into(), U32), ("count".into(), U32)],
            body: Block {
                ops: vec![],
                exit: Exit::Loop {
                    initial: vec![Slot(0), Slot(1)],
                    body: Box::new(Block {
                        ops: vec![Op::Binary(Eq, Slot(3), 0u32.into())],
                        exit: Exit::Branch {
                            condition: Slot(4),
                            yes: Box::new(Block {
                                ops: vec![],
                                exit: Exit::ReturnMany {
                                    values: vec![Slot(2), Slot(3)],
                                    pointer: None,
                                },
                            }),
                            no: Box::new(Block {
                                ops: vec![
                                    Op::Store {
                                        address: Slot(2),
                                        value: 0u32.into(),
                                    },
                                    Op::Binary(Add, Slot(2), stride.into()),
                                    Op::Binary(Sub, Slot(3), 1u32.into()),
                                ],
                                exit: Exit::Continue(vec![Slot(5), Slot(6)]),
                            }),
                        },
                    }),
                },
            },
        };
        let mut symbols = Symbols::default();
        symbols
            .functions
            .insert(1, ("buffer".into(), "clear".into()));
        Linker::default()
            .with_structural_recovery(&StringIndex::default())
            .with_symbols(symbols)
            .link_named([1], |_| Ok(Some((f.clone(), None))))
            .unwrap()
            .source()
    };
    assert!(!build(8).contains(".clear_words("));
    let source = build(4);
    assert!(
        source.contains(".clear_words(") && !source.contains("while "),
        "{source}"
    );
    let driver = r#"
struct Ram { trace:Vec<u32>, fail:usize }
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{panic!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((w,x),(4,0));
        self.trace.push(a);
        if self.trace.len()==self.fail {Err(self.fail)} else {Ok(())}
    }
}
fn main(){
    for base in [0u32,1,u32::MAX-4] {
        for n in 0..=4 {
            for fail in 1..=5 {
                let mut ram=Ram{trace:vec![],fail};
                let got=buffer::clear(base,n,&mut ram);
                assert_eq!(got,if fail<=n as usize {Err(fail)} else {Ok((base.wrapping_add(n*4),0))});
                assert_eq!(ram.trace,(0..n.min(fail as u32)).map(|i|base.wrapping_add(4*i)).collect::<Vec<_>>());
            }
        }
    }
}
"#;
    common::compile_and_run(
        "counted-clear",
        &(oxidise::ir::MEMORY_SOURCE.to_string() + &source + driver),
    );
}

#[test]
fn a_match_inside_a_shared_return_groups_identical_host_calls() {
    use oxidise::ir::{HOST_SOURCE, MEMORY_SOURCE, StackLayout, StringIndex, Type::Bool};

    let restore = |slot, value| Block {
        ops: vec![Op::Load {
            address: Slot(3),
            ty: U32,
        }],
        exit: Exit::ReturnMany {
            values: vec![value, Slot(slot)],
            pointer: Some(Slot(1)),
        },
    };
    let mut cases = restore(7, 44u32.into());
    for i in (0..3usize).rev() {
        cases = Block {
            ops: vec![Op::Binary(Eq, Slot(0), (i as u32).into())],
            exit: Exit::Branch {
                condition: Slot(4 + i),
                yes: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Call {
                        target: 7u32.into(),
                        arguments: vec![if i < 2 { 70u32.into() } else { 90u32.into() }],
                        next: Box::new(restore(6 + i, Slot(5 + i))),
                    },
                }),
                no: Box::new(cases),
            },
        };
    }
    let f = Function {
        inputs: vec![
            ("key".into(), U32),
            ("sp".into(), U32),
            ("use_host".into(), Bool),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(3),
                    value: 10u32.into(),
                },
            ],
            exit: Exit::Branch {
                condition: Slot(2),
                yes: Box::new(cases),
                no: Box::new(restore(4, 33u32.into())),
            },
        },
    };
    let stack = StackLayout {
        pointer: 1,
        first_argument: 4,
        argument_stride: 4,
    };
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .link_named([1], |id| Ok((id == 1).then(|| (f.clone(), Some(stack)))))
        .unwrap();
    let src = &graph.functions[&1].source;
    assert!(src.contains("match key"), "{src}");
    assert_eq!(src.matches(".dispatch(").count(), 2, "{src}");
    assert_eq!(src.matches(".read_local(").count(), 1, "{src}");
    common::compile_and_run(
        "match-shared-host-return",
        &format!(
            "{MEMORY_SOURCE}\n{HOST_SOURCE}\n{src}\n{}",
            r#"
struct Ram { events: Vec<(char, u32)>, word: u32, fail: usize }
impl Ram {
    fn event(&mut self, kind: char, value: u32) -> Result<(), usize> {
        self.events.push((kind, value));
        if self.events.len() == self.fail { Err(self.fail) } else { Ok(()) }
    }
}
impl Memory for Ram {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        assert_eq!(w, 4);
        self.event('r', a)?;
        Ok(self.word)
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        assert_eq!(w, 4);
        self.event('w', a)?;
        self.word = v;
        Ok(())
    }
}
impl Host for Ram {
    fn dispatch(&mut self, mode: Transfer, target: u32, args: &[u32]) -> Result<u32, usize> {
        assert_eq!((mode, target, args.len()), (Transfer::Call, 7, 1));
        self.event('c', args[0])?;
        self.word = args[0];
        Ok(args[0])
    }
}
fn main() {
    for key in [0, 1, 2, 3, u32::MAX] {
        for use_host in [false, true] {
            let mut trace = vec![('w', u32::MAX - 3)];
            let (result, word) = if use_host && key <= 2 {
                let value = if key == 2 { 90 } else { 70 };
                trace.push(('c', value));
                (value, value)
            } else if use_host { (44, 10) } else { (33, 10) };
            trace.push(('r', u32::MAX - 3));
            for fail in 0..=3 {
                let mut ram = Ram { events: Vec::new(), word: 0, fail };
                let got = sub_00000001(key, 0, use_host, &mut ram);
                if fail > 0 && fail <= trace.len() {
                    assert_eq!(got, Err(fail));
                    assert_eq!(ram.events, trace[..fail]);
                } else {
                    assert_eq!(got, Ok((result, word)));
                    assert_eq!(ram.events, trace);
                }
            }
        }
    }
}
"#
        ),
    );
}
