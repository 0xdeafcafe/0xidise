mod common;
use oxidise::ir::{
    Binary::Sub,
    Block, Exit, Function, Linker, MEMORY_SOURCE, Op, StackLayout, StringIndex,
    Type::{U16, U32},
    Value::{self, Slot},
};

const STACK: StackLayout = StackLayout {
    pointer: 1,
    first_argument: 4,
    argument_stride: 4,
};

fn branch(slot: usize, yes: Block, no: Block) -> Exit {
    Exit::Branch {
        condition: Slot(slot),
        yes: Box::new(yes),
        no: Box::new(no),
    }
}

// The arms return in guest register order, which differs from the order
// of their reloads. One arm performs an earlier read and a possibly aliased
// byte write before entering the shared epilogue.
#[test]
fn shared_epilogue_keeps_register_bits_and_fault_order() {
    use oxidise::ir::{
        Binary::{And, Or},
        Cast,
        Type::{Bool, U8},
    };

    let make = |reverse: bool| Function {
        inputs: vec![
            ("word".into(), U32),
            ("sp".into(), U32),
            ("choose".into(), Bool),
            ("alias".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(4),
                    value: 10u32.into(),
                },
                Op::Store {
                    address: Slot(5),
                    value: 20u32.into(),
                },
            ],
            exit: Exit::Branch {
                condition: Slot(2),
                yes: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(4),
                            ty: U32,
                        },
                        Op::Load {
                            address: Slot(5),
                            ty: U32,
                        },
                        Op::Binary(And, Slot(0), (!0xffu32).into()),
                        Op::Binary(Or, Slot(8), 1u32.into()),
                    ],
                    exit: Exit::ReturnMany {
                        values: vec![Slot(9), Slot(7), Slot(6)],
                        pointer: Some(Slot(1)),
                    },
                }),
                no: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(4),
                            ty: U32,
                        },
                        Op::Cast(Cast::Truncate, Slot(0), U8),
                        Op::Store {
                            address: Slot(3),
                            value: Slot(7),
                        },
                        Op::Load {
                            address: Slot(if reverse { 5 } else { 4 }),
                            ty: U32,
                        },
                        Op::Load {
                            address: Slot(if reverse { 4 } else { 5 }),
                            ty: U32,
                        },
                        Op::Binary(And, Slot(0), (!0xffu32).into()),
                        Op::Cast(Cast::ZeroExtend, Slot(7), U32),
                        Op::Binary(Or, Slot(10), Slot(11)),
                    ],
                    exit: Exit::ReturnMany {
                        values: vec![
                            Slot(12),
                            Slot(if reverse { 8 } else { 9 }),
                            Slot(if reverse { 9 } else { 8 }),
                        ],
                        pointer: Some(Slot(1)),
                    },
                }),
            },
        },
    };
    let raw = epilogue_source(&make(false), false, "raw");
    let recovered = epilogue_source(&make(false), true, "recovered");
    let reversed = epilogue_source(&make(true), true, "reversed");
    assert!(
        recovered.contains("let low_byte = if choose"),
        "{recovered}"
    );
    assert_eq!(recovered.matches("read_locals(").count(), 1, "{recovered}");
    assert!(
        recovered.find("read_locals(") > recovered.find("} else {"),
        "{recovered}"
    );
    assert_eq!(reversed.matches("read_local(sp,").count(), 3, "{reversed}");
    common::compile_and_run(
        "shared-epilogue",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{reversed}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for sp in [0u32, 4, u32::MAX, 1024] {
        for alias in [sp.wrapping_sub(8), sp.wrapping_sub(4), 91] {
            for word in [0u32, 1, 0xabcdef98, u32::MAX] {
                for choose in [true, false] {
                    for stop in 0..=7 {
                        let mut before = Ram { stop, ..Default::default() };
                        let mut after = before.clone();
                        let x = raw(word, sp, choose, alias, &mut before);
                        let y = recovered(word, sp, choose, alias, &mut after);
                        assert_eq!((x, before), (y, after));
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn loop_break_carries_a_flag_and_a_value_before_restoring_registers() {
    use oxidise::ir::Binary::{And, Eq, Or};

    let returned = |start, flag| Block {
        ops: vec![
            Op::Load {
                address: Slot(3),
                ty: U32,
            },
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
            Op::Binary(Or, Slot(5), u32::from(flag).into()),
        ],
        exit: Exit::ReturnMany {
            values: vec![
                if flag { Slot(start + 2) } else { Slot(5) },
                Slot(6),
                Slot(start + 1),
                Slot(start),
            ],
            pointer: Some(Slot(1)),
        },
    };
    let f = Function {
        inputs: vec![
            ("word".into(), U32),
            ("sp".into(), U32),
            ("count".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Binary(And, Slot(0), (!0xffu32).into()),
                Op::Store {
                    address: Slot(3),
                    value: 30u32.into(),
                },
                Op::Store {
                    address: Slot(4),
                    value: 40u32.into(),
                },
            ],
            exit: Exit::Loop {
                initial: vec![Slot(2)],
                body: Box::new(Block {
                    ops: vec![Op::Binary(Eq, Slot(6), 0u32.into())],
                    exit: Exit::Branch {
                        condition: Slot(7),
                        yes: Box::new(returned(8, false)),
                        no: Box::new(Block {
                            ops: vec![
                                Op::Load {
                                    address: Slot(6),
                                    ty: U32,
                                },
                                Op::Binary(Eq, Slot(8), 40u32.into()),
                            ],
                            exit: Exit::Branch {
                                condition: Slot(9),
                                yes: Box::new(returned(10, true)),
                                no: Box::new(Block {
                                    ops: vec![Op::Binary(Sub, Slot(6), 1u32.into())],
                                    exit: Exit::Continue(vec![Slot(10)]),
                                }),
                            },
                        }),
                    },
                }),
            },
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    assert!(
        recovered.contains("let (flag, result) = loop"),
        "{recovered}"
    );
    assert!(
        recovered.contains("break (true,") && recovered.contains("break (false,"),
        "{recovered}"
    );
    assert_eq!(recovered.matches("read_locals(").count(), 1, "{recovered}");
    common::compile_and_run(
        "loop-epilogue",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for (sp, count) in [(7, 0), (7, 7), (7, 2), (0, 3), (u32::MAX, 3)] {
        for word in [0u32, 1, 0xabcdef98, u32::MAX] {
            for stop in 0..=12 {
                let mut before = Ram { stop, ..Default::default() };
                let mut after = before.clone();
                let x = raw(word, sp, count, &mut before);
                let y = recovered(word, sp, count, &mut after);
                if stop == 0 {
                    assert_eq!(x.unwrap().0, (word & !0xff) | u32::from(sp == 7 && count >= 3));
                }
                assert_eq!((x, before), (y, after));
            }
        }
    }
}
"#
        ),
    );
}

fn epilogue_graph(f: &Function, structured: bool) -> oxidise::ir::LinkedGraph {
    let mut linker = Linker::default();
    if structured {
        linker = linker.with_structural_recovery(&StringIndex::default());
    }
    linker
        .link_named([1], |_| Ok(Some((f.clone(), Some(STACK)))))
        .unwrap()
}

fn epilogue_source(f: &Function, structured: bool, name: &str) -> String {
    epilogue_graph(f, structured).functions[&1]
        .source
        .replace("sub_00000001", name)
}

const EPILOGUE_MEMORY: &str = r#"
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Ram {
    stop: usize,
    trace: Vec<(u32, u8, Option<u32>)>,
    bytes: std::collections::BTreeMap<u32, u8>,
}
impl Memory for Ram {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        self.trace.push((a, w, None));
        if self.stop == self.trace.len() { return Err(self.stop); }
        Ok(u32::from_le_bytes(std::array::from_fn(|i|
            if i < w as usize { *self.bytes.get(&a.wrapping_add(i as u32)).unwrap_or(&0) } else { 0 }
        )))
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        self.trace.push((a, w, Some(v)));
        if self.stop == self.trace.len() { return Err(self.stop); }
        for (i, b) in v.to_le_bytes().into_iter().take(w as usize).enumerate() {
            self.bytes.insert(a.wrapping_add(i as u32), b);
        }
        Ok(())
    }
}
"#;

#[test]
fn predicate_packages_guest_registers_after_ordered_lazy_checks() {
    use oxidise::ir::Binary::{Add, And, Eq, F32Eq, F32Lt, Or, Sle};

    let ret = |flag, saved| Block {
        ops: vec![],
        exit: Exit::ReturnMany {
            values: vec![Slot(if flag { 7 } else { 6 }), Slot(5), Slot(saved)],
            pointer: Some(Slot(1)),
        },
    };
    let f = Function {
        inputs: ["word", "sp", "left", "right", "saved", "object"]
            .map(|name| (name.into(), U32))
            .to_vec(),
        body: Block {
            ops: vec![
                Op::Binary(And, Slot(0), (!0xffu32).into()),
                Op::Binary(Or, Slot(6), 1u32.into()),
                Op::Binary(F32Lt, Slot(2), Slot(3)),
                Op::Binary(F32Eq, Slot(2), Slot(3)),
                Op::Binary(Or, Slot(8), Slot(9)),
            ],
            exit: branch(
                10,
                ret(false, 4),
                Block {
                    ops: vec![
                        Op::Binary(Sub, Slot(1), 4u32.into()),
                        Op::Store {
                            address: Slot(11),
                            value: Slot(4),
                        },
                        Op::Load {
                            address: Slot(5),
                            ty: U32,
                        },
                        Op::Load {
                            address: Slot(11),
                            ty: U32,
                        },
                        Op::Binary(Sle, Slot(12), 0u32.into()),
                    ],
                    exit: branch(
                        14,
                        ret(true, 13),
                        Block {
                            ops: vec![
                                Op::Binary(Add, Slot(5), 4u32.into()),
                                Op::Load {
                                    address: Slot(15),
                                    ty: U32,
                                },
                                Op::Load {
                                    address: Slot(16),
                                    ty: U16,
                                },
                                Op::Binary(Eq, Slot(17), Value::Literal(U16, 0)),
                            ],
                            exit: branch(
                                18,
                                ret(true, 13),
                                Block {
                                    ops: vec![
                                        Op::Binary(Add, Slot(5), 8u32.into()),
                                        Op::Load {
                                            address: Slot(19),
                                            ty: U16,
                                        },
                                        Op::Binary(Eq, Slot(20), Value::Literal(U16, 0)),
                                    ],
                                    exit: branch(21, ret(false, 13), ret(true, 13)),
                                },
                            ),
                        },
                    ),
                },
            ),
        },
    };
    let raw = epilogue_graph(&f, false).source();
    let recovered = epilogue_graph(&f, true).source();
    assert_eq!(recovered.matches("Ok(").count(), 1, "{recovered}");
    assert!(recovered.contains("let (flag, result) = if"), "{recovered}");
    assert!(recovered.contains("|| {"), "{recovered}");
    assert!(
        recovered.contains(" <= f32::from_bits(right)"),
        "{recovered}"
    );
    assert!(recovered.contains("u32::from(flag)"), "{recovered}");
    common::compile_and_run(
        "lazy-register-predicate",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\nmod raw {{ use super::Memory; {raw} }}\nmod recovered {{ use super::Memory; {recovered} }}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for left in [0.0f32, -0.0, 1.0, f32::INFINITY, f32::NAN] {
        for right in [0.0f32, -0.0, -1.0, f32::NAN] {
            for state in [0u32, 1, u32::MAX] {
                for (first, last) in [(0, 2), (1, 0), (1, 2)] {
                    for sp in [0u32, 104, 0xffff_fffc] {
                        let mut initial = Ram::default();
                        for (address, value) in [(100, state), (104, 200), (108, last), (200, first)] {
                            for (i, byte) in value.to_le_bytes().into_iter().enumerate() {
                                initial.bytes.insert(address + i as u32, byte);
                            }
                        }
                        let mut reached = 0;
                        for stop in 0..=6 {
                            if stop > reached { break; }
                            let mut a = Ram { stop, ..initial.clone() };
                            let mut b = a.clone();
                            let x = raw::sub_00000001(0xfedcba9a, sp, left.to_bits(), right.to_bits(), 7, 100, &mut a);
                            let y = recovered::sub_00000001(0xfedcba9a, sp, left.to_bits(), right.to_bits(), 7, 100, &mut b);
                            assert_eq!((x, &a), (y, &b));
                            if stop == 0 {
                                reached = a.trace.len();
                                let state = if sp == 104 { 7 } else { state };
                                let pass = !(left <= right) && ((state as i32) <= 0 || first == 0 || last != 0);
                                assert_eq!(y, Ok((0xfedcba00 | u32::from(pass), 100, 7)));
                                assert_eq!(reached, if left <= right { 0 } else if (state as i32) <= 0 { 3 } else if first == 0 { 5 } else { 6 });
                            } else {
                                assert_eq!(y, Err(stop));
                            }
                        }
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn byte_loop_returns_an_ordering_without_emulating_boolean_arithmetic() {
    use oxidise::ir::{
        Binary::{Add, Eq, Ne, Ult},
        Cast,
        Type::U8,
    };

    let restore = |mut ops: Vec<Op>, next, ordering| {
        ops.extend([
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
            Op::Load {
                address: Slot(5),
                ty: U32,
            },
        ]);
        Block {
            ops,
            exit: Exit::ReturnMany {
                values: vec![ordering, Slot(next + 1), Slot(next)],
                pointer: Some(Slot(1)),
            },
        }
    };
    let f = Function {
        inputs: ["left", "sp", "right", "count"]
            .map(|name| (name.into(), U32))
            .to_vec(),
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(4),
                    value: 73u32.into(),
                },
                Op::Store {
                    address: Slot(5),
                    value: 92u32.into(),
                },
            ],
            exit: Exit::Loop {
                initial: vec![Slot(0), Slot(2), Slot(3)],
                body: Box::new(Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(6),
                            ty: U8,
                        },
                        Op::Load {
                            address: Slot(7),
                            ty: U8,
                        },
                        Op::Binary(Ne, Slot(9), Slot(10)),
                    ],
                    exit: branch(
                        11,
                        Block {
                            ops: vec![
                                Op::Binary(Ult, Slot(9), Slot(10)),
                                Op::Cast(Cast::ZeroExtend, Slot(12), U32),
                                Op::Binary(Ult, 0u32.into(), Slot(13)),
                                Op::Cast(Cast::ZeroExtend, Slot(14), U32),
                                Op::Binary(Sub, 0u32.into(), Slot(13)),
                                Op::Binary(Add, Slot(16), 1u32.into()),
                                Op::Binary(Eq, Slot(17), Slot(15)),
                            ],
                            exit: branch(
                                18,
                                restore(
                                    vec![Op::Load {
                                        address: 0x11223344u32.into(),
                                        ty: U32,
                                    }],
                                    20,
                                    Slot(19),
                                ),
                                restore(vec![Op::Binary(Sub, Slot(17), Slot(15))], 20, Slot(19)),
                            ),
                        },
                        Block {
                            ops: vec![Op::Binary(Eq, Slot(8), 1u32.into())],
                            exit: branch(
                                12,
                                restore(vec![], 13, 0u32.into()),
                                Block {
                                    ops: vec![
                                        Op::Binary(Add, Slot(6), 1u32.into()),
                                        Op::Binary(Add, Slot(7), 1u32.into()),
                                        Op::Binary(Sub, Slot(8), 1u32.into()),
                                    ],
                                    exit: Exit::Continue(vec![Slot(13), Slot(14), Slot(15)]),
                                },
                            ),
                        },
                    ),
                }),
            },
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    assert!(raw.contains("0x11223344"), "{raw}");
    assert!(!recovered.contains("0x11223344"), "{recovered}");
    assert!(!recovered.contains("u32::from("), "{recovered}");
    assert!(
        recovered.contains("= loop {") && recovered.contains("u32::MAX"),
        "{recovered}"
    );
    assert_eq!(recovered.matches("read_locals(").count(), 1, "{recovered}");
    common::compile_and_run(
        "byte-ordering-loop",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for left in [0u32, 4, u32::MAX, 32] {
        for right in [0u32, 4, u32::MAX, 64] {
            for sp in [0u32, 4, 8, 92] {
                for seed in 0..4 {
                    let mut initial = Ram::default();
                    for i in 0..4 {
                        initial.bytes.insert(left.wrapping_add(i), (i + seed) as u8);
                        initial.bytes.insert(right.wrapping_add(i), (i ^ seed) as u8);
                    }
                    let mut reached = 0;
                    for stop in 0..=12 {
                        if stop > reached { break; }
                        let mut a = Ram { stop, ..initial.clone() };
                        let mut b = a.clone();
                        let x = raw(left, sp, right, 4, &mut a);
                        let y = recovered(left, sp, right, 4, &mut b);
                        assert_eq!((x, &a), (y, &b));
                        if stop == 0 {
                            reached = a.trace.len();
                            assert!(matches!(y, Ok((0 | 1 | u32::MAX, 92, 73))));
                        } else {
                            assert_eq!(y, Err(stop));
                        }
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn a_loop_constant_survives_only_if_reachable_back_edges_preserve_it() {
    use oxidise::ir::Binary::{Add, Eq, Ult};

    let make = |initial: u32| Function {
        inputs: vec![("count".into(), U32), ("sp".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(2),
                    value: 17u32.into(),
                },
            ],
            exit: Exit::Loop {
                initial: vec![initial.into(), Slot(0)],
                body: Box::new(Block {
                    ops: vec![
                        Op::Binary(Add, Slot(3), 8u32.into()),
                        Op::Binary(Ult, Slot(5), 8u32.into()),
                    ],
                    exit: branch(
                        6,
                        Block {
                            ops: vec![Op::Store {
                                address: Slot(2),
                                value: 99u32.into(),
                            }],
                            exit: Exit::Continue(vec![Slot(5), Slot(4)]),
                        },
                        Block {
                            ops: vec![
                                Op::Load {
                                    address: Slot(4),
                                    ty: U32,
                                },
                                Op::Binary(Eq, Slot(4), 1u32.into()),
                            ],
                            exit: branch(
                                8,
                                Block {
                                    ops: vec![],
                                    exit: Exit::ReturnWithStack {
                                        value: Slot(3),
                                        pointer: Slot(1),
                                    },
                                },
                                Block {
                                    ops: vec![Op::Binary(Sub, Slot(4), 1u32.into())],
                                    exit: Exit::Continue(vec![Slot(3), Slot(9)]),
                                },
                            ),
                        },
                    ),
                }),
            },
        },
    };
    let stable = make(0);
    let changing = make(u32::MAX - 7);
    let raw = epilogue_source(&stable, false, "raw");
    let recovered = epilogue_source(&stable, true, "recovered");
    let raw_carry = epilogue_source(&changing, false, "raw_carry");
    let recovered_carry = epilogue_source(&changing, true, "recovered_carry");
    assert!(
        !recovered.contains("99u32") && !recovered.contains("wrapping_add(8)"),
        "{recovered}"
    );
    assert!(
        recovered_carry.contains("99u32") && recovered_carry.contains("wrapping_add(8)"),
        "{recovered_carry}"
    );
    common::compile_and_run(
        "loop-invariant-carry",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{raw_carry}\n{recovered_carry}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for sp in [0u32, 4, 6, 32, u32::MAX] {
        for count in 1..=4 {
            for carry in [false, true] {
                for stop in 0..=6 {
                    let mut a = Ram { stop, ..Default::default() };
                    let mut b = a.clone();
                    let x = if carry { raw_carry(count, sp, &mut a) } else { raw(count, sp, &mut a) };
                    let y = if carry { recovered_carry(count, sp, &mut b) } else { recovered(count, sp, &mut b) };
                    assert_eq!((x, &a), (y, &b));
                    if stop == 0 {
                        assert_eq!(y, Ok(0));
                        assert_eq!(a.trace.len(), (count + 1 + u32::from(carry)) as usize);
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn one_time_loop_setup_moves_before_iteration_but_restarts_stay_lazy() {
    use oxidise::ir::{Binary::Eq, Type::Bool};

    let make = |recurring| Function {
        inputs: ["seed_addr", "sp", "count"]
            .map(|name| (name.into(), U32))
            .to_vec(),
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(3),
                    value: 11u32.into(),
                },
            ],
            exit: Exit::Loop {
                initial: vec![Value::Literal(Bool, 1), 0u32.into(), Slot(2)],
                body: Box::new(Block {
                    ops: vec![],
                    exit: Exit::Branch {
                        condition: Slot(4),
                        yes: Box::new(Block {
                            ops: vec![Op::Load {
                                address: Slot(0),
                                ty: U32,
                            }],
                            exit: Exit::Continue(vec![Value::Literal(Bool, 0), Slot(7), Slot(6)]),
                        }),
                        no: Box::new(Block {
                            ops: vec![
                                Op::Load {
                                    address: Slot(5),
                                    ty: U32,
                                },
                                Op::Binary(Eq, Slot(6), 1u32.into()),
                            ],
                            exit: Exit::Branch {
                                condition: Slot(8),
                                yes: Box::new(Block {
                                    ops: vec![],
                                    exit: Exit::ReturnWithStack {
                                        value: Slot(7),
                                        pointer: Slot(1),
                                    },
                                }),
                                no: Box::new(Block {
                                    ops: vec![Op::Binary(Sub, Slot(6), 1u32.into())],
                                    exit: Exit::Continue(vec![
                                        if recurring {
                                            Value::Literal(Bool, 1)
                                        } else {
                                            Slot(4)
                                        },
                                        Slot(5),
                                        Slot(9),
                                    ]),
                                }),
                            },
                        }),
                    },
                }),
            },
        },
    };
    let once = make(false);
    let recurring = make(true);
    let raw = epilogue_source(&once, false, "raw");
    let recovered = epilogue_source(&once, true, "recovered");
    let raw_recurring = epilogue_source(&recurring, false, "raw_recurring");
    let recovered_recurring = epilogue_source(&recurring, true, "recovered_recurring");
    assert!(
        recovered.find(".read(seed_addr, 4)?") < recovered.find("loop {"),
        "{recovered}"
    );
    assert!(!recovered.contains("restart"), "{recovered}");
    assert!(!recovered.contains("} else {"), "{recovered}");
    assert!(
        recovered_recurring.contains("if restart"),
        "{recovered_recurring}"
    );
    common::compile_and_run(
        "loop-setup",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{raw_recurring}\n{recovered_recurring}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for sp in [0u32, 4, 6, 32, u32::MAX] {
        for seed_addr in [sp.wrapping_sub(4), 5] {
            for count in 1..=4 {
                for recurring in [false, true] {
                    let mut reached = 0;
                    for stop in 0..=9 {
                        if stop > reached { break; }
                        let mut a = Ram { stop, ..Default::default() };
                        let mut b = a.clone();
                        let x = if recurring { raw_recurring(seed_addr, sp, count, &mut a) }
                                else { raw(seed_addr, sp, count, &mut a) };
                        let y = if recurring { recovered_recurring(seed_addr, sp, count, &mut b) }
                                else { recovered(seed_addr, sp, count, &mut b) };
                        assert_eq!((x, &a), (y, &b));
                        if stop == 0 {
                            reached = a.trace.len();
                            assert_eq!(reached, (1 + count + if recurring { count } else { 1 }) as usize);
                        } else {
                            assert_eq!(y, Err(stop));
                        }
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn separate_boolean_words_do_not_share_a_folded_condition() {
    use oxidise::ir::{Binary::Eq, Cast, Type::Bool};
    let f = Function {
        inputs: vec![("left".into(), Bool), ("right".into(), Bool)],
        body: Block {
            ops: vec![
                Op::Cast(Cast::ZeroExtend, Slot(0), U32),
                Op::Cast(Cast::ZeroExtend, Slot(1), U32),
                Op::Binary(Sub, 1u32.into(), Slot(2)),
                Op::Binary(Eq, Slot(4), Slot(3)),
                Op::Cast(Cast::ZeroExtend, Slot(5), U32),
            ],
            exit: Exit::Return(Slot(6)),
        },
    };
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    common::compile_and_run(
        "independent-boolean-words",
        &(graph.source()
            + r#"
fn main() {
    for left in [false, true] {
        for right in [false, true] {
            assert_eq!(sub_00000001(left, right), u32::from(left != right));
        }
    }
}
"#),
    );
}

#[test]
fn shared_returns_follow_join_effects_and_direct_or_host_calls() {
    use oxidise::ir::{HOST_SOURCE, HostTarget, Type::Bool};

    let restore = |result| Block {
        ops: vec![
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
            Op::Load {
                address: Slot(5),
                ty: U32,
            },
        ],
        exit: Exit::ReturnMany {
            values: vec![Slot(result), Slot(result + 2), Slot(result + 1)],
            pointer: Some(Slot(1)),
        },
    };
    let root = Function {
        inputs: vec![
            ("address".into(), U32),
            ("sp".into(), U32),
            ("direct".into(), Bool),
            ("overwrite".into(), Bool),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(4),
                    value: 10u32.into(),
                },
                Op::Store {
                    address: Slot(5),
                    value: 20u32.into(),
                },
            ],
            exit: branch(
                2,
                Block {
                    ops: vec![],
                    exit: Exit::Join {
                        condition: Slot(3),
                        yes: Box::new(Block {
                            ops: vec![Op::Store {
                                address: Slot(4),
                                value: 33u32.into(),
                            }],
                            exit: Exit::Yield(vec![Slot(0)]),
                        }),
                        no: Box::new(Block {
                            ops: vec![],
                            exit: Exit::Yield(vec![Slot(5)]),
                        }),
                        next: Box::new(Block {
                            ops: vec![],
                            exit: Exit::Call {
                                target: 2u32.into(),
                                arguments: vec![Slot(6)],
                                next: Box::new(restore(7)),
                            },
                        }),
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::Call {
                        target: 3u32.into(),
                        arguments: vec![Slot(0)],
                        next: Box::new(restore(6)),
                    },
                },
            ),
        },
    };
    let leaf = Function {
        inputs: vec![("address".into(), U32)],
        body: Block {
            ops: vec![Op::Load {
                address: Slot(0),
                ty: U32,
            }],
            exit: Exit::Return(Slot(1)),
        },
    };
    let graph = |structured| {
        let mut linker = Linker::default();
        if structured {
            linker = linker.with_structural_recovery(&StringIndex::default());
        }
        linker
            .link_named([1], |target| {
                Ok(match target {
                    1 => Some((root.clone(), Some(STACK))),
                    2 => Some((leaf.clone(), None)),
                    _ => None,
                })
            })
            .unwrap()
    };
    let raw = graph(false);
    let recovered = graph(true);
    assert_eq!(raw.functions[&1].linked_targets, [2]);
    assert_eq!(
        raw.functions[&1].linked_targets,
        recovered.functions[&1].linked_targets
    );
    assert_eq!(raw.boundaries, recovered.boundaries);
    assert_eq!(recovered.boundaries[0].target, HostTarget::Missing(3));
    let source = &recovered.functions[&1].source;
    assert_eq!(source.matches("read_locals(").count(), 1, "{source}");
    assert!(!source.contains("let result_2 ="), "{source}");
    assert!(
        source.contains("let result = if direct") && source.contains("dispatch(Transfer::Call"),
        "{source}"
    );
    let raw = raw.source();
    let recovered = recovered.source();
    common::compile_and_run(
        "return-through-transfers",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{HOST_SOURCE}\nmod raw {{ use super::{{Host, Transfer}}; {raw} }}\nmod recovered {{ use super::{{Host, Transfer}}; {recovered} }}\n{EPILOGUE_MEMORY}\n{}",
            r#"
struct TestHost {
    ram: Ram,
    dispatched: usize,
}
impl Memory for TestHost {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> { self.ram.read(a, w) }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> { self.ram.write(a, w, v) }
}
impl Host for TestHost {
    fn dispatch(&mut self, mode: Transfer, target: u32, args: &[u32]) -> Result<u32, usize> {
        assert_eq!((mode, target, args.len()), (Transfer::Call, 3, 1));
        self.dispatched += 1;
        self.write(args[0], 4, 99)?;
        self.read(args[0], 4)
    }
}
fn main() {
    for sp in [0u32, 4, 11, 128, u32::MAX] {
        for address in [sp.wrapping_sub(8), sp.wrapping_sub(4), 63] {
            for direct in [true, false] {
                for overwrite in [true, false] {
                    let mut reached = 0;
                    for stop in 0..=6 {
                        if stop > reached { break }
                        let host = || TestHost { ram: Ram { stop, ..Default::default() }, dispatched: 0 };
                        let mut a = host();
                        let mut b = host();
                        let x = raw::sub_00000001(address, sp, direct, overwrite, &mut a);
                        let y = recovered::sub_00000001(address, sp, direct, overwrite, &mut b);
                        assert_eq!((x, &a.ram, a.dispatched), (y, &b.ram, b.dispatched));
                        if stop == 0 { reached = a.ram.trace.len(); }
                        else { assert_eq!(y, Err(stop)); }
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn readability_recovery_preserves_indexed_guest_call_sites() {
    use oxidise::ir::{Binary::Eq, Cast, Type::Bool};

    let f = Function {
        inputs: vec![("flag".into(), Bool)],
        body: Block {
            ops: vec![
                Op::Cast(Cast::ZeroExtend, Slot(0), U32),
                Op::Binary(Sub, 1u32.into(), Slot(1)),
                Op::Binary(Eq, Slot(1), Slot(2)),
            ],
            exit: branch(
                3,
                Block {
                    ops: vec![],
                    exit: Exit::Call {
                        target: 2u32.into(),
                        arguments: vec![],
                        next: Box::new(Block::returning(Slot(4))),
                    },
                },
                Block::returning(17u32.into()),
            ),
        },
    };
    let leaf = Function {
        inputs: vec![],
        body: Block::returning(42u32.into()),
    };
    let graph = Linker::default()
        .with_structural_recovery(&StringIndex::default())
        .link_named([1], |target| {
            Ok(match target {
                1 => Some((f.clone(), None)),
                2 => Some((leaf.clone(), None)),
                _ => None,
            })
        })
        .unwrap();
    assert_eq!(graph.functions[&1].linked_targets, [2]);
    common::compile_and_run(
        "keep-guest-call",
        &(graph.source()
            + r#"
fn main() {
    assert_eq!(sub_00000001(false), 17);
    assert_eq!(sub_00000001(true), 17);
}
"#),
    );
}

#[test]
fn loop_projection_hoists_only_bits_retained_on_every_back_edge() {
    use oxidise::ir::{
        Binary::{And, Eq, Or, Xor},
        Cast,
        Type::U8,
    };

    let make = |preserve| {
        let mut step = vec![Op::Binary(Sub, Slot(5), 1u32.into())];
        let next = if preserve {
            Slot(9)
        } else {
            step.push(Op::Binary(Xor, Slot(9), 0x100u32.into()));
            Slot(14)
        };
        Function {
            inputs: vec![
                ("word".into(), U32),
                ("sp".into(), U32),
                ("count".into(), U32),
            ],
            body: Block {
                ops: vec![
                    Op::Binary(Sub, Slot(1), 4u32.into()),
                    Op::Store {
                        address: Slot(3),
                        value: 17u32.into(),
                    },
                ],
                exit: Exit::Loop {
                    initial: vec![Slot(0), Slot(2)],
                    body: Box::new(Block {
                        ops: vec![
                            Op::Binary(And, Slot(4), (!0xffu32).into()),
                            Op::Load {
                                address: Slot(5),
                                ty: U8,
                            },
                            Op::Cast(Cast::ZeroExtend, Slot(7), U32),
                            Op::Binary(Or, Slot(6), Slot(8)),
                            Op::Binary(Eq, Slot(5), 1u32.into()),
                        ],
                        exit: branch(
                            10,
                            Block {
                                ops: vec![],
                                exit: Exit::ReturnWithStack {
                                    value: Slot(9),
                                    pointer: Slot(1),
                                },
                            },
                            Block {
                                ops: vec![
                                    Op::Load {
                                        address: 64u32.into(),
                                        ty: U32,
                                    },
                                    Op::Binary(Eq, Slot(5), Slot(11)),
                                ],
                                exit: branch(
                                    12,
                                    Block {
                                        ops: vec![],
                                        exit: Exit::ReturnWithStack {
                                            value: Slot(9),
                                            pointer: Slot(1),
                                        },
                                    },
                                    Block {
                                        ops: step,
                                        exit: Exit::Continue(vec![next, Slot(13)]),
                                    },
                                ),
                            },
                        ),
                    }),
                },
            },
        }
    };
    let stable = make(true);
    let changing = make(false);
    let raw = epilogue_source(&stable, false, "raw");
    let recovered = epilogue_source(&stable, true, "recovered");
    let raw_change = epilogue_source(&changing, false, "raw_change");
    let recovered_change = epilogue_source(&changing, true, "recovered_change");
    assert_eq!(
        recovered.matches("word & 0xffffff00").count(),
        1,
        "{recovered}"
    );
    assert!(recovered.contains("let low_byte = loop"), "{recovered}");
    assert_eq!(recovered.matches("break byte;").count(), 1, "{recovered}");
    assert!(
        recovered.contains("|| ") && recovered.contains(".read(64u32, 4)?"),
        "{recovered}"
    );
    assert!(!recovered.contains("let mut state"), "{recovered}");
    assert!(
        recovered_change
            .split_once("loop {")
            .unwrap()
            .1
            .contains("& 0xffffff00"),
        "{recovered_change}"
    );
    common::compile_and_run(
        "invariant-register-bits",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{raw_change}\n{recovered_change}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for sp in [0u32, 4, 5, 6, 32, u32::MAX] {
        for word in [0u32, 1, 0x123456ab, u32::MAX] {
            for count in 0..=4 {
                for change in [false, true] {
                    for stop in 0..=9 {
                        let mut a = Ram { stop, ..Default::default() };
                        let mut b = a.clone();
                        let x = if change { raw_change(word, sp, count, &mut a) } else { raw(word, sp, count, &mut a) };
                        let y = if change { recovered_change(word, sp, count, &mut b) } else { recovered(word, sp, count, &mut b) };
                        assert_eq!((x, &a), (y, &b));
                        if stop == 0 {
                            let high = (word & !255) ^ if change && count != 0 && count % 2 == 0 { 0x100 } else { 0 };
                            assert_eq!(y.unwrap() & !255, high);
                            assert_eq!(a.trace.len(), if count == 0 { 3 } else { 2 * count as usize });
                        }
                    }
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn shared_return_checks_keep_the_order_of_restore_and_frame_faults() {
    use oxidise::ir::{
        Binary::{And, Or},
        Type::Bool,
    };

    let arm = |value, target_check| {
        let mut ops = vec![Op::Load {
            address: Slot(4),
            ty: U32,
        }];
        if target_check {
            ops.push(Op::CheckTarget {
                actual: Slot(3),
                expected: 7,
            });
        }
        ops.extend([
            Op::Load {
                address: Slot(5),
                ty: U32,
            },
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
            Op::CheckFrame {
                actual: Slot(0),
                expected: Slot(1),
            },
        ]);
        Block {
            ops,
            exit: Exit::ReturnMany {
                values: vec![value, Slot(9), Slot(8), Slot(10)],
                pointer: Some(Slot(0)),
            },
        }
    };
    let make = |target_check, packed| Function {
        inputs: vec![
            ("claimed".into(), U32),
            ("sp".into(), U32),
            ("choose".into(), Bool),
            ("target".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(4),
                    value: 10u32.into(),
                },
                Op::Store {
                    address: Slot(5),
                    value: 20u32.into(),
                },
                Op::Binary(And, Slot(0), (!0xffu32).into()),
                Op::Binary(Or, Slot(6), 1u32.into()),
            ],
            exit: branch(
                2,
                arm(if packed { Slot(7) } else { 1u32.into() }, target_check),
                arm(if packed { Slot(6) } else { 0u32.into() }, false),
            ),
        },
    };
    let with_check = make(true, true);
    let frame_only = make(false, true);
    let raw = epilogue_source(&with_check, false, "raw");
    let recovered = epilogue_source(&with_check, true, "recovered");
    let frame_only = epilogue_source(&frame_only, true, "frame_only");
    let plain = epilogue_source(&make(false, false), true, "plain");
    assert!(plain.contains("let result = u32::from(choose);"), "{plain}");

    assert_eq!(
        recovered.matches("Err(FrameError").count(),
        1,
        "{recovered}"
    );
    assert_eq!(
        frame_only.matches("Err(FrameError").count(),
        1,
        "{frame_only}"
    );
    assert_eq!(
        frame_only.matches(".read_locals(").count(),
        1,
        "{frame_only}"
    );
    assert!(!recovered.contains(".read_locals("), "{recovered}");
    assert!(frame_only.contains("let flag = choose;"), "{frame_only}");
    assert!(recovered.contains("if choose"), "{recovered}");
    assert_eq!(
        recovered.matches(".read_local(sp, 4)?").count(),
        1,
        "{recovered}"
    );
    common::compile_and_run(
        "shared-return-checks",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{frame_only}\n{plain}\n{EPILOGUE_MEMORY}\n{}",
            r#"
impl From<FrameError> for usize {
    fn from(_: FrameError) -> Self { 101 }
}
impl From<TargetError> for usize {
    fn from(_: TargetError) -> Self { 102 }
}
struct Ordered(Ram);
impl Memory for Ordered {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        let v = self.0.read(a, w)?;
        Ok(v ^ self.0.trace.len() as u32)
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        self.0.write(a, w, v)
    }
}
fn main() {
    for sp in [0u32, 4, u32::MAX, 128] {
        for claimed in [sp, sp.wrapping_add(1)] {
            for target in [7u32, 9] {
                for choose in [true, false] {
                    let mut reached = 0;
                    for stop in 0..=5 {
                        if stop > reached { break }
                        let mut a = Ram { stop, ..Default::default() };
                        let mut b = a.clone();
                        let x = raw(claimed, sp, choose, target, &mut a);
                        let y = recovered(claimed, sp, choose, target, &mut b);
                        assert_eq!((x, &a), (y, &b));
                        if stop == 0 {
                            reached = a.trace.len();
                            if choose && target != 7 {
                                assert_eq!((y, reached), (Err(102), 3));
                            } else if sp != claimed {
                                assert_eq!((y, reached), (Err(101), 5));
                            } else {
                                assert_eq!((y, reached), (Ok(((claimed & !255) | u32::from(choose), 20, 10, 10)), 5));
                            }
                        } else {
                            assert_eq!(y, Err(stop));
                        }
                    }
                }
            }
        }
    }
    assert_eq!(frame_only(0, 0, true, &mut Ordered(Ram::default())), Ok((1, 16, 9, 15)));
    assert_eq!(plain(0, 0, true, &mut Ram::default()), Ok((1, 20, 10, 10)));
    assert_eq!(plain(0, 0, false, &mut Ram::default()), Ok((0, 20, 10, 10)));

}
"#
        ),
    );
}

#[test]
fn return_check_uses_the_actual_stack_pointer_from_the_taken_arm() {
    use oxidise::ir::Type::Bool;
    let arm = |address, result| Block {
        ops: vec![
            Op::Load { address, ty: U32 },
            Op::CheckFrame {
                actual: Slot(4),
                expected: Slot(1),
            },
        ],
        exit: Exit::ReturnWithStack {
            value: result,
            pointer: Slot(4),
        },
    };
    let f = Function {
        inputs: vec![
            ("left".into(), U32),
            ("sp".into(), U32),
            ("right".into(), U32),
            ("choose".into(), Bool),
        ],
        body: Block {
            ops: vec![],
            exit: branch(3, arm(Slot(0), 1u32.into()), arm(Slot(2), 2u32.into())),
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    assert_eq!(
        recovered.matches("Err(FrameError").count(),
        1,
        "{recovered}"
    );
    assert!(
        recovered.contains("let (result, return_stack) = if choose"),
        "{recovered}"
    );
    common::compile_and_run(
        "selected-return-check",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
impl From<FrameError> for usize {
    fn from(error: FrameError) -> Self {
        assert_eq!(error.actual, error.expected.wrapping_add(1));
        99
    }
}
fn main() {
    for sp in [0u32, 4, u32::MAX] {
        for choose in [true, false] {
            for fail in [true, false] {
                for stop in 0..=1 {
                    let mut a = Ram { stop, ..Default::default() };
                    let address = if choose { u32::MAX } else { 64 };
                    let value = sp.wrapping_add(u32::from(fail));
                    for (i,b) in value.to_le_bytes().into_iter().enumerate() {
                        a.bytes.insert(address.wrapping_add(i as u32), b);
                    }
                    let mut b = a.clone();
                    let old = raw(u32::MAX, sp, 64, choose, &mut a);
                    let new = recovered(u32::MAX, sp, 64, choose, &mut b);
                    assert_eq!((old, a), (new, b.clone()));
                    assert_eq!(b.trace, [(address, 4, None)]);
                    assert_eq!(new, if stop == 1 { Err(1) } else if fail { Err(99) } else { Ok(if choose { 1 } else { 2 }) });
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn counted_clear_and_the_return_epilogue_can_both_be_recovered() {
    use oxidise::ir::{
        Binary::{Add, And, Eq, Or},
        Type::Bool,
    };
    let ret = |word| Block {
        ops: vec![],
        exit: Exit::ReturnMany {
            values: vec![Slot(word), Slot(7)],
            pointer: Some(Slot(1)),
        },
    };
    let f = Function {
        inputs: vec![
            ("base".into(), U32),
            ("sp".into(), U32),
            ("count".into(), U32),
            ("choose".into(), Bool),
            ("word".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(And, Slot(4), (!0xffu32).into()),
                Op::Binary(Or, Slot(5), 1u32.into()),
            ],
            exit: Exit::Loop {
                initial: vec![Slot(0), Slot(2)],
                body: Box::new(Block {
                    ops: vec![Op::Binary(Eq, Slot(8), 0u32.into())],
                    exit: branch(
                        9,
                        Block {
                            ops: vec![],
                            exit: branch(3, ret(6), ret(5)),
                        },
                        Block {
                            ops: vec![
                                Op::Store {
                                    address: Slot(7),
                                    value: 0u32.into(),
                                },
                                Op::Binary(Add, Slot(7), 4u32.into()),
                                Op::Binary(Sub, Slot(8), 1u32.into()),
                            ],
                            exit: Exit::Continue(vec![Slot(10), Slot(11)]),
                        },
                    ),
                }),
            },
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    assert!(recovered.contains(".clear_words("), "{recovered}");
    assert_eq!(recovered.matches("Ok(").count(), 1, "{recovered}");
    common::compile_and_run(
        "clear-shared-return",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for base in [0u32, 32, u32::MAX - 3] {
        for count in 0..=4 {
            for choose in [true, false] {
                for stop in 0..=count as usize {
                    let mut a = Ram { stop, ..Default::default() };
                    let mut b = a.clone();
                    let x = raw(base, count, choose, 0xabcdef98, &mut a);
                    let y = recovered(base, count, choose, 0xabcdef98, &mut b);
                    assert_eq!((x, a), (y, b));
                    assert_eq!(y, if stop > 0 { Err(stop) }
                        else { Ok((0xabcdef00 | u32::from(choose), base.wrapping_add(count * 4))) });
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn shared_halfword_return_preserves_upper_bits_and_load_order() {
    use oxidise::ir::{
        Binary::{And, Or},
        Cast,
        Type::Bool,
    };

    let arm = |load| {
        let mut ops = vec![Op::Binary(And, Slot(0), (!0xffffu32).into())];
        let (low, result) = if load {
            ops.push(Op::Load {
                address: Slot(3),
                ty: U16,
            });
            ops.push(Op::Cast(Cast::ZeroExtend, Slot(6), U32));
            (Slot(7), 8)
        } else {
            (0x8123u32.into(), 6)
        };
        ops.push(Op::Binary(Or, low, Slot(5)));
        ops.push(Op::Load {
            address: Slot(4),
            ty: U32,
        });
        Block {
            ops,
            exit: Exit::ReturnMany {
                values: vec![Slot(result), Slot(result + 1)],
                pointer: Some(Slot(1)),
            },
        }
    };
    let f = Function {
        inputs: vec![
            ("word".into(), U32),
            ("sp".into(), U32),
            ("choose".into(), Bool),
            ("address".into(), U32),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(4),
                    value: 0xabcdef98u32.into(),
                },
            ],
            exit: branch(2, arm(true), arm(false)),
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    assert!(
        recovered.contains("let low_halfword = if choose"),
        "{recovered}"
    );
    assert!(recovered.contains("u32::from(low_halfword)"), "{recovered}");
    assert_eq!(
        recovered.matches("read_local(sp, 4)?").count(),
        1,
        "{recovered}"
    );
    common::compile_and_run(
        "shared-halfword-return",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for word in [0u32, 0x1234ffff, u32::MAX] {
        for choose in [true, false] {
            for stop in 0..=3 {
                let mut a = Ram { stop, ..Default::default() };
                let mut b = a.clone();
                let x = raw(word, 1, choose, u32::MAX, &mut a);
                let y = recovered(word, 1, choose, u32::MAX, &mut b);
                assert_eq!((x, a), (y, b));
                if stop == 0 {
                    let low = if choose { 0xabcd } else { 0x8123 };
                    assert_eq!(y, Ok(((word & !0xffff) | low, 0xabcdef98)));
                }
            }
        }
    }
}
"#
        ),
    );
}

#[test]
fn common_guest_reads_stay_after_arm_writes_and_between_stack_restores() {
    use oxidise::ir::Type::Bool;

    let arm = |value: u32| Block {
        ops: vec![
            Op::Store {
                address: Slot(0),
                value: value.into(),
            },
            Op::Load {
                address: Slot(3),
                ty: U32,
            },
            Op::Load {
                address: Slot(0),
                ty: U32,
            },
            Op::Load {
                address: 64u32.into(),
                ty: U32,
            },
            Op::Load {
                address: Slot(4),
                ty: U32,
            },
        ],
        exit: Exit::ReturnMany {
            values: vec![Slot(7), Slot(6), Slot(5), Slot(8), Slot(6)],
            pointer: Some(Slot(1)),
        },
    };
    let f = Function {
        inputs: vec![
            ("addr".into(), U32),
            ("sp".into(), U32),
            ("choose".into(), Bool),
        ],
        body: Block {
            ops: vec![
                Op::Binary(Sub, Slot(1), 8u32.into()),
                Op::Binary(Sub, Slot(1), 4u32.into()),
                Op::Store {
                    address: Slot(3),
                    value: 10u32.into(),
                },
                Op::Store {
                    address: Slot(4),
                    value: 20u32.into(),
                },
            ],
            exit: branch(2, arm(30), arm(40)),
        },
    };
    let raw = epilogue_source(&f, false, "raw");
    let recovered = epilogue_source(&f, true, "recovered");
    for read in [
        ".read(addr, 4)?",
        ".read(64u32, 4)?",
        ".read_local(sp, 8)?",
        ".read_local(sp, 4)?",
    ] {
        assert_eq!(recovered.matches(read).count(), 1, "{recovered}");
    }
    common::compile_and_run(
        "common-guest-reads",
        &format!(
            "#![deny(unused_variables)]\n{MEMORY_SOURCE}\n{raw}\n{recovered}\n{EPILOGUE_MEMORY}\n{}",
            r#"
fn main() {
    for addr in [64u32, 68, 90, u32::MAX] {
        for choose in [true, false] {
            for stop in 0..=7 {
                let mut a = Ram { stop, ..Default::default() };
                let mut b = a.clone();
                let x = raw(addr, 72, choose, &mut a);
                let y = recovered(addr, 72, choose, &mut b);
                assert_eq!((x, a), (y, b));
                if stop == 0 {
                    let written = if choose { 30 } else { 40 };
                    let first = if addr == 64 { written } else { 10 };
                    let last = if addr == 68 { written } else { 20 };
                    assert_eq!(y, Ok((first, written, first, last, written)));
                }
            }
        }
    }
}
"#
        ),
    );
}
