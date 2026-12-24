mod common;
use oxidise::ir::{
    Binary::*,
    Block,
    Cast::*,
    Exit, Function, Op, Type,
    Type::*,
    Unary::I32ToF32,
    Value::{Literal, Slot},
};

fn emit(inputs: &[(&str, Type)], ops: Vec<Op>, name: &str) -> String {
    let last = inputs.len() + ops.len() - 1;
    Function {
        inputs: inputs.iter().map(|&(s, t)| (s.to_owned(), t)).collect(),
        body: Block {
            ops,
            exit: Exit::Return(Slot(last)),
        },
    }
    .compile()
    .unwrap()
    .source
    .replace("candidate", name)
}

#[test]
fn unsigned_limits_fold_without_eliding_a_fallible_read() {
    for ty in [U8, U16, U32, U64] {
        let max = Literal(ty, u64::MAX >> (64 - ty.bits()));
        let zero = Literal(ty, 0);
        for (lhs, rhs) in [(max, Slot(0)), (Slot(0), zero)] {
            for (op, text) in [
                (Op::Binary(Ult, lhs, rhs), "false"),
                (Op::Binary(Ule, rhs, lhs), "true"),
            ] {
                let src = emit(&[("x", ty)], vec![op], "check");
                assert!(src.contains("check()") && src.contains(text), "{src}");
            }
        }
    }
    let src = emit(
        &[("addr", U32)],
        vec![
            Op::Load {
                address: Slot(0),
                ty: U8,
            },
            Op::Cast(ZeroExtend, Slot(1), U32),
            Op::Binary(Ult, Slot(2), 256u32.into()),
        ],
        "check",
    );
    assert!(!src.contains(" < "), "{src}");
    common::compile_and_run(
        "limit-read",
        &(src
            + r#"
fn main() {
    let mut seen = Vec::new();
    assert_eq!(check(7, |a,w| {seen.push((a,w)); Ok::<_,()>(255)}), Ok(true));
    assert_eq!(seen, [(7,1)]);
    assert_eq!(check(8, |a,_| Err(a)), Err(8));
}"#),
    );
}

#[test]
fn low_and_high_lane_recovery_requires_nonoverlapping_masks() {
    let merged = vec![
        Op::Binary(And, Slot(0), 0xffff_ff00u32.into()),
        Op::Cast(ZeroExtend, Slot(1), U32),
        Op::Binary(Or, Slot(3), Slot(2)),
    ];
    let inputs = &[("word", U32), ("byte", U8)];
    let extract = |op, name| {
        let mut ops = merged.clone();
        ops.push(op);
        emit(inputs, ops, name)
    };
    let high = extract(Op::Binary(And, Slot(4), 0xffff_ff00u32.into()), "high");
    let low = extract(Op::Cast(Truncate, Slot(4), U8), "low");
    let overlap = extract(Op::Binary(And, Slot(4), 0xffff_ff80u32.into()), "overlap");
    assert!(
        !high.contains("byte") && !low.contains("word"),
        "{high}\n{low}"
    );
    let predicate = emit(
        &[("x", U32)],
        vec![
            Op::Binary(And, Slot(0), 0xffff_ff00u32.into()),
            Op::Binary(Ne, Slot(0), 0u32.into()),
            Op::Cast(ZeroExtend, Slot(2), U32),
            Op::Binary(Or, Slot(1), Slot(3)),
            Op::Cast(Truncate, Slot(4), U8),
            Op::Binary(Eq, Slot(5), Literal(U8, 0)),
        ],
        "is_zero",
    );
    assert!(predicate.contains("x == 0u32"), "{predicate}");
    common::compile_and_run(
        "lane-masks",
        &(high
            + &low
            + &overlap
            + &predicate
            + r#"
fn main() {
    for x in [0u32,1,128,255,256,0xff00ff80,u32::MAX] {
        for y in 0..=u8::MAX {
            let merged=(x & !255) | u32::from(y);
            assert_eq!(high(x),merged & !255);
            assert_eq!(low(y),merged as u8);
            assert_eq!(overlap(x,y),merged & !127);
            assert_eq!(is_zero(x),x==0);
        }
    }
}"#),
    );
}

#[test]
fn float_predicates_keep_nan_order_and_signed_zero() {
    let pair = &[("x", U32), ("y", U32)];
    let mut src = String::new();
    for (op, name) in [
        (F32Eq, "equal"),
        (F32Lt, "less"),
        (F32Unordered, "unordered"),
    ] {
        src += &emit(pair, vec![Op::Binary(op, Slot(0), Slot(1))], name);
    }
    src += &emit(
        &pair[..1],
        vec![Op::Binary(F32Eq, Slot(0), Slot(0))],
        "self_equal",
    );
    src += &emit(&pair[..1], vec![Op::Unary(I32ToF32, Slot(0))], "as_float");
    common::compile_and_run(
        "float-predicates",
        &(src
            + r#"
fn main() {
    let values = [0f32,-0.,-3.,3.,f32::INFINITY,f32::NEG_INFINITY,f32::NAN,f32::from_bits(0x7f800001)];
    for a in values {
        let x = a.to_bits();
        assert_eq!(self_equal(x), !a.is_nan());
        assert_eq!(as_float(x), (x as i32 as f32).to_bits());
        for b in values {
            let y = b.to_bits();
            assert_eq!(equal(x,y), a == b);
            assert_eq!(less(x,y), a < b);
            assert_eq!(unordered(x,y), a.is_nan() || b.is_nan());
        }
    }
}"#),
    );
}

#[test]
fn store_fences_are_ordered_fallible_and_never_occupy_slots() {
    use oxidise::ir::MEMORY_SOURCE;
    let f = Function {
        inputs: vec![],
        body: Block {
            ops: vec![
                Op::Store {
                    address: 4u32.into(),
                    value: 7u32.into(),
                },
                Op::StoreFence,
                Op::Load {
                    address: 8u32.into(),
                    ty: U32,
                },
                Op::StoreFence,
                Op::Store {
                    address: 12u32.into(),
                    value: Slot(0),
                },
            ],
            exit: Exit::Return(Slot(0)),
        },
    };
    let code = f.compile().unwrap();
    assert!(code.writes_memory && code.reads_memory);
    assert_eq!(code.source.matches("store_fence()?").count(), 2);
    let fence_only = Function {
        inputs: vec![],
        body: Block {
            ops: vec![Op::StoreFence],
            exit: Exit::Return(0u32.into()),
        },
    }
    .compile()
    .unwrap();
    assert!(fence_only.writes_memory && !fence_only.reads_memory);
    common::compile_and_run(
        "store-fence",
        &(MEMORY_SOURCE.to_owned()
            + &code.source
            + &fence_only.source.replace("candidate", "barrier")
            + r#"
struct Bus(Vec<u32>, usize);
impl Bus {
    fn observe(&mut self, n:u32) -> Result<(),usize> {
        self.0.push(n);
        if self.0.len()==self.1 { Err(self.1) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((a,w),(8,4));
        self.observe(a)?;
        Ok(11)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!(w,4);
        assert_eq!(v,if a==4 {7} else {11});
        self.observe(a)
    }
    fn store_fence(&mut self)->Result<(),usize>{self.observe(0)}
}
fn main(){
    let trace=[4,0,8,0,12];
    for failure in 1..=5 {
        let mut bus=Bus(vec![],failure);
        assert_eq!(candidate(&mut bus),Err(failure));
        assert_eq!(bus.0,trace[..failure]);
    }
    let mut bus=Bus(vec![],0);
    assert_eq!(candidate(&mut bus),Ok(11));
    assert_eq!(bus.0,trace);
    assert_eq!(barrier(&mut bus),Ok(0));
    assert_eq!(bus.0,[4,0,8,0,12,0]);
}"#),
    );
}

#[test]
fn combine_constant_steps_modulo_the_operand_width() {
    for ty in [U8, U16, U32, U64] {
        let max = u64::MAX >> (64 - ty.bits());
        for (first, m, second, n, expected) in [
            (Add, 1, Add, 1, "x.wrapping_add(2)"),
            (Sub, 7, Add, 2, "x.wrapping_sub(5)"),
            (Sub, max, Sub, max, "x.wrapping_add(2)"),
            (Add, max, Add, max, "x.wrapping_sub(2)"),
        ] {
            let src = emit(
                &[("x", ty)],
                vec![
                    Op::Binary(first, Slot(0), Literal(ty, m)),
                    Op::Binary(second, Slot(1), Literal(ty, n)),
                ],
                "step",
            );
            assert!(src.contains(expected), "{src}");
            assert_eq!(src.matches("wrapping_").count(), 1);
        }
    }
    let src = emit(
        &[("addr", U32)],
        vec![
            Op::Load {
                address: Slot(0),
                ty: U8,
            },
            Op::Binary(Add, Literal(U8, 255), Slot(1)),
            Op::Binary(Add, Slot(2), Literal(U8, 1)),
        ],
        "step",
    );
    assert!(!src.contains("wrapping_"), "{src}");
    common::compile_and_run(
        "cancel-steps",
        &(src
            + r#"
fn main() {
    for x in 0..=255 {
        assert_eq!(step(7, |a,w| {assert_eq!((a,w),(7,1));Ok::<u32,()>(x)}), Ok(x as u8));
    }
    assert_eq!(step(7, |_,_|Err(9)), Err(9));
}
"#),
    );
}

#[test]
fn negative_displacements_use_small_magnitudes_in_the_original_width() {
    for ty in [U8, U16, U32, U64] {
        let max = u64::MAX >> (64 - ty.bits());
        for (op, magnitude, expected) in [
            (Add, max, "x.wrapping_sub(1)"),
            (Sub, max - 3, "x.wrapping_add(4)"),
            (Add, max / 2 + 1, "x.wrapping_add("),
        ] {
            let code = emit(
                &[("x", ty)],
                vec![Op::Binary(op, Slot(0), Literal(ty, magnitude))],
                "step",
            );
            assert!(code.contains(expected), "{code}");
        }
    }
}

#[test]
fn signed_consumers_use_the_narrow_value_without_changing_width_or_accesses() {
    let cast = |op, name| {
        emit(
            &[("x", U32)],
            vec![
                Op::Cast(Truncate, Slot(0), U16),
                Op::Cast(SignExtend, Slot(1), U32),
                op,
            ],
            name,
        )
    };
    let convert = cast(Op::Unary(I32ToF32, Slot(2)), "convert");
    let compare = cast(Op::Binary(Slt, 0u32.into(), Slot(2)), "positive");
    let shift = cast(Op::Binary(Sar, Slot(2), 20u32.into()), "shift");
    let both = cast(Op::Binary(Sle, Slot(2), Slot(0)), "both");
    let shared = cast(Op::Binary(Sar, Slot(2), Slot(2)), "shared");
    for code in [&convert, &compare, &shift, &both, &shared] {
        assert!(!code.contains("as u16) as i16"), "{code}");
        assert!(!code.contains("as u32) as i32"), "{code}");
    }
    common::compile_and_run(
        "signed-consumers",
        &(convert
            + &compare
            + &shift
            + &both
            + &shared
            + r#"
fn main() {
    for low in 0..=65535u32 {
        for x in [low, 0x80000000 | low, 0x7fff0000 | low] {
            let y = x as i16 as i32;
            assert_eq!(convert(x), (y as f32).to_bits());
            assert_eq!(positive(x), y > 0);
            assert_eq!(both(x), y <= x as i32);
            assert_eq!(shift(x), (y >> 20) as u32);
            assert_eq!(shared(x), (y >> (y as u32).min(31)) as u32);
        }
    }
}
"#),
    );
}

#[test]
fn integer_complements_are_direct_but_ordered_floats_keep_unordered_inputs() {
    use oxidise::ir::Unary::Not;
    let mut src = String::new();
    for (op, name, cmp) in [
        (Eq, "neq", "!="),
        (Ne, "equal", "=="),
        (Ult, "at_least", ">="),
        (Ule, "greater", ">"),
        (Slt, "signed_at_least", "<="),
        (Sle, "signed_greater", "<"),
        (F32Lt, "not_less", "!("),
    ] {
        let code = emit(
            &[("x", U32), ("y", U32)],
            vec![Op::Binary(op, Slot(0), Slot(1)), Op::Unary(Not, Slot(2))],
            name,
        );
        assert!(code.contains(cmp), "{code}");
        src.push_str(&code);
    }
    common::compile_and_run(
        "integer-complements",
        &(src
            + r#"
fn main() {
    let values = [0,1,2,0x80000000,0xffffffff,0x7fc00000,0x7f800000];
    for x in values { for y in values {
        assert_eq!(neq(x,y),x!=y);
        assert_eq!(equal(x,y),x==y);
        assert_eq!(at_least(x,y),x>=y);
        assert_eq!(greater(x,y),x>y);
        assert_eq!(signed_at_least(x,y),(x as i32)>=(y as i32));
        assert_eq!(signed_greater(x,y),(x as i32)>(y as i32));
        assert_eq!(not_less(x,y),!(f32::from_bits(x)<f32::from_bits(y)));
    }}
}
"#),
    );
}

#[test]
fn signed_extrema_use_the_operand_width_and_keep_a_fallible_read() {
    for ty in [U8, U16, U32, U64] {
        let sign = 1u64 << (ty.bits() - 1);
        let min = Literal(ty, sign);
        let max = Literal(ty, sign - 1);
        for (lhs, rhs) in [(max, Slot(0)), (Slot(0), min)] {
            for (op, text) in [
                (Op::Binary(Slt, lhs, rhs), "false"),
                (Op::Binary(Sle, rhs, lhs), "true"),
            ] {
                let src = emit(&[("x", ty)], vec![op], "check");
                assert!(src.contains("check()") && src.contains(text), "{src}");
            }
        }
        let src = emit(
            &[("x", ty)],
            vec![Op::Binary(Slt, Slot(0), max)],
            "below_max",
        );
        assert!(src.contains("x:"), "{src}");
    }
    let code = emit(
        &[("p", U32)],
        vec![
            Op::Load {
                address: Slot(0),
                ty: U8,
            },
            Op::Binary(Sle, Slot(1), Literal(U8, 127)),
        ],
        "check",
    );
    common::compile_and_run(
        "signed-limit-read",
        &(code
            + r#"
fn main(){
    for x in 0..=255 {assert_eq!(check(7, |_,_| Ok::<_,()>(x)),Ok(true));}
    assert_eq!(check(7, |a,_| Err(a)), Err(7));
}
"#),
    );
}
