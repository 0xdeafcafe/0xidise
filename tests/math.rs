mod common;
use oxidise::ir::{
    Binary::*,
    Block, Cast, Exit, Function, Linker, Op,
    Type::{U8, U32},
    Unary,
    Value::{self, Slot},
};

fn word(ops: Vec<Op>, exit: Exit) -> Function {
    Function {
        inputs: vec![("x".into(), U32), ("y".into(), U32)],
        body: Block { ops, exit },
    }
}
fn select(i: usize, yes: Value, no: Value) -> Op {
    Op::Select {
        condition: Slot(i),
        yes,
        no,
    }
}
fn ret(i: usize) -> Exit {
    Exit::Return(Slot(i))
}

#[test]
fn different_encodings_collapse_to_the_same_interval() {
    let a = word(
        vec![
            Op::Binary(Ule, 5u32.into(), Slot(0)),
            Op::Binary(Ult, Slot(0), 8u32.into()),
            Op::Binary(And, Slot(3), Slot(2)),
            Op::Cast(Cast::ZeroExtend, Slot(4), U32),
        ],
        ret(5),
    );
    let b = word(
        vec![
            Op::Binary(Ult, Slot(0), 5u32.into()),
            Op::Binary(Ult, 7u32.into(), Slot(0)),
            Op::Binary(Or, Slot(2), Slot(3)),
            select(4, 0u32.into(), 1u32.into()),
        ],
        ret(5),
    );
    let src = a.compile().unwrap().source;
    assert_eq!(src, b.compile().unwrap().source);
    assert!(src.contains("(5..=7).contains(&x)"), "{src}");
    let hole = word(
        vec![
            Op::Binary(Ule, 5u32.into(), Slot(0)),
            Op::Binary(Ule, Slot(0), 70_000u32.into()),
            Op::Binary(And, Slot(3), Slot(2)),
            Op::Binary(Ne, Slot(0), 42_321u32.into()),
            Op::Binary(And, Slot(4), Slot(5)),
            Op::Cast(Cast::ZeroExtend, Slot(6), U32),
        ],
        ret(7),
    );
    assert!(!hole.compile().unwrap().source.contains(".contains("));
}

#[test]
fn clamp_and_extrema_preserve_signed_order_and_reversed_bounds() {
    let clamp = |lo: u32, hi: u32| {
        word(
            vec![
                Op::Binary(Slt, Slot(0), lo.into()),
                select(2, lo.into(), Slot(0)),
                Op::Binary(Slt, hi.into(), Slot(3)),
                select(4, hi.into(), Slot(3)),
            ],
            ret(5),
        )
    };
    let signed = clamp((-9i32) as u32, 17).compile().unwrap().source;
    assert!(signed.contains(".clamp(-9, 17)"), "{signed}");
    let reversed = clamp(10, 4).compile().unwrap().source;
    assert!(!reversed.contains(".clamp("));
    let small = word(
        vec![
            Op::Binary(Sle, Slot(1), Slot(0)),
            select(2, Slot(1), Slot(0)),
        ],
        ret(3),
    )
    .compile()
    .unwrap()
    .source;
    let large = word(
        vec![Op::Binary(Ult, Slot(1), Slot(0))],
        Exit::Branch {
            condition: Slot(2),
            yes: Box::new(Block::returning(Slot(0))),
            no: Box::new(Block::returning(Slot(1))),
        },
    )
    .compile()
    .unwrap()
    .source;
    assert!(
        small.contains(".min(") && large.contains(".max("),
        "{small}\n{large}"
    );
    let src = signed
        + &reversed.replace("candidate", "reversed")
        + &small.replace("candidate", "smaller")
        + &large.replace("candidate", "larger");
    common::compile_and_run(
        "extrema",
        &(src
            + r#"
fn main(){
    let xs=[0,1,16,17,18,i32::MAX as u32,0x80000000,(-10i32) as u32,(-9i32) as u32,u32::MAX];
    for x in xs {
        assert_eq!(candidate(x),(x as i32).clamp(-9,17) as u32);
        assert_eq!(reversed(x),4);
        for y in xs {
            assert_eq!(smaller(x,y),(x as i32).min(y as i32) as u32);
            assert_eq!(larger(x,y),x.max(y));
        }
    }
}"#),
    );
}

#[test]
fn scalar_sqrt_and_length_keep_rounding_and_negative_zero() {
    let length = word(
        vec![
            Op::Binary(F32Mul, Slot(0), Slot(0)),
            Op::Binary(F32Mul, Slot(1), Slot(1)),
            Op::Binary(F32Add, Slot(2), Slot(3)),
            Op::Unary(Unary::F32Sqrt, Slot(4)),
        ],
        ret(5),
    );
    let root = word(vec![Op::Unary(Unary::F32Sqrt, Slot(0))], ret(2));
    let mut invalid = root.clone();
    invalid.inputs[0].1 = U8;
    assert!(invalid.compile().is_err());
    let src = length.compile().unwrap().source
        + &root.compile().unwrap().source.replace("candidate", "root");
    assert!(src.contains(".sqrt()") && !src.contains("hypot"));
    common::compile_and_run(
        "sqrt",
        &(src
            + r#"
fn main(){
    for x in [0.,-0.,f32::INFINITY,4.,f32::from_bits(1),f32::MAX]{
        assert_eq!(root(x.to_bits()), x.sqrt().to_bits());
    }
    for x in [-1.,f32::NEG_INFINITY,f32::NAN]{assert!(f32::from_bits(root(x.to_bits())).is_nan());}
    assert_eq!(candidate(3f32.to_bits(),4f32.to_bits()), 5f32.to_bits());
    assert_eq!(candidate(f32::MAX.to_bits(),0),f32::INFINITY.to_bits());
}"#),
    );
}

#[test]
fn signed_range_after_a_load_keeps_the_access_and_fault() {
    let zero = || Box::new(Block::returning(0u32.into()));
    let f = word(
        vec![
            Op::Load {
                address: Slot(0),
                ty: U32,
            },
            Op::Binary(Slt, Slot(2), 5u32.into()),
        ],
        Exit::Branch {
            condition: Slot(3),
            yes: zero(),
            no: Box::new(Block {
                ops: vec![Op::Binary(Slt, 7u32.into(), Slot(2))],
                exit: Exit::Branch {
                    condition: Slot(4),
                    yes: zero(),
                    no: Box::new(Block::returning(1u32.into())),
                },
            }),
        },
    );
    let graph = Linker::default()
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    let code = &graph.functions[&1];
    assert!(code.source.contains(".contains("), "{}", code.source);
    assert_eq!(code.symbol, "in_range_00000001");
    let src = code.source.replace(&code.symbol, "candidate");
    common::compile_and_run(
        "range-load",
        &(src
            + r#"
fn main(){
    assert_eq!(candidate(24,|a,_| Err(a)), Err(24));
    for v in [4,5,6,7,8,u32::MAX]{
        let mut reads=0;
        assert_eq!(candidate(24,|_,_|{reads+=1; Ok::<_,()>(v)}),Ok(u32::from((5..=7).contains(&v))));
        assert_eq!(reads,1);
    }
}"#),
    );
}

#[test]
fn float_predicates_use_ordered_equality_and_preserve_unordered_inputs() {
    let mut src = String::new();
    for (op, name) in [
        (F32Eq, "equal"),
        (F32Lt, "less"),
        (F32Unordered, "unordered"),
    ] {
        let f = word(vec![Op::Binary(op, Slot(0), Slot(1))], ret(2));
        let code = f.compile().unwrap();
        assert_eq!(code.output, oxidise::ir::Type::Bool);
        src.push_str(&code.source.replace("candidate", name));
        for n in 0..2 {
            let mut invalid = f.clone();
            invalid.inputs[n].1 = U8;
            assert!(invalid.compile().is_err());
        }
    }
    let same = word(vec![Op::Binary(F32Eq, Slot(0), Slot(0))], ret(2));
    src.push_str(
        &same
            .compile()
            .unwrap()
            .source
            .replace("candidate", "self_eq"),
    );
    src.push_str(
        r#"
fn main() {
    use std::cmp::Ordering::*;
    let bits = [0u32, 0x80000000, 1, 0x80000001, 0x7f800000, 0xff800000,
                0x3f800000, 0xbf800000, 0x7fc00000, 0x7f800001, 0xff800001];
    for x in bits {
        let a = f32::from_bits(x);
        assert_eq!(self_eq(x), !a.is_nan());
        for y in bits {
            let order = a.partial_cmp(&f32::from_bits(y));
            assert_eq!(equal(x,y), order == Some(Equal));
            assert_eq!(less(x,y), order == Some(Less));
            assert_eq!(unordered(x,y), order.is_none());
        }
    }
}"#,
    );
    common::compile_and_run("f32-predicates", &src);
}

#[test]
fn explicit_nan_policy_shares_one_helper_across_named_functions() {
    let mut symbols = oxidise::ir::Symbols::default();
    let ops = [F32QuietAdd, F32QuietSub, F32QuietMul, F32QuietDiv];
    for (i, name) in ["plus", "minus", "times", "over"].iter().enumerate() {
        symbols
            .functions
            .insert(i as u32, ("math".into(), name.to_string()));
    }
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named(0..4, |i| {
            Ok(Some((
                word(vec![Op::Binary(ops[i as usize], Slot(0), Slot(1))], ret(2)),
                None,
            )))
        })
        .unwrap();
    let src = graph.source();
    assert_eq!(src.matches("impl Float32 {").count(), 1);
    assert_eq!(src.matches("use super::Float32;").count(), 1);
    // This crate has no writers or host calls to pull in the runtime for it.
    let dir = std::env::temp_dir().join(format!("oxidise-float-{}", std::process::id()));
    graph.write_project(&dir).unwrap();
    let read = |file: &str| std::fs::read_to_string(dir.join(file)).unwrap();
    assert!(read("crates/topic_math/Cargo.toml").contains("ox_runtime ="));
    assert!(read("crates/topic_math/src/modules/math.rs").contains("use ::ox_runtime::Float32;"));
    assert_eq!(
        read("crates/runtime/src/lib.rs")
            .matches("impl Float32 {")
            .count(),
        1
    );
    std::fs::remove_dir_all(dir).unwrap();
    for f in graph.functions.values() {
        assert!(f.uses_float32());
        assert!(!f.source.contains("is_nan"));
    }
    common::compile_and_run(
        "float-policy",
        &(src
            + r#"
fn main() {
    for f in [math::plus, math::minus, math::times, math::over] {
        assert_eq!(f(0xff800123, 0x7fc00456), 0xffc00123);
        assert_eq!(f(0x7fc00456, 0xff800123), 0x7fc00456);
        assert_eq!(f(0, 0xff800123), 0xffc00123);
    }
    let inf = f32::INFINITY.to_bits();
    assert_eq!(math::plus(inf, (-f32::INFINITY).to_bits()), 0xffc00000);
    assert_eq!(math::minus(inf, inf), 0xffc00000);
    assert_eq!(math::times(0, inf), 0xffc00000);
    assert_eq!(math::over(0, 0), 0xffc00000);
    let a = 6f32.to_bits();
    let b = 2f32.to_bits();
    assert_eq!([math::plus(a,b), math::minus(a,b), math::times(a,b), math::over(a,b)],
               [8f32,4.,12.,3.].map(f32::to_bits));
    assert_eq!(math::times(0x80000000, a), 0x80000000);
    assert_eq!(math::plus(1, 1), 2);
}"#),
    );
}

#[test]
fn quiet_float_ops_reject_narrow_inputs_and_leave_native_math_alone() {
    for op in [F32QuietAdd, F32QuietSub, F32QuietMul, F32QuietDiv] {
        let mut f = word(vec![Op::Binary(op, Slot(0), Slot(1))], ret(2));
        for (_, ty) in &mut f.inputs {
            *ty = U8;
        }
        assert!(f.compile().is_err());
    }
    let mut root = word(vec![Op::Unary(Unary::F32QuietSqrt, Slot(0))], ret(2));
    assert!(root.compile().unwrap().uses_float32());
    root.inputs[0].1 = U8;
    assert!(root.compile().is_err());
    let plain = word(vec![Op::Binary(F32Div, Slot(0), Slot(1))], ret(2));
    assert!(!plain.compile().unwrap().uses_float32());
}
