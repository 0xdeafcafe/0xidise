mod common;

use oxidise::ir::{
    Binary::{F32QuietAdd as Add, F32QuietMul as Mul, F32QuietSub as Sub},
    Block, Exit, Function, Linker, Op,
    Type::U32,
    Value::Slot,
};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq)]
enum Form {
    Dot,
    Length,
    Distance,
}
use Form::*;

fn reduction(form: Form, lanes: usize, loads: bool, right_fold: bool) -> Function {
    let count = if loads {
        0
    } else if form == Length {
        lanes
    } else {
        lanes * 2
    };
    let mut ops = Vec::new();
    let mut emit = |op| {
        let v = Slot(count + ops.len());
        ops.push(op);
        v
    };
    let mut terms = Vec::new();
    for i in 0..lanes {
        let (a, b) = if loads {
            // Read two ports repeatedly. Arithmetic order differs from read order.
            let load = |port: u32| Op::Load {
                address: port.into(),
                ty: U32,
            };
            if form == Length {
                let x = emit(load(4 * (i as u32 & 1)));
                (x, x)
            } else {
                let b = emit(load(4));
                let a = emit(load(0));
                if i % 2 == 0 { (a, b) } else { (b, a) }
            }
        } else {
            (Slot(i), Slot(lanes + i))
        };
        let term = match form {
            Dot => emit(Op::Binary(Mul, a, b)),
            Length => emit(Op::Binary(Mul, a, a)),
            Distance => {
                let delta = emit(Op::Binary(Sub, a, b));
                emit(Op::Binary(Mul, delta, delta))
            }
        };
        terms.push(term);
    }
    let value = if right_fold {
        terms
            .into_iter()
            .rev()
            .reduce(|b, a| emit(Op::Binary(Add, a, b)))
    } else {
        terms.into_iter().reduce(|a, b| emit(Op::Binary(Add, a, b)))
    }
    .unwrap();
    Function {
        inputs: (0..count).map(|i| (format!("word_{i}"), U32)).collect(),
        body: Block {
            ops,
            exit: Exit::Return(value),
        },
    }
}

#[test]
fn vector_reductions_preserve_float_bits_and_observable_reads() {
    let mut cases = Vec::new();
    for form in [Dot, Length, Distance] {
        for lanes in 2..=4 {
            cases.push((form, lanes, false, false));
            cases.push((form, lanes, true, false));
            if lanes > 2 {
                cases.push((form, lanes, false, true));
            }
        }
    }
    let link = |mut linker: Linker| {
        linker
            .link_named(1..=cases.len() as u32, |id| {
                let (form, lanes, loads, right) = cases[id as usize - 1];
                Ok(Some((reduction(form, lanes, loads, right), None)))
            })
            .unwrap()
    };
    let baseline = link(Linker::default());
    let graph = link(Linker::default().with_learned_cleanup());
    let mut src = graph.source();
    src.push_str(DRIVER);
    src.push_str("fn check(a: [u32; 4], b: [u32; 4]) {\n");
    for (index, (form, n, loads, right)) in cases.into_iter().enumerate() {
        let code = &graph.functions[&(index as u32 + 1)];
        let symbol = &code.symbol;
        let (helper, term) = match form {
            Dot => ("dot", "Float32::mul(x, y)"),
            Length => ("length_squared", "Float32::mul(x, x)"),
            Distance => (
                "distance_squared",
                "{ let d = Float32::sub(x, y); Float32::mul(d, d) }",
            ),
        };
        if !loads && !right {
            let original = &baseline.functions[&(index as u32 + 1)].source;
            assert!(
                !original.contains(&format!("Float32::{helper}(")),
                "cleanup must be opt-in: {original}"
            );
            assert!(
                code.source.contains(&format!("Float32::{helper}(")),
                "expected {helper} for {n} lanes:\n{}",
                code.source
            );
        }
        let swap = loads && form != Length;
        writeln!(
            src,
            r#"
        let terms: [u32; {n}] = std::array::from_fn(|i| {{
            let (x, y) = if {swap} && i % 2 == 1 {{ (b[i], a[i]) }} else {{ (a[i], b[i]) }};
            let _ = y;
            {term}
        }});"#
        )
        .unwrap();
        src.push_str(if right {
            "let expected = terms.into_iter().rev().reduce(|acc, t| Float32::add(t, acc)).unwrap();\n"
        } else {
            "let expected = terms.into_iter().reduce(Float32::add).unwrap();\n"
        });
        if loads {
            writeln!(
                src,
                "ports(&a[..{n}], &b[..{n}], {}, expected, |read| {symbol}(read));",
                form == Length
            )
            .unwrap();
        } else {
            let mut args = (0..n).map(|i| format!("a[{i}]")).collect::<Vec<_>>();
            if form != Length {
                args.extend((0..n).map(|i| format!("b[{i}]")));
            }
            writeln!(src, r#"assert_eq!({symbol}({}), expected, "{helper}, {n} lanes, right fold {right}: {{a:x?}} {{b:x?}}");"#,args.join(", ")).unwrap();
        }
    }
    src.push_str("}\n");
    common::compile_and_run("vector-reductions", &src);
}

const DRIVER: &str = r#"
type Read<'a> = dyn FnMut(u32, u8) -> Result<u32, usize> + 'a;

fn ports(a: &[u32], b: &[u32], length: bool, expected: u32,
         run: impl Fn(&mut Read<'_>) -> Result<u32, usize>) {
    let mut trace = Vec::new();
    for i in 0..a.len() {
        if length {
            trace.push(((i as u32 % 2) * 4, a[i]));
        } else {
            trace.extend([(4, b[i]), (0, a[i])]);
        }
    }
    // A read advances the port even if it fails. Stop at every possible prefix.
    for fail in 0..=trace.len() {
        let mut next = 0;
        let result = run(&mut |address, width| {
            let i = next;
            next += 1;
            assert_eq!((address, width), (trace[i].0, 4));
            if i == fail { Err(i) } else { Ok(trace[i].1) }
        });
        assert_eq!(next, (fail + 1).min(trace.len()));
        assert_eq!(result, if fail == trace.len() { Ok(expected) } else { Err(fail) });
    }
}

fn main() {
    let edge = [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x7f7fffff,
                0x7f800000, 0xff800000, 0x7fc00123, 0xffc00345, 0x7f800456, 0xff800789,
                0x3f800000, 0xbf800000];
    for x in edge {
        for y in edge {
            check([x, y, x, y], [y, x, y, x]);
            check([0, x, y, x], [0, y, x, y]);
        }
    }
    // Exercise non-associativity in the dot and in sums of positive squares.
    check([16777216., -16777216., 1., 0.].map(f32::to_bits), [1f32.to_bits(); 4]);
    check([1., 1./4096., 1./4096., 0.].map(f32::to_bits), [0; 4]);
    let mut state = 0x42c0ffee_u32;
    let mut words = || std::array::from_fn(|_| {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state
    });
    for _ in 0..1024 { check(words(), words()); }
}
"#;

#[test]
fn weighted_sum_can_stay_scalar_even_when_dot_would_be_legal() {
    let mut weighted = reduction(Dot, 2, false, false);
    weighted.body.ops[0] = Op::Binary(Mul, Slot(0), 0.25f32.to_bits().into());
    weighted.body.ops[1] = Op::Binary(Mul, Slot(1), 0.75f32.to_bits().into());
    let link = |mut linker: Linker| {
        linker
            .link_named([1], |_| Ok(Some((weighted.clone(), None))))
            .unwrap()
    };
    let before = link(Linker::default());
    let after = link(Linker::default().with_learned_cleanup());
    assert!(before.functions[&1].source.contains("Float32::add"));
    assert_eq!(before.functions[&1].source, after.functions[&1].source);
}

#[test]
fn reused_differences_stay_bound_and_in_order() {
    let mut f = reduction(Distance, 2, false, false);
    // Slots 4 and 6 are the differences. Both feed a second reduction.
    f.body.ops.extend([
        Op::Binary(Mul, Slot(0), Slot(4)),
        Op::Binary(Mul, Slot(1), Slot(6)),
        Op::Binary(Add, Slot(9), Slot(10)),
        Op::Binary(Sub, Slot(8), Slot(11)),
    ]);
    f.body.exit = Exit::Return(Slot(12));
    let graph = Linker::default()
        .with_learned_cleanup()
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    let src = &graph.functions[&1].source;
    assert!(
        src.contains("let distance_squared = Float32::length_squared("),
        "{src}"
    );
    assert_eq!(src.matches("Float32::sub(").count(), 3, "{src}");
}
