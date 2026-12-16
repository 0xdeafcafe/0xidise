use oxidise::trace::{Engine, Read, Trace};

#[test]
fn pure_functions_keep_only_used_inputs() {
    let rows: Vec<_> = (0..256u32)
        .map(|i| {
            let x = i.wrapping_mul(0x95179513);
            Trace {
                inputs: [i * i, x],
                reads: vec![],
                output: x.count_ones(),
            }
        })
        .collect();
    let (seed, checks) = rows.split_at(128);
    let engine = Engine::default();
    assert!(engine.solve(seed, false).is_none());
    for guided in [true, false] {
        let p = engine.refine(seed, checks, guided, &[], 8).outcome.unwrap();
        let compact = p.compact_rust();
        assert_eq!(compact.used_inputs, [false, true]);
        assert!(!compact.reads_memory);
        assert!(compact.source.contains("other.count_ones()"));
        assert!(!compact.source.contains("Result"));
        assert!(p.rust().contains("_input: u32"));
    }
}

#[test]
fn two_independent_read_guards_preserve_repeated_access_and_faults() {
    fn row(x: u32, y: u32, a: u32, b: u32) -> Trace {
        let read = |value| Read {
            address: x.wrapping_add(20),
            width: 4,
            value,
        };
        let mut reads = vec![];
        let output = if y == 0 {
            0
        } else {
            reads.push(read(a));
            if a == 0 {
                11
            } else {
                reads.push(read(b));
                b.swap_bytes()
            }
        };
        Trace {
            inputs: [x, y],
            output,
            reads,
        }
    }
    let rows: Vec<_> = (0..384u32)
        .map(|i| {
            row(
                i.wrapping_mul(0x945598ff),
                i % 7,
                i % 5,
                i.wrapping_mul(0x65670121),
            )
        })
        .collect();
    let (seed, checks) = rows.split_at(192);
    let p = Engine::default()
        .refine(seed, checks, false, &[], 12)
        .outcome
        .unwrap();
    let compact = p.compact_rust();
    assert_eq!(compact.used_inputs, [true, true]);
    assert!(compact.reads_memory);
    assert_eq!(
        compact
            .source
            .matches("read(base.wrapping_add(0x14), 4)")
            .count(),
        2
    );
    assert_eq!(p.run(0, 0, |_, _| Err(0)), Ok(0));
    for stop in 0..2 {
        let mut calls = 0;
        let result = p.run(u32::MAX, 2, |address, width| {
            assert_eq!((address, width), (19, 4));
            calls += 1;
            if calls == stop + 1 { Err(stop) } else { Ok(7) }
        });
        assert_eq!(result, Err(stop));
        assert_eq!(calls, stop + 1);
    }
    assert!(p.matches(&row(500, 1, 1, 0x829dab76)));
}

#[test]
fn result_does_not_hide_an_unused_read() {
    let rows: Vec<_> = (0..64u32)
        .map(|i| Trace {
            inputs: [i, 0],
            reads: vec![Read {
                address: 100,
                width: 2,
                value: i,
            }],
            output: 9,
        })
        .collect();
    let p = Engine::default().solve(&rows, false).unwrap();
    let code = p.compact_rust();
    assert_eq!(code.used_inputs, [false, false]);
    assert!(code.reads_memory);
    assert!(code.source.contains("let _ = read(0x00000064, 2)?;"));
    assert_eq!(p.run(0, 0, |_, _| Err(123)), Err(123));
}

#[test]
fn scaled_difference_wraps() {
    let row = |x: u32, y: u32| Trace {
        inputs: [x, y],
        reads: vec![],
        output: x.wrapping_sub(y).wrapping_mul(40).wrapping_add(7),
    };
    let rows: Vec<_> = (0..256u32)
        .map(|i| row(i * i, i.wrapping_mul(0x9566922a)))
        .collect();
    let (seed, checks) = rows.split_at(128);
    let p = Engine::default()
        .refine(seed, checks, false, &[], 8)
        .outcome
        .unwrap();
    assert!(p.matches(&row(u32::MAX, 12)));
    assert!(p.matches(&row(0, u32::MAX)));
}
