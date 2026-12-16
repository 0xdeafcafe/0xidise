use oxidise::trace::{Engine, Read, Trace};

fn chase(x: u32, y: u32, ptr: u32, value: u32) -> Trace {
    let mut reads = vec![Read {
        address: x.wrapping_add(4),
        width: 4,
        value: ptr,
    }];
    let output = if ptr == 0 {
        y
    } else {
        reads.push(Read {
            address: ptr.wrapping_add(8),
            width: 2,
            value,
        });
        y.wrapping_add(value)
    };
    Trace {
        inputs: [x, y],
        reads,
        output,
    }
}

fn fixture(seed: u32) -> Trace {
    chase(
        seed.wrapping_mul(1234567),
        seed.wrapping_mul(0x75439bc1),
        if seed % 3 == 1 {
            0
        } else {
            seed.wrapping_mul(31337)
        },
        (seed ^ 0xaa55) & 65535,
    )
}

#[test]
fn guarded_pointer_chase_is_lazy_and_preserves_faults() {
    let traces: Vec<_> = (0..128).map(fixture).collect();
    let engine = Engine::default();
    for guided in [true, false] {
        let p = engine.solve(&traces, guided).unwrap();
        for i in 128..1024 {
            assert!(p.matches(&fixture(i)))
        }
        assert!(p.matches(&chase(u32::MAX, u32::MAX, u32::MAX, 123)));
        let mut n = 0;
        assert_eq!(
            p.run(10, 42, |a, w| {
                n += 1;
                assert_eq!((a, w), (14, 4));
                Ok::<_, u32>(0)
            }),
            Ok(42)
        );
        assert_eq!(n, 1);
        assert_eq!(p.run(10, 42, |a, w| Err((a, w))), Err((14, 4)));
        assert_eq!(
            p.run(10, 42, |a, w| if a == 14 { Ok(999) } else { Err((a, w)) }),
            Err((1007, 2))
        );
        let mut wrong = fixture(8);
        wrong.reads.reverse();
        assert!(!p.matches(&wrong));
    }
}

#[test]
fn signed_branch_and_variable_shifts() {
    let engine = Engine::default();
    for f in [
        |x: u32, y: u32| {
            if (x as i32) < (y as i32) {
                x ^ y
            } else {
                x.wrapping_sub(y)
            }
        },
        |x: u32, y: u32| x.wrapping_shr(y),
    ] {
        let trace = |x, y| Trace {
            inputs: [x, y],
            output: f(x, y),
            reads: vec![],
        };
        let samples: Vec<_> = (0..128u32)
            .map(|i| trace(i.wrapping_mul(0x915c_b77d), i.wrapping_mul(0x1122_3345)))
            .collect();
        let p = engine.solve(&samples, true).unwrap();
        for x in [0, 1, 128, 0x80000000, u32::MAX] {
            for y in [0, 1, 32, 63, 0x7fffffff, u32::MAX] {
                assert!(p.matches(&trace(x, y)))
            }
        }
    }
}

#[test]
fn refuses_missing_or_contradictory_evidence() {
    let engine = Engine::default();
    assert!(engine.solve(&[], true).is_none());
    let a = fixture(8);
    let mut b = a.clone();
    b.output ^= 1;
    assert!(engine.solve(&[a, b], true).is_none());
    for (width, value) in [(0, 0), (3, 0), (1, 256), (2, 65536)] {
        let mut t = fixture(8);
        t.reads[1].width = width;
        t.reads[1].value = value;
        assert!(engine.solve(&[t], true).is_none());
    }
    let mut t = fixture(8);
    t.reads.push(t.reads[0]);
    assert!(engine.solve(&[t], true).is_none());
}

#[test]
fn short_circuit_reads_are_observable_even_when_results_match() {
    fn sample(x: u32, a: u32, b: u32) -> Trace {
        let mut reads = vec![Read {
            address: x.wrapping_add(4),
            width: 4,
            value: a,
        }];
        if a == 0 {
            reads.push(Read {
                address: x.wrapping_add(12),
                width: 4,
                value: b,
            });
        }
        Trace {
            inputs: [x, 0],
            reads,
            output: u32::from(a != 0 || b != 0),
        }
    }
    let rows: Vec<_> = (0..60).map(|i| sample(i * 73, i % 3, i % 5)).collect();
    let p = Engine::default().solve(&rows, false).unwrap();
    let mut t = sample(123, 1, 1);
    assert!(p.matches(&t));
    t.reads.push(Read {
        address: 135,
        width: 4,
        value: 1,
    });
    assert!(!p.matches(&t));
    assert_eq!(
        p.run(123, 0, |addr, _| if addr == 127 {
            Ok(0)
        } else {
            Err(addr)
        }),
        Err(135)
    );
}

#[test]
fn learns_array_address_and_packed_field_with_wrapping() {
    fn sample(x: u32, y: u32, bits: u32) -> Trace {
        let address = x.wrapping_add(y.wrapping_mul(148)).wrapping_add(66);
        Trace {
            inputs: [x, y],
            output: (bits >> 11) & 31,
            reads: vec![Read {
                address,
                width: 4,
                value: bits,
            }],
        }
    }
    let rows: Vec<_> = (0..128u32)
        .map(|i| {
            sample(
                i.wrapping_mul(0x91f615b1),
                i * i,
                i.wrapping_mul(0x3394ee83),
            )
        })
        .collect();
    let engine = Engine::default();
    let p = engine.solve(&rows, false).unwrap();
    assert!(p.matches(&sample(u32::MAX, 0x80000007, 0xffff_ffff)));
    assert!(p.matches(&sample(17, 0xfffffffe, 0)));
    assert_eq!(p.run(0xffff_fffe, 3, |a, w| Err((a, w))), Err((508, 4)));
}

#[test]
fn signed_short_index_handles_negative_values() {
    let sample = |x: u32, y: u32| Trace {
        inputs: [x, y],
        reads: vec![],
        output: (x as i16 as i32 as u32).wrapping_mul(12).wrapping_add(32),
    };
    let rows: Vec<_> = (0..64u32)
        .map(|i| sample(i.wrapping_mul(0x845f_ffff), i * i))
        .collect();
    let p = Engine::default().solve(&rows, false).unwrap();
    for x in [0x8000, 0x7fff, 0x10000, u32::MAX] {
        assert!(p.matches(&sample(x, 42)))
    }
}

#[test]
fn external_literal_only_proposes_a_guard() {
    let sample = |x: u32| {
        let mut reads = vec![];
        let output = if x == 37 {
            0
        } else {
            reads.push(Read {
                address: x.wrapping_add(20),
                width: 1,
                value: x % 251,
            });
            x % 251
        };
        Trace {
            inputs: [x, x.wrapping_mul(3)],
            output,
            reads,
        }
    };
    let mut rows: Vec<_> = (0..256).map(sample).collect();
    let e = Engine::default();
    assert!(e.solve(&rows, false).is_none());
    assert!(e.solve_with_hints(&rows, false, &[36, 38]).is_none());
    let p = e.solve_with_hints(&rows, false, &[36, 37, 38]).unwrap();
    assert!(p.matches(&sample(0x7fff_ffff)));
    assert_eq!(p.run(37, 111, |_, _| Err(())), Ok(0));
    // An identical input cannot both issue and skip the first read.
    let mut bad = sample(37);
    bad.reads.push(Read {
        address: 57,
        width: 1,
        value: 0,
    });
    rows.push(bad);
    assert!(e.solve_with_hints(&rows, false, &[37]).is_none());
}
