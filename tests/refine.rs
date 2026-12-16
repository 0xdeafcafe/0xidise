use oxidise::trace::{Engine, Read, RefineError, Trace};

fn sample(x: u32, y: u32) -> Trace {
    Trace {
        inputs: [x, y],
        output: if (x as i32) < 10 {
            x.wrapping_add(43)
        } else {
            x.wrapping_add(71)
        },
        reads: vec![],
    }
}
#[test]
fn signed_cutoff_needs_more_than_one_retry() {
    let rows: Vec<_> = (0..128u32)
        .map(|i| {
            sample(
                [0, 1, 128, 255, 256, u32::MAX, 0x80000000, 0x7fff_ffff][i as usize % 8],
                i.wrapping_mul(0x8899aabb),
            )
        })
        .collect();
    let challenges: Vec<_> = (0..256).map(|i| sample(i, 0xaba8_0788 ^ i)).collect();
    let e = Engine::default();
    for guided in [false, true] {
        let fit = e.refine(&rows, &challenges, guided, &[4], 0);
        assert!(matches!(fit.outcome, Err(RefineError::LimitReached(4))));
        let short = e.refine(&rows, &challenges, guided, &[4], 1);
        assert_eq!(short.counterexamples, vec![4]);
        assert!(matches!(short.outcome, Err(RefineError::LimitReached(_))));
        let fit = e.refine(&rows, &challenges, guided, &[4], 16);
        assert!(fit.counterexamples.len() > 1);
        let p = fit.outcome.unwrap();
        for x in [9, 10, 11, 0, 0x80000001, u32::MAX, 0x7fff_ffff] {
            assert!(p.matches(&sample(x, 0x456789ab)));
        }
        assert!(rows.iter().chain(&challenges).all(|t| p.matches(t)));
    }
}

#[test]
fn reads_must_match_even_when_the_return_is_constant() {
    let row = |x: u32, y| Trace {
        inputs: [x, y],
        output: 42,
        reads: if x == 13 {
            vec![Read {
                address: y,
                width: 1,
                value: 8,
            }]
        } else {
            vec![]
        },
    };
    let seed: Vec<_> = (0..64)
        .filter(|&x| x != 13)
        .map(|x| row(x, x * x))
        .collect();
    let challenges = [row(13, 100), row(13, 333), row(1, 111), row(7, 100)];
    let result = Engine::default().refine(&seed, &challenges, false, &[], 8);
    let p = result.outcome.unwrap();
    assert!(p.matches(&row(13, 999)));
    assert_eq!(p.run(13, 888, |a, w| Err((a, w))), Err((888, 1)));
    assert_eq!(p.run(14, 888, |_, _| Err(())), Ok(42));
}

#[test]
fn rejects_empty_malformed_or_contradictory_evidence() {
    let engine = Engine::default();
    let rows = [sample(100, 50), sample(200, 40)];
    let run = |extra: &[Trace]| {
        engine
            .refine(&rows, extra, false, &[], 10)
            .outcome
            .unwrap_err()
    };
    assert_eq!(run(&[]), RefineError::InvalidExamples);
    let mut bad = rows[0].clone();
    bad.output ^= 1;
    assert_eq!(run(&[bad.clone()]), RefineError::Unsupported);
    bad.reads.push(Read {
        address: 100,
        width: 1,
        value: 256,
    });
    assert_eq!(run(&[bad]), RefineError::InvalidExamples);
    assert!(engine.refine(&rows, &rows, false, &[], 0).outcome.is_ok());
}

#[test]
fn sparse_dispatch_keeps_a_default_and_needs_evidence_for_keys() {
    fn row(x: u32, y: u32) -> Trace {
        Trace {
            inputs: [x, y],
            output: match x {
                0 => 1001,
                1 => 0x20052,
                _ => u32::MAX,
            },
            reads: vec![],
        }
    }
    let seed: Vec<_> = (0..60)
        .map(|i| row(if i < 2 { i } else { i * 111 }, i * i + 2))
        .collect();
    let extra: Vec<_> = (0..32).map(|i| row(i, 75 - i)).collect();
    let e = Engine::default();
    let fit = e.refine(&seed, &extra, false, &[0, 1, 7], 8);
    assert!(!fit.counterexamples.is_empty());
    let p = fit.outcome.unwrap();
    assert!(p.rust().contains("match key"));
    for x in [0, 1, 2, u32::MAX] {
        assert!(p.matches(&row(x, 0)));
    }
    assert!(e.refine(&seed, &extra, false, &[7], 8).outcome.is_err());
}

#[test]
fn learns_an_inclusive_interval_preserving_upper_bytes() {
    fn sample(x: u32, byte: u32) -> Trace {
        Trace {
            inputs: [x, 0],
            output: (x & !255) | u32::from((20..=27).contains(&byte)),
            reads: vec![Read {
                address: 100,
                width: 1,
                value: byte,
            }],
        }
    }
    let seed: Vec<_> = (0..128u32)
        .map(|i| {
            sample(
                i.wrapping_mul(0x825521b7),
                if i == 0 { 25 } else { 128 + i },
            )
        })
        .collect();
    let extra: Vec<_> = (0..256u32)
        .map(|i| sample(i.wrapping_mul(0x28913f37), i))
        .collect();
    let fit = Engine::default().refine(&seed, &extra, false, &[25], 16);
    let p = fit.outcome.unwrap();
    for byte in 0..256 {
        assert!(p.matches(&sample(0xabcde031, byte)));
    }
    assert!(p.rust().contains("20..=27"));
}

#[test]
fn power_of_two_handles_zero_one_and_the_sign_bit() {
    let row = |x: u32| Trace {
        inputs: [x, 173],
        reads: vec![],
        output: u32::from(x > 1 && x.count_ones() == 1),
    };
    let initial: Vec<_> = (100..125).map(row).collect();
    let checks: Vec<_> = (0..256).map(row).collect();
    let fit = Engine::default().refine(&initial, &checks, false, &[], 16);
    let p = fit.outcome.unwrap();
    for bit in 0..32 {
        let n = 1u32 << bit;
        for x in [n - 1, n, n + 1] {
            assert!(p.matches(&row(x)));
        }
    }
    assert!(p.rust().contains("u32::from("));
}
