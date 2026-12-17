use oxidise::ir::{Binary, Block, Exit, Extended, Function, Op, Type, Unary, Value};

#[test]
fn arithmetic_keeps_low_bits_and_range_until_projection() {
    let one = Extended::from_i32(1);
    let half = Extended::from_f32(0.5f32.to_bits());
    let huge = Extended::from_f32(f32::MAX.to_bits());
    let tiny = Extended::from_f32(1);
    assert_eq!(huge.times(huge).sqrt(), huge);
    assert_eq!(tiny.times(tiny).sqrt(), tiny);
    assert_eq!(tiny.times(half).to_f32(), 0);
    assert_eq!(tiny.times(half).plus(tiny).to_f32(), 2);
    assert_eq!(huge.over(tiny).times(tiny), huge);
    assert_eq!(
        one.over(Extended::from_i32(3)).times(Extended::from_i32(3)),
        one
    );
    let large = Extended::from_f32((63 + 127) << 23);
    assert_eq!(large.plus(one).minus(large), one);
    assert_eq!(large.plus(half), large);
    assert_eq!(large.minus(half).minus(large), half.flipped());
    assert_eq!(large.plus(one).plus(half).minus(large), one.plus(one));
    assert_eq!(one.plus(half).round_i32(), 2);
    assert_eq!(one.plus(half).flipped().trunc_i32(), (-1i32) as u32);
}

#[test]
fn invalid_operations_and_reversed_nan_ties_preserve_guest_bits() {
    let zero = Extended::from_i32(0);
    let positive = Extended::from_f32(0x7fc0_0002);
    let negative = positive.flipped();
    assert_eq!(positive.reverse_minus(negative), positive);
    assert_eq!(negative.reverse_over(positive), negative);
    assert_eq!(Extended::from_f32(0x7fbf_ffff).plus(positive), positive);
    assert_eq!(zero.over(zero).to_f32(), 0xffc0_0000);
    assert_eq!(zero.flipped().sqrt().to_f32(), 0x8000_0000);
    assert_eq!(zero.flipped().relation(zero), 0);
    assert_eq!(negative.round_i32(), 0x8000_0000);
    assert!(f32::from_bits(negative.relation(negative)).is_nan());
}

#[test]
fn extended_values_are_not_integer_bit_patterns() {
    let x = Value::Slot(0);
    for invalid in [
        Op::Binary(Binary::Add, x, x),
        Op::Binary(Binary::F80Mul, x, 1u32.into()),
        Op::Unary(Unary::F80Sqrt, 1u32.into()),
        Op::Unary(Unary::F64ToF80, 1u32.into()),
        Op::Unary(Unary::I64ToF80, 1u32.into()),
        Op::Unary(Unary::F80RoundToI64, Value::Literal(Type::U64, 1)),
        Op::Unary(Unary::F80TruncToI64, Value::Literal(Type::U64, 1)),
        Op::Unary(Unary::F80ToF64, Value::Literal(Type::U64, 1)),
        Op::Unary(Unary::Not, x),
        Op::Unary(Unary::F80Abs, Value::Literal(Type::F80, 1)),
    ] {
        let f = Function {
            inputs: vec![],
            body: Block {
                ops: vec![Op::Unary(Unary::I32ToF80, 1u32.into()), invalid],
                exit: Exit::Return(0u32.into()),
            },
        };
        assert!(f.compile().is_err());
    }
}

#[test]
fn binary64_round_trips_every_exponent_and_quiets_only_nans() {
    let fraction_mask = (1u64 << 52) - 1;
    for sign in [0u64, 1 << 63] {
        for exponent in 0..=0x7ffu64 {
            for fraction in [0, 1, (1 << 51) - 1, 1 << 51, fraction_mask] {
                let bits = sign | (exponent << 52) | fraction;
                let expected = if exponent == 0x7ff && fraction != 0 {
                    bits | (1 << 51)
                } else {
                    bits
                };
                assert_eq!(Extended::from_f64(bits).to_f64(), expected, "{bits:#018x}");
            }
        }
    }
}

#[test]
fn binary64_projection_rounds_once_including_underflow_and_overflow() {
    let tiny = Extended::from_f64(1);
    let half = tiny.times(Extended::from_f64(0.5f64.to_bits()));
    assert_eq!(half.to_f64(), 0);
    assert_eq!(half.flipped().to_f64(), 1 << 63);
    assert_eq!(tiny.plus(half).to_f64(), 2);
    let normal = Extended::from_f64(f64::MIN_POSITIVE.to_bits());
    assert_eq!(normal.minus(half).to_f64(), f64::MIN_POSITIVE.to_bits());
    let huge = Extended::from_f64(f64::MAX.to_bits());
    let midpoint = Extended::from_f64(1993u64 << 52);
    assert_eq!(huge.plus(midpoint).to_f64(), f64::INFINITY.to_bits());
    assert_eq!(huge.plus(midpoint).minus(midpoint), huge);
    // Precision beyond a binary64 store stays available on the stack.
    let large = Extended::from_f64(1076u64 << 52); // 2^53
    let one = Extended::from_i32(1);
    assert_eq!(large.plus(one).to_f64(), large.to_f64());
    assert_eq!(large.plus(one).minus(large), one);
    assert_eq!(
        large.plus(one).plus(one).plus(one).to_f64(),
        large.to_f64() + 2
    );
}

#[test]
fn signed_quadword_conversions_preserve_every_integer_bit() {
    for integer in [
        i64::MIN,
        i64::MIN + 1,
        -(1i64 << 53) - 1,
        -1,
        0,
        1,
        (1i64 << 53) + 1,
        i64::MAX - 1,
        i64::MAX,
    ] {
        let value = Extended::from_i64(integer as u64);
        assert_eq!(value.round_i64() as i64, integer);
        assert_eq!(value.trunc_i64() as i64, integer);
        assert_eq!(value.to_f64(), (integer as f64).to_bits());
    }

    let one = Extended::from_i32(1);
    let half = Extended::from_f64(0.5f64.to_bits());
    let max = Extended::from_i64(i64::MAX as u64);
    let min = Extended::from_i64(i64::MIN as u64);
    let indefinite = i64::MIN;
    assert_eq!(max.plus(one), min.flipped());
    // The midpoint above MAX rounds to +2^63, while truncation still fits.
    for (value, nearest, trunc) in [
        (max.plus(half), indefinite, i64::MAX),
        (max.minus(half), i64::MAX - 1, i64::MAX - 1),
        (min.plus(half), i64::MIN, i64::MIN + 1),
        // Truncation moves toward zero. At MIN + 2.5 it differs from ties-to-even.
        (min.plus(one).plus(half), i64::MIN + 2, i64::MIN + 2),
        (
            min.plus(one).plus(one).plus(half),
            i64::MIN + 2,
            i64::MIN + 3,
        ),
        (min.minus(one), indefinite, indefinite),
        (min.flipped(), indefinite, indefinite),
        (min.flipped().plus(one), indefinite, indefinite),
        (half, 0, 0),
        (half.flipped(), 0, 0),
        (one.plus(half).flipped(), -2, -1),
        (one.plus(one).plus(half), 2, 2),
        (
            Extended::from_f64(f64::INFINITY.to_bits()),
            indefinite,
            indefinite,
        ),
        (
            Extended::from_f64(f64::NEG_INFINITY.to_bits()),
            indefinite,
            indefinite,
        ),
        (
            Extended::from_f64(f64::NAN.to_bits()),
            indefinite,
            indefinite,
        ),
        (
            Extended::from_f64(0x7ff0_0000_0000_0001),
            indefinite,
            indefinite,
        ),
    ] {
        assert_eq!(value.round_i64() as i64, nearest, "{value:?}");
        assert_eq!(value.trunc_i64() as i64, trunc, "{value:?}");
    }
}
