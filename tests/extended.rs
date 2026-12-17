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
