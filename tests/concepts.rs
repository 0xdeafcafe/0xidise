//! Held out from training: nested branch blocks, reversed comparisons,
//! negations, and non-adjacent definitions rather than flat select templates.
use oxidise::ir::{
    Binary::*,
    Block,
    Concept::{self, *},
    Exit, Function, Op,
    Type::U32,
    Unary,
    Value::{self, Slot},
};

fn suggest(ops: Vec<Op>, exit: Exit) -> Option<Concept> {
    let f = Function {
        inputs: ["zeta", "other", "alpha"].map(|s| (s.into(), U32)).to_vec(),
        body: Block { ops, exit },
    };
    f.compile().unwrap();
    f.suggest_concept()
}

fn branch(test: usize, yes: Value, no: Value) -> Exit {
    Exit::Branch {
        condition: Slot(test),
        yes: Box::new(Block::returning(yes)),
        no: Box::new(Block::returning(no)),
    }
}

#[test]
fn learns_order_from_decisions_not_names_or_slots() {
    for cmp in [Ule, Sle, Ult, Slt] {
        for (x, y) in [(Slot(2), Slot(0)), (Slot(0), Slot(2))] {
            let ops = vec![
                Op::Binary(Xor, Slot(1), 0x300u32.into()), // unused
                Op::Binary(cmp, x, y),
                Op::Unary(Unary::Not, Slot(4)),
            ];
            assert_eq!(suggest(ops.clone(), branch(5, y, x)), Some(Min));
            assert_eq!(suggest(ops.clone(), branch(5, x, y)), Some(Max));
            assert_eq!(suggest(ops, branch(5, Slot(1), x)), None);
        }
    }
}

#[test]
fn relates_bounds_across_blocks() {
    let x = Slot(2);
    let lo = 90u32.into();
    let hi = 900u32.into();
    let outer = vec![Op::Binary(Slt, x, lo)];
    let outside = |lower, subject, inside, upper| Exit::Branch {
        condition: Slot(3),
        yes: Box::new(Block::returning(lower)),
        no: Box::new(Block {
            ops: vec![Op::Binary(Slt, hi, subject)],
            exit: branch(4, upper, inside),
        }),
    };
    let zero = 0u32.into();
    let one = 1u32.into();
    assert_eq!(
        suggest(outer.clone(), outside(zero, x, one, zero)),
        Some(Contains)
    );
    assert_eq!(suggest(outer.clone(), outside(lo, x, x, hi)), Some(Clamp));
    assert_eq!(
        suggest(outer.clone(), outside(zero, Slot(0), one, zero)),
        None
    );
    assert_eq!(
        suggest(outer.clone(), outside(zero, x, 17u32.into(), zero)),
        None
    );
    // Both out-of-bounds paths must agree. Returning a status code on
    // one edge carries weaker evidence than a boolean membership test.
    assert_eq!(suggest(outer, outside(17u32.into(), x, one, zero)), None);
}

#[test]
fn nested_selects_share_the_decision_features_of_branches() {
    let x = Slot(1);
    let low = 500u32.into();
    let high = 1_003u32.into();
    let ops = vec![
        Op::Binary(Ule, x, low),
        Op::Select {
            condition: Slot(3),
            yes: low,
            no: x,
        },
        Op::Binary(Ule, high, Slot(4)),
        Op::Select {
            condition: Slot(5),
            yes: high,
            no: Slot(4),
        },
    ];
    assert_eq!(suggest(ops, Exit::Return(Slot(6))), Some(Clamp));
}

#[test]
fn a_conjunction_needs_two_bounds_on_the_same_value() {
    for (second, expected) in [
        (Op::Binary(Ule, Slot(1), 188u32.into()), Some(Contains)),
        (Op::Binary(Sle, Slot(1), 188u32.into()), None),
        (Op::Binary(Ule, Slot(0), 188u32.into()), None),
        (Op::Binary(Ule, 188u32.into(), Slot(1)), None),
    ] {
        let ops = vec![
            Op::Binary(Ule, 55u32.into(), Slot(1)),
            second,
            Op::Binary(And, Slot(3), Slot(4)),
        ];
        assert_eq!(suggest(ops, Exit::Return(Slot(5))), expected);
    }
}

#[test]
fn separates_writeback_from_copying_or_arithmetic() {
    for (address, k, expected) in [
        (Slot(3), 1, Some(Counter)),
        (Slot(3), u32::MAX, Some(Counter)),
        (Slot(3), 13, None),
        (Slot(2), 1, None),
    ] {
        let ops = vec![
            Op::Binary(Add, Slot(0), 84u32.into()),
            Op::Load {
                address: Slot(3),
                ty: U32,
            },
            Op::Binary(Sub, Slot(4), k.into()),
            Op::Store {
                address,
                value: Slot(5),
            },
        ];
        assert_eq!(suggest(ops, Exit::Return(Slot(4))), expected);
    }
}
