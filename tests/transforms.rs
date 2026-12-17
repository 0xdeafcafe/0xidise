mod common;
use oxidise::ir::{
    Binary::{Add, F32QuietAdd as Sum, F32QuietMul as Mul, F32QuietSub},
    Block, Exit, Function, LinkedGraph, Linker, MEMORY_SOURCE, Op,
    Type::U32,
    Value::{self, Slot},
    Wide,
};

// Three ordinary pointers. No addresses, symbols or instruction patterns
// from a binary. Each record holds scale, three columns and translation.
fn composition() -> Function {
    product(13)
}

fn product(words: usize) -> Function {
    let first = usize::from(words != 13);
    let mut ops = Vec::new();
    let mut emit = |op| {
        let v = Slot(3 + ops.len());
        ops.push(op);
        v
    };
    let [a, b]: [[Value; 13]; 2] = [Slot(0), Slot(1)].map(|base| {
        std::array::from_fn(|i| {
            if !(first..first + words).contains(&i) {
                return 0u32.into();
            }
            let address = emit(Op::Binary(Add, base, (4 * i as u32).into()));
            emit(Op::Load { address, ty: U32 })
        })
    });
    let mut result = [0u32.into(); 13];
    if words == 13 {
        result[0] = emit(Op::Binary(Mul, b[0], a[0]));
    }
    for column in 0..words / 3 {
        for row in 0..3 {
            let [x, y, z] =
                [0, 1, 2].map(|k| emit(Op::Binary(Mul, b[1 + 3 * column + k], a[1 + 3 * k + row])));
            result[1 + 3 * column + row] = if column == 3 {
                let xy = emit(Op::Binary(Sum, x, y));
                let xyz = emit(Op::Binary(Sum, xy, z));
                let scaled = if words == 13 {
                    emit(Op::Binary(Mul, xyz, a[0]))
                } else {
                    xyz
                };
                emit(Op::Binary(Sum, scaled, a[10 + row]))
            } else {
                let yz = emit(Op::Binary(Sum, y, z));
                emit(Op::Binary(Sum, x, yz))
            };
        }
    }
    let stores: [Op; 13] = std::array::from_fn(|i| Op::Store {
        address: emit(Op::Binary(Add, Slot(2), (4 * i as u32).into())),
        value: result[i],
    });
    ops.extend_from_slice(&stores[first..first + words]);
    Function {
        inputs: ["a", "b", "out"].map(|s| (s.into(), U32)).to_vec(),
        body: Block {
            ops,
            exit: Exit::Return(Slot(2)),
        },
    }
}

fn link(f: Function) -> LinkedGraph {
    Linker::default()
        .link_named([1], |_| Ok(Some((f.clone(), None))))
        .unwrap()
}

#[test]
fn scalar_composition_gets_a_name_and_computes_all_thirteen_words() {
    let graph = link(composition());
    let symbol = &graph.functions[&1].symbol;
    assert!(
        symbol
            .rsplit("::")
            .next()
            .unwrap()
            .starts_with("compose_transform"),
        "{symbol}"
    );
    let test = r#"
struct Ram([u32; 48]);
impl Memory for Ram {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        assert_eq!((a % 4, w), (0, 4));
        Ok(self.0[a as usize / 4])
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), ()> {
        assert_eq!((a % 4, w), (0, 4));
        self.0[a as usize / 4] = value;
        Ok(())
    }
}
fn main() {
    let mut ram = Ram([u32::MAX; 48]);
    ram.0[..13].copy_from_slice(&[2., 1.,2.,3., 4.,5.,6., 7.,8.,10., 9.,8.,7.].map(f32::to_bits));
    ram.0[16..29].copy_from_slice(&[-3., 3.,0.,-1., 2.,-2.,1., 0.,-1.,2., -1.,3.,2.].map(f32::to_bits));
    let mut expected = ram.0;
    expected[32..45].copy_from_slice(&[-6., -4.,-2.,-1., 1.,2.,4., 10.,11.,14., 59.,66.,77.].map(f32::to_bits));
    assert_eq!(ROOT(0, 64, 128, &mut ram), Ok(128));
    assert_eq!(ram.0, expected);
}"#;
    common::compile_and_run(
        "transform",
        &(MEMORY_SOURCE.to_owned() + &graph.source() + &test.replace("ROOT", symbol)),
    );
}

#[test]
fn layout_alone_does_not_imply_composition() {
    let mut missing = composition();
    missing.body.ops.pop().unwrap();
    let mut wrong_lane = composition();
    let mut stores = wrong_lane.body.ops.iter_mut().filter_map(|op| match op {
        Op::Store { value, .. } => Some(value),
        _ => None,
    });
    let x = *stores.nth(1).unwrap();
    *stores.next().unwrap() = x;
    let mut different_math = composition();
    let first_sum = different_math
        .body
        .ops
        .iter_mut()
        .find_map(|op| match op {
            Op::Binary(b @ Sum, _, _) => Some(b),
            _ => None,
        })
        .unwrap();
    *first_sum = F32QuietSub;
    let mut extra_read = composition();
    extra_read.body.ops.push(Op::Load {
        address: Slot(0),
        ty: U32,
    });
    for f in [missing, wrong_lane, different_math, extra_read] {
        let graph = link(f);
        let symbol = &graph.functions[&1].symbol;
        assert!(!symbol.contains("compose_transform"), "{symbol}");
    }
}

#[test]
fn accepts_unscaled_products_and_tracks_operand_order() {
    for (words, name) in [
        (9, "multiply_mat3"),
        (12, "compose_transform"),
        (13, "compose_transform"),
    ] {
        let mut f = product(words);
        for op in &mut f.body.ops {
            match op {
                Op::Binary(Mul | Sum, a, b) => std::mem::swap(a, b),
                // Put the scale after the translation.
                Op::Binary(Add, _, Value::Literal(U32, offset)) if *offset == 0 => *offset = 64,
                _ => {}
            }
        }
        let graph = link(f);
        assert!(graph.functions[&1].symbol.contains(name));
        let source = graph.source();
        assert!(source.contains("Float32::mul(basis_x[i], v_x)"));
        assert!(source.contains("Float32::add(Float32::add(z, y), x)"));
        assert_eq!(source.contains("let translation:"), words >= 12);
        assert_eq!(source.contains("let scale ="), words == 13);
    }
}

#[test]
fn vec3_writes_must_not_close_a_gap_between_fields() {
    for gap in [0, 4] {
        let mut f = composition();
        for op in &mut f.body.ops {
            if let Op::Binary(Add, _, Value::Literal(U32, offset)) = op
                && *offset >= 8
            {
                *offset += gap;
            }
        }
        let start = f.body.ops.len() - 13;
        let Op::Store { address, .. } = f.body.ops[start + 2] else {
            unreachable!()
        };
        for lane in 0..2 {
            let op = &mut f.body.ops[start + 2 + lane];
            let Op::Store { value, .. } = *op else {
                unreachable!()
            };
            *op = Op::Wide {
                address,
                width: Wide::Pair,
                lane: lane as u8,
                store: Some(value),
            };
        }
        let graph = link(f);
        assert!(graph.functions[&1].symbol.contains("compose_transform"));
        let source = graph.source();
        assert_eq!(source.contains("fn write_vec3"), gap == 0);
        if gap != 0 {
            assert!(source.contains(
                "memory.write_words(output.wrapping_add(12), 1, [axis_x[1], axis_x[2]])?"
            ));
        }
    }
}
