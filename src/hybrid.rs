//! Search a bounded expression grammar. The network only orders work.
use crate::synth::{Expr, Network, OPS, Op, PROBES, Signature};
use std::cell::OnceCell;

/// Additional observations used to reject coincidental probe matches.
const EDGES: [u32; 16] = [
    3,
    7,
    16,
    31,
    63,
    127,
    255,
    256,
    257,
    65535,
    65536,
    0x7fff_ffff,
    0x8000_0001,
    0xffff_fffe,
    0xdead_beef,
    0xb315_c612,
];
/// Exercise all 8-bit carry boundaries near unsigned wraparound. MAX and
/// MAX-1 are already present, and MAX-255 tests a cleared low byte.
pub const CHECKS: [u32; EDGES.len() + 255] = {
    let mut xs = [0; EDGES.len() + 255];
    let mut i = 0;
    while i < EDGES.len() {
        xs[i] = EDGES[i];
        i += 1;
    }
    while i < xs.len() {
        xs[i] = u32::MAX - (i - EDGES.len() + 2) as u32;
        i += 1;
    }
    xs
};

pub struct Observations {
    pub signature: Signature,
    pub checks: [u32; CHECKS.len()],
}

impl Observations {
    pub fn observe(mut f: impl FnMut(u32) -> u32) -> Self {
        Self {
            signature: Signature::observe(&mut f),
            checks: CHECKS.map(f),
        }
    }
    fn matches(&self, p: Program) -> bool {
        CHECKS
            .iter()
            .zip(&self.checks)
            .all(|(&x, &out)| p.eval(x) == out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prefix {
    Left(u32),
    Right(u32),
    Rotate(u32),
    Arithmetic(Expr),
}

impl Prefix {
    fn family(index: usize, k: u32) -> Self {
        match index {
            0 => Self::Left(k),
            1 => Self::Right(k),
            2 => Self::Rotate(k),
            _ => Self::Arithmetic(Expr {
                op: [Op::Add, Op::Mul, Op::And, Op::Or, Op::Xor][index - 3],
                k,
            }),
        }
    }

    pub fn eval(self, x: u32) -> u32 {
        match self {
            Self::Left(k) => x.wrapping_shl(k),
            Self::Right(k) => x.wrapping_shr(k),
            Self::Rotate(k) => x.rotate_right(k),
            Self::Arithmetic(e) => e.eval(x),
        }
    }

    fn rust(self) -> String {
        match self {
            Self::Left(k) => format!("(x << {})", k % 32),
            Self::Right(k) => format!("(x >> {})", k % 32),
            Self::Rotate(k) => format!("x.rotate_right({k})"),
            Self::Arithmetic(e) => format!("({})", e.apply("x")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Program {
    pub first: Option<Prefix>,
    pub last: Expr,
}

impl Program {
    pub fn eval(self, x: u32) -> u32 {
        self.last.eval(self.first.map_or(x, |op| op.eval(x)))
    }

    pub fn rust(self) -> String {
        let x = self.first.map_or_else(|| "x".to_owned(), Prefix::rust);
        let body = self.last.apply(&x);
        format!("pub fn candidate(x: u32) -> u32 {{ {body} }}")
    }
}

struct Row {
    first: Prefix,
    inputs: [u32; PROBES.len()],
    // Solve c * input = output (mod 2^32) using the input with the fewest trailing zero bits.
    pivot: usize,
    shift: u32,
    inverse: u32,
}

impl Row {
    fn new(first: Prefix) -> Self {
        let inputs = PROBES.map(|x| first.eval(x));
        let pivot = (0..inputs.len())
            .min_by_key(|&i| inputs[i].trailing_zeros())
            .unwrap();
        let shift = inputs[pivot].trailing_zeros();
        let odd = inputs[pivot].wrapping_shr(shift);
        // Newton iteration doubles the number of correct inverse bits.
        let mut inverse = 1u32;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u32.wrapping_sub(odd.wrapping_mul(inverse)));
        }
        Self {
            first,
            inputs,
            pivot,
            shift,
            inverse,
        }
    }
}

/// Construct once per batch. Only a failed single-operation search needs the
/// table. Only guided search needs training.
#[derive(Default)]
pub struct Engine {
    network: OnceCell<Network>,
    rows: OnceCell<[Vec<Row>; 8]>,
}

#[derive(Debug, Default)]
pub struct Search {
    pub program: Option<Program>,
    pub prefixes_tried: usize,
    pub rejected: usize,
}

impl Engine {
    fn network(&self) -> &Network {
        self.network.get_or_init(|| {
            Network::train_with(|label, k, rng| {
                let first = Prefix::family(label, if label < 3 { k % 32 } else { k % 256 });
                let op = OPS[rng() as usize % OPS.len()];
                let last = Expr { op, k: rng() | 1 };
                Signature::observe(|x| last.eval(first.eval(x)))
            })
        })
    }

    /// The callback can reject any proposal and resume search. Supplying
    /// observations independent of the ten probes is strongly recommended.
    pub fn solve(
        &self,
        obs: &Observations,
        guided: bool,
        mut accept: impl FnMut(Program) -> bool,
    ) -> Search {
        let mut result = Search::default();
        let sig = &obs.signature;
        for op in OPS {
            if let Some(last) = sig.fit(op) {
                let p = Program { first: None, last };
                if obs.matches(p) && accept(p) {
                    result.program = Some(p);
                    return result;
                }
                result.rejected += 1;
            }
        }
        let rows = self.rows.get_or_init(|| {
            std::array::from_fn(|i| {
                (1..=if i < 3 { 31 } else { 255 })
                    .map(|k| Row::new(Prefix::family(i, k)))
                    .collect()
            })
        });
        let order = if guided {
            self.network().ranking(sig)
        } else {
            std::array::from_fn(|i| i)
        };
        let y = &sig.0;
        // A cap/floor and the bits of a mask can be read from output
        // extrema and unions. Unobserved bits use a canonical representative.
        let outputs = || y.iter().chain(&obs.checks);
        let cap = *outputs().max().unwrap();
        let floor = *outputs().min().unwrap();
        let union = outputs().fold(0, |a, b| a | b);
        let common = outputs().fold(u32::MAX, |a, b| a & b);
        for family in order {
            for row in &rows[family] {
                result.prefixes_tried += 1;
                let x = row.inputs[0];
                for op in OPS {
                    let k = match op {
                        Op::Min => cap,
                        Op::Max => floor,
                        Op::Add => y[0].wrapping_sub(x),
                        Op::Mul => y[row.pivot]
                            .wrapping_shr(row.shift)
                            .wrapping_mul(row.inverse),
                        Op::And => union,
                        Op::Or => common,
                        Op::Xor => y[0] ^ x,
                        Op::ReverseSub => y[0].wrapping_add(x),
                    };
                    let last = Expr { op, k };
                    if row
                        .inputs
                        .iter()
                        .zip(y)
                        .all(|(&x, &out)| last.eval(x) == out)
                    {
                        let p = Program {
                            first: Some(row.first),
                            last,
                        };
                        if obs.matches(p) && accept(p) {
                            result.program = Some(p);
                            return result;
                        }
                        result.rejected += 1;
                    }
                }
            }
        }
        result
    }
}

/// 32 held-out pairs for each of the 64 operator combinations. Constants
/// are even, whereas training examples use odd literals.
pub fn benchmark_cases() -> impl Iterator<Item = Program> {
    (0..8).flat_map(|i| {
        OPS.into_iter().flat_map(move |op| {
            (1..=32u32).map(move |n| {
                let k = if i < 3 {
                    2 * (1 + (n - 1) % 15)
                } else {
                    2 * ((n * 37) % 127 + 1)
                };
                let literal = n.wrapping_mul(0x9e37_79ba);
                Program {
                    first: Some(Prefix::family(i, k)),
                    last: Expr { op, k: literal },
                }
            })
        })
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fast_path_skips_training_and_table() {
        let engine = Engine::default();
        let sig = Observations::observe(|x| x.min(6));
        let r = engine.solve(&sig, true, |_| true);
        assert!(r.program.is_some());
        assert!(engine.network.get().is_none() && engine.rows.get().is_none());
    }

    #[test]
    fn rejects_wraparound_collisions() {
        let engine = Engine::default();
        let f = |x: u32| x.wrapping_add(44) & 0x78dde6e8;
        let obs = Observations::observe(f);
        let wrong = |x: u32| x.wrapping_add(43) & 0x78dde6e8;
        assert!(PROBES.into_iter().all(|x| wrong(x) == f(x)));
        assert_ne!(wrong(4), f(4));
        let p = engine.solve(&obs, true, |_| true).program.unwrap();
        assert_eq!(p.eval(4), f(4));
    }

    #[test]
    fn both_orders_recover_compositions() {
        let engine = Engine::default();
        for f in [
            |x: u32| (x >> 8) & 255,
            |x: u32| x.wrapping_add(78) ^ 0x1234,
            |x: u32| (x & 254).wrapping_mul(0x9321),
            |x: u32| x.rotate_right(18).wrapping_add(20),
        ] {
            let sig = Observations::observe(f);
            for guided in [false, true] {
                let r = engine.solve(&sig, guided, |_| true);
                let p = r.program.expect("missing composition");
                for x in 0u32..1000 {
                    let x = x.wrapping_mul(0x9183_114d);
                    assert_eq!(p.eval(x), f(x));
                }
            }
        }
    }

    #[test]
    fn rejection_resumes_search_and_can_exhaust_it() {
        let engine = Engine::default();
        let sig = Observations::observe(|x| x);
        let r = engine.solve(&sig, true, |p| p.last.op == Op::Add);
        assert!(r.rejected > 0 && r.program.is_some());
        let r = engine.solve(&sig, true, |_| false);
        assert_eq!(r.program, None);
        assert_eq!(r.prefixes_tried, 3 * 31 + 5 * 255);
    }
}
