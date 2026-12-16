//! Learn an operator from concrete input/output pairs. Solve its single
//! literal algebraically and discard predictions that fail any probe.
use std::array;

pub const PROBES: [u32; 10] = [
    0,
    1,
    u32::MAX,
    2,
    15,
    128,
    0x8000_0000,
    0x5555_5555,
    0xaaaa_aaaa,
    0x8ca2_75e9,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Min,
    Max,
    Add,
    Mul,
    And,
    Or,
    Xor,
    ReverseSub,
}

pub const OPS: [Op; 8] = [
    Op::Min,
    Op::Max,
    Op::Add,
    Op::Mul,
    Op::And,
    Op::Or,
    Op::Xor,
    Op::ReverseSub,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Expr {
    pub op: Op,
    pub k: u32,
}

impl Expr {
    pub fn eval(self, x: u32) -> u32 {
        let k = self.k;
        match self.op {
            Op::Min => x.min(k),
            Op::Max => x.max(k),
            Op::Add => x.wrapping_add(k),
            Op::Mul => x.wrapping_mul(k),
            Op::And => x & k,
            Op::Or => x | k,
            Op::Xor => x ^ k,
            Op::ReverseSub => k.wrapping_sub(x),
        }
    }

    pub fn rust(self) -> String {
        let body = self.apply("x");
        format!("pub fn candidate(x: u32) -> u32 {{ {body} }}")
    }

    pub(crate) fn apply(self, x: &str) -> String {
        if self
            == (Expr {
                op: Op::Min,
                k: u32::MAX,
            })
        {
            return x.to_owned();
        }
        let k = self.k;
        match self.op {
            Op::Min => format!("{x}.min({k})"),
            Op::Max => format!("{x}.max({k})"),
            Op::Add => format!("{x}.wrapping_add({k})"),
            Op::Mul => format!("{x}.wrapping_mul({k})"),
            Op::And => format!("{x} & {k:#x}"),
            Op::Or => format!("{x} | {k:#x}"),
            Op::Xor => format!("{x} ^ {k:#x}"),
            Op::ReverseSub => format!("{k}u32.wrapping_sub({x})"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Signature(pub [u32; PROBES.len()]);

impl Signature {
    /// Supply the return register of a deterministic function under a fixed ABI.
    pub fn observe(f: impl FnMut(u32) -> u32) -> Self {
        Self(PROBES.map(f))
    }

    pub(crate) fn fit(&self, op: Op) -> Option<Expr> {
        // PROBES starts with 0, 1, MAX, the three identities needed here.
        let k = match op {
            Op::Min | Op::And => self.0[2],
            Op::Mul => self.0[1],
            _ => self.0[0],
        };
        let expr = Expr { op, k };
        PROBES
            .iter()
            .zip(self.0)
            .all(|(&x, y)| expr.eval(x) == y)
            .then_some(expr)
    }

    /// Non-neural baseline using exactly the same literal solver and checks.
    pub fn search(&self) -> Option<Expr> {
        OPS.into_iter().find_map(|op| self.fit(op))
    }

    pub(crate) fn features(&self) -> [f32; INPUT] {
        let mut input = [0.; INPUT];
        for ((vals, x), y) in input
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(PROBES)
            .zip(self.0)
        {
            vals.copy_from_slice(&[
                f32::from(y == x),
                f32::from(y == 0),
                f32::from(y == u32::MAX),
                f32::from(y == self.0[0]),
                f32::from(y == self.0[2]),
                f32::from(y > x),
                y.count_ones() as f32 / 32.,
                (x ^ y).count_ones() as f32 / 32.,
            ]);
        }
        input
    }
}

const INPUT: usize = PROBES.len() * 8;
const HIDDEN: usize = 16;
const OUTPUT: usize = OPS.len();

/// One ReLU layer, eight logits. Train once per batch, reuse across functions.
pub struct Network {
    first: [[f32; INPUT]; HIDDEN],
    bias: [f32; HIDDEN],
    last: [[f32; HIDDEN]; OUTPUT],
    offset: [f32; OUTPUT],
}

fn dot<const N: usize>(weights: &[f32; N], x: &[f32; N]) -> f32 {
    weights.iter().zip(x).map(|(a, b)| a * b).sum()
}

impl Network {
    fn forward(&self, x: &[f32; INPUT]) -> ([f32; HIDDEN], [f32; OUTPUT]) {
        let h = array::from_fn(|i| (dot(&self.first[i], x) + self.bias[i]).max(0.));
        let logits = array::from_fn(|i| dot(&self.last[i], &h) + self.offset[i]);
        (h, logits)
    }

    fn update(&mut self, input: &[f32; INPUT], label: usize) {
        const RATE: f32 = 0.015;
        let (h, logits) = self.forward(input);
        // Stable softmax cross-entropy, stochastic gradient descent.
        let peak = logits.into_iter().fold(f32::NEG_INFINITY, f32::max);
        let exp = logits.map(|v| (v - peak).exp());
        let sum: f32 = exp.iter().sum();
        let mut dh = [0.; HIDDEN];
        for (i, p) in exp.into_iter().enumerate() {
            let grad = p / sum - f32::from(i == label);
            for (j, w) in self.last[i].iter_mut().enumerate() {
                dh[j] += *w * grad;
                *w -= RATE * h[j] * grad;
            }
            self.offset[i] -= RATE * grad;
        }
        for (i, delta) in dh.into_iter().enumerate() {
            if h[i] > 0. {
                for (w, x) in self.first[i].iter_mut().zip(input) {
                    *w -= RATE * delta * x;
                }
                self.bias[i] -= RATE * delta;
            }
        }
    }

    /// Only odd literals are seen in training. No compiler, corpus, model
    /// download or project data is needed to generate the training pairs.
    pub fn train() -> Self {
        Self::train_with(|label, k, _| {
            let expr = Expr { op: OPS[label], k };
            Signature::observe(|x| expr.eval(x))
        })
    }

    pub(crate) fn train_with(
        example: impl Fn(usize, u32, &mut dyn FnMut() -> u32) -> Signature,
    ) -> Self {
        Self::train_features(|label, k, rng| example(label, k, rng).features())
    }

    pub(crate) fn train_features(
        example: impl Fn(usize, u32, &mut dyn FnMut() -> u32) -> [f32; INPUT],
    ) -> Self {
        let mut seed = 0x915c_b77du32;
        let mut random = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed
        };
        let mut weight = || (random() as f32 / u32::MAX as f32 - 0.5) * 0.4;
        let mut net = Self {
            first: array::from_fn(|_| array::from_fn(|_| weight())),
            last: array::from_fn(|_| array::from_fn(|_| weight())),
            bias: [0.; HIDDEN],
            offset: [0.; OUTPUT],
        };
        for step in 0..24_000 {
            let label = random() as usize % OUTPUT;
            let k = if step % 2 == 0 {
                3 + 2 * (random() % 127)
            } else {
                random() | 1
            };
            let features = example(label, k, &mut random);
            net.update(&features, label);
        }
        net
    }

    pub(crate) fn ranking(&self, sig: &Signature) -> [usize; OUTPUT] {
        self.rank_features(&sig.features())
    }

    pub(crate) fn rank_features(&self, features: &[f32; INPUT]) -> [usize; OUTPUT] {
        let (_, logits) = self.forward(features);
        let mut order = array::from_fn(|i| i);
        order.sort_by(|&a, &b| logits[b].total_cmp(&logits[a]));
        order
    }

    /// Exactly one neural guess. No automatic fallback to enumeration.
    pub fn propose(&self, sig: &Signature) -> Option<Expr> {
        let (_, logits) = self.forward(&sig.features());
        let index = (0..OUTPUT).max_by(|&a, &b| logits[a].total_cmp(&logits[b]))?;
        sig.fit(OPS[index])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn search_recovers_all_operators() {
        for op in OPS {
            for k in [2, 1000, 0x8000_0102, 0xffff_fffe] {
                let expr = Expr { op, k };
                let sig = Signature::observe(|x| expr.eval(x));
                let fit = sig.search().unwrap();
                for x in (0..512).chain([u32::MAX, 0x8888_8888]) {
                    assert_eq!(fit.eval(x), expr.eval(x));
                }
            }
        }
    }

    #[test]
    fn predicts_unseen_literals_and_rejects_missed_probes() {
        let net = Network::train();
        let mut correct = 0;
        for op in OPS {
            for k in (2..=256).step_by(2) {
                let target = Expr { op, k };
                let sig = Signature::observe(|x| target.eval(x));
                correct += usize::from(net.propose(&sig) == Some(target));
            }
        }
        assert!(correct > 900, "{correct}/1024");
        let bad = Signature::observe(|x| x.rotate_left(3));
        assert_eq!(net.propose(&bad), None);
        assert_eq!(bad.search(), None);
    }

    #[test]
    fn finite_probes_are_not_a_proof() {
        let f = |x: u32| if x == 77 { 0 } else { x.wrapping_add(2) };
        let expr = Signature::observe(f).search().unwrap();
        assert_ne!(expr.eval(77), f(77));
    }
}
