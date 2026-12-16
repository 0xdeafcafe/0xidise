//! Small CPU-only classifier shared by the independent rankers.
use std::array;
const HIDDEN: usize = 16;
pub(crate) struct Mlp<const INPUT: usize, const OUTPUT: usize> {
    first: [[f32; INPUT]; HIDDEN],
    bias: [f32; HIDDEN],
    last: [[f32; HIDDEN]; OUTPUT],
    offset: [f32; OUTPUT],
}

fn dot<const N: usize>(weights: &[f32; N], x: &[f32; N]) -> f32 {
    weights.iter().zip(x).map(|(a, b)| a * b).sum()
}

impl<const INPUT: usize, const OUTPUT: usize> Mlp<INPUT, OUTPUT> {
    pub fn new(random: &mut impl FnMut() -> u32) -> Self {
        let mut weight = || (random() as f32 / u32::MAX as f32 - 0.5) * 0.4;
        Self {
            first: array::from_fn(|_| array::from_fn(|_| weight())),
            last: array::from_fn(|_| array::from_fn(|_| weight())),
            bias: [0.; HIDDEN],
            offset: [0.; OUTPUT],
        }
    }
    pub fn forward(&self, x: &[f32; INPUT]) -> ([f32; HIDDEN], [f32; OUTPUT]) {
        let h = array::from_fn(|i| (dot(&self.first[i], x) + self.bias[i]).max(0.));
        let logits = array::from_fn(|i| dot(&self.last[i], &h) + self.offset[i]);
        (h, logits)
    }

    pub fn update(&mut self, input: &[f32; INPUT], label: usize) {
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
}
pub(crate) fn generator(mut seed: u32) -> impl FnMut() -> u32 {
    move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    }
}
