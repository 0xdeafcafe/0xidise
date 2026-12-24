//! Small CPU-only classifier shared by the independent rankers.
use std::array;
pub(crate) struct Mlp<const INPUT: usize, const OUTPUT: usize, const HIDDEN: usize = 16> {
    first: [[f32; INPUT]; HIDDEN],
    bias: [f32; HIDDEN],
    last: [[f32; HIDDEN]; OUTPUT],
    offset: [f32; OUTPUT],
}

fn dot<const N: usize>(weights: &[f32; N], x: &[f32; N]) -> f32 {
    weights.iter().zip(x).map(|(a, b)| a * b).sum()
}

impl<const I: usize, const O: usize, const H: usize> Default for Mlp<I, O, H> {
    fn default() -> Self {
        Self {
            first: [[0.; I]; H],
            bias: [0.; H],
            last: [[0.; H]; O],
            offset: [0.; O],
        }
    }
}

impl<const INPUT: usize, const OUTPUT: usize, const HIDDEN: usize> Mlp<INPUT, OUTPUT, HIDDEN> {
    pub fn new(random: &mut impl FnMut() -> u32) -> Self {
        let mut weight = || (random() as f32 / u32::MAX as f32 - 0.5) * 0.4;
        Self {
            first: array::from_fn(|_| array::from_fn(|_| weight())),
            last: array::from_fn(|_| array::from_fn(|_| weight())),
            ..Self::default()
        }
    }
    /// Stable row-major parameter order for the bundled classifier.
    pub fn parameters(&mut self) -> impl Iterator<Item = &mut f32> {
        self.first
            .iter_mut()
            .flatten()
            .chain(&mut self.bias)
            .chain(self.last.iter_mut().flatten())
            .chain(&mut self.offset)
    }

    pub fn forward(&self, x: &[f32; INPUT]) -> ([f32; HIDDEN], [f32; OUTPUT]) {
        let h = array::from_fn(|i| (dot(&self.first[i], x) + self.bias[i]).max(0.));
        let logits = array::from_fn(|i| dot(&self.last[i], &h) + self.offset[i]);
        (h, logits)
    }

    pub fn update(&mut self, input: &[f32; INPUT], label: usize) {
        self.update_with_rate(input, label, 0.015);
    }

    pub fn update_with_rate(&mut self, input: &[f32; INPUT], label: usize, rate: f32) {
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
                *w -= rate * h[j] * grad;
            }
            self.offset[i] -= rate * grad;
        }
        for (i, delta) in dh.into_iter().enumerate() {
            if h[i] > 0. {
                for (w, x) in self.first[i].iter_mut().zip(input) {
                    *w -= rate * delta * x;
                }
                self.bias[i] -= rate * delta;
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
