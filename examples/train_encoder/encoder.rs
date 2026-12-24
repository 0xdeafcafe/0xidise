//! A shared embedding table for instruction shapes and adjacent instructions.
//! One learned linear message from neighbours precedes L2 normalisation.
//! Gradients flow through both sides of the compiler pair and each message.
use super::data::{Bag, Body, VOCAB};
use std::array;

pub const DIM: usize = 32;
pub const BATCH: usize = 6;
type Vector = [f32; DIM];
const SCALE: f32 = 12.;
pub struct Encoder {
    tokens: Vec<Vector>,
    message: [Vector; DIM],
}

struct State {
    peers: Vector,
    output: Vector,
    norm: f32,
}
pub fn dot(a: &Vector, b: &Vector) -> f32 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
fn add(dest: &mut Vector, source: &Vector, weight: f32) {
    for (x, y) in dest.iter_mut().zip(source) {
        *x += weight * y;
    }
}

impl Encoder {
    pub fn new(rng: &mut impl FnMut() -> u32) -> Self {
        Self {
            tokens: (0..VOCAB)
                .map(|_| array::from_fn(|_| (rng() as f32 / u32::MAX as f32 - 0.5) * 0.2))
                .collect(),
            message: [[0.; DIM]; DIM],
        }
    }
    fn parameters(&mut self) -> impl Iterator<Item = &mut f32> {
        self.tokens.iter_mut().chain(&mut self.message).flatten()
    }
    pub fn encode(&mut self) -> Vec<u8> {
        self.parameters().flat_map(|x| x.to_le_bytes()).collect()
    }
    pub fn restore(&mut self, bytes: &[u8]) -> Result<(), String> {
        if bytes.len() != 4 * self.parameters().count() {
            return Err("invalid encoder length".into());
        }
        for (x, b) in self.parameters().zip(bytes.as_chunks::<4>().0) {
            *x = f32::from_le_bytes(*b);
            if !x.is_finite() {
                return Err("nonfinite encoder".into());
            }
        }
        Ok(())
    }
    fn embed(&self, bag: &Bag) -> Vector {
        let mut v = [0.; DIM];
        for &(id, w) in bag {
            add(&mut v, &self.tokens[id as usize], w);
        }
        v
    }
    fn forward(&self, input: &Body, context: bool) -> State {
        let mut output = self.embed(&input.local);
        let mut peers = [0.; DIM];
        if context && !input.peers.is_empty() {
            peers = self.embed(&input.peers);
            for (x, row) in output.iter_mut().zip(&self.message) {
                *x += dot(row, &peers);
            }
        }
        let norm = dot(&output, &output).sqrt().max(1e-8);
        for x in &mut output {
            *x /= norm;
        }
        State {
            peers,
            output,
            norm,
        }
    }
    pub fn vector(&self, b: &Body, context: bool) -> Vector {
        self.forward(b, context).output
    }

    // Each of the other five functions is a negative from the same
    // project. Average row and column cross entropy over the paired views.
    pub fn step(&mut self, batch: [&Body; 2 * BATCH], rate: f32) -> f32 {
        let states = batch.map(|b| self.forward(b, true));
        let mut delta = [[0.; DIM]; 2 * BATCH];
        let mut loss = 0.;
        let scale = 1. / (2 * BATCH) as f32;
        for i in 0..2 * BATCH {
            let target = i % BATCH;
            let base = if i < BATCH { BATCH } else { 0 };
            let logits: [f32; BATCH] =
                array::from_fn(|j| SCALE * dot(&states[i].output, &states[base + j].output));
            let peak = logits.into_iter().fold(f32::NEG_INFINITY, f32::max);
            let probs = logits.map(|x| (x - peak).exp());
            let total = probs.iter().sum::<f32>();
            loss += scale * (total.ln() + peak - logits[target]);
            for (j, p) in probs.into_iter().enumerate() {
                let d = scale * SCALE * (p / total - f32::from(j == target));
                add(&mut delta[i], &states[base + j].output, d);
                add(&mut delta[base + j], &states[i].output, d);
            }
        }
        // All forward vectors are cached. Delay the matrix update until
        // every derivative back to the shared table uses the same matrix.
        let mut dm = [[0.; DIM]; DIM];
        for ((mut d, s), input) in delta.into_iter().zip(states).zip(batch) {
            let along = dot(&s.output, &d);
            add(&mut d, &s.output, -along);
            for x in &mut d {
                *x /= s.norm;
            }
            let mut neighbour = [0.; DIM];
            for j in 0..DIM {
                add(&mut dm[j], &s.peers, d[j]);
                add(&mut neighbour, &self.message[j], d[j]);
            }
            for (bag, grad) in [(&input.local, d), (&input.peers, neighbour)] {
                for &(id, w) in bag {
                    add(&mut self.tokens[id as usize], &grad, -rate * w);
                }
            }
        }
        for (row, d) in self.message.iter_mut().zip(dm) {
            add(row, &d, -rate);
        }
        loss
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample() -> [Body; BATCH * 2] {
        array::from_fn(|i| Body {
            signature: Default::default(),
            cues: Default::default(),
            local: vec![(i as u16, 0.8), ((i % BATCH + 20) as u16, 0.6)],
            peers: vec![((i % BATCH + 30) as u16, 1.)],
            stats: [0.; 48],
            histogram: vec![],
        })
    }
    #[test]
    fn gradient_matches_finite_differences_through_tokens_and_message() {
        let mut net = Encoder::new(&mut crate::mlp::generator(31));
        for (i, row) in net.message.iter_mut().enumerate() {
            row[i] = 0.3;
        }
        let data = sample();
        let batch = data.each_ref();
        let mut original = net.encode();
        let rate = 0.01;
        net.step(batch, rate);
        let trained = net.encode();
        let value = |bytes: &[u8], i: usize| f32::from_le_bytes(bytes.as_chunks::<4>().0[i]);
        for i in [3, 20 * DIM + 4, 30 * DIM + 2, VOCAB * DIM + 5] {
            let w = value(&original, i);
            let grad = (w - value(&trained, i)) / rate;
            let mut loss = |offset: f32| {
                original[i * 4..i * 4 + 4].copy_from_slice(&(w + offset).to_le_bytes());
                net.restore(&original).unwrap();
                net.step(batch, 0.)
            };
            let numeric = (loss(0.001) - loss(-0.001)) / 0.002;
            assert!((grad - numeric).abs() < 0.002, "{i}: {grad} vs {numeric}");
            original[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
        }
    }

    #[test]
    fn restore_keeps_both_paths_and_rejects_bad_data() {
        let mut net = Encoder::new(&mut crate::mlp::generator(5));
        let input = sample();
        let before = net.vector(&input[0], false);
        net.step(input.each_ref(), 0.01);
        let after = net.vector(&input[0], true);
        assert_ne!(before, net.vector(&input[0], false));
        assert_ne!(after, net.vector(&input[0], false));
        let mut bytes = net.encode();
        let mut restored = Encoder::new(&mut crate::mlp::generator(99));
        restored.restore(&bytes).unwrap();
        assert_eq!(restored.vector(&input[0], true), after);
        assert!(restored.restore(&bytes[4..]).is_err());
        bytes[..4].copy_from_slice(&f32::NAN.to_le_bytes());
        assert!(restored.restore(&bytes).is_err());
    }
}
