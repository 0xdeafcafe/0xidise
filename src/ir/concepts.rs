//! Optional whole-function hints. A label never authorises a rewrite.
use super::{Function, Linker, validate};
use features::{Model, observe};
use std::sync::OnceLock;
mod features;

/// Likely purpose of a function, inferred from its data and control flow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Concept {
    Contains,
    Min,
    Max,
    Clamp,
    Counter,
}

fn bundled() -> Model {
    let bytes = include_bytes!("../../models/concepts.bin");
    let mut model = Model::default();
    let (weights, tail) = bytes.as_chunks::<4>();
    assert!(tail.is_empty() && weights.len() == model.parameters().count());
    for (weight, &bits) in model.parameters().zip(weights) {
        *weight = f32::from_le_bytes(bits);
    }
    model
}

impl Function {
    /// Suggest a concept for a simple scalar function. Unsupported effects,
    /// weak scores and the model's unknown class all yield `None`.
    pub fn suggest_concept(&self) -> Option<Concept> {
        validate::analyse(self, None, &Linker::default(), false).ok()?;
        predict(self)
    }
}

/// Called after the linker validates the adapter's own stack convention.
pub(super) fn predict(f: &Function) -> Option<Concept> {
    use Concept::*;
    static MODEL: OnceLock<Model> = OnceLock::new();
    let labels = [Contains, Min, Max, Clamp, Counter];
    let (_, logits) = MODEL.get_or_init(bundled).forward(&observe(f)?);
    let best = (0..logits.len()).max_by(|&a, &b| logits[a].total_cmp(&logits[b]))?;
    // This is a rejection threshold, not an estimate of correctness.
    let mass = logits.iter().map(|x| (x - logits[best]).exp()).sum::<f32>();
    if 1. / mass < 0.99 {
        return None;
    }
    labels.get(best.checked_sub(1)?).copied()
}
