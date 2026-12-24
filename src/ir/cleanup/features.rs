//! Shared representation of a short scalar sum. Neither side supplies names,
//! addresses, types of user-defined vectors or a target library to the model.
use crate::mlp::Mlp;
pub type Features = [f32; 8];
pub type Model = Mlp<8, 4, 12>;

#[derive(Clone, Copy, Default)]
pub struct Term {
    pub product: bool,
    pub same: bool,
    pub difference: bool,
    pub constant: bool,
}

pub fn observe(terms: &[Term]) -> Features {
    let fraction =
        |f: fn(&Term) -> bool| terms.iter().filter(|t| f(t)).count() as f32 / terms.len() as f32;
    [
        fraction(|t| t.product),
        fraction(|t| t.same),
        fraction(|t| t.difference),
        fraction(|t| t.constant),
        fraction(|t| t.same && t.difference),
        fraction(|t| t.product && !t.same),
        fraction(|t| t.product && !t.constant),
        terms.len() as f32 / 4.,
    ]
}

pub fn classify(model: &Model, x: &Features) -> usize {
    let logits = model.forward(x).1;
    let (label, peak) = logits
        .iter()
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(b.1))
        .unwrap();
    let mass = logits.iter().map(|v| (v - peak).exp()).sum::<f32>();
    if 1. / mass >= 0.8 { label } else { 0 }
}
