//! One x87 boundary proposal per body. Only decoded instructions enter
//! the network. The lifter is responsible for checking the proposal.
use crate::mlp::Mlp;
use iced_x86::{FlowControl, Instruction, Mnemonic as M, OpKind, Register};
use std::collections::BTreeMap;
use std::sync::OnceLock;

// An unordered histogram plus positions of the first three and final x87 operations.
// Separate operand forms where the same mnemonic can name a stack register
// or memory. No simulation, depths, callee signatures or error messages.
const TOKENS: usize = 15;
pub(crate) type Features = [f32; TOKENS * 5 + 1];
pub(crate) type Model = Mlp<{ TOKENS * 5 + 1 }, 10, 32>;

fn token(i: &Instruction) -> Option<usize> {
    let reg = match (i.op0_register(), i.op1_register()) {
        (Register::ST0, other) => other,
        (other, _) => other,
    };
    let other = usize::from(!matches!(reg, Register::ST0 | Register::None));
    Some(match i.mnemonic() {
        M::Fld if i.op0_kind() == OpKind::Register => 1 + other,
        M::Fld | M::Fild | M::Fld1 | M::Fldz => 0,
        M::Fstp | M::Fistp | M::Fisttp => 3 + other,
        M::Fst | M::Fist => 5 + other,
        M::Fadd
        | M::Fmul
        | M::Fsub
        | M::Fsubr
        | M::Fdiv
        | M::Fdivr
        | M::Fiadd
        | M::Fimul
        | M::Fisub
        | M::Fisubr
        | M::Fidiv
        | M::Fidivr
        | M::Fcom
        | M::Fucom
        | M::Fcomi
        | M::Fucomi => 7 + other,
        M::Faddp | M::Fmulp | M::Fsubp | M::Fsubrp | M::Fdivp | M::Fdivrp => 9,
        M::Fcomp | M::Fucomp | M::Fcomip | M::Fucomip => 10 + other,
        M::Fcompp | M::Fucompp => 12,
        M::Fxch => 13,
        M::Fabs | M::Fchs | M::Fsqrt => 14,
        _ => return None,
    })
}

pub(crate) fn features(entry: u32, code: &BTreeMap<u32, Instruction>) -> Features {
    let mut x = [0.; TOKENS * 5 + 1];
    let mut pc = entry;
    let mut position = 1;
    let mut last = None;
    let mut visits = 0u32;
    // Follow at most four distinct direct helpers, retaining their token
    // order in the caller. Never expand a cycle or multiply a shared body.
    let mut targets = [0; 4];
    let mut returns = [0; 4];
    let mut used = 0;
    let mut depth = 0;
    // A single bounded trace is evidence, not a claim about all paths.
    for _ in 0..256 {
        let Some(i) = code.get(&pc) else { break };
        if let Some(t) = token(i) {
            x[t] += 0.25;
            visits += 1;
            last = Some(t);
            if position < 4 {
                x[position * TOKENS + t] = 1.;
                position += 1;
            }
        }
        pc = match i.flow_control() {
            FlowControl::Call
                if i.is_call_near()
                    && i.near_branch32() != i.next_ip32()
                    && i.near_branch32() != entry
                    && used < targets.len()
                    && !targets[..used].contains(&i.near_branch32())
                    && code.contains_key(&i.near_branch32()) =>
            {
                targets[used] = i.near_branch32();
                used += 1;
                returns[depth] = i.next_ip32();
                depth += 1;
                i.near_branch32()
            }
            FlowControl::Return if depth > 0 => {
                depth -= 1;
                returns[depth]
            }
            FlowControl::Call | FlowControl::IndirectCall => {
                // A missing callee obscures part of the observed expression.
                x[TOKENS * 5] += 0.25;
                i.next_ip32()
            }
            FlowControl::Next | FlowControl::ConditionalBranch => i.next_ip32(),
            FlowControl::UnconditionalBranch
                if i.is_jmp_short_or_near() && i.near_branch32() > pc =>
            {
                i.near_branch32()
            }
            _ => break,
        };
    }
    // Prevent long arithmetic kernels outside the training length
    // distribution from swamping the prefix and final operand forms.
    if visits > 32 {
        for v in &mut x[..TOKENS] {
            *v *= 32. / visits as f32;
        }
    }
    if let Some(t) = last {
        x[4 * TOKENS + t] = 1.;
    }
    x
}

pub(crate) fn predict<const H: usize>(model: &Mlp<76, 10, H>, x: &Features) -> Option<(u8, u8)> {
    if x[..TOKENS].iter().all(|&v| v == 0.) {
        return None;
    }
    let scores = model.forward(x).1;
    let (label, &peak) = scores
        .iter()
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(b.1))?;
    let confidence = 1. / scores.iter().map(|s| (s - peak).exp()).sum::<f32>();
    // 0 is the conventional empty stack, 9 is outside this search space.
    (label > 0 && label < 9 && confidence >= 0.2).then_some((label as u8 / 3, label as u8 % 3))
}

pub(crate) fn propose(entry: u32, code: &BTreeMap<u32, Instruction>) -> Option<(u8, u8)> {
    static MODEL: OnceLock<Option<Model>> = OnceLock::new();
    let model = MODEL.get_or_init(|| {
        let mut model = Model::default();
        let data = include_bytes!("../../models/proposals.bin");
        let (words, tail) = data.as_chunks::<4>();
        let mut words = words.iter();
        for weight in model.parameters() {
            *weight = f32::from_le_bytes(*words.next()?);
            if !weight.is_finite() {
                return None;
            }
        }
        (words.next().is_none() && tail.is_empty()).then_some(model)
    });
    let x = features(entry, code);
    predict(model.as_ref()?, &x)
}

#[cfg(test)]
mod tests {
    use super::*;
    use iced_x86::{Decoder, DecoderOptions};

    fn attempt(bytes: &[u8]) -> Option<(u8, u8)> {
        let code = Decoder::with_ip(32, bytes, 0x200, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        propose(0x200, &code)
    }

    #[test]
    fn one_contract_from_the_bundled_network() {
        assert_eq!(attempt(&[0xd9, 0x44, 0x24, 0x04, 0xc3]), Some((0, 1))); // fld [esp+4]
        assert_eq!(attempt(&[0xdd, 0x5a, 0x20, 0xc3]), Some((1, 0))); // fstp [edx+32]
        assert_eq!(attempt(&[0xd9, 0xe0, 0xc3]), Some((1, 1))); // fchs
        assert_eq!(attempt(&[0xde, 0xc1, 0xc3]), Some((2, 1))); // faddp
    }

    #[test]
    fn wrappers_include_each_forward_helper_once() {
        // Both calls target the same FLD1 routine.
        let bytes = [0xe8, 6, 0, 0, 0, 0xe8, 1, 0, 0, 0, 0xc3, 0xd9, 0xe8, 0xc3];
        let code = Decoder::new(32, &bytes, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        assert_eq!(features(0, &code)[..TOKENS], features(11, &code)[..TOKENS]);
        assert_eq!(
            attempt(&[0xe8, 1, 0, 0, 0, 0xc3, 0xd9, 0xe8, 0xc3]),
            Some((0, 1))
        );
        assert_eq!(attempt(&[0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3]), None);
    }

    #[test]
    fn backward_helper_and_empty_call_body() {
        let bytes = [0xd9, 0xe8, 0xc3, 0xe8, 0xf8, 0xff, 0xff, 0xff, 0xc3];
        let code = Decoder::new(32, &bytes, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        assert_eq!(propose(3, &code), Some((0, 1)));
        assert_eq!(attempt(&[0xe8, 1, 0, 0, 0, 0xc3, 0x55, 0x5d, 0xc3]), None);
    }

    #[test]
    fn abstain_when_no_new_contract_is_supported() {
        assert_eq!(attempt(&[0xc3, 0xd9, 0xe8]), None);
        assert_eq!(attempt(&[0xd9, 0xe8, 0xdd, 0xd8, 0xc3]), None); // fld1, fstp st(0)
        assert_eq!(predict(&Model::default(), &[1.; TOKENS * 5 + 1]), None);
    }
}
