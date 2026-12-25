//! Read independent stripped views. Join the labels only once every feature,
//! including the graph neighbourhood, has been computed in isolation.
use super::{features, graph::Graph, stripped};
use iced_x86::{Decoder, DecoderOptions, OpKind};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

pub const VOCAB: usize = 8192;
pub type Bag = Vec<(u16, f32)>;
pub struct Body {
    pub signature: super::structure::Signature,
    pub local: Bag,
    pub cues: [Set<u16>; 2],
    pub peers: Bag,
    pub histogram: Bag,
    pub stats: [f32; features::WIDTH],
}

fn normalise(counts: Map<u16, f32>) -> Bag {
    let norm = counts.values().map(|x| x * x).sum::<f32>().sqrt().max(1e-8);
    counts.into_iter().map(|(i, x)| (i, x / norm)).collect()
}

fn tokens(code: &[u8]) -> Bag {
    let mut counts = Map::<u16, f32>::new();
    let mut previous = 0u32;
    for ins in Decoder::new(32, code, DecoderOptions::NONE) {
        let mnemonic = ins.mnemonic() as u32;
        // A shape sees widths and operand roles, never register identity,
        // constants, displacements, target addresses or symbol names.
        let mut shape = mnemonic;
        for i in 0..ins.op_count() {
            let role = match ins.op_kind(i) {
                OpKind::Register => ins.op_register(i).size() as u32,
                OpKind::Memory => 64 + ins.memory_size().size() as u32,
                OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => 129,
                _ => 130,
            };
            shape = shape.wrapping_mul(257).wrapping_add(role);
        }
        let bucket = |x: u32| (x.wrapping_mul(2654435761) >> 21) as u16;
        let ids = [
            mnemonic as u16,
            2048 + bucket(shape),
            4096 + bucket(previous * 2048 + mnemonic),
        ];
        for id in ids {
            *counts.entry(id).or_default() += 1.;
        }
        previous = mnemonic;
    }
    for count in counts.values_mut() {
        *count = count.sqrt();
    }
    normalise(counts)
}

// Pair-only evidence. Keep small integer immediates and small positive
// object offsets separate. Exclude branch targets, absolute addresses,
// stack-frame offsets and stack adjustments.
fn cues(code: &[u8]) -> [Set<u16>; 2] {
    use iced_x86::Register::{EBP, ESP, None as Absent};
    let mut out = [Set::new(), Set::new()];
    for ins in Decoder::new(32, code, DecoderOptions::NONE) {
        for i in 0..ins.op_count() {
            match ins.op_kind(i) {
                OpKind::Memory
                    if !matches!(ins.memory_base(), Absent | ESP | EBP)
                        && !ins.has_segment_prefix() =>
                {
                    let v = ins.memory_displacement32();
                    if (1..=4095).contains(&v) {
                        out[1].insert(v as u16);
                    }
                }
                OpKind::Immediate8
                | OpKind::Immediate16
                | OpKind::Immediate32
                | OpKind::Immediate8to32
                    if !matches!(ins.op0_register(), ESP | EBP) =>
                {
                    let v = ins.immediate(i);
                    if (2..=65535).contains(&v) {
                        out[0].insert(v as u16);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

pub fn from_bytes(bytes: &[u8]) -> Result<(Graph, Vec<Body>), String> {
    let strings = super::structure::Strings::from(bytes)?;
    let mut bags = Map::new();
    let input = stripped::read_with(bytes, |addr, code| {
        let cues = cues(code);
        let signature = super::structure::Signature::read(code, &strings, &cues);
        bags.insert(addr, (tokens(code), cues, signature));
    })?;
    let graph = Graph::from(&input.nodes)?;
    let mut bodies = Vec::new();
    for id in &graph.ids {
        let (local, cues, signature) = bags.remove(id).unwrap();
        let histogram = normalise(
            local
                .iter()
                .take_while(|(k, _)| *k < 2048)
                .copied()
                .collect(),
        );
        let mut stats = input
            .stats
            .get(id)
            .copied()
            .unwrap_or([0.; features::WIDTH]);
        let length = stats.iter().map(|x| x * x).sum::<f32>().sqrt().max(1e-8);
        for x in &mut stats {
            *x /= length;
        }
        bodies.push(Body {
            signature,
            cues,
            local,
            peers: vec![],
            histogram,
            stats,
        });
    }
    let mut messages = vec![Map::new(); bodies.len()];
    for e in &graph.edges {
        for (a, b) in [(e.a, e.b), (e.b, e.a)] {
            for &(id, x) in &bodies[b].local {
                *messages[a].entry(id).or_default() += x;
            }
        }
    }
    for (body, msg) in bodies.iter_mut().zip(messages) {
        body.peers = normalise(msg);
    }

    Ok((graph, bodies))
}

pub fn eligible(b: &Body) -> bool {
    b.stats[0] > 0.
}

pub(super) fn sparse_dot(a: &Bag, b: &Bag) -> f32 {
    let (mut j, mut result) = (0, 0.);
    for &(k, v) in a {
        while j < b.len() && b[j].0 < k {
            j += 1;
        }
        if j < b.len() && b[j].0 == k {
            result += v * b[j].1;
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_small_immediates_and_object_offsets_survive() {
        let code = [
            0x83, 0xec, 0x24, // sub esp, 36
            0x8b, 0x45, 0x18, // mov eax, [ebp+24]
            0xa1, 0x0c, 0, 0, 0, // absolute
            0xe8, 0x40, 0, 0, 0, // relative call
            0x8b, 0x41, 0x10, // mov eax, [ecx+16]
            0x83, 0xf8, 0x2a, // cmp eax, 42
        ];
        assert_eq!(cues(&code), [Set::from([42]), Set::from([16])]);
    }
    #[test]
    fn tokens_preserve_local_order_without_literals_or_call_targets() {
        let a = tokens(&[0xb8, 1, 2, 3, 4, 0xe8, 4, 2, 1, 0, 0xc3]);
        let b = tokens(&[0xb9, 5, 7, 2, 3, 0xe8, 1, 9, 3, 2, 0xc3]);
        let c = tokens(&[0xe8, 1, 9, 3, 2, 0xb9, 5, 7, 2, 3, 0xc3]);
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
