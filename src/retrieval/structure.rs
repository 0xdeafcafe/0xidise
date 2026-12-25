//! Stripped-view evidence independent of the instruction embedding.
//! Only equality and frequency enter the scorer. Numeric addresses never do.
use super::data::{Body, eligible};
use iced_x86::{Decoder, DecoderOptions, FlowControl, OpKind, Register};
use object::{Object, ObjectSection};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

#[derive(Default)]
pub struct Signature {
    keys: Set<Key>,
    counts: [u32; 4],
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Literal(u16),
    Field(u16),
    Access(u16, u16),
    String(u64),
    Shape(u16),
}

#[derive(Default)]
pub struct Strings<'a> {
    base: u64,
    bytes: &'a [u8],
}
impl<'a> Strings<'a> {
    pub fn from(bytes: &'a [u8]) -> Result<Self, String> {
        let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
        let Some(section) = file.section_by_name(".rodata") else {
            return Ok(Self::default());
        };
        Ok(Self {
            base: section.address(),
            bytes: section.data().map_err(|e| e.to_string())?,
        })
    }
    fn key(&self, addr: u32) -> Option<Key> {
        let offset = u64::from(addr).checked_sub(self.base)? as usize;
        let suffix = self.bytes.get(offset..)?;
        let mut h = 0xcbf29ce484222325u64;
        for (i, &byte) in suffix.iter().take(257).enumerate() {
            match byte {
                0 => return (i >= 4).then_some(Key::String(h)),
                b' '..=b'~' | b'\t' | b'\r' | b'\n' => {
                    h = (h ^ u64::from(byte)).wrapping_mul(0x100000001b3)
                }
                _ => return None,
            }
        }
        None
    }
}
impl Signature {
    pub fn read(code: &[u8], strings: &Strings<'_>, cues: &[Set<u16>; 2]) -> Self {
        let mut s = Self::default();
        s.keys.extend(cues[0].iter().copied().map(Key::Literal));
        s.keys.extend(cues[1].iter().copied().map(Key::Field));
        for ins in Decoder::new(32, code, DecoderOptions::NONE) {
            s.counts[0] += 1;
            match ins.flow_control() {
                FlowControl::ConditionalBranch => s.counts[1] += 1,
                FlowControl::Call | FlowControl::IndirectCall => s.counts[2] += 1,
                _ => {}
            }
            for op in 0..ins.op_count() {
                match ins.op_kind(op) {
                    OpKind::Immediate32 => s.keys.extend(strings.key(ins.immediate32())),
                    OpKind::Memory if !ins.has_segment_prefix() => {
                        let disp = ins.memory_displacement32();
                        match ins.memory_base() {
                            Register::None => s.keys.extend(strings.key(disp)),
                            Register::EBP | Register::ESP => {}
                            _ if disp <= 4095 => {
                                s.counts[3] += 1;
                                let width = ins.memory_size().size().min(255) as u16;
                                let scale = if ins.memory_index() == Register::None {
                                    0
                                } else {
                                    ins.memory_index_scale() as u16
                                };
                                s.keys
                                    .insert(Key::Access(disp as u16, width | (scale << 8)));
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }
        s
    }
}

fn keys(b: &Body) -> impl Iterator<Item = Key> + '_ {
    b.signature.keys.iter().copied().chain(
        b.local
            .iter()
            .filter(|(k, _)| *k >= 2048)
            .map(|&(k, _)| Key::Shape(k)),
    )
}

#[derive(Default, Clone, Copy)]
struct Evidence {
    weight: f32,
    hits: [u32; 5],
}
impl Evidence {
    fn add(&mut self, k: Key, weight: f32) {
        self.weight += weight;
        self.hits[match k {
            Key::Literal(_) => 0,
            Key::Field(_) => 1,
            Key::Access(..) => 2,
            Key::String(_) => 3,
            Key::Shape(_) => 4,
        }] += 1
    }
}

// Compute sparse overlaps by postings. Common features cannot flood the
// candidate pool. Frequencies use this pair of images only.
pub struct Index {
    postings: Map<Key, (f32, Vec<usize>)>,
    mass: Vec<f32>,
}
impl Index {
    pub fn new(left: &[Body], right: &[Body]) -> Self {
        let mut freq = Map::<Key, usize>::new();
        let mut n = 0;
        for b in left.iter().chain(right).filter(|b| eligible(b)) {
            n += 1;
            for k in keys(b) {
                *freq.entry(k).or_default() += 1;
            }
        }
        let limit = (n / 4).clamp(8, 256);
        let mut postings: Map<_, _> = freq
            .into_iter()
            .filter(|(_, count)| (2..=limit).contains(count))
            .map(|(key, count)| {
                let idf = ((n + 1) as f32 / count as f32).ln();
                let scale = match key {
                    Key::String(_) => 8.,
                    Key::Shape(_) => 0.3,
                    _ => 1.,
                };
                (key, (idf * idf * scale, Vec::new()))
            })
            .collect();
        let mut mass = vec![0.; right.len()];
        for (j, b) in right.iter().enumerate().filter(|(_, b)| eligible(b)) {
            for k in keys(b) {
                if let Some((weight, list)) = postings.get_mut(&k) {
                    list.push(j);
                    mass[j] += *weight;
                }
            }
        }
        Self { postings, mass }
    }
    pub fn lookup(&self, b: &Body) -> Matches {
        let mut hits = Map::<usize, Evidence>::new();
        let mut mass = 0.;
        for k in keys(b) {
            if let Some((weight, ids)) = self.postings.get(&k) {
                mass += weight;
                for &j in ids {
                    hits.entry(j).or_default().add(k, *weight)
                }
            }
        }
        let mut scores: Vec<_> = hits
            .into_iter()
            .map(|(j, e)| {
                let l = e.weight / mass;
                let r = e.weight / self.mass[j];
                (j, [(l * r).sqrt(), l, r, e.weight.ln_1p()], e.hits)
            })
            .collect();
        scores.sort_unstable_by(|a, b| b.1[0].total_cmp(&a.1[0]));
        Matches(scores)
    }
}
type Hit = (usize, [f32; 4], [u32; 5]);
pub struct Matches(Vec<Hit>);
impl Matches {
    pub fn extra(&self) -> impl Iterator<Item = usize> + '_ {
        // Never split an equal-score group at the boundary.
        let cutoff = self.0.get(12).map_or(0., |row| row.1[0]);
        self.0
            .iter()
            .take_while(move |r| r.1[0] > cutoff)
            .map(|r| r.0)
    }
    pub fn features(&self, j: usize, a: &Body, b: &Body) -> [f32; 16] {
        let mut x = [0.; 16];
        if let Some((_, scores, hits)) = self.0.iter().find(|r| r.0 == j) {
            x[..4].copy_from_slice(scores);
            x[4..9].copy_from_slice(&hits.map(|n| (n as f32).ln_1p()));
            let runner = self.0.iter().find(|r| r.0 != j).map_or(0., |r| r.1[0]);
            x[9] = scores[0] - runner;
        }
        for (dst, (l, r)) in x[10..14]
            .iter_mut()
            .zip(a.signature.counts.into_iter().zip(b.signature.counts))
        {
            *dst = ((r as f32).ln_1p() - (l as f32).ln_1p()).clamp(-3., 3.);
        }
        x[14] = (a.signature.counts[0] as f32).ln_1p() / 5.;
        x[15] = (b.signature.counts[0] as f32).ln_1p() / 5.;
        x
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn body(code: &[u8], strings: &Strings<'_>) -> Body {
        let cues = Default::default();
        let signature = Signature::read(code, strings, &cues);
        Body {
            signature,
            cues,
            local: vec![],
            peers: vec![],
            histogram: vec![],
            stats: [1.; super::super::features::WIDTH],
        }
    }
    #[test]
    fn string_evidence_is_relocation_independent() {
        let text = b"shared message\0";
        let a = Strings {
            base: 0x101000,
            bytes: text,
        };
        let b = Strings {
            base: 0x381000,
            bytes: text,
        };
        let l = body(&[0x68, 0, 0x10, 0x10, 0], &a);
        let r = body(&[0x68, 0, 0x10, 0x38, 0], &b);
        assert_eq!(l.signature.keys.len(), 1);
        assert!(l.signature.keys == r.signature.keys);
        assert!(a.key(0x100fff).is_none());
        assert!(b.key(0x38100c).is_none());
        assert!(
            Strings {
                base: 42,
                bytes: b"unterminated"
            }
            .key(42)
            .is_none()
        );
    }
    #[test]
    fn stack_and_branch_targets_do_not_create_index_entries() {
        let b = body(
            &[0x8b, 0x45, 8, 0xe8, 4, 0, 0, 0, 0x8b, 0x44, 0x24, 0x10],
            &Strings::default(),
        );
        assert!(b.signature.keys.is_empty());
        assert_eq!(b.signature.counts, [3, 0, 1, 0]);
    }
    #[test]
    fn field_width_and_eligibility_filter_candidates() {
        let make = |op| body(&[op, 0x41, 0x10], &Strings::default());
        let left = [make(0x8b)];
        let mut right = [make(0x8a), make(0x8b), make(0x8b)];
        right[2].stats[0] = 0.;
        let index = Index::new(&left, &right);
        let hits = index.lookup(&left[0]);
        assert_eq!(hits.extra().collect::<Vec<_>>(), [1]);
        assert!(
            hits.features(1, &left[0], &right[1])
                .iter()
                .all(|x| x.is_finite())
        );
    }
    #[test]
    fn structural_ties_do_not_get_split_by_address() {
        let tied = Matches((0..13).map(|id| (id, [0.5; 4], [0; 5])).collect());
        assert_eq!(tied.extra().count(), 0);
    }
}
