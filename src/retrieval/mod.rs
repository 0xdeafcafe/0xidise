//! Reference matching is advisory. Nothing here changes discovery,
//! control flow, names, crate boundaries or generated Rust.
use crate::mlp;
mod data;
#[allow(dead_code)] // The trainer shares the encoder and graph implementations.
mod encoder;
mod features;
#[allow(dead_code)]
mod graph;
mod ranker;
mod search;
mod stripped;
pub(crate) use stripped::unwind_entries;
mod structure;

const ENCODER: &[u8] = include_bytes!("../../models/reference-encoder.bin");
const CLASSIFIER: &[u8] = include_bytes!("../../models/reference-pair.bin");
const SETTINGS: &str = include_str!("../../models/reference-settings.txt");

/// One decision per eligible reference function. Addresses are guest VAs.
pub struct Matches {
    rows: Vec<(u32, Option<(u32, f32)>)>,
}
impl Matches {
    /// Each eligible reference address and, when selected, the target and review score.
    pub fn decisions(&self) -> impl Iterator<Item = (u32, Option<(u32, f32)>)> + '_ {
        self.rows.iter().copied()
    }
    pub fn candidates(&self) -> usize {
        self.rows.len()
    }
    pub fn suggestions(&self) -> usize {
        self.rows.iter().filter(|(_, r)| r.is_some()).count()
    }
}

/// Match an unoptimised reference against an optimised export image.
/// Both must be stripped i386 ELF images with an LLD-style unwind index.
pub fn compare(reference: &[u8], image: &[u8]) -> Result<Matches, String> {
    let mut enc = encoder::Encoder::new(&mut mlp::generator(1));
    enc.restore(ENCODER)?;
    if !CLASSIFIER.starts_with(b"OXPAIR02") {
        return Err("expected OXPAIR02 weights".into());
    }
    let net = ranker::decode(CLASSIFIER)?;
    let cutoff = SETTINGS
        .lines()
        .next()
        .and_then(|s| s.parse::<f32>().ok())
        .filter(|s| (0.001..=1.).contains(s) || *s == 2.)
        .ok_or("invalid reference cutoff")?;
    let (a, left) = data::from_bytes(reference).map_err(|e| format!("reference: {e}"))?;
    let (b, right) = data::from_bytes(image).map_err(|e| format!("export image: {e}"))?;
    let queries = ranker::queries(&enc, &a, &left, &b, &right, true);
    let rows = queries
        .iter()
        .zip(ranker::rank(&queries, &net))
        .map(|(q, r)| {
            (
                a.ids[q.i],
                r.filter(|(_, s)| *s >= cutoff).map(|(j, s)| (b.ids[j], s)),
            )
        })
        .collect();
    Ok(Matches { rows })
}

#[cfg(test)]
mod tests {
    #[test]
    fn embedded_checkpoint_decodes_before_image_validation() {
        let Err(msg) = super::compare(&[], &[]) else {
            panic!("expected invalid ELF")
        };
        assert!(msg.starts_with("reference:"), "{msg}");
    }
}
