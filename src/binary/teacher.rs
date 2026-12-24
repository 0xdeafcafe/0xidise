//! Offline weak labels for training. A successful lift proves consistency
//! with a projected x87 interface, not the original source-level ABI.
use super::{BoundaryTier, Image, Profile, discover::Discovery, lift, proposals};
use iced_x86::{Code, FlowControl};
use std::collections::{BTreeMap, BTreeSet};

fn credible(d: &Discovery, entry: u32) -> bool {
    d.evidence.get(&entry).is_some_and(|e| {
        e.inside.is_empty()
            && matches!(
                e.boundary.tier(),
                BoundaryTier::Image | BoundaryTier::Disconnected
            )
    })
}

// Do not infer a procedure's interface by guessing another procedure's
// behavior. Even calls that the production lifter could inline are excluded.
fn isolated(d: &Discovery, entry: u32, limit: usize) -> bool {
    let mut work = vec![entry];
    let mut seen = BTreeSet::new();
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) {
            continue;
        }
        if seen.len() > limit || (pc != entry && credible(d, pc)) {
            return false;
        }
        let Some(i) = d.code.get(&pc) else {
            return false;
        };
        if lift::direct_branch(i) {
            work.push(i.near_branch32());
            if !i.is_jmp_short_or_near() {
                work.push(i.next_ip32());
            }
        } else if i.flow_control() == FlowControl::Next {
            work.push(i.next_ip32());
        } else if !matches!(i.code(), Code::Retnd | Code::Retnd_imm16) {
            return false;
        }
    }
    true
}

/// Return only opcode features and the unique minimal shape encoded as
/// `3 * input_depth + output_depth`. No model weights or scores are consulted.
pub fn examples(bytes: &[u8]) -> Result<Vec<([f32; 76], usize)>, String> {
    let profile = Profile::default();
    let image = Image::parse(bytes)?;
    let d = image.discover(&profile.analysis)?;
    let abis = BTreeMap::new();
    let mut rows = Vec::new();
    for &entry in &d.entries {
        if !credible(&d, entry) {
            continue;
        }
        let x = proposals::features(entry, &d.code);
        if x.iter().all(|&v| v == 0.)
            || !isolated(&d, entry, profile.analysis.max_expanded_instructions)
        {
            continue;
        }
        let context = || lift::Context::new(&abis, [true; 7], &profile);
        if !matches!(
            lift::lift(entry, &d.code, &mut context()),
            Err("unknown x87 input" | "live x87 stack at boundary")
        ) {
            continue;
        }
        // Fresh state per hypothesis. The production checker verifies all
        // exits and rejects redundant or unproven incoming stack values.
        let valid: Vec<_> = (1u8..=8)
            .filter(|&label| {
                lift::check_proposal(entry, &d.code, &mut context(), (label / 3, label % 3)).is_ok()
            })
            .collect();
        if let &[label] = valid.as_slice() {
            rows.push((x, usize::from(label)));
        }
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Stripped i386 ELF with one executable segment.
    fn elf(code: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0u8; 84];
        bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        let size = code.len() as u32;
        for (off, value) in [
            (16, 0x0003_0002),
            (20, 1),
            (24, 0x1000),
            (28, 52),
            (40, 0x0020_0034),
            (44, 1),
            (52, 1),
            (56, 84),
            (60, 0x1000),
            (68, size),
            (72, size),
            (76, 5),
        ] {
            bytes[off..off + 4].copy_from_slice(&value.to_le_bytes());
        }
        bytes.extend_from_slice(code);
        bytes
    }

    #[test]
    fn minimal_leaf_labels_and_reproducible_features() {
        for (code, expected) in [
            ([0xd9, 0xe8, 0xc3], 1), // fld1
            ([0xd9, 0x19, 0xc3], 3), // fstp [ecx]
            ([0xd9, 0xe0, 0xc3], 4), // fchs
            ([0xde, 0xc1, 0xc3], 7), // faddp st(1),st(0)
        ] {
            let image = elf(&code);
            let rows = examples(&image).unwrap();
            assert_eq!(rows, examples(&image).unwrap());
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].1, expected);
        }
    }

    #[test]
    fn skips_bad_stack_overlaps_mixed_exits_and_calls() {
        for code in [
            &[0xd9, 0xe8, 0x50, 0xc3][..],            // extra push
            &[0x85, 0xc0, 0x74, 2, 0xd9, 0xe8, 0xc3], // depths disagree
            &[0xd9, 0xe8, 0xff, 0xd0, 0xc3],          // call eax
            &[
                0xb8, 0xd9, 0xe8, 0xc3, 0, 0xe8, 0xf7, 0xff, 0xff, 0xff, 0xc3,
            ], // call inside MOV
            &[0xd9, 0xe8, 0xd9, 0x19, 0xc3],          // baseline already succeeds
        ] {
            assert!(examples(&elf(code)).unwrap().is_empty(), "{code:x?}");
        }
        // Call an isolated producer. Only the direct target is eligible.
        let image = elf(&[0xe8, 1, 0, 0, 0, 0xc3, 0xd9, 0xe8, 0xc3]);
        let rows = examples(&image).unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].1, 1);
    }
}
