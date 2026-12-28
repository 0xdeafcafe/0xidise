#[path = "build/lift_sources.rs"]
mod lift_sources;

use sha2::{Digest, Sha256};

fn hash_part(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

fn main() {
    for root in lift_sources::roots() {
        println!("cargo:rerun-if-changed={root}");
    }
    let mut hash = Sha256::new();
    for path in lift_sources::sources().unwrap() {
        hash_part(&mut hash, path.to_str().unwrap().as_bytes());
        hash_part(&mut hash, &lift_sources::bytes(&path));
    }
    for name in ["TARGET", "CARGO_CFG_TARGET_FEATURE"] {
        hash_part(
            &mut hash,
            std::env::var(name).unwrap_or_default().as_bytes(),
        );
    }
    let mut features: Vec<_> = std::env::vars()
        .filter_map(|(name, _)| name.starts_with("CARGO_FEATURE_").then_some(name))
        .collect();
    features.sort_unstable();
    for name in features {
        hash_part(&mut hash, name.as_bytes());
    }
    println!("cargo:rustc-env=OXIDISE_LIFT_SOURCE={:x}", hash.finalize());
}
