use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};

// These clean modules are also called while preparing the lift. The
// standalone export and passes after the saved boundary are outside the key.
const CLEAN_INPUTS: &[&str] = &[
    "bind.rs",
    "callbacks.rs",
    "closed.rs",
    "fixed.rs",
    "lift_cache.rs",
    "lifting.rs",
    "machine.rs",
    "own.rs",
    "plain.rs",
    "singles.rs",
    "states.rs",
    "surface.rs",
    "tree.rs",
    "unnamed.rs",
    "virtuals.rs",
    "walk.rs",
];

fn collect(path: &Path, files: &mut Vec<PathBuf>) {
    if path == Path::new("src/binary/clean") || path == Path::new("src/binary/clean.rs") {
        return;
    }
    if path.is_dir() {
        for entry in fs::read_dir(path).unwrap() {
            collect(&entry.unwrap().path(), files);
        }
    } else {
        files.push(path.to_owned());
    }
}

fn hash_part(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

fn main() {
    // Includes binary, IR, signatures, facts, owners and their transitive
    // crate modules, entry point input handling, and embedded model bytes.
    let mut files = ["build.rs", "Cargo.toml", "Cargo.lock"]
        .map(PathBuf::from)
        .to_vec();
    for dir in ["src", "models"] {
        println!("cargo:rerun-if-changed={dir}");
        collect(Path::new(dir), &mut files);
    }
    files.extend(
        CLEAN_INPUTS
            .iter()
            .map(|name| Path::new("src/binary/clean").join(name)),
    );
    files.sort_unstable();
    let mut hash = Sha256::new();
    for path in files {
        let name = path.to_str().unwrap();
        println!("cargo:rerun-if-changed={name}");
        hash_part(&mut hash, name.as_bytes());
        hash_part(&mut hash, &fs::read(path).unwrap());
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
