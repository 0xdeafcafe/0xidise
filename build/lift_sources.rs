use std::fs;
use std::io;
use std::path::{Path, PathBuf};

// The lifting pipeline and the linker, including the named link that checks
// signatures before frame recovery. Directory roots include new submodules.
const WHOLE: &[&str] = &[
    "build.rs",
    "build/lift_sources.rs",
    "Cargo.toml",
    "Cargo.lock",
    "src/lib.rs",
    "src/facts.rs",
    "src/facts",
    "src/ir.rs",
    "src/ir",
    "src/mlp.rs",
    "src/owners.rs",
    "src/signatures.rs",
    "src/signatures",
    "src/binary/cache_strings.rs",
    "src/binary/calls.rs",
    "src/binary/calls",
    "src/binary/discover.rs",
    "src/binary/discover",
    "src/binary/frames.rs",
    "src/binary/frames",
    "src/binary/image.rs",
    "src/binary/lift.rs",
    "src/binary/lift",
    "src/binary/methods.rs",
    "src/binary/methods",
    "src/binary/original.rs",
    "src/binary/runner/cpu.rs",
    "src/binary/peel.rs",
    "src/binary/profile.rs",
    "src/binary/proposals.rs",
    "src/binary/regions.rs",
    "src/binary/shape.rs",
    "src/binary/workers.rs",
    "src/binary/clean/bind.rs",
    "src/binary/clean/fixed.rs",
    "src/binary/clean/lift_cache.rs",
    "src/binary/clean/lifting.rs",
    "src/binary/clean/machine.rs",
    "src/binary/clean/plain.rs",
    "src/binary/clean/singles.rs",
    "src/binary/clean/walk.rs",
    "models/proposals.bin",
    "models/roles-v2.bin",
    "models/roles-v3.bin",
];

// CLI and clean modules shared by the reader and exporter. Hash only the
// regions marked before-save, including table readers and virtual targets.
const MARKED: &[&str] = &[
    "src/main.rs",
    "src/binary/mod.rs",
    "src/binary/coverage.rs",
    "src/binary/externals.rs",
    "src/binary/clean.rs",
    "src/binary/clean/callbacks.rs",
    "src/binary/clean/closed.rs",
    "src/binary/clean/states.rs",
    "src/binary/clean/tree.rs",
    "src/binary/clean/unnamed.rs",
    "src/binary/clean/virtuals.rs",
];

pub(crate) fn roots() -> impl Iterator<Item = &'static str> {
    WHOLE.iter().chain(MARKED).copied()
}

pub(crate) fn collect(path: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_dir() {
            collect(&entry.path(), files)?;
        } else if kind.is_file() {
            files.push(entry.path());
        }
    }
    Ok(())
}

pub(crate) fn sources() -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    for root in roots().map(Path::new) {
        if root.is_dir() {
            collect(root, &mut files)?;
        } else {
            files.push(root.to_owned());
        }
    }
    files.sort_unstable();
    files.dedup();
    Ok(files)
}

pub(crate) fn bytes(path: &Path) -> Vec<u8> {
    let data = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if !MARKED.iter().any(|name| path == Path::new(name)) {
        return data;
    }
    let source = std::str::from_utf8(&data).unwrap();
    let mut inside = false;
    let mut selected = String::new();
    for line in source.split_inclusive('\n') {
        match line.trim() {
            "// before-save" => {
                assert!(!inside, "nested before-save in {}", path.display());
                inside = true;
            }
            "// end before-save" => {
                assert!(inside, "unexpected end before-save in {}", path.display());
                inside = false;
            }
            _ if inside => selected.push_str(line),
            _ => {}
        }
    }
    assert!(
        !inside && !selected.is_empty(),
        "missing or unclosed before-save in {}",
        path.display()
    );
    selected.into_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn before_save_modules_are_hashed() {
        let hashed = sources().unwrap();
        let mut sources = Vec::new();
        collect(Path::new("src"), &mut sources).unwrap();
        let mut marked = Vec::new();
        for path in sources
            .iter()
            .filter(|path| path.extension().is_some_and(|ext| ext == "rs"))
        {
            let text = fs::read_to_string(path).unwrap();
            for line in text.lines() {
                let Some(declaration) = line.strip_suffix("; // before-save module") else {
                    continue;
                };
                let (_, name) = declaration.rsplit_once("mod ").unwrap();
                let directory = match path.file_stem().unwrap().to_str().unwrap() {
                    "lib" | "mod" => path.parent().unwrap().to_owned(),
                    name => path.with_file_name(name),
                };
                let source = directory.join(format!("{name}.rs"));
                let module = directory.join(name);
                let entry = if source.exists() {
                    source
                } else {
                    module.join("mod.rs")
                };
                assert!(
                    hashed.contains(&entry),
                    "missing before-save module {}",
                    entry.display()
                );
                if module.is_dir() && !MARKED.iter().any(|mixed| entry == Path::new(mixed)) {
                    let mut children = Vec::new();
                    collect(&module, &mut children).unwrap();
                    for child in children {
                        assert!(
                            hashed.contains(&child),
                            "missing before-save module file {}",
                            child.display()
                        );
                    }
                }
            }
            if text.lines().any(|line| line.trim() == "// before-save") {
                assert!(
                    hashed.contains(path),
                    "missing before-save source {}",
                    path.display()
                );
                marked.push(path.as_path());
                bytes(path);
            }
        }
        // Every mixed file must retain its markers.
        for path in MARKED {
            assert!(
                marked.contains(&Path::new(path)),
                "missing before-save markers in {path}"
            );
        }
    }

    #[test]
    fn export_sources_stay_out_of_the_key() {
        let hashed = sources().unwrap();
        for path in [
            "src/binary/clean/own.rs",
            "src/binary/clean/own/links.rs",
            "src/binary/clean/emit.rs",
        ] {
            assert!(!hashed.contains(&PathBuf::from(path)));
        }
        let closed = bytes(Path::new("src/binary/clean/closed.rs"));
        let closed = std::str::from_utf8(&closed).unwrap();
        assert!(closed.contains("fn check("));
        assert!(closed.contains("fn settle("));
        assert!(!closed.contains("fn hold("));
        assert!(!closed.contains("fn lent("));

        let virtuals = bytes(Path::new("src/binary/clean/virtuals.rs"));
        let virtuals = std::str::from_utf8(&virtuals).unwrap();
        assert!(virtuals.contains("fn classify("));
        assert!(!virtuals.contains("fn arguments("));

        let clean = bytes(Path::new("src/binary/clean.rs"));
        let clean = std::str::from_utf8(&clean).unwrap();
        assert!(clean.contains("fn lift_state("));
        assert!(!clean.contains("closed.hold_named("));
    }
}
