//! Functions that already have a handwritten Rust implementation.
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Implementation {
    /// Full path, such as `clock::timer::Timer::tick`.
    pub path: String,
    /// The two were shown to behave alike. Anything else is a candidate.
    pub proved: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Native {
    pub entries: BTreeMap<u32, Implementation>,
}

impl Native {
    /// Read tab-separated rows of entry, crate, path and evidence. The
    /// evidence starts with `proved` or `unproved`.
    pub fn from_tsv(text: &str) -> Result<Self, String> {
        let mut lines = text.lines();
        if lines.next() != Some("entry\tcrate\trust_path\tevidence") {
            return Err("expected the columns entry, crate, rust_path and evidence".into());
        }
        let mut entries = BTreeMap::new();
        for (n, line) in lines.enumerate().filter(|(_, line)| !line.is_empty()) {
            let error = |what: &str| format!("line {}: {what}", n + 2);
            let fields: Vec<_> = line.split('\t').collect();
            let [entry, _, path, evidence] = fields[..] else {
                return Err(error("expected four columns"));
            };
            let id = u32::from_str_radix(entry.trim_start_matches("0x"), 16)
                .map_err(|_| error("invalid entry"))?;
            let proved = match evidence.split_whitespace().next() {
                Some("proved") => true,
                Some("unproved") => false,
                _ => return Err(error("evidence starts with neither proved nor unproved")),
            };
            if syn::parse_str::<syn::Path>(path).is_err() {
                return Err(error("invalid Rust path"));
            }
            let path = path.to_owned();
            if entries
                .insert(id, Implementation { path, proved })
                .is_some()
            {
                return Err(error("repeated entry"));
            }
        }
        Ok(Self { entries })
    }

    /// The path that callers should use instead of new code.
    pub fn replaces(&self, id: u32) -> Option<&str> {
        let found = self.entries.get(&id).filter(|native| native.proved)?;
        Some(&found.path)
    }

    /// One row per listed function that the export contains.
    pub fn report(&self, exported: impl Fn(u32) -> bool) -> String {
        let mut out = String::from("entry\trust_path\tuse\n");
        for (&id, native) in self.entries.iter().filter(|(id, _)| exported(**id)) {
            let what = match self.replaces(id) {
                Some(_) => "alias",
                None => "candidate",
            };
            writeln!(out, "{id:08x}\t{}\t{what}", native.path).unwrap();
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_proved_implementations_replace_code() {
        let head = "entry\tcrate\trust_path\tevidence\n";
        let native = Native::from_tsv(&format!(
            "{head}00000010\tclock\tclock::timer::Timer::tick\tproved replay\n\
             00000020\tclock\tclock::now\tunproved proved elsewhere\n\
             00000030\tclock\tclock::wait\tproved replay\n"
        ))
        .unwrap();
        assert_eq!(native.replaces(0x10), Some("clock::timer::Timer::tick"));
        assert_eq!(native.replaces(0x20), None);
        assert_eq!(native.replaces(0x40), None);
        assert_eq!(
            native.report(|id| id != 0x30),
            "entry\trust_path\tuse\n\
             00000010\tclock::timer::Timer::tick\talias\n\
             00000020\tclock::now\tcandidate\n"
        );
        for row in [
            "00000010\tclock\tclock::now\tprobably\n",
            "00000010\tclock\tclock now\tproved\n",
            "zz\tclock\tclock::now\tproved\n",
        ] {
            assert!(Native::from_tsv(&format!("{head}{row}")).is_err());
        }
    }
}
