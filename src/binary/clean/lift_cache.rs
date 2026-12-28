use super::{Binding, closed, lifting::Interface, singles::Singles};
use crate::binary::calls::Batch;
use crate::signatures::Contract;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Default, Serialize, Deserialize)]
pub(super) struct State {
    pub batch: Batch,
    pub closed: closed::Closed,
    pub tree: BTreeSet<u32>,
    pub extra: BTreeSet<u32>,
    pub shared: BTreeSet<u32>,
    pub blocks: BTreeSet<u32>,
    pub contracts: BTreeMap<u32, Arc<Contract>>,
    pub helpers: BTreeMap<u32, Interface>,
    pub singles: Singles,
    pub order: Vec<u32>,
    pub plain: BTreeMap<u32, String>,
    pub survey: Option<SurveyLift>,
    pub external: BTreeSet<u32>,
    pub externals_check: Option<String>,
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct SurveyLift {
    pub calls: BTreeMap<u32, BTreeSet<u32>>,
    #[serde(deserialize_with = "crate::binary::cache_strings::map")]
    pub roots: BTreeMap<u32, &'static str>,
}

/// Cache inputs collected while the CLI reads its files. The image and sorted
/// entry set are added at the point where they enter lifting.
pub struct LiftCache {
    directory: PathBuf,
    inputs: RefCell<Sha256>,
}

fn part(hash: &mut Sha256, name: &str, bytes: &[u8]) {
    hash.update((name.len() as u64).to_le_bytes());
    hash.update(name.as_bytes());
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

impl LiftCache {
    pub fn from_env() -> Option<Self> {
        let directory = std::env::var_os("OXIDISE_LIFT_CACHE")?.into();
        Some(Self {
            directory,
            inputs: RefCell::new(Sha256::new()),
        })
    }

    /// Hash the same bytes the input parser sees, including their role.
    pub fn input(&self, name: &str, bytes: &[u8]) {
        part(&mut self.inputs.borrow_mut(), name, bytes);
    }

    pub(super) fn key(
        &self,
        image: &[u8],
        entries: &BTreeSet<u32>,
        binding: Option<&Binding>,
        survey: bool,
    ) -> String {
        let mut hash = self.inputs.borrow().clone();
        part(&mut hash, "source", env!("OXIDISE_LIFT_SOURCE").as_bytes());
        part(&mut hash, "image", image);
        let entries: Vec<_> = entries.iter().flat_map(|id| id.to_le_bytes()).collect();
        part(&mut hash, "entries", &entries);
        let flags = [binding.is_some(), binding.is_some_and(|b| b.all), survey];
        part(&mut hash, "mode", &flags.map(u8::from));
        format!("{:x}", hash.finalize())
    }

    pub(super) fn load(&self, key: &str) -> Option<State> {
        let mut file = BufReader::new(File::open(self.directory.join(key)).ok()?);
        let (stored, state): (String, State) =
            bincode::serde::decode_from_std_read(&mut file, bincode::config::standard()).ok()?;
        if stored != key || file.read(&mut [0]).ok()? != 0 {
            return None;
        }
        eprintln!("lift cache: loaded {key}");
        Some(state)
    }

    pub(super) fn save(&self, key: &str, state: &State) {
        match self.write(key, state) {
            Some(size) => eprintln!(
                "lift cache: wrote {key} ({:.1} MB)",
                size as f64 / 1_000_000.0
            ),
            None => eprintln!("lift cache: miss"),
        }
    }

    fn write(&self, key: &str, state: &State) -> Option<usize> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        fs::create_dir_all(&self.directory).ok()?;
        let (path, file) = loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = self
                .directory
                .join(format!(".{key}.{}.{n}", std::process::id()));
            match OpenOptions::new().create_new(true).write(true).open(&path) {
                Ok(file) => break (path, file),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(_) => return None,
            }
        };
        let mut file = BufWriter::new(file);
        let size = bincode::serde::encode_into_std_write(
            (key, state),
            &mut file,
            bincode::config::standard(),
        )
        .ok();
        let size = size.filter(|_| file.flush().is_ok());
        drop(file);
        if size.is_some() && fs::rename(&path, self.directory.join(key)).is_ok() {
            return size;
        }
        let _ = fs::remove_file(path);
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, Function, Type, Value};

    #[test]
    fn changing_an_input_changes_the_lift_key() {
        let cache = |profile| {
            let cache = LiftCache {
                directory: PathBuf::new(),
                inputs: RefCell::new(Sha256::new()),
            };
            cache.input("profile", profile);
            cache
        };
        let first = cache(b"first");
        let entries = BTreeSet::from([1, 2]);
        let key = first.key(b"image", &entries, None, false);
        assert_ne!(key, first.key(b"other image", &entries, None, false));
        assert_ne!(key, first.key(b"image", &BTreeSet::from([1]), None, false));
        assert_ne!(key, first.key(b"image", &entries, None, true));
        assert_ne!(key, cache(b"second").key(b"image", &entries, None, false));
    }

    #[test]
    fn lift_state_round_trips() {
        let mut state = State::default();
        let function = Function {
            inputs: vec![("word".into(), Type::U32)],
            body: Block::returning(Value::Slot(0)),
        };
        state.batch.functions.insert(1, function.clone());
        state.batch.extra_registers.insert(1, vec!["invented"]);
        state.batch.skipped.insert(2, "invented refusal");
        state.batch.proposals.insert(
            1,
            crate::binary::Proposal {
                contract: None,
                verdict: "invented proposal",
            },
        );
        state.order.push(1);
        state.plain.insert(1, "00000001: ret\n".into());
        state.survey = Some(SurveyLift {
            roots: BTreeMap::from([(1, "invented root")]),
            ..SurveyLift::default()
        });
        let config = bincode::config::standard();
        let before = bincode::serde::encode_to_vec(&state, config).unwrap();
        let (after, length): (State, usize) =
            bincode::serde::decode_from_slice(&before, config).unwrap();
        assert_eq!(length, before.len());
        assert_eq!(after.batch.functions[&1], function);
        assert_eq!(
            bincode::serde::encode_to_vec(&after, config).unwrap(),
            before
        );
    }
}
