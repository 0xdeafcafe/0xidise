use super::{Binding, lifting::Interface, singles::Singles};
use crate::binary::{calls::Batch, regions};
use crate::signatures::Contract;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(test)]
#[path = "../../../build/lift_sources.rs"]
mod lift_sources;

const CHECKSUM_BYTES: usize = 32;
const KEY_BYTES: usize = 64;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct State {
    pub batch: Batch,
    pub closed_objects: BTreeMap<u32, String>,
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
    pub dependencies: Dependencies,
}

/// Call edges before frame recovery and method rewriting can erase them.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Dependencies {
    pub direct: BTreeMap<u32, BTreeSet<u32>>,
    pub virtuals: BTreeMap<u32, BTreeSet<u32>>,
}

impl State {
    fn reachable(&self, entries: &BTreeSet<u32>, virtuals: bool) -> BTreeSet<u32> {
        let mut reached = BTreeSet::new();
        let mut work: Vec<_> = entries.iter().copied().collect();
        while let Some(id) = work.pop() {
            if !self.tree.contains(&id) || !reached.insert(id) {
                continue;
            }
            let direct = self.dependencies.direct.get(&id);
            let methods = self.dependencies.virtuals.get(&id);
            work.extend(direct.into_iter().flatten().copied());
            if virtuals {
                work.extend(methods.into_iter().flatten().copied());
            }
            // Frame recovery can also expose a direct edge. Keep its callee
            // available when relinking the selected bodies.
            if let Some(function) = self.batch.functions.get(&id) {
                work.extend(regions::targets(&function.body).into_iter().filter(|to| {
                    virtuals
                        || !methods.is_some_and(|targets| targets.contains(to))
                        || direct.is_some_and(|targets| targets.contains(to))
                }));
            }
        }
        reached
    }

    pub(super) fn restrict(&mut self, entries: &BTreeSet<u32>) {
        let ordinary = self.reachable(entries, false);
        let selected = self.reachable(entries, true);
        self.extra = selected.difference(&ordinary).copied().collect();
        self.batch.functions.retain(|id, _| selected.contains(id));
        self.batch
            .extra_registers
            .retain(|id, _| selected.contains(id));
        self.shared.retain(|id| selected.contains(id));
        self.blocks.retain(|id| selected.contains(id));
        self.contracts.retain(|id, _| selected.contains(id));
        self.helpers.retain(|id, _| selected.contains(id));
        self.singles.retain(|id, _| selected.contains(id));
        self.order.retain(|id| selected.contains(id));
        if let Some(survey) = &mut self.survey {
            // Keep the discovery graph as evidence of callers outside the
            // selection. Only the requested entries get reported as roots.
            survey.roots.retain(|id, _| entries.contains(id));
        }
        // Keep full-image register readers and failure evidence. A caller
        // omitted from this export can still explain why a result is kept.
        self.tree = selected;
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct SurveyLift {
    pub calls: BTreeMap<u32, BTreeSet<u32>>,
    #[serde(deserialize_with = "crate::binary::cache_strings::map")]
    pub roots: BTreeMap<u32, &'static str>,
}

/// Cache inputs collected while the CLI reads its files. Requested entries
/// describe coverage in the cache file and are independent of its input key.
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

fn entry_key(entries: &BTreeSet<u32>) -> String {
    let mut hash = Sha256::new();
    for entry in entries {
        hash.update(entry.to_le_bytes());
    }
    format!("{:x}", hash.finalize())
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

    pub(super) fn key(&self, image: &[u8], binding: Option<&Binding>, survey: bool) -> String {
        let mut hash = self.inputs.borrow().clone();
        part(&mut hash, "source", env!("OXIDISE_LIFT_SOURCE").as_bytes());
        part(&mut hash, "image", image);
        let flags = [binding.is_some(), binding.is_some_and(|b| b.all), survey];
        part(&mut hash, "mode", &flags.map(u8::from));
        format!("{:x}", hash.finalize())
    }

    pub(super) fn with_declarations(&self, key: &str, specs: &super::finished::Boundaries) -> String {
        let mut hash = Sha256::new();
        part(&mut hash, "lift", key.as_bytes());
        for (&id, spec) in specs {
            part(&mut hash, "entry", &id.to_le_bytes());
            part(&mut hash, "abi", spec.names.join(",").as_bytes());
            part(&mut hash, "signature", spec.signature.as_bytes());
        }
        format!("{:x}", hash.finalize())
    }

    pub(super) fn load(

        &self,
        key: &str,
        entries: &BTreeSet<u32>,
    ) -> Option<(BTreeSet<u32>, State)> {
        let prefix = format!("{key}-");
        let mut candidates = Vec::new();
        for item in fs::read_dir(&self.directory).ok()?.flatten() {
            let name = item.file_name();
            let Some(suffix) = name.to_str().and_then(|name| name.strip_prefix(&prefix)) else {
                continue;
            };
            if suffix.len() != KEY_BYTES || !item.file_type().is_ok_and(|ty| ty.is_file()) {
                continue;
            }
            let path = item.path();
            let Some(covered) = File::open(&path).ok().and_then(|file| {
                let mut file = BufReader::new(file);
                file.seek(SeekFrom::Start(CHECKSUM_BYTES as u64)).ok()?;
                read_coverage(&mut file, key)
            }) else {
                continue;
            };
            if entries.is_subset(&covered) && entry_key(&covered) == suffix {
                candidates.push((covered.len(), path));
            }
        }
        // Prefer the most complete context, with a stable tie break.
        candidates.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (_, path) in candidates {
            let saved = File::open(path)
                .ok()
                .and_then(|file| read_state(&mut BufReader::new(file), key, entries));
            if saved.is_some() {
                eprintln!("lift cache: loaded {key}");
                return saved;
            }
        }
        None
    }

    pub(super) fn save(&self, key: &str, entries: &BTreeSet<u32>, state: &State) {
        match self.write(key, entries, state) {
            Some(size) => eprintln!(
                "lift cache: wrote {key} ({:.1} MB)",
                size as f64 / 1_000_000.0
            ),
            None => eprintln!("lift cache: miss"),
        }
    }

    fn write(&self, key: &str, entries: &BTreeSet<u32>, state: &State) -> Option<u64> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        fs::create_dir_all(&self.directory).ok()?;
        let (path, mut file) = loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = self
                .directory
                .join(format!(".{key}.{}.{n}", std::process::id()));
            match OpenOptions::new()
                .create_new(true)
                .read(true)
                .write(true)
                .open(&path)
            {
                Ok(file) => break (path, file),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(_) => return None,
            }
        };
        let size = write_state(&mut file, key, entries, state);
        drop(file);
        let destination = self.directory.join(format!("{key}-{}", entry_key(entries)));
        if size.is_some() && fs::rename(&path, destination).is_ok() {
            return size;
        }
        let _ = fs::remove_file(path);
        None
    }
}

fn checksum(file: &mut impl Read) -> io::Result<[u8; CHECKSUM_BYTES]> {
    let mut hash = Sha256::new();
    io::copy(file, &mut hash)?;
    Ok(hash.finalize().into())
}

// The checksum covers the entire payload: input key, little-endian coverage
// count and entries, then the bincode state.
fn write_state(
    file: &mut (impl Read + Write + Seek),
    key: &str,
    entries: &BTreeSet<u32>,
    state: &State,
) -> Option<u64> {
    if key.len() != KEY_BYTES {
        return None;
    }
    let count = u32::try_from(entries.len()).ok()?;
    {
        let mut out = BufWriter::new(&mut *file);
        out.write_all(&[0; CHECKSUM_BYTES]).ok()?;
        out.write_all(key.as_bytes()).ok()?;
        out.write_all(&count.to_le_bytes()).ok()?;
        for id in entries {
            out.write_all(&id.to_le_bytes()).ok()?;
        }
        bincode::serde::encode_into_std_write(state, &mut out, bincode::config::standard()).ok()?;
        out.flush().ok()?;
    }
    let size = file.stream_position().ok()?;
    file.seek(SeekFrom::Start(CHECKSUM_BYTES as u64)).ok()?;
    let digest = checksum(file).ok()?;
    file.rewind().ok()?;
    file.write_all(&digest).ok()?;
    file.flush().ok()?;
    Some(size)
}

fn read_coverage(file: &mut impl Read, key: &str) -> Option<BTreeSet<u32>> {
    let mut stored = [0; KEY_BYTES];
    file.read_exact(&mut stored).ok()?;
    if stored.as_slice() != key.as_bytes() {
        return None;
    }
    let mut word = [0; 4];
    file.read_exact(&mut word).ok()?;
    let count = u32::from_le_bytes(word);
    let mut covered = BTreeSet::new();
    for _ in 0..count {
        file.read_exact(&mut word).ok()?;
        let id = u32::from_le_bytes(word);
        if covered.last().is_some_and(|&last| last >= id) {
            return None;
        }
        covered.insert(id);
    }
    Some(covered)
}

fn read_state(
    file: &mut (impl Read + Seek),
    key: &str,
    entries: &BTreeSet<u32>,
) -> Option<(BTreeSet<u32>, State)> {
    let mut expected = [0; CHECKSUM_BYTES];
    file.read_exact(&mut expected).ok()?;
    if checksum(file).ok()? != expected {
        return None;
    }
    file.seek(SeekFrom::Start(CHECKSUM_BYTES as u64)).ok()?;
    let covered = read_coverage(file, key)?;
    if !entries.is_subset(&covered) {
        return None;
    }
    let state = bincode::serde::decode_from_std_read(file, bincode::config::standard()).ok()?;
    (file.read(&mut [0]).ok()? == 0).then_some((covered, state))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, Function, Type, Value};
    use std::io::Cursor;

    const KEY: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            loop {
                let n = NEXT.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir()
                    .join(format!("oxidise-lift-test-{}-{n}", std::process::id()));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("{error}"),
                }
            }
        }

        fn cache(&self) -> LiftCache {
            LiftCache {
                directory: self.0.clone(),
                inputs: RefCell::new(Sha256::new()),
            }
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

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
        let key = first.key(b"image", None, false);
        assert_ne!(key, first.key(b"other image", None, false));
        assert_ne!(key, first.key(b"image", None, true));
        assert_ne!(key, cache(b"second").key(b"image", None, false));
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
        state.closed_objects.insert(1, "InventedVariant".into());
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
        assert_eq!(after.closed_objects, state.closed_objects);
        assert_eq!(
            bincode::serde::encode_to_vec(&after, config).unwrap(),
            before
        );
    }

    #[test]
    fn a_saved_lift_covers_subsets_and_keeps_their_callees() {
        let mut state = State::default();
        let leaf = Function {
            inputs: vec![],
            body: Block::returning(0u32.into()),
        };
        state.batch.functions = (1..=5).map(|id| (id, leaf.clone())).collect();
        state.batch.functions.get_mut(&4).unwrap().body.exit = crate::ir::Exit::TailCall {
            target: 5u32.into(),
            arguments: vec![],
            pointer: None,
        };
        state
            .batch
            .extra_registers
            .insert(2, vec!["kept_by_another_caller"]);
        state
            .batch
            .result_readers
            .insert((2, "kept_by_another_caller"), BTreeSet::from([3]));
        state.batch.external_readers.insert((2, "edx"), 8);
        state.batch.abi_results.insert(
            8,
            crate::binary::calls::ExternalResults {
                locations: "eax".into(),
                writes_edx: false,
                clobbers: vec!["ecx"],
            },
        );
        state.batch.skipped.insert(7, "invented refusal");
        state.tree = (1..=5).collect();
        state.order = vec![5, 4, 2, 1, 3];
        state.dependencies.direct.insert(1, BTreeSet::from([2]));
        state.dependencies.virtuals.insert(2, BTreeSet::from([4]));
        let covered = BTreeSet::from([1, 3, 4, 7]);
        let mut file = Cursor::new(Vec::new());
        write_state(&mut file, KEY, &covered, &state).unwrap();
        file.rewind().unwrap();
        assert!(read_state(&mut file, KEY, &BTreeSet::from([6])).is_none());
        let requested = BTreeSet::from([1, 7]);
        file.rewind().unwrap();
        let (saved, mut state) = read_state(&mut file, KEY, &requested).unwrap();
        assert_eq!(saved, covered);
        state.restrict(&requested);
        assert_eq!(state.tree, BTreeSet::from([1, 2, 4, 5]));
        assert_eq!(state.extra, BTreeSet::from([4, 5]));
        assert_eq!(state.order, [5, 4, 2, 1]);
        assert!(!state.batch.functions.contains_key(&3));
        assert_eq!(state.batch.extra_registers[&2], ["kept_by_another_caller"]);
        assert_eq!(
            state.batch.result_readers[&(2, "kept_by_another_caller")],
            BTreeSet::from([3])
        );
        assert_eq!(state.batch.external_readers[&(2, "edx")], 8);
        assert_eq!(state.batch.abi_results[&8].clobbers, ["ecx"]);
        assert_eq!(state.batch.skipped[&7], "invented refusal");
    }

    #[test]
    fn smaller_saves_coexist_and_corrupt_saves_are_skipped() {
        let scratch = Scratch::new();
        let cache = scratch.cache();
        let full = BTreeSet::from([1, 2, 3]);
        let small = BTreeSet::from([1, 4]);
        let mut state = State::default();
        state.batch.results = "full".into();
        assert!(cache.write(KEY, &full, &state).is_some());
        state.batch.results = "small".into();
        assert!(cache.write(KEY, &small, &state).is_some());
        assert_eq!(
            cache
                .load(KEY, &BTreeSet::from([4]))
                .unwrap()
                .1
                .batch
                .results,
            "small"
        );
        assert_eq!(
            cache
                .load(KEY, &BTreeSet::from([1]))
                .unwrap()
                .1
                .batch
                .results,
            "full"
        );

        let path = scratch.0.join(format!("{KEY}-{}", entry_key(&full)));
        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, bytes).unwrap();
        assert!(cache.load(KEY, &BTreeSet::from([2])).is_none());
        assert_eq!(
            cache
                .load(KEY, &BTreeSet::from([1]))
                .unwrap()
                .1
                .batch
                .results,
            "small"
        );
    }

    #[test]
    fn an_invalid_state_with_a_valid_checksum_is_a_miss() {
        let mut file = Cursor::new(Vec::new());
        write_state(&mut file, KEY, &BTreeSet::new(), &State::default()).unwrap();
        let mut bytes = file.into_inner();
        bytes.truncate(CHECKSUM_BYTES + KEY_BYTES + 4);
        let digest = Sha256::digest(&bytes[CHECKSUM_BYTES..]);
        bytes[..CHECKSUM_BYTES].copy_from_slice(&digest);
        assert!(read_state(&mut Cursor::new(bytes), KEY, &BTreeSet::new()).is_none());
    }

    #[test]
    fn a_failed_rename_removes_the_temporary_file() {
        let scratch = Scratch::new();
        let cache = scratch.cache();
        let entries = BTreeSet::from([1]);
        let destination = scratch.0.join(format!("{KEY}-{}", entry_key(&entries)));
        fs::create_dir(&destination).unwrap();
        assert!(cache.write(KEY, &entries, &State::default()).is_none());
        assert_eq!(fs::read_dir(&scratch.0).unwrap().count(), 1);
        assert!(destination.is_dir());
    }
}
