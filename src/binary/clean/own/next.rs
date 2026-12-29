//! What one walk learns, kept apart from what it was handed.
//!
//! A walk reads what the group knows so far and adds to it. Here it reads
//! through to a base it shares with the walks beside it and keeps only its own
//! changes, with every key it read from the base. Walks that ran beside each
//! other are then applied one by one in the order of their functions: a walk
//! that read nothing an earlier one of them changed found exactly what it
//! would have found after it, so its changes stand as they are. One that did
//! is walked again on top of the others. The result is the same as walking
//! every function after the one before.
use super::{Answer, Known, Link, links};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// A map that reads through to a base and keeps its own changes.
pub(in crate::binary::clean) struct Map<'a, K, V> {
    base: &'a BTreeMap<K, V>,
    /// Entries that this walk has set or removed, or copied to change.
    local: BTreeMap<K, Option<V>>,
    /// Keys read from the base.
    read: RefCell<BTreeSet<K>>,
}

impl<'a, K: Ord + Clone, V: Clone> Map<'a, K, V> {
    fn over(base: &'a BTreeMap<K, V>) -> Self {
        Self {
            base,
            local: BTreeMap::new(),
            read: RefCell::default(),
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        match self.local.get(key) {
            Some(v) => v.as_ref(),
            None => {
                self.read.borrow_mut().insert(key.clone());
                self.base.get(key)
            }
        }
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: K, value: V) {
        self.local.insert(key, Some(value));
    }

    pub fn remove(&mut self, key: &K) {
        self.local.insert(key.clone(), None);
    }

    /// The entry, copied from the base to change.
    fn slot(&mut self, key: K) -> &mut Option<V> {
        let base = self.base;
        let read = &self.read;
        self.local.entry(key).or_insert_with_key(|key| {
            read.borrow_mut().insert(key.clone());
            base.get(key).cloned()
        })
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.slot(key.clone()).as_mut()
    }

    pub fn entry(&mut self, key: K) -> Slot<'_, V> {
        Slot(self.slot(key))
    }
}

/// An entry of a [Map], as from `BTreeMap::entry`.
pub(in crate::binary::clean) struct Slot<'s, V>(&'s mut Option<V>);

impl<'s, V> Slot<'s, V> {
    pub fn or_insert_with(self, f: impl FnOnce() -> V) -> &'s mut V {
        self.0.get_or_insert_with(f)
    }

    pub fn or_insert(self, value: V) -> &'s mut V {
        self.0.get_or_insert(value)
    }

    pub fn or_default(self) -> &'s mut V
    where
        V: Default,
    {
        self.0.get_or_insert_with(V::default)
    }
}

/// A set that reads through to a base and keeps its own changes.
pub(in crate::binary::clean) struct Set<'a, K> {
    base: &'a BTreeSet<K>,
    local: BTreeMap<K, bool>,
    read: RefCell<BTreeSet<K>>,
}

impl<'a, K: Ord + Clone> Set<'a, K> {
    fn over(base: &'a BTreeSet<K>) -> Self {
        Self {
            base,
            local: BTreeMap::new(),
            read: RefCell::default(),
        }
    }

    pub fn contains(&self, key: &K) -> bool {
        match self.local.get(key) {
            Some(&there) => there,
            None => {
                self.read.borrow_mut().insert(key.clone());
                self.base.contains(key)
            }
        }
    }

    pub fn insert(&mut self, key: K) {
        self.local.insert(key, true);
    }

    pub fn remove(&mut self, key: &K) {
        self.local.insert(key.clone(), false);
    }

    pub fn extend(&mut self, keys: impl IntoIterator<Item = K>) {
        for key in keys {
            self.insert(key);
        }
    }
}

/// The changes of one map or set, and the keys it read.
struct Changes<K, V> {
    local: BTreeMap<K, V>,
    read: BTreeSet<K>,
}

impl<K: Ord, V> Changes<K, V> {
    /// Whether it read a key that has changed since its base.
    fn stale(&self, changed: &BTreeSet<K>) -> bool {
        let (small, big) = match self.read.len() < changed.len() {
            true => (&self.read, changed),
            false => (changed, &self.read),
        };
        small.iter().any(|k| big.contains(k))
    }
}

impl<K: Ord + Clone, V> Changes<K, Option<V>> {
    fn apply_map(self, to: &mut BTreeMap<K, V>, changed: &mut BTreeSet<K>) {
        for (k, v) in self.local {
            changed.insert(k.clone());
            match v {
                Some(v) => _ = to.insert(k, v),
                None => _ = to.remove(&k),
            }
        }
    }
}

impl<K: Ord + Clone> Changes<K, bool> {
    fn apply_set(self, to: &mut BTreeSet<K>, changed: &mut BTreeSet<K>) {
        for (k, there) in self.local {
            changed.insert(k.clone());
            match there {
                true => _ = to.insert(k),
                false => _ = to.remove(&k),
            }
        }
    }
}

type Key = (u32, String);
type Field = (String, String);
type Uses = BTreeSet<(Vec<u32>, u32, bool)>;

macro_rules! fields {
    (maps { $($m:ident: $mk:ty => $mv:ty,)* } sets { $($s:ident: $sk:ty,)* }) => {
        /// What a walk has learnt: [Known] as it reads to it.
        pub(in crate::binary::clean) struct Next<'a> {
            $(pub $m: Map<'a, $mk, $mv>,)*
            $(pub $s: Set<'a, $sk>,)*
        }

        /// What a walk changed in [Known], and what it read there.
        pub(in crate::binary::clean) struct Delta {
            $($m: Changes<$mk, Option<$mv>>,)*
            $($s: Changes<$sk, bool>,)*
        }

        /// The keys of [Known] that applied walks have changed.
        #[derive(Default)]
        pub(in crate::binary::clean) struct Changed {
            $($m: BTreeSet<$mk>,)*
            $($s: BTreeSet<$sk>,)*
        }

        impl<'a> Next<'a> {
            pub fn over(base: &'a Known) -> Self {
                Self {
                    $($m: Map::over(&base.$m),)*
                    $($s: Set::over(&base.$s),)*
                }
            }

            pub fn finish(self) -> Delta {
                Delta {
                    $($m: Changes { local: self.$m.local, read: self.$m.read.into_inner() },)*
                    $($s: Changes { local: self.$s.local, read: self.$s.read.into_inner() },)*
                }
            }
        }

        impl Delta {
            /// Whether it read something that has changed since its base.
            pub fn stale(&self, changed: &Changed) -> bool {
                false $(|| self.$m.stale(&changed.$m))* $(|| self.$s.stale(&changed.$s))*
            }

            /// Note what it changes, without changing anything.
            pub fn mark(&self, changed: &mut Changed) {
                $(changed.$m.extend(self.$m.local.keys().cloned());)*
                $(changed.$s.extend(self.$s.local.keys().cloned());)*
            }

            pub fn apply(self, to: &mut Known, changed: &mut Changed) {
                $(self.$m.apply_map(&mut to.$m, &mut changed.$m);)*
                $(self.$s.apply_set(&mut to.$s, &mut changed.$s);)*
            }
        }
    };
}

fields! {
    maps {
        open: Key => Uses,
        inputs: Key => String,
        answers: u32 => Answer,
        roots: u32 => BTreeMap<String, bool>,
        strides: Key => u32,
        links: u32 => BTreeMap<String, Link>,
        relinks: u32 => BTreeSet<links::Changed>,
        behind: u32 => BTreeSet<links::Behind>,
        handed: Key => String,
        untyped: Key => BTreeSet<u32>,
        stubbed: u32 => String,
    }
    sets {
        many: Field,
        wide: u32,
        written: Key,
        followed: Field,
        raised: Key,
        called: u32,
        kept: u32,
        rows: Key,
        guessed: Key,
        based: Key,
        addressed: Key,
    }
}
