//! What one walk learns, kept apart from what it was handed.
//!
//! A walk reads what the group knew before its step (what it was shown) and
//! what was learnt before it, and adds to that. Here many walks start from the
//! same [Known] at once: each reads through to it, notes every key it read,
//! and keeps its own changes. They are then applied one by one in the order of
//! their functions. A walk that read nothing changed by those before it, back
//! to its step for what it was shown and back to itself for what was learnt,
//! found exactly what it would have found walking after them, so its changes
//! stand as they are. One that did is walked again on what it should have
//! seen. The result is the same as walking every function after the one
//! before.
use super::{Answer, Known, Link, links};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, RangeBounds};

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

/// What a walk read of what it was shown, from one map or set.
struct Looks<K> {
    keys: RefCell<BTreeSet<K>>,
    ranges: RefCell<Vec<(Bound<K>, Bound<K>)>>,
    whole: Cell<bool>,
}

impl<K> Default for Looks<K> {
    fn default() -> Self {
        Self {
            keys: RefCell::default(),
            ranges: RefCell::default(),
            whole: Cell::new(false),
        }
    }
}

/// A map of what a walk was shown, which notes what it reads.
pub(in crate::binary::clean) struct ShownMap<'a, K, V> {
    base: &'a BTreeMap<K, V>,
    looks: Looks<K>,
}

impl<'a, K: Ord + Clone, V> ShownMap<'a, K, V> {
    pub fn get(&self, key: &K) -> Option<&'a V> {
        self.looks.keys.borrow_mut().insert(key.clone());
        self.base.get(key)
    }

    pub fn range(
        &self,
        range: impl RangeBounds<K>,
    ) -> std::collections::btree_map::Range<'a, K, V> {
        let bounds = (range.start_bound().cloned(), range.end_bound().cloned());
        self.looks.ranges.borrow_mut().push(bounds.clone());
        self.base.range(bounds)
    }
}

/// A set of what a walk was shown, which notes what it reads.
pub(in crate::binary::clean) struct ShownSet<'a, K> {
    base: &'a BTreeSet<K>,
    looks: Looks<K>,
}

impl<'a, K: Ord + Clone> ShownSet<'a, K> {
    pub fn contains(&self, key: &K) -> bool {
        self.looks.keys.borrow_mut().insert(key.clone());
        self.base.contains(key)
    }

    /// All of it.
    pub fn all(&self) -> &'a BTreeSet<K> {
        self.looks.whole.set(true);
        self.base
    }

    pub fn iter(&self) -> std::collections::btree_set::Iter<'a, K> {
        self.all().iter()
    }
}

/// When each key of one map or set first changed among the walks that ran
/// beside each other, by their place in the round.
struct Since<K> {
    at: BTreeMap<K, usize>,
    first: Option<usize>,
}

impl<K> Default for Since<K> {
    fn default() -> Self {
        Self {
            at: BTreeMap::new(),
            first: None,
        }
    }
}

impl<K: Ord + Clone> Since<K> {
    fn note(&mut self, key: &K, n: usize) {
        if !self.at.contains_key(key) {
            self.at.insert(key.clone(), n);
        }
        self.first.get_or_insert(n);
    }

    /// Whether a key changed before walk `limit`.
    fn before(&self, key: &K, limit: usize) -> bool {
        self.at.get(key).is_some_and(|&n| n < limit)
    }
}

/// The changes of one map or set, the keys it read of what it learnt, and
/// what it read of what it was shown.
struct Changes<K, V> {
    local: BTreeMap<K, V>,
    read: BTreeSet<K>,
    keys: BTreeSet<K>,
    ranges: Vec<(Bound<K>, Bound<K>)>,
    whole: bool,
}

impl<K: Ord + Clone, V> Changes<K, V> {
    fn new(local: BTreeMap<K, V>, read: RefCell<BTreeSet<K>>, looks: &Looks<K>) -> Self {
        Self {
            local,
            read: read.into_inner(),
            keys: looks.keys.take(),
            ranges: looks.ranges.take(),
            whole: looks.whole.get(),
        }
    }

    /// Whether it read what changed before it: before walk `shown` for what
    /// it was shown, and before walk `learnt` for what it learnt.
    fn stale(&self, since: &Since<K>, shown: usize, learnt: usize) -> bool {
        if since.first.is_none_or(|n| n >= shown.max(learnt)) {
            return false;
        }
        self.read.iter().any(|k| since.before(k, learnt))
            || self.keys.iter().any(|k| since.before(k, shown))
            || (self.ranges.iter()).any(|r| since.at.range(r.clone()).any(|(_, &n)| n < shown))
            || self.whole && since.first.is_some_and(|n| n < shown)
    }
}

impl<K: Ord + Clone, V: PartialEq> Changes<K, Option<V>> {
    /// Only what differs counts as changed. What it was goes in `undo`.
    fn apply_map(
        self,
        to: &mut BTreeMap<K, V>,
        since: &mut Since<K>,
        n: usize,
        undo: &mut Vec<(K, Option<V>)>,
    ) {
        for (k, v) in self.local {
            if to.get(&k) == v.as_ref() {
                continue;
            }
            since.note(&k, n);
            let old = match v {
                Some(v) => to.insert(k.clone(), v),
                None => to.remove(&k),
            };
            undo.push((k, old));
        }
    }
}

impl<K: Ord + Clone> Changes<K, bool> {
    fn apply_set(
        self,
        to: &mut BTreeSet<K>,
        since: &mut Since<K>,
        n: usize,
        undo: &mut Vec<(K, bool)>,
    ) {
        for (k, there) in self.local {
            if to.contains(&k) == there {
                continue;
            }
            since.note(&k, n);
            match there {
                true => _ = to.insert(k.clone()),
                false => _ = to.remove(&k),
            }
            undo.push((k, !there));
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

        /// What a walk was shown of [Known], noting what it reads.
        pub(in crate::binary::clean) struct View<'a> {
            $(pub $m: ShownMap<'a, $mk, $mv>,)*
            $(pub $s: ShownSet<'a, $sk>,)*
            pub sure: &'a std::sync::Arc<BTreeSet<Key>>,
        }

        /// What a walk changed in [Known], and what it read there.
        pub(in crate::binary::clean) struct Delta {
            $($m: Changes<$mk, Option<$mv>>,)*
            $($s: Changes<$sk, bool>,)*
        }

        /// When the keys of [Known] changed among walks that ran beside each
        /// other.
        #[derive(Default)]
        pub(in crate::binary::clean) struct Changed {
            $($m: Since<$mk>,)*
            $($s: Since<$sk>,)*
        }

        /// What applied walks changed, as it was before them.
        #[derive(Default)]
        pub(in crate::binary::clean) struct Undo {
            $($m: Vec<($mk, Option<$mv>)>,)*
            $($s: Vec<($sk, bool)>,)*
        }

        impl Undo {
            /// Put back in `known` what it was before the walks applied since
            /// this was made.
            pub fn revert(&self, known: &mut Known) {
                $(for (k, old) in self.$m.iter().rev() {
                    match old {
                        Some(v) => _ = known.$m.insert(k.clone(), v.clone()),
                        None => _ = known.$m.remove(k),
                    }
                })*
                $(for (k, old) in self.$s.iter().rev() {
                    match old {
                        true => _ = known.$s.insert(k.clone()),
                        false => _ = known.$s.remove(k),
                    }
                })*
            }
        }

        impl<'a> Next<'a> {
            pub fn over(base: &'a Known) -> Self {
                Self {
                    $($m: Map::over(&base.$m),)*
                    $($s: Set::over(&base.$s),)*
                }
            }
        }

        impl<'a> View<'a> {
            pub fn of(base: &'a Known) -> Self {
                Self {
                    $($m: ShownMap { base: &base.$m, looks: Looks::default() },)*
                    $($s: ShownSet { base: &base.$s, looks: Looks::default() },)*
                    sure: &base.sure,
                }
            }
        }

        impl Delta {
            pub fn new(next: Next<'_>, view: &View<'_>) -> Self {
                Delta {
                    $($m: Changes::new(next.$m.local, next.$m.read, &view.$m.looks),)*
                    $($s: Changes::new(next.$s.local, next.$s.read, &view.$s.looks),)*
                }
            }

            /// Whether it read what changed before it: before walk `shown`
            /// for what it was shown, and before walk `learnt` for what it
            /// learnt.
            pub fn stale(&self, changed: &Changed, shown: usize, learnt: usize) -> bool {
                false
                    $(|| self.$m.stale(&changed.$m, shown, learnt))*
                    $(|| self.$s.stale(&changed.$s, shown, learnt))*
            }

            /// Apply it as walk `n`, noting in `changed` what differs, and in
            /// `undo` what that was.
            pub fn apply(self, to: &mut Known, changed: &mut Changed, n: usize, undo: &mut Undo) {
                $(self.$m.apply_map(&mut to.$m, &mut changed.$m, n, &mut undo.$m);)*
                $(self.$s.apply_set(&mut to.$s, &mut changed.$s, n, &mut undo.$s);)*
            }
        }
    };
}

fields! {
    maps {
        open: Key => Uses,
        inputs: Key => String,
        answers: u32 => Answer,
        extras: (u32, usize) => Answer,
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

impl Next<'_> {
    /// An indexed lookup belongs to the implementation that proved it.
    /// A declaration has no such lookup. Remove its synthetic parameters,
    /// including handles followed from the selected object. As in relearn,
    /// parents sort before their children because their names prefix them.
    pub fn discard_selections(&mut self, id: u32) {
        let Some(links) = self.links.get_mut(&id) else { return };
        let mut dropped = BTreeSet::new();
        links.retain(|name, link| {
            if link.selection.is_none() && !dropped.contains(&link.root) {
                return true;
            }
            dropped.insert(name.clone());
            let key = (id, name.clone());
            self.inputs.remove(&key);
            self.written.remove(&key);
            false
        });
        if links.is_empty() {
            self.links.remove(&id);
        }
    }

    /// An unsuccessful caller cannot specialize an opaque argument of
    /// a declaration. Keep the read set so the parallel walk can retry.
    pub fn discard_specializations(&mut self, opaque: impl Fn(&Key) -> bool) {
        self.inputs.local.retain(|key, _| !opaque(key));
        self.handed.local.retain(|key, _| !opaque(key));
    }
}

impl View<'_> {
    /// What an input leads to that is a handle: one that no caller gives an
    /// object.
    pub fn hands(&self, key: &Key) -> Option<&String> {
        let object = self.addressed.contains(key) || self.raised.contains(key);
        self.handed.get(key).filter(|_| !object)
    }
}
