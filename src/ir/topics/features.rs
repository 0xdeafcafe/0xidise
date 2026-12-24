use std::collections::{BTreeMap, BTreeSet};

pub type Model = crate::mlp::Mlp<8, 2, 12>;
pub type EvidenceModel = crate::mlp::Mlp<16, 2, 12>;
pub type TableModel = crate::mlp::Mlp<5, 2, 8>;

/// Keep identifier boundaries before folding case. In `HTTPServer` the
/// last capital starts a new word. Preserve punctuation for path features.
pub(crate) fn split_case(text: &str) -> String {
    let mut result = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    let mut previous = ' ';
    while let Some(c) = chars.next() {
        if c.is_ascii_uppercase()
            && (previous.is_ascii_lowercase()
                || (previous.is_ascii_uppercase()
                    && chars.peek().is_some_and(char::is_ascii_lowercase)))
        {
            result.push('_');
        }
        result.push(c.to_ascii_lowercase());
        previous = c;
    }
    result
}

/// String cross-references and direct calls from any adapter. Each function
/// contributes at most one vote per distinct string, regardless of site count.
#[derive(Default, Clone)]
pub struct StringIndex {
    order: Vec<u32>,
    pub(super) strings: BTreeMap<u32, BTreeSet<String>>,
    neighbours: BTreeMap<u32, BTreeSet<u32>>,
    pub(super) calls: BTreeSet<(u32, u32)>,
    pub(super) tables: Vec<Vec<u32>>,
    // Keep repeated targets and the original spacing independently of the
    // topic model's sorted, distinct callback sets. None records a conflict.
    slots: std::sync::Arc<BTreeMap<u32, Option<u32>>>,
    pub(super) globals: std::sync::Arc<BTreeMap<u32, BTreeMap<u32, bool>>>,
    reads: std::sync::Arc<BTreeSet<(u32, u32)>>,
    excluded: BTreeSet<u32>,
}

#[derive(Default)]
struct Term<'a> {
    users: BTreeSet<u32>,
    messages: BTreeSet<&'a str>,
    sites: usize,
    leading: usize,
    path: usize,
    structure: Structure,
}

// Describe how a term is used. The network never sees the word itself.
#[derive(Default)]
struct Structure {
    counts: [usize; 8],
    observations: usize,
}

impl Structure {
    fn observe(&mut self, message: &str, token: &str) {
        // token is a subslice from split(), so positions are byte boundaries.
        let at = token.as_ptr() as usize - message.as_ptr() as usize;
        let before = &message[..at];
        let after = &message[at + token.len()..];
        let path = ['/', '\\'];
        let separator = ['_', '-', '.', ':'];
        let cues = [
            before.ends_with(separator),
            after.starts_with(separator) && !after.starts_with(". ") && after != ".",
            before.ends_with(path) || after.starts_with(path),
            (before.ends_with('[') && after.starts_with(']'))
                || (before.ends_with('<') && after.starts_with('>')),
            before.trim().is_empty() && after.trim().is_empty(),
            message.contains(char::is_whitespace),
            before.ends_with('\'') || after.starts_with('\''),
            before.is_empty()
                && after
                    .split_once(':')
                    .is_some_and(|(_, fields)| fields.contains('%')),
        ];
        self.observations += 1;
        for (sum, cue) in self.counts.iter_mut().zip(cues) {
            *sum += usize::from(cue);
        }
    }

    fn rates(&self) -> [f32; 8] {
        self.counts.map(|n| n as f32 / self.observations as f32)
    }
}

pub struct Candidate<'a> {
    pub id: u32,
    pub token: &'a str,
    pub users: usize,
    pub messages: usize,
    pub linked: bool,
    pub input: [f32; 8],
    local: [f32; 8],
    corpus: [f32; 8],
}

impl Candidate<'_> {
    pub fn evidence(&self) -> [f32; 16] {
        let mut features = [0.; 16];
        features[..8].copy_from_slice(&self.local);
        features[8..].copy_from_slice(&self.corpus);
        features
    }
}

impl StringIndex {
    pub fn reference(&mut self, function: u32, text: &str) {
        if (4..=1024).contains(&text.len()) {
            self.strings
                .entry(function)
                .or_default()
                .insert(split_case(text));
        }
    }

    /// Uncertain function boundaries still count towards fanout but cannot
    /// establish a learned group or supply a shared call witness.
    pub fn exclude_from_grouping(&mut self, id: u32) {
        self.excluded.insert(id);
    }

    pub(crate) fn excluded(&self, id: u32) -> bool {
        self.excluded.contains(&id)
    }

    /// True for a candidate that must not establish a structural relationship.
    pub fn is_excluded(&self, id: u32) -> bool {
        self.excluded(id)
    }

    /// Normalised, deduplicated strings referenced directly by this entry.
    pub fn referenced_strings(&self, id: u32) -> impl Iterator<Item = &str> + '_ {
        self.strings
            .get(&id)
            .into_iter()
            .flatten()
            .map(String::as_str)
    }

    /// Distinct direct callees, excluding self calls and incoming edges.
    pub fn callees(&self, id: u32) -> impl Iterator<Item = u32> + '_ {
        self.calls
            .range((id, 0)..=(id, u32::MAX))
            .map(|&(_, target)| target)
    }

    /// Fixed addresses read but never written by this entry. Other functions
    /// can still write them, so this is not a guarantee of immutable storage.
    pub fn read_globals(&self, id: u32) -> impl Iterator<Item = u32> + '_ {
        self.reads
            .range((id, 0)..=(id, u32::MAX))
            .map(|&(_, address)| address)
    }

    /// All observed users, including skipped and ambiguous entries. A write
    /// subsumes any read by the same function at that address.
    pub(crate) fn global_users(&self) -> impl Iterator<Item = (u32, &BTreeMap<u32, bool>)> {
        self.globals
            .iter()
            .map(|(&address, users)| (address, users))
    }

    /// One vote per function at a fixed data address. A write subsumes a read.
    pub fn global_access(&mut self, function: u32, address: u32, write: bool) {
        let writes = std::sync::Arc::make_mut(&mut self.globals)
            .entry(address)
            .or_default()
            .entry(function)
            .or_default();
        *writes |= write;
        // Reverse lookup avoids rescanning every global for each callback.
        let reads = std::sync::Arc::make_mut(&mut self.reads);
        if *writes {
            reads.remove(&(function, address));
        } else {
            reads.insert((function, address));
        }
    }

    pub fn call(&mut self, caller: u32, callee: u32) {
        if caller != callee {
            self.calls.insert((caller, callee));
            self.neighbours.entry(caller).or_default().insert(callee);
            self.neighbours.entry(callee).or_default().insert(caller);
        }
    }

    pub(crate) fn candidates(&self) -> Vec<Candidate<'_>> {
        let mut terms = BTreeMap::<&str, Term>::new();
        let mut local = BTreeMap::<(u32, &str), Structure>::new();
        for (&id, messages) in &self.strings {
            for message in messages {
                let mut seen = BTreeSet::new();
                let path = message.contains(['/', '\\']);
                for (i, t) in message
                    .split(|c: char| !c.is_ascii_alphanumeric())
                    .filter(|t| !t.is_empty())
                    .enumerate()
                {
                    if !(4..=32).contains(&t.len())
                        || !t.bytes().all(|c| c.is_ascii_lowercase())
                        || !seen.insert(t)
                    {
                        continue;
                    }
                    let term = terms.entry(t).or_default();
                    if term.users.insert(id) {
                        term.sites += messages.len();
                    }
                    term.messages.insert(message);
                    term.leading += usize::from(i == 0);
                    term.path += usize::from(path);
                    term.structure.observe(message, t);
                    local.entry((id, t)).or_default().observe(message, t);
                }
            }
        }
        let mut out = Vec::new();
        for ((id, token), usage) in local {
            let term = &terms[token];
            let users = term.users.len();
            let messages = term.messages.len();
            if users < 2 || messages < 2 {
                continue;
            }
            let linked = self
                .neighbours
                .get(&id)
                .is_some_and(|peers| !peers.is_disjoint(&term.users));
            let sites = term.sites;
            let input = [
                users.min(5) as f32 / 5.,
                users as f32 / self.strings.len() as f32,
                messages.min(5) as f32 / 5.,
                usage.observations as f32 / self.strings[&id].len() as f32,
                term.leading as f32 / sites as f32,
                term.path as f32 / sites as f32,
                f32::from(linked),
                messages as f32 / sites as f32,
            ];
            out.push(Candidate {
                id,
                token,
                users,
                messages,
                linked,
                input,
                local: usage.rates(),
                corpus: term.structure.rates(),
            });
        }
        out
    }
}

pub type ContextModel = crate::mlp::Mlp<9, 2, 12>;
pub type DirectionModel = crate::mlp::Mlp<6, 2, 8>;

/// Relative positions in the function order. Addresses, pointer values
/// and the spelling of the candidate never reach the network.
pub(crate) fn table_input(rank: usize, members: &[usize], anchors: &[usize]) -> [f32; 5] {
    let nearest = anchors.iter().map(|a| rank.abs_diff(*a)).min().unwrap();
    let neighbours = |radius| {
        members
            .iter()
            .filter(|&&m| m != rank && rank.abs_diff(m) <= radius)
            .count()
    };
    [
        nearest.min(32) as f32 / 32.,
        neighbours(4) as f32 / 8.,
        neighbours(16) as f32 / 32.,
        f32::from(anchors.iter().any(|a| *a < rank) && anchors.iter().any(|a| *a > rank)),
        anchors.len().min(8) as f32 / 8.,
    ]
}

pub struct Neighbour<'a> {
    pub id: u32,
    pub token: &'a str,
    pub anchors: Vec<u32>,
    pub direct: usize,
    pub indirect: usize,
    pub bracketed: bool,
    pub input: [f32; 9],
    pub direction: Option<[f32; 6]>,
}

impl StringIndex {
    /// Optional physical order of *all* functions, including unlabelled ones.
    pub fn function_order(&mut self, order: impl IntoIterator<Item = u32>) {
        self.order = order.into_iter().collect();
    }

    /// Record a contiguous function-pointer table for topic ranking, where
    /// repeated slots represent one callback. Use `callback_table_at` when
    /// the slot addresses are available.
    pub fn callback_table(&mut self, entries: &[u32]) {
        if (3..=128).contains(&entries.len()) {
            let mut ids = entries.to_vec();
            ids.sort_unstable();
            ids.dedup();
            if ids.len() >= 3 {
                self.tables.push(ids);
            }
        }
    }

    /// Supply the first slot's guest address and the targets in data order.
    /// Slots are four bytes wide. Reject runs that wrap the address space.
    /// Topic ranking still uses the original table length and distinct IDs.
    pub fn callback_table_at(&mut self, base: u32, entries: &[u32]) {
        if entries.len() as u64 > ((1u64 << 32) - u64::from(base)) / 4 {
            return;
        }
        self.callback_table(entries);
        let slots = std::sync::Arc::make_mut(&mut self.slots);
        for (i, &target) in entries.iter().enumerate() {
            let address = base + 4 * i as u32;
            let known = slots.entry(address).or_insert(Some(target));
            if *known != Some(target) {
                *known = None;
            }
        }
    }

    /// Unambiguous (data address, target) pairs in address order. Repeated
    /// targets remain distinct. Gaps are significant, even within a section.
    pub fn callback_slots(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.slots
            .iter()
            .filter_map(|(&address, &target)| target.map(|value| (address, value)))
    }

    pub(super) fn table_candidates(
        &self,
        seeds: &BTreeMap<u32, (&str, f32)>,
        mut visit: impl FnMut(u32, &[u32], [f32; 5]),
    ) {
        if self.tables.is_empty() || self.order.is_empty() {
            return;
        }
        let ranks: BTreeMap<_, _> = self
            .order
            .iter()
            .enumerate()
            .map(|(i, &id)| (id, i))
            .collect();
        let mut seen = BTreeSet::new();
        let shared: BTreeSet<_> = self
            .tables
            .iter()
            .flatten()
            .copied()
            .filter(|id| !seen.insert(*id))
            .collect();
        for table in &self.tables {
            let mut anchors: Vec<_> = table
                .iter()
                .copied()
                .filter(|id| seeds.contains_key(id))
                .collect();
            if anchors.len() < 2 || anchors.iter().any(|id| seeds[id].0 != seeds[&anchors[0]].0) {
                continue;
            }
            // Copied slots across tables are often defaults. Neither
            // propagate from them nor rely on two identical messages.
            anchors.retain(|id| !shared.contains(id));
            if anchors.len() < 2
                || anchors
                    .iter()
                    .all(|id| self.strings[id] == self.strings[&anchors[0]])
            {
                continue;
            }
            let Some(members) = table
                .iter()
                .map(|id| ranks.get(id).copied())
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let labelled: Vec<_> = anchors.iter().map(|id| ranks[id]).collect();
            for &id in table {
                if self.strings.contains_key(&id)
                    || shared.contains(&id)
                    || !labelled.iter().any(|&a| ranks[&id].abs_diff(a) <= 16)
                    || self.neighbours.get(&id).is_some_and(|n| n.len() > 32)
                {
                    continue;
                }
                visit(id, &anchors, table_input(ranks[&id], &members, &labelled));
            }
        }
    }

    /// Mask all references on an entry for held-out evaluation.
    pub fn hide(&mut self, entry: u32) {
        self.strings.remove(&entry);
    }

    // A generic diagnostic can be the only reference in an otherwise
    // unlabelled function. Require the exact message in three independently
    // named modules. A single additional local string still vetoes inference.
    fn shared_only(&self, seeds: &BTreeMap<u32, (&str, f32)>) -> BTreeSet<u32> {
        let mut sources = BTreeMap::<&str, BTreeSet<&str>>::new();
        for (&id, &(module, _)) in seeds {
            if let Some(messages) = self.strings.get(&id) {
                for message in messages {
                    sources.entry(message).or_default().insert(module);
                }
            }
        }
        self.strings
            .iter()
            .filter(|(id, messages)| {
                !seeds.contains_key(*id)
                    && messages
                        .iter()
                        .all(|message| sources.get(message.as_str()).is_some_and(|s| s.len() >= 3))
            })
            .map(|(&id, _)| id)
            .collect()
    }

    // Expand once from original anchors. A prediction never votes for another.
    pub(crate) fn context<'a>(&self, seeds: &BTreeMap<u32, (&'a str, f32)>) -> Vec<Neighbour<'a>> {
        let shared_only = self.shared_only(seeds);
        let ranks: BTreeMap<_, _> = self
            .order
            .iter()
            .enumerate()
            .map(|(i, &id)| (id, i))
            .collect();
        let mut votes = BTreeMap::<u32, BTreeMap<u32, u8>>::new();
        for &seed in seeds.keys() {
            let mut add = |id, kind| {
                if !seeds.contains_key(&id)
                    && (!self.strings.contains_key(&id) || shared_only.contains(&id))
                {
                    let level = votes.entry(id).or_default().entry(seed).or_insert(kind);
                    *level = kind.min(*level);
                }
            };
            if let Some(peers) = self.neighbours.get(&seed).filter(|p| p.len() <= 32) {
                for &p in peers {
                    add(p, 0);
                    if let Some(others) = self.neighbours.get(&p).filter(|o| o.len() <= 12) {
                        for &other in others {
                            add(other, 1);
                        }
                    }
                }
            }
            if let Some(&i) = ranks.get(&seed) {
                for &id in self.order.iter().take(i + 5).skip(i.saturating_sub(4)) {
                    add(id, 2);
                }
            }
        }
        let mut out = Vec::new();
        for (id, near) in votes {
            let mut topics = BTreeMap::<_, Vec<_>>::new();
            let mut callers = 0;
            let mut callees = 0;
            let mut direct_count = 0usize;
            let mut direct_topics = BTreeSet::new();
            for &seed in near.keys() {
                topics.entry(seeds[&seed].0).or_default().push(seed);
                if near[&seed] == 0 {
                    direct_count += 1;
                    direct_topics.insert(seeds[&seed].0);
                    callers += usize::from(self.calls.contains(&(seed, id)));
                    callees += usize::from(self.calls.contains(&(id, seed)));
                }
            }
            // Only compare directions where direct anchors disagree. A
            // reciprocal edge still contributes just one independent anchor.
            let competing = direct_topics.len() > 1;
            for (token, anchors) in topics {
                let direct = anchors.iter().filter(|s| near[s] == 0).count();
                let indirect = anchors.iter().filter(|s| near[s] == 1).count();
                let direction = (competing && direct >= 2).then(|| {
                    let mut incoming = 0usize;
                    let mut outgoing = 0usize;
                    for &seed in &anchors {
                        if near[&seed] == 0 {
                            incoming += usize::from(self.calls.contains(&(seed, id)));
                            outgoing += usize::from(self.calls.contains(&(id, seed)));
                        }
                    }
                    [
                        incoming.min(3) as f32 / 3.,
                        outgoing.min(3) as f32 / 3.,
                        incoming as f32 / callers.max(1) as f32,
                        outgoing as f32 / callees.max(1) as f32,
                        direct.min(4) as f32 / 4.,
                        direct as f32 / direct_count as f32,
                    ]
                });
                let mut left = false;
                let mut right = false;
                let mut adjacent = 0;
                let mut strength = 0.;
                for seed in &anchors {
                    strength += seeds[seed].1;
                    if let (Some(a), Some(b)) = (ranks.get(&id), ranks.get(seed))
                        && a.abs_diff(*b) <= 4
                    {
                        left |= a > b;
                        right |= a < b;
                        adjacent += 1;
                    }
                }
                let bracketed = left && right;
                let n = anchors.len() as f32;
                let degree = self.neighbours.get(&id).map_or(0, BTreeSet::len);
                let input = [
                    direct.min(3) as f32 / 3.,
                    indirect.min(3) as f32 / 3.,
                    adjacent as f32 / 8.,
                    f32::from(bracketed),
                    n / near.len() as f32,
                    strength / n,
                    degree.min(16) as f32 / 16.,
                    direct as f32 / degree.max(1) as f32,
                    n.min(5.) / 5.,
                ];
                out.push(Neighbour {
                    id,
                    token,
                    anchors,
                    direct,
                    indirect,
                    bracketed,
                    input,
                    direction,
                });
            }
        }
        out
    }
}
