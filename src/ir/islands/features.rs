//! Shared by the offline trainer and the workspace partitioner. A witness
//! is one distinct caller, callee, callback table, string or global, not
//! one instruction. Addresses identify nodes but never enter the network.
use std::collections::BTreeMap;

pub type Model = crate::mlp::Mlp<12, 2, 12>;
pub const MIN_SCORE: f32 = 0.95;
pub const MAX_USERS: usize = 16;

#[derive(Clone, Copy)]
pub enum Kind {
    Caller,
    Callee,
    Table,
    Text,
    Global,
}

#[derive(Default)]
pub struct Evidence {
    counts: [usize; 5],
    writers: usize,
    exchange: usize,
    rare: usize,
    users: usize,
}

impl Evidence {
    pub fn input(&self) -> [f32; 12] {
        let n = self.counts.iter().sum::<usize>() as f32;
        let [a, b, c, d, e] = self.counts.map(|x| x.min(4) as f32 / 4.);
        [
            a,
            b,
            c,
            d,
            e,
            self.writers as f32 / n,
            self.exchange as f32 / n,
            self.rare as f32 / n,
            self.users as f32 / (MAX_USERS as f32 * n),
            self.counts.iter().filter(|&&x| x > 0).count() as f32 / 5.,
            n.min(6.) / 6.,
            f32::from(self.counts[4] > 0 && self.writers == 0),
        ]
    }

    pub fn eligible(&self) -> bool {
        // A shared constant pool or repeated callback roster alone is weak.
        let [callers, callees, tables, text, globals] = self.counts();
        callers + callees + tables.min(1) + text + globals >= 2
            && (callers + callees + tables + text + self.writers > 0)
    }

    pub fn counts(&self) -> [usize; 5] {
        self.counts
    }
}

#[derive(Default)]
pub struct Pairs {
    pub links: BTreeMap<(u32, u32), Evidence>,
    pub overflow: bool,
}

impl Pairs {
    /// Count fanout before filtering to emitted entries. A ubiquitous
    /// helper must not look rare just because its other users failed.
    pub fn witness(&mut self, kind: Kind, users: &BTreeMap<u32, bool>, keep: impl Fn(u32) -> bool) {
        let n = users.len();
        if self.overflow || !(2..=MAX_USERS).contains(&n) {
            return;
        }
        for (&a, &wa) in users {
            if !keep(a) {
                continue;
            }
            for (&b, &wb) in users.range(..a) {
                if !keep(b) {
                    continue;
                }
                // Discard the whole partial result on overflow. Address
                // order must not decide which functions can be grouped.
                if self.links.len() >= 131_072 && !self.links.contains_key(&(b, a)) {
                    self.links.clear();
                    self.overflow = true;
                    return;
                }
                let e = self.links.entry((b, a)).or_default();
                e.counts[kind as usize] += 1;
                e.rare += usize::from(n <= 4);
                e.users += n;
                if matches!(kind, Kind::Global) {
                    e.writers += usize::from(wa || wb);
                    e.exchange += usize::from(wa != wb);
                }
            }
        }
    }
}

pub fn score(model: &Model, x: &[f32; 12]) -> f32 {
    let (_, [no, yes]) = model.forward(x);
    1. / (1. + (no - yes).exp())
}
