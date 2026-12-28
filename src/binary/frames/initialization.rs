//! Reads that need initialized bytes on entry, and writes made on every exit.
use crate::ir::{Block, Exit, Value};
use std::collections::{BTreeMap, BTreeSet};

type Byte = (usize, i32);

/// Caller-frame bytes and bytes reached through a particular indexed value.
#[derive(Clone, Default)]
struct Written {
    fixed: BTreeSet<Byte>,
    indexed: BTreeSet<Byte>,
}

#[derive(Clone, Copy)]
struct Access {
    base: usize,
    at: i32,
    width: i32,
    by: i32,
    index: Option<usize>,
    write: bool,
}

#[derive(Default)]
pub(in crate::binary) struct Effects {
    cursor: usize,
    accesses: BTreeMap<usize, Vec<Access>>,
}

#[derive(Default)]
pub(in crate::binary) struct Initialization {
    pub reads: BTreeSet<Byte>,
    pub writes: BTreeSet<Byte>,
}

impl Effects {
    pub fn advance(&mut self) {
        self.cursor += 1;
    }

    pub fn access(
        &mut self,
        base: usize,
        at: i32,
        width: i32,
        by: i32,
        index: Option<usize>,
        write: bool,
    ) {
        self.accesses.entry(self.cursor).or_default().push(Access {
            base,
            at,
            width,
            by,
            index,
            write,
        });
    }

    pub fn summarize(&self, body: &Block) -> Initialization {
        if self.accesses.is_empty() {
            return Initialization::default();
        }
        let mut walk = Walk {
            accesses: &self.accesses,
            cursor: 0,
            reads: BTreeSet::new(),
        };
        let ends = walk.block(body, Some(Written::default()));
        Initialization {
            reads: walk.reads,
            writes: ends.returned.unwrap_or_default().fixed,
        }
    }
}

fn meet(a: Option<Written>, b: Option<Written>) -> Option<Written> {
    match (a, b) {
        (Some(mut a), Some(b)) => {
            a.fixed.retain(|byte| b.fixed.contains(byte));
            a.indexed.retain(|byte| b.indexed.contains(byte));
            Some(a)
        }
        (a, b) => a.or(b),
    }
}

#[derive(Default)]
struct Ends {
    yielded: Option<Written>,
    returned: Option<Written>,
}

impl Ends {
    fn meet(self, other: Self) -> Self {
        Self {
            yielded: meet(self.yielded, other.yielded),
            returned: meet(self.returned, other.returned),
        }
    }
}

struct Walk<'a> {
    accesses: &'a BTreeMap<usize, Vec<Access>>,
    cursor: usize,
    reads: BTreeSet<Byte>,
}

impl Walk<'_> {
    fn step(&mut self, written: &mut Option<Written>) {
        if let Some(written) = written
            && let Some(accesses) = self.accesses.get(&self.cursor)
        {
            for &a in accesses {
                let Some(end) = a.at.checked_add(a.width) else {
                    continue;
                };
                let exact = a.at..end;
                if a.write {
                    if let Some(i) = a.index {
                        written.indexed.extend(exact.clone().map(|n| (i, n)));
                    }
                    // A variable offset guarantees only the intersection of its writes.
                    if let Some(first) = a.at.checked_add(a.by) {
                        written.fixed.extend((first..end).map(|n| (a.base, n)));
                    }
                } else if a
                    .index
                    .is_none_or(|i| !exact.clone().all(|n| written.indexed.contains(&(i, n))))
                    && let Some(last) = end.checked_add(a.by)
                {
                    let bytes = (a.at..last).map(|n| (a.base, n));
                    self.reads
                        .extend(bytes.filter(|byte| !written.fixed.contains(byte)));
                }
            }
        }
        self.cursor += 1;
    }

    fn block(&mut self, mut b: &Block, mut written: Option<Written>) -> Ends {
        let mut returned = None;
        loop {
            for _ in &b.ops {
                self.step(&mut written);
            }
            self.step(&mut written);
            match &b.exit {
                Exit::Branch { condition, yes, no }
                | Exit::Join {
                    condition, yes, no, ..
                } => {
                    let (left, right) = match condition {
                        Value::Literal(_, 0) => (None, written),
                        Value::Literal(..) => (written, None),
                        _ => (written.clone(), written),
                    };
                    let arms = self.block(yes, left).meet(self.block(no, right));
                    returned = meet(returned, arms.returned);
                    written = arms.yielded;
                    if let Exit::Join { next, .. } = &b.exit {
                        b = next;
                    } else {
                        return Ends {
                            yielded: written,
                            returned,
                        };
                    }
                }
                Exit::Loop { body, .. } => b = body,
                Exit::Call { next, .. } | Exit::CallMany { next, .. } => b = next,
                Exit::Yield(_) => {
                    return Ends {
                        yielded: written,
                        returned,
                    };
                }
                Exit::Continue(_) => {
                    return Ends {
                        yielded: None,
                        returned,
                    };
                }
                _ => {
                    return Ends {
                        yielded: None,
                        returned: meet(returned, written),
                    };
                }
            }
        }
    }
}
