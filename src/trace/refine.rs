//! Counterexample-guided search over finite, successful reference traces.
use super::{Engine, Node, Program, Rows, Test, Trace, Value};

#[derive(Debug, PartialEq, Eq)]
pub enum RefineError {
    InvalidExamples,
    Unsupported,
    /// Zero-based index of the first remaining disagreement.
    LimitReached(usize),
}

#[derive(Debug)]
pub struct Refinement {
    pub outcome: Result<Program, RefineError>,
    /// Indices into the challenge set, in the order added to the fit.
    pub counterexamples: Vec<usize>,
}

impl Engine {
    /// Start with the normal search, then try separating paths by their next read.
    /// Retain one counterexample and refit after each disagreement. Scan *all* challenges after each change.
    /// Keep a separate holdout for validation. A zero limit only checks.
    pub fn refine(
        &self,
        examples: &[Trace],
        challenges: &[Trace],
        guided: bool,
        literals: &[u32],
        limit: usize,
    ) -> Refinement {
        let mut counterexamples = Vec::new();
        let mut search = || {
            if examples.is_empty()
                || challenges.is_empty()
                || !examples.iter().chain(challenges).all(Trace::valid)
            {
                return Err(RefineError::InvalidExamples);
            }
            let mut rows: Vec<_> = examples.iter().collect();
            let initial = self.solve_rows(&rows, guided, literals);
            let needs_structure = initial.is_none();
            let rebuild = |rows: &Rows<'_>| {
                if needs_structure {
                    self.structured(rows, 0, guided, literals)
                } else {
                    self.fit(rows, 0, true, guided, Some(literals), true)
                }
                .map(Program)
                .filter(|p| rows.iter().all(|t| p.matches(t)))
            };
            let mut candidate = initial
                .or_else(|| rebuild(&rows))
                .ok_or(RefineError::Unsupported)?;
            loop {
                let Some(i) = challenges.iter().position(|t| !candidate.matches(t)) else {
                    return Ok(candidate);
                };
                if counterexamples.len() == limit {
                    return Err(RefineError::LimitReached(i));
                }
                counterexamples.push(i);
                rows.push(&challenges[i]);
                candidate = rebuild(&rows).ok_or(RefineError::Unsupported)?;
            }
        };
        Refinement {
            outcome: search(),
            counterexamples,
        }
    }
}

// Infer possible decision boundaries from two groups of observed effects.
// A boundary only proposes a split. The solver must still explain every
// returned bit and every read in both groups using available operands.
pub(super) fn guards(
    rows: &Rows<'_>,
    count: usize,
    split: impl Fn(Test) -> Option<Node>,
) -> Option<Node> {
    for i in 0..count {
        for skip_one in [true, false] {
            if let Some(node) = split(Test::PowerOfTwo(i, skip_one)) {
                return Some(node);
            }
        }
    }
    // A branch can change the next read, the result, its low byte or an
    // additive offset. A label with more than two outcomes isn't binary.
    for kind in 0..(3 + count) {
        let label = |t: &Trace| match kind {
            0 => t.reads.get(count - 2).map_or(0, |r| u32::from(r.width)),
            1 => t.output,
            2 => t.output & 255,
            n => t.output.wrapping_sub(t.values()[n - 3]),
        };
        let first = label(rows[0]);
        let Some(second) = rows.iter().map(|t| label(t)).find(|&v| v != first) else {
            continue;
        };
        if !rows.iter().all(|t| {
            let v = label(t);
            v == first || v == second
        }) {
            continue;
        }
        for i in 0..count {
            let mut bounds = [(u32::MAX, 0); 2];
            let mut signed = [(i32::MAX, i32::MIN); 2];
            for t in rows {
                let g = usize::from(label(t) != first);
                let x = t.values()[i];
                bounds[g] = (bounds[g].0.min(x), bounds[g].1.max(x));
                signed[g] = (signed[g].0.min(x as i32), signed[g].1.max(x as i32));
            }
            for g in 0..2 {
                let (lo, hi) = bounds[g];
                let test = if lo == hi {
                    Test::Equal(i, Value::Constant(lo))
                } else if hi < bounds[1 - g].0 {
                    Test::Bound(i, hi + 1, false)
                } else if signed[g].1 < signed[1 - g].0 {
                    Test::Bound(i, (signed[g].1 + 1) as u32, true)
                } else if bounds[1 - g].0 < lo && bounds[1 - g].1 > hi {
                    Test::Narrow(i, u32::MAX, lo, hi)
                } else {
                    continue;
                };
                if let Some(node) = split(test) {
                    return Some(node);
                }
            }
        }
    }
    None
}

// A small constant dispatch is safer to read than interpolating between
// unrelated answers. Only suggest keys explicitly supplied as literals.
pub(super) fn lookup(rows: &Rows<'_>, count: usize, hints: &[u32]) -> Option<Node> {
    use std::collections::BTreeMap;
    let mut frequency = BTreeMap::new();
    for row in rows {
        *frequency.entry(row.output).or_insert(0usize) += 1;
        if frequency.len() > 5 {
            return None;
        }
    }
    let (&default, _) = frequency.iter().find(|&(_, n)| *n > rows.len() / 2)?;
    if frequency.len() < 3 {
        return None;
    }
    'inputs: for i in 0..count {
        let mut cases = BTreeMap::new();
        for row in rows.iter().filter(|row| row.output != default) {
            let key = row.values()[i];
            if !hints.contains(&key) {
                continue 'inputs;
            }
            cases.insert(key, row.output);
            if cases.len() > 4 {
                continue 'inputs;
            }
        }
        if rows
            .iter()
            .all(|row| *cases.get(&row.values()[i]).unwrap_or(&default) == row.output)
        {
            return Some(Node::Lookup(i, cases, default));
        }
    }
    None
}
