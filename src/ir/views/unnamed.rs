//! Describe what a field points to when no source gives it a type. The record
//! is named after the field, and gets its shape from the accesses that go
//! through it. Any type with a name is better evidence and takes its place.
use super::{Base, flow::Trace};
use crate::owners::{Shape, Table, Unnamed};
use std::collections::{BTreeMap, BTreeSet};

/// Ends the name of every record described here.
const SUFFIX: &str = "Target";
/// Fields to follow one after another, from the last type with a name.
const DEPTH: usize = 3;
/// Rounds of merging and measuring before what is known has to do.
const ROUNDS: usize = 16;

type Place = (String, u32);

/// The accesses that go through one record.
#[derive(Clone, Default)]
struct Seen {
    parts: BTreeSet<(u32, u32)>,
    /// Offset, step and width of an access that moves by a step.
    steps: BTreeSet<(u32, u32, u32)>,
    accesses: u32,
    functions: BTreeSet<u32>,
}

impl Seen {
    fn shape(&self) -> Result<Shape, &'static str> {
        let Some(step) = self.steps.iter().map(|s| s.1).min() else {
            return Ok(Shape::Record(None));
        };
        let spans = || (self.parts.iter().copied()).chain(self.steps.iter().map(|s| (s.0, s.2)));
        let mut widths: Vec<_> = spans().map(|s| s.1).collect();
        widths.sort_unstable();
        widths.dedup();
        if self.steps.iter().any(|s| !s.1.is_multiple_of(step)) {
            return Err("steps differ");
        }
        if widths == [step] && step <= 8 && spans().all(|s| s.0.is_multiple_of(step)) {
            return Ok(Shape::Row(step));
        }
        // A step of one is only known to be some number of bytes.
        if step < 4 {
            return Err("step not known");
        }
        let fits = |(at, width): (u32, u32)| at.checked_add(width).is_some_and(|end| end <= step);
        if !self.parts.iter().all(|&part| fits(part)) {
            return Err("accesses past one step");
        }
        // A step can start anywhere, but the access must stay in its element.
        if self.steps.iter().any(|&(at, _, w)| at % step + w > step) {
            return Err("access crosses two elements");
        }
        Ok(Shape::Record(Some(step)))
    }

    /// Two records can be one if no access of either cuts one of the other.
    fn agrees(&self, other: &Self) -> bool {
        let end = |s: (u32, u32)| u64::from(s.0) + u64::from(s.1);
        let steps = |s: &Self| s.steps.iter().map(|s| s.1).min();
        let same = match (steps(self), steps(other)) {
            (Some(a), Some(b)) => a == b,
            _ => true,
        };
        same && (self.parts.iter()).all(|&a| {
            (other.parts.iter())
                .all(|&b| a == b || u64::from(a.0) >= end(b) || u64::from(b.0) >= end(a))
        })
    }
}

pub(super) struct Search<'a> {
    known: &'a Table,
    /// The known types and every record found so far.
    pub table: Table,
    /// Each record, with the fields that point to it.
    groups: BTreeMap<String, BTreeSet<Place>>,
    shapes: BTreeMap<String, Shape>,
    seen: BTreeMap<String, Seen>,
    candidates: BTreeMap<String, BTreeSet<String>>,
    /// Pairs that meet and still are not one record.
    apart: BTreeSet<(String, String)>,
    rounds: usize,
}

fn name((record, offset): &Place) -> String {
    match record.as_str() {
        "" => format!("Global{offset:08x}{SUFFIX}"),
        record => format!("{record}{offset:#x}{SUFFIX}"),
    }
}

impl<'a> Search<'a> {
    pub fn new(known: &'a Table) -> Self {
        Self {
            known,
            table: known.clone(),
            groups: BTreeMap::new(),
            shapes: BTreeMap::new(),
            seen: BTreeMap::new(),
            candidates: BTreeMap::new(),
            apart: BTreeSet::new(),
            rounds: 0,
        }
    }

    /// Take what one round shows. Tells whether another can show more.
    pub fn learn(
        &mut self,
        held: &BTreeMap<Base, &String>,
        trace: &Trace,
        accesses: impl Iterator<Item = (u32, Base, u32, u32)>,
    ) -> bool {
        self.seen.clear();
        for (function, base, offset, width) in accesses {
            let moved = trace.strides.get(&base);
            let (ty, at, step) = if let Some((ty, at)) = trace.interior.get(&base) {
                (ty, at.wrapping_add(offset), 0)
            } else if let Some(ty) = held.get(&base) {
                (*ty, offset, 0)
            } else if let Some((ty, at, step)) = moved {
                (ty, at.wrapping_add(offset), *step)
            } else {
                continue;
            };
            if !self.table.unnamed(ty) {
                continue;
            }
            let seen = self.seen.entry(ty.clone()).or_default();
            if step == 0 {
                seen.parts.insert((at, width));
            } else {
                seen.steps.insert((at, step, width));
            }
            seen.accesses += 1;
            seen.functions.insert(function);
        }
        self.candidates.clear();
        self.rounds += 1;
        if self.rounds >= ROUNDS {
            return false;
        }
        let mut changed = self.merge(&trace.meetings);
        for hole in &trace.holes {
            if hole.0.matches(SUFFIX).count() < DEPTH
                && self.table.can_point(&hole.0, hole.1)
                && !self.groups.values().any(|g| g.contains(hole))
            {
                changed |= (self.groups.entry(name(hole)).or_default()).insert(hole.clone());
            }
        }
        // Records that merged have to be seen together first.
        if !changed {
            for (record, seen) in &self.seen {
                // Once it has a size, a step no longer shows.
                if self.shapes.contains_key(record) || seen.steps.is_empty() {
                    continue;
                }
                if let Ok(shape) = seen.shape() {
                    self.shapes.insert(record.clone(), shape);
                    changed = true;
                }
            }
        }
        if changed {
            self.table = self.known.clone();
            for (record, origins) in &self.groups {
                let shape = self.shapes.get(record).copied();
                let shape = shape.unwrap_or(Shape::Record(None));
                self.table.add_unnamed(record, shape, origins);
            }
        }
        changed
    }

    /// Make one record of two that reach the same place.
    fn merge(&mut self, meetings: &BTreeSet<(String, String)>) -> bool {
        let mut into = BTreeMap::<String, String>::new();
        let mut changed = false;
        for (one, other) in meetings {
            let mut pair = [one, other].map(|ty| {
                let mut ty = ty;
                while let Some(next) = into.get(ty) {
                    ty = next;
                }
                ty.clone()
            });
            pair.sort_by_key(|ty| (ty.matches(SUFFIX).count(), ty.clone()));
            let [keep, gone] = pair;
            if keep == gone {
                continue;
            }
            match (self.table.unnamed(&keep), self.table.unnamed(&gone)) {
                (true, true) => {}
                (true, false) => {
                    self.candidates.entry(keep).or_default().insert(gone);
                    continue;
                }
                (false, true) => {
                    self.candidates.entry(gone).or_default().insert(keep);
                    continue;
                }
                (false, false) => continue,
            }
            let [a, b] = [&keep, &gone].map(|ty| self.seen.get(ty).cloned().unwrap_or_default());
            let shapes = [&keep, &gone].map(|ty| self.shapes.get(ty));
            let same = shapes[0].is_none() || shapes[1].is_none() || shapes[0] == shapes[1];
            if !same || !a.agrees(&b) || self.apart.contains(&(keep.clone(), gone.clone())) {
                self.candidates
                    .entry(keep.clone())
                    .or_default()
                    .insert(gone.clone());
                self.apart.insert((keep, gone));
                continue;
            }
            let origins = self.groups.remove(&gone).unwrap_or_default();
            // What it points to is found again behind the record that stays.
            self.groups.retain(|_, places| {
                places.retain(|place| place.0 != gone);
                !places.is_empty()
            });
            self.groups.entry(keep.clone()).or_default().extend(origins);
            // The shape comes from what both show together.
            self.shapes.remove(&keep);
            self.shapes.remove(&gone);
            let seen = self.seen.entry(keep.clone()).or_default();
            seen.parts.extend(b.parts);
            seen.steps.extend(b.steps);
            into.insert(gone, keep);
            changed = true;
        }
        changed
    }

    pub fn report(&self) -> Vec<Unnamed> {
        let mut out: Vec<_> = (self.groups.iter())
            .map(|(name, origins)| {
                let seen = self.seen.get(name).cloned().unwrap_or_default();
                let shape = self
                    .shapes
                    .get(name)
                    .copied()
                    .map_or_else(|| seen.shape(), Ok);
                Unnamed {
                    name: name.clone(),
                    origins: origins.clone(),
                    kind: match shape {
                        Ok(Shape::Row(width)) => format!("[u{}]", width * 8),
                        Ok(Shape::Record(Some(size))) => format!("[record of {size}]"),
                        Ok(Shape::Record(None)) if seen.accesses == 0 => "pointer".into(),
                        Ok(Shape::Record(None)) | Err(_) => "record".into(),
                    },
                    unclear: shape.err(),
                    parts: seen.parts,
                    accesses: seen.accesses,
                    functions: seen.functions,
                    candidates: self.candidates.get(name).cloned().unwrap_or_default(),
                }
            })
            .collect();
        out.sort_by_key(|r| (std::cmp::Reverse(r.accesses), r.name.clone()));
        out
    }
}
