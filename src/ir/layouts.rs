//! Candidate metadata from repeated name pointers in a data section.
//! Never join views, change their widths or infer ownership from proximity.
mod features;
use super::{RecoveredField, Type, symbols};
use features::{Facts, Model};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

#[derive(Clone, Debug)]
pub struct LayoutInference {
    /// Address of the name pointer or first member row in the image.
    pub address: u32,
    /// Synthetic classifier score, not calibrated for any particular image.
    pub score: f32,
    pub owner: Option<String>,
    /// Field names in ascending offset order. Empty without a full match.
    pub fields: Vec<String>,
}

#[derive(Clone)]
struct Candidate {
    address: u32,
    owner: Option<String>,
    fields: Vec<String>,
    facts: Facts,
}

#[derive(Default, Clone)]
pub struct LayoutIndex {
    by_callback: BTreeMap<u32, Vec<Candidate>>,
}

fn identifier(s: &str) -> Option<String> {
    if s.len() > 64 || !s.starts_with(|c: char| c.is_ascii_alphabetic()) {
        return None;
    }
    let mut name = String::new();
    let mut lower = false;
    for c in s.chars() {
        if c == '-' || c == '_' {
            if !name.ends_with('_') {
                name.push('_');
            }
        } else if c.is_ascii_alphanumeric() {
            if lower && c.is_ascii_uppercase() {
                name.push('_');
            }
            name.push(c.to_ascii_lowercase());
        } else {
            return None;
        }
        lower = c.is_ascii_lowercase();
    }
    Some(name)
}

fn score(facts: Facts) -> f32 {
    static MODEL: OnceLock<Model> = OnceLock::new();
    let model = MODEL.get_or_init(|| {
        let mut m = Model::default();
        let data = include_bytes!("../../models/layouts.bin");
        assert_eq!(m.parameters().count() * 4, data.len());
        for (w, bytes) in m.parameters().zip(data.as_chunks::<4>().0) {
            *w = f32::from_le_bytes(*bytes);
        }
        m
    });
    let (_, [no, yes]) = model.forward(&facts.input());
    1. / (1. + (no - yes).exp())
}

impl LayoutInference {
    pub(super) fn type_name(&self) -> Option<String> {
        let mut ty = String::new();
        for word in self.owner.as_ref()?.split('_').filter(|w| !w.is_empty()) {
            ty.push_str(&word[..1].to_ascii_uppercase());
            ty.push_str(&word[1..]);
        }
        Some(ty + "View")
    }
}

impl LayoutIndex {
    /// Scan aligned guest words. Virtual addresses refer to the supplied
    /// strings and discovered entries. Each slice must belong to one section.
    pub fn scan(
        &mut self,
        base: u32,
        words: &[u32],
        entries: &BTreeSet<u32>,
        strings: &BTreeMap<u32, String>,
    ) {
        if words.len() as u64 * 4 + u64::from(base) > 1 << 32 {
            return;
        }
        let names: Vec<_> = words
            .iter()
            .enumerate()
            .filter_map(|(i, w)| Some((i, identifier(strings.get(w)?)?)))
            .collect();
        let mut first = 0;
        while first + 2 < names.len() {
            let stride = names[first + 1].0 - names[first].0;
            if !(2..=128).contains(&stride) || names[first + 2].0 - names[first + 1].0 != stride {
                first += 1;
                continue;
            }
            let mut end = first + 3;
            while end < names.len() && names[end].0 - names[end - 1].0 == stride {
                end += 1;
            }
            let rows = &names[first..end];
            self.registry(base, words, entries, rows, stride);
            self.members(base, words, entries, rows, stride);
            first = end - 1;
        }
    }

    fn registry(
        &mut self,
        base: u32,
        words: &[u32],
        entries: &BTreeSet<u32>,
        rows: &[(usize, String)],
        stride: usize,
    ) {
        let count = rows.iter().map(|(_, n)| n).collect::<BTreeSet<_>>().len();
        if count < 3 {
            return;
        }
        // Require code pointers at corresponding columns of distinct rows.
        let mut columns = vec![0; stride];
        for (i, _) in rows {
            for (col, w) in words[*i..].iter().take(stride).enumerate() {
                if entries.contains(w) {
                    columns[col] += 1;
                }
            }
        }
        let repeated_columns = columns.iter().filter(|&&n| n >= 2).count();
        if repeated_columns == 0 {
            return;
        }
        for (i, name) in rows {
            if !symbols::module_name(name) {
                continue;
            }
            let Some(row) = words.get(*i..i + stride) else {
                continue;
            };
            let callbacks: BTreeSet<_> = row
                .iter()
                .copied()
                .filter(|w| entries.contains(w))
                .collect();
            for &id in &callbacks {
                let repeated = row
                    .iter()
                    .enumerate()
                    .any(|(col, &w)| w == id && columns[col] >= 2);
                // A pointer unique to a column needs an established table of
                // other methods. Do not treat neighbouring data as a method.
                if !repeated && (callbacks.len() < 3 || repeated_columns < 2) {
                    continue;
                }
                self.by_callback.entry(id).or_default().push(Candidate {
                    address: base + *i as u32 * 4,
                    owner: Some(name.clone()),
                    fields: vec![],
                    facts: Facts {
                        rows: count,
                        callbacks: callbacks.len(),
                        repeated_columns,
                        ..Facts::default()
                    },
                });
            }
        }
    }

    fn members(
        &mut self,
        base: u32,
        words: &[u32],
        entries: &BTreeSet<u32>,
        rows: &[(usize, String)],
        stride: usize,
    ) {
        // Detect a column of consecutive byte offsets before a callback list.
        // Look for both full words and packed 16-bit offsets. Multiple adjacent
        // schemas may share a stride, so start at the last zero offset.
        let stop = rows.last().unwrap().0 + stride;
        let Some(tail) = words.get(stop..) else {
            return;
        };
        let callbacks: BTreeSet<_> = tail
            .iter()
            .take(32)
            .take_while(|w| entries.contains(w))
            .copied()
            .collect();
        if callbacks.len() < 2 {
            return;
        }
        let mut starts = BTreeSet::new();
        for column in 1..stride {
            for shift in [0, 16] {
                let Some(last) = rows.last() else { continue };
                let offset = |i: usize| (words[i + column] >> shift) & 0xffff;
                let final_offset = offset(last.0) as usize;
                if final_offset < 8 || !final_offset.is_multiple_of(4) {
                    continue;
                }
                let Some(start) = rows.len().checked_sub(final_offset / 4 + 1) else {
                    continue;
                };
                if rows[start..]
                    .iter()
                    .enumerate()
                    .all(|(j, (i, _))| offset(*i) == 4 * j as u32)
                {
                    starts.insert(start);
                }
            }
        }
        if starts.len() != 1 {
            return;
        }
        let rows = &rows[*starts.first().unwrap()..];
        let mut names = BTreeSet::new();
        if !rows.iter().all(|(_, n)| {
            symbols::local_name(n)
                && !n.starts_with("read_")
                && !n.starts_with("set_")
                && names.insert(n)
        }) {
            return;
        }
        for &id in &callbacks {
            self.by_callback.entry(id).or_default().push(Candidate {
                address: base + rows[0].0 as u32 * 4,
                owner: None,
                fields: rows.iter().map(|(_, n)| n.clone()).collect(),
                facts: Facts {
                    rows: rows.len(),
                    callbacks: callbacks.len(),
                    reflection: true,
                    ..Facts::default()
                },
            });
        }
    }

    pub(super) fn infer(
        &self,
        functions: &BTreeSet<u32>,
        returned: &BTreeSet<u32>,
        fields: &BTreeMap<u32, RecoveredField>,
    ) -> Option<LayoutInference> {
        let mut result: Option<LayoutInference> = None;
        for id in functions {
            let Some(candidates) = self.by_callback.get(id) else {
                continue;
            };
            let [c] = candidates.as_slice() else {
                return None;
            };
            let mut facts = c.facts;
            facts.returned = returned.contains(id);
            facts.fields = fields.len();
            facts.writes = fields.values().filter(|f| f.writes > 0).count();
            if facts.reflection {
                facts.matches = fields
                    .iter()
                    .enumerate()
                    .filter(|(i, (offset, f))| **offset as usize == 4 * i && f.ty == Type::U32)
                    .count();
                if facts.matches != facts.rows || facts.matches != facts.fields {
                    return None;
                }
            }
            let confidence = score(facts);
            if confidence < 0.95 || !facts.returned || facts.writes < 2 {
                continue;
            }
            if result
                .as_ref()
                .is_some_and(|prior| prior.address != c.address)
            {
                return None;
            }
            result = Some(LayoutInference {
                address: c.address,
                score: confidence,
                owner: c.owner.clone(),
                fields: c.fields.clone(),
            });
        }
        result
    }
}
