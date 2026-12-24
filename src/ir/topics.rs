//! Rank possible module names using string references and call neighbours.
//! The network sees corpus statistics, never a vocabulary of project names.
mod features;
use super::symbols::module_name;
use features::Model;
pub use features::StringIndex;
pub(super) use features::split_case;
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct ModuleHint {
    pub module: String,
    pub score: f32,
    pub functions: usize,
    pub distinct_strings: usize,
    pub linked_neighbour: bool,
}

impl StringIndex {
    /// At most one suggestion per function. Conflicting scores abstain.
    /// No access to memory, code generation or dependency partitioning.
    pub fn suggest_modules(&self) -> BTreeMap<u32, ModuleHint> {
        let bytes = include_bytes!("../../models/topics.bin");
        let mut model = Model::default();
        let mut evidence = features::EvidenceModel::default();
        let offset = bytes.len() - evidence.parameters().count() * 4;
        for (weight, bits) in evidence
            .parameters()
            .zip(bytes[offset..].as_chunks::<4>().0)
        {
            *weight = f32::from_le_bytes(*bits);
        }
        for (weight, bits) in model.parameters().zip(bytes.as_chunks::<4>().0) {
            *weight = f32::from_le_bytes(*bits);
        }
        let mut ranked = BTreeMap::<_, Vec<_>>::new();
        for c in self.candidates() {
            if !module_name(c.token)
                || matches!(
                    c.token,
                    "start"
                        | "post"
                        | "generic"
                        | "close"
                        | "choose"
                        | "deleting"
                        | "application"
                        | "error"
                        | "failed"
                        | "invalid"
                        | "warning"
                        | "debug"
                        | "trace"
                        | "assert"
                        | "assertion"
                        | "unknown"
                        | "missing"
                        | "file"
                        | "line"
                        | "source"
                        | "common"
                        | "unable"
                        | "could"
                        | "cannot"
                        | "null"
                        | "true"
                        | "false"
                )
            {
                continue;
            }
            // Structure filters prose. Only the topic model ranks words
            // within a path or identifier, preserving its ambiguity margin.
            let (_, [prose, structured]) = evidence.forward(&c.evidence());
            if prose > structured {
                continue;
            }
            let (_, [no, yes]) = model.forward(&c.input);
            let score = 1. / (1. + (no - yes).exp());
            ranked.entry(c.id).or_default().push(ModuleHint {
                module: c.token.into(),
                score,
                functions: c.users,
                distinct_strings: c.messages,
                linked_neighbour: c.linked,
            });
        }
        let mut best = BTreeMap::new();
        let mut votes = BTreeMap::new();
        for (id, mut choices) in ranked {
            choices.sort_by(|a, b| b.score.total_cmp(&a.score));
            if choices[0].score >= 0.95
                && choices
                    .get(1)
                    .is_none_or(|b| choices[0].score - b.score >= 0.1)
            {
                let hint = choices.swap_remove(0);
                *votes.entry(hint.module.clone()).or_insert(0) += 1;
                best.insert(id, hint);
            }
        }
        best.retain(|_, hint| votes[&hint.module] >= 2);
        best
    }
}

/// Approximate support for a module among unlabelled functions. The score
/// ranks alternatives. It is not a calibrated probability on a new binary.
#[derive(Debug, Clone)]
pub struct ModuleScore {
    pub module: String,
    pub score: f32,
    /// Distinct original string-bearing functions, regardless of path count.
    pub anchors: Vec<u32>,
    pub direct: usize,
    pub two_hop: usize,
    pub bracketed: bool,
    /// Independent anchors in the same function-pointer table.
    pub callback_table: bool,
}

impl StringIndex {
    /// Rank neighbouring topics separately from direct string evidence.
    /// Hubs never relay a vote. Unambiguous table evidence can fill
    /// a gap only where the call graph and physical order abstain.
    pub fn neighbour_scores(&self) -> BTreeMap<u32, Vec<ModuleScore>> {
        let anchors = self.suggest_modules();
        let seeds = anchors
            .iter()
            .map(|(&id, h)| (id, (h.module.as_str(), h.score)))
            .collect();
        let mut model = features::ContextModel::default();
        let mut direction = features::DirectionModel::default();
        let mut table = features::TableModel::default();
        let bytes = include_bytes!("../../models/topics.bin");
        let bytes = &bytes[Model::default().parameters().count() * 4
            ..bytes.len() - features::EvidenceModel::default().parameters().count() * 4];
        assert_eq!(
            (model.parameters().count()
                + direction.parameters().count()
                + table.parameters().count())
                * 4,
            bytes.len()
        );
        let weights = model
            .parameters()
            .chain(direction.parameters())
            .chain(table.parameters());
        for (weight, bits) in weights.zip(bytes.as_chunks::<4>().0) {
            *weight = f32::from_le_bytes(*bits);
        }
        let mut out = BTreeMap::<_, Vec<_>>::new();
        for c in self.context(&seeds) {
            let (_, [no, yes]) = model.forward(&c.input);
            let mut score = 1. / (1. + (no - yes).exp());
            if let Some(input) = c.direction {
                let (_, [no, yes]) = direction.forward(&input);
                let directional = 1. / (1. + (no - yes).exp());
                // A failed directional hypothesis must not make an
                // unrelated, purely two-hop candidate win by default.
                score = (score + directional.max(score)) * 0.5;
            }
            out.entry(c.id).or_default().push(ModuleScore {
                module: c.token.into(),
                score,
                anchors: c.anchors,
                direct: c.direct,
                two_hop: c.indirect,
                bracketed: c.bracketed,
                callback_table: false,
            });
        }
        for scores in out.values_mut() {
            scores.sort_by(|a, b| b.score.total_cmp(&a.score));
        }
        self.table_candidates(&seeds, |id, anchors, input| {
            let (_, [no, yes]) = table.forward(&input);
            let score = 1. / (1. + (no - yes).exp());
            let token = seeds[&anchors[0]].0;
            if score < 0.9
                || out.get(&id).is_some_and(|ranked| {
                    ModuleScore::supported(ranked).is_some()
                        || ranked
                            .iter()
                            .any(|r| r.module != token && (r.direct > 0 || r.bracketed))
                })
            {
                return;
            }
            out.insert(
                id,
                vec![ModuleScore {
                    module: token.into(),
                    score,
                    anchors: anchors.to_vec(),
                    direct: 0,
                    two_hop: 0,
                    bracketed: false,
                    callback_table: true,
                }],
            );
        });
        out
    }
}

impl ModuleScore {
    /// Keep a clear winner with independent support. Proximity on just one
    /// side, a single string-bearing function or a tie cannot name a module.
    pub fn supported(ranked: &[Self]) -> Option<&Self> {
        let best = ranked.first()?;
        (best.anchors.len() >= 2
            && (best.direct + best.two_hop >= 2 || best.bracketed || best.callback_table)
            && ranked
                .get(1)
                .is_none_or(|other| best.score - other.score >= 0.2))
        .then_some(best)
    }
}

/// Measured recovery of a hidden string token. This proxy cannot establish
/// the historical name or even the purpose of the function.
#[derive(Clone, Copy, Debug, Default)]
pub struct HitRate {
    pub hits: usize,
    pub trials: usize,
}

impl HitRate {
    /// Laplace smoothing avoids claiming certainty on small samples.
    pub fn estimate(self) -> Option<f32> {
        (self.trials > 0).then(|| (self.hits + 1) as f32 / (self.trials + 2) as f32)
    }
}

/// Graph predictions are binned by score. Table votes are checked
/// separately against masked module labels and all masked string tokens.
#[derive(Default, Debug)]
pub struct Calibration {
    bins: [HitRate; 10],
    table_labels: HitRate,
    /// Raw token matches across every masked callback, including those
    /// with diagnostics that never provided an independent module label.
    pub table_tokens: HitRate,
}

fn decile(score: f32) -> usize {
    ((score * 10.) as usize).min(9)
}

impl Calibration {
    /// For tables the target is the withheld direct module suggestion.
    /// For the call graph it is a token in the withheld strings.
    pub fn rate(&self, ranked: &[ModuleScore]) -> Option<HitRate> {
        let best = ModuleScore::supported(ranked)?;
        Some(if best.callback_table {
            self.table_labels
        } else {
            self.bins[decile(best.score)]
        })
    }

    pub fn preferred<'a>(&self, ranked: &'a [ModuleScore]) -> Option<&'a ModuleScore> {
        let rate = self.rate(ranked)?;
        if ranked[0].callback_table && self.table_tokens.estimate()? < 0.5 {
            return None;
        }
        (rate.trials >= 10 && rate.estimate()? >= 0.75).then(|| &ranked[0])
    }
}

impl StringIndex {
    /// Five folds over whole functions. Recompute the vocabulary and scores
    /// inside every fold so the hidden strings cannot become their own anchors.
    pub fn calibrate(&self) -> Calibration {
        let mut result = Calibration::default();
        // These are evaluation targets only. Each fold recomputes its
        // own seeds with all held-out references removed.
        let labels = self.suggest_modules();
        for fold in 0..5 {
            let mut masked = self.clone();
            let held: Vec<_> = self.strings.keys().copied().skip(fold).step_by(5).collect();
            for &id in &held {
                masked.hide(id);
            }
            let scores = masked.neighbour_scores();
            for id in held {
                let Some(best) = scores.get(&id).and_then(|r| ModuleScore::supported(r)) else {
                    continue;
                };
                let matched = self.strings[&id].iter().any(|text| {
                    text.split(|c: char| !c.is_ascii_alphanumeric())
                        .any(|s| s == best.module)
                });
                let rate = if best.callback_table {
                    if let Some(label) = labels.get(&id) {
                        result.table_labels.trials += 1;
                        result.table_labels.hits += usize::from(label.module == best.module);
                    }
                    &mut result.table_tokens
                } else {
                    &mut result.bins[decile(best.score)]
                };
                rate.trials += 1;
                rate.hits += usize::from(matched);
            }
        }
        result
    }
}

impl StringIndex {
    pub(super) fn pairs(&self, keep: impl Fn(u32) -> bool) -> super::islands::features::Pairs {
        use super::islands::features::{Kind, Pairs};
        let mut pairs = Pairs::default();
        let mut callers = BTreeMap::<_, BTreeMap<_, _>>::new();
        let mut callees = BTreeMap::<_, BTreeMap<_, _>>::new();
        for &(from, to) in &self.calls {
            if !self.excluded(from) {
                callers.entry(from).or_default().insert(to, false);
            }
            if !self.excluded(to) {
                callees.entry(to).or_default().insert(from, false);
            }
        }
        let mut strings = BTreeMap::<_, BTreeMap<_, _>>::new();
        for (&id, texts) in &self.strings {
            for text in texts {
                strings.entry(text).or_default().insert(id, false);
            }
        }
        for users in callers.values() {
            pairs.witness(Kind::Caller, users, &keep);
        }
        for users in callees.values() {
            pairs.witness(Kind::Callee, users, &keep);
        }
        for users in strings.values() {
            pairs.witness(Kind::Text, users, &keep);
        }
        for users in self.globals.values() {
            pairs.witness(Kind::Global, users, &keep);
        }
        let unique: std::collections::BTreeSet<_> = self.tables.iter().collect();
        for table in unique {
            let users = table.iter().map(|&id| (id, false)).collect();
            pairs.witness(Kind::Table, &users, &keep);
        }
        pairs
    }
}
