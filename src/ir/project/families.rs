//! Placement evidence only. A shared role in several callback tables need
//! not mean the callbacks perform the same operation or own the same data.
use crate::ir::{LinkedGraph, StringIndex, symbols};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SLOTS: u32 = 128;
const MAX_FANOUT: usize = 16;
const MAX_WITNESSES: usize = 131_072;

// Require the original string, including any prefix elided in its Rust path.
fn label(index: &StringIndex, id: u32, symbol: &str) -> Option<String> {
    let (module, stem) = symbol.strip_suffix("_label_addr")?.split_once("::")?;
    let mut strings = index.referenced_strings(id);
    let text = strings.next()?;
    if strings.next().is_some() || text.len() > 64 {
        return None;
    }
    let full = text.replace('-', "_");
    (symbols::module_name(&full) && (full == stem || full == format!("{module}_{stem}")))
        .then_some(full)
}

// Prefer the longest common whole-word phrase. A shared prefix AND a
// different shared suffix leave the domain ambiguous.
fn topic<'a>(labels: &BTreeSet<&'a str>) -> Option<&'a str> {
    if labels.len() < 3 {
        return None;
    }
    let first = *labels.first()?;
    let mut prefix = None;
    let mut suffix = None;
    for (i, _) in first.match_indices('_') {
        if labels.iter().all(|s| s.starts_with(&first[..=i])) {
            prefix = Some(&first[..i]);
        }
        if suffix.is_none() && labels.iter().all(|s| s.ends_with(&first[i..])) {
            suffix = Some(&first[i + 1..]);
        }
    }
    let choices: BTreeSet<_> = [prefix, suffix]
        .into_iter()
        .flatten()
        .filter(|s| {
            symbols::module_name(s)
                && s.contains('_')
                && s.split('_')
                    .all(|w| w.bytes().any(|b| b.is_ascii_alphabetic()))
        })
        .collect();
    (choices.len() == 1).then(|| *choices.first().unwrap())
}

pub(super) fn infer(graph: &LinkedGraph, index: &StringIndex) -> BTreeMap<u32, String> {
    let mut seen = BTreeSet::new();
    let mut repeated = BTreeSet::new();
    for (_, id) in index.callback_slots() {
        if !seen.insert(id) {
            repeated.insert(id);
        }
    }
    if seen.is_empty() {
        return BTreeMap::new();
    }
    let mut callers = BTreeMap::<u32, usize>::new();
    for &id in graph.functions.keys() {
        for callee in index.callees(id) {
            *callers.entry(callee).or_default() += 1;
        }
    }

    // Each callback contributes once per distinct callee. Do not remove
    // repeated defaults from the physical layout or bridge a hole in it.
    let mut groups = BTreeMap::<(u32, u32), Vec<(u32, u32)>>::new();
    let mut labels = BTreeMap::new();
    let mut anchor = None;
    let mut next = None;
    let mut budget = MAX_WITNESSES;
    for (slot, id) in index.callback_slots() {
        if next != Some(slot) {
            anchor = None;
        }
        next = slot.checked_add(4);
        let Some(f) = graph.functions.get(&id) else {
            continue;
        };
        let unique = !repeated.contains(&id) && !index.is_excluded(id);
        if f.symbol.ends_with("_label_addr") {
            anchor = None;
            if unique && let Some(text) = label(index, id, &f.symbol) {
                labels.insert(id, text);
                anchor = Some((slot, id));
            }
            continue;
        }
        let Some((base, owner)) = anchor else {
            continue;
        };
        if !unique
            || slot - base > MAX_SLOTS * 4
            || f.symbol != format!("sub_{id:08x}")
            || index.referenced_strings(id).next().is_some()
        {
            continue;
        }
        for callee in index.callees(id) {
            if index.is_excluded(callee) || !(3..=MAX_FANOUT).contains(&callers[&callee]) {
                continue;
            }
            if budget == 0 {
                return BTreeMap::new();
            }
            budget -= 1;
            groups
                .entry((slot - base, callee))
                .or_default()
                .push((owner, id));
        }
    }

    let mut votes = BTreeMap::<u32, BTreeSet<&str>>::new();
    for peers in groups.values() {
        let names = peers
            .iter()
            .map(|(owner, _)| labels[owner].as_str())
            .collect();
        if let Some(name) = topic(&names) {
            for &(_, id) in peers {
                votes.entry(id).or_default().insert(name);
            }
        }
    }
    votes
        .into_iter()
        .filter_map(|(id, names)| {
            (names.len() == 1).then(|| (id, names.first().unwrap().to_string()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Block, Function, RustFunction};

    fn function(symbol: String) -> RustFunction {
        let mut f = Function {
            inputs: vec![],
            body: Block::returning(0u32.into()),
        }
        .compile()
        .unwrap();
        f.symbol = symbol;
        f
    }

    fn sample(names: &[&str]) -> (LinkedGraph, StringIndex) {
        let mut graph = LinkedGraph::default();
        let mut index = StringIndex::default();
        for (i, &text) in names.iter().enumerate() {
            let id = i as u32 + 1;
            let anchor = 100 + id;
            index.reference(anchor, text);
            graph
                .functions
                .insert(anchor, function(format!("labels::{text}_label_addr")));
            graph
                .functions
                .insert(id, function(format!("sub_{id:08x}")));
            // A repeated default still occupies one slot.
            index.callback_table_at(0x1000 * id, &[anchor, 900, id]);
            index.call(id, 500);
        }
        (graph, index)
    }

    const LABELS: [&str; 3] = [
        "red_sensor_array",
        "blue_sensor_array",
        "green_sensor_array",
    ];

    #[test]
    fn whole_word_suffix_or_prefix_with_distinct_anchors() {
        let (mut graph, index) = sample(&LABELS);
        graph.functions.get_mut(&101).unwrap().symbol = "red::sensor_array_label_addr".into();
        assert_eq!(
            infer(&graph, &index),
            BTreeMap::from([
                (1, "sensor_array".into()),
                (2, "sensor_array".into()),
                (3, "sensor_array".into()),
            ])
        );
        let (graph, index) = sample(&["data_stream_open", "data_stream_read", "data_stream_close"]);
        assert_eq!(infer(&graph, &index)[&3], "data_stream");
        let (graph, index) = sample(&["red_sensor_array", "blue_sensor_array", "red_sensor_array"]);
        assert!(infer(&graph, &index).is_empty());
    }

    #[test]
    fn repeated_excluded_or_conflicting_slots_cannot_supply_votes() {
        let (mut graph, index) = sample(&LABELS);
        for id in [1, 101, 500] {
            let mut excluded = index.clone();
            excluded.exclude_from_grouping(id);
            assert!(infer(&graph, &excluded).is_empty());
        }
        for id in [1, 101] {
            let mut repeated = index.clone();
            repeated.callback_table_at(0x5000, &[id]);
            assert!(infer(&graph, &repeated).is_empty());
        }
        let mut gap = index.clone();
        gap.callback_table_at(0x1004, &[999]);
        assert!(infer(&graph, &gap).is_empty());
        graph.functions.get_mut(&1).unwrap().symbol = "explicit::read".into();
        assert!(infer(&graph, &index).is_empty());
    }

    #[test]
    fn unrelated_offsets_and_ubiquitous_helpers_abstain() {
        let (mut graph, mut index) = sample(&LABELS);
        graph.functions.insert(4, function("sub_00000004".into()));
        graph.functions.insert(
            104,
            function("labels::white_sensor_array_label_addr".into()),
        );
        index.reference(104, "white_sensor_array");
        index.callback_table_at(0x4000, &[104, 4]);
        index.call(4, 500);
        assert!(!infer(&graph, &index).contains_key(&4));
        for id in 10..10 + MAX_FANOUT as u32 {
            graph
                .functions
                .insert(id, function(format!("sub_{id:08x}")));
            index.call(id, 500);
        }
        assert!(infer(&graph, &index).is_empty());
    }

    #[test]
    fn distant_slots_and_competing_phrases_abstain() {
        let (graph, old) = sample(&LABELS);
        let mut index = StringIndex::default();
        for id in 1..=3 {
            let anchor = id + 100;
            index.reference(anchor, old.referenced_strings(anchor).next().unwrap());
            index.call(id, 500);
            let mut slots = vec![900; MAX_SLOTS as usize + 1];
            slots[0] = anchor;
            slots.push(id);
            index.callback_table_at(0x1000 * id, &slots);
        }
        assert!(infer(&graph, &index).is_empty());
        let (graph, index) = sample(&[
            "buffer_pool_red_slot_count",
            "buffer_pool_blue_slot_count",
            "buffer_pool_green_slot_count",
        ]);
        assert!(infer(&graph, &index).is_empty());
    }

    #[test]
    fn two_independently_supported_domains_veto_each_other() {
        let (graph, mut index) = sample(&[
            "audio_frame_fast_file_index",
            "audio_frame_left",
            "audio_frame_right",
            "left_file_index",
            "right_file_index",
        ]);
        for id in [1, 2, 3] {
            index.call(id, 501);
        }
        for id in [1, 4, 5] {
            index.call(id, 502);
        }
        let hints = infer(&graph, &index);
        assert!(!hints.contains_key(&1));
        assert_eq!(hints[&2], "audio_frame");
        assert_eq!(hints[&4], "file_index");
    }
}
