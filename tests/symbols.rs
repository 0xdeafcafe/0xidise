mod common;
use oxidise::ir::{
    Binary::*, Block, Exit, Function, Linker, Op, Record, StringIndex, Symbols, Type::*,
    Value::Slot,
};

#[test]
fn unfamiliar_terms_cluster_across_calls_and_ignore_shared_noise() {
    let mut index = StringIndex::default();
    for (i, s) in [
        "glacier/open.dat",
        "glacier/close.dat",
        "beacon/init.dat",
        "beacon/tick.dat",
        "ledger/new.dat",
        "ledger/free.dat",
    ]
    .iter()
    .enumerate()
    {
        index.reference(i as u32, s);
        index.reference(i as u32, "ERROR: runtime failure");
    }
    for i in [0, 2, 4] {
        index.call(i, i + 1);
    }
    let hints = index.suggest_modules();
    assert_eq!(hints.len(), 6, "{hints:?}");
    assert_eq!(hints[&0].module, "glacier");
    assert_eq!(hints[&1].distinct_strings, 2);
    assert_eq!(hints[&2].module, "beacon");
    assert_eq!(hints[&4].module, "ledger");
    assert!(hints.values().all(|h| h.linked_neighbour));
}

#[test]
fn one_shared_string_is_not_a_subsystem() {
    let mut index = StringIndex::default();
    for i in 0..10 {
        index.call(i, i + 1);
        for _ in 0..4 {
            index.reference(i, "allocation failure at %s");
        }
        index.reference(i, "/* invalid */");
    }
    assert!(index.suggest_modules().is_empty());
}

const RECORD: Record = Record {
    name: "Cart",
    fields: &[(0, U32, "price"), (4, U32, "tax")],
};

fn graph(symbols: Symbols) -> oxidise::ir::LinkedGraph {
    Linker::default()
        .with_symbols(symbols)
        .link_named([1], |id| {
            let body = if id == 3 {
                Block {
                    ops: vec![
                        Op::Load {
                            address: Slot(0),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(0), 4u32.into()),
                        Op::Load {
                            address: Slot(2),
                            ty: U32,
                        },
                        Op::Binary(Add, Slot(1), Slot(3)),
                    ],
                    exit: Exit::Return(Slot(4)),
                }
            } else {
                Block {
                    ops: vec![],
                    exit: Exit::TailCall {
                        target: (id + 1).into(),
                        arguments: vec![Slot(0)],
                        pointer: None,
                    },
                }
            };
            Ok(Some((
                Function {
                    inputs: vec![("cart".into(), U32)],
                    body,
                },
                None,
            )))
        })
        .unwrap()
}

#[test]
fn layout_and_calls_cross_module_boundaries() {
    let mut symbols = Symbols::default();
    symbols
        .functions
        .insert(2, ("store".into(), "balance".into()));
    symbols.modules.insert(2, "wrong".into());
    symbols
        .functions
        .insert(3, ("checkout".into(), "total".into()));
    symbols.records.insert((1, 0), RECORD);
    let g = graph(symbols);
    assert_eq!(g.islands().len(), 1);
    let src = g.source();
    assert!(src.contains("let price = cart_view.read_price("), "{src}");
    assert!(src.contains("let tax = cart_view.read_tax("));
    assert!(src.contains("Cart(cart)"));
    assert!(src.contains("super::checkout::total"));
    assert!(src.contains("self::store::balance"));
    common::compile_and_run(
        "scope",
        &format!(
            "{src}
fn main(){{
    let mut events=vec![];
    assert_eq!({}(8,|a,w|{{events.push((a,w));Ok::<_,()>(a)}}),Ok(20));
    assert_eq!(events,[(8,4),(12,4)]);
    assert_eq!(checkout::total(8,|a,_| Err(a)),Err(8));
}}",
            g.functions[&1].symbol
        ),
    );
}

#[test]
fn a_named_global_cannot_shadow_a_live_numbered_view() {
    let load = |address| Op::Load { address, ty: U32 };
    let f = Function {
        inputs: vec![("stack".into(), U32), ("source_view".into(), U32)],
        body: Block {
            ops: vec![
                Op::Binary(Add, Slot(0), 4u32.into()),
                load(Slot(2)),
                load(Slot(3)),
                load(0x2000u32.into()),
                Op::Binary(Add, Slot(3), 4u32.into()),
                load(Slot(6)),
                Op::Binary(Add, Slot(4), Slot(5)),
                Op::Binary(Add, Slot(8), Slot(7)),
                Op::Binary(Add, Slot(9), Slot(1)),
            ],
            exit: Exit::ReturnWithStack {
                value: Slot(10),
                pointer: Slot(0),
            },
        },
    };
    let stack = oxidise::ir::StackLayout {
        pointer: 0,
        first_argument: 4,
        argument_stride: 4,
    };
    // The second input already owns source_view. The pointer view needs
    // source_view_2, which the intervening global also requests.
    let mut symbols = Symbols::default();
    symbols
        .globals
        .insert(0x2000, (U32, "data", "source_view_2"));
    let g = Linker::default()
        .with_symbols(symbols)
        .link_named([1], |_| Ok(Some((f.clone(), Some(stack)))))
        .unwrap();
    let src = g.source();
    assert_eq!(src.matches("let source_view_2 =").count(), 1, "{src}");
    assert_eq!(src.matches("source_view_2.read_").count(), 2, "{src}");
    common::compile_and_run(
        "numbered-view",
        &format!(
            "{src}
fn main() {{
    let mut events = vec![];
    let result = {}(32, 7, |a, w| {{
        events.push((a, w));
        Ok::<_, ()>(match a {{ 36 => 256, 256 => 2, 0x2000 => 3, 260 => 5, _ => unreachable!() }})
    }});
    assert_eq!(result, Ok(17));
    assert_eq!(events, [(36, 4), (256, 4), (0x2000, 4), (260, 4)]);
}}",
            g.functions[&1].symbol
        ),
    );
}

#[test]
fn bad_hints_are_discarded() {
    let mut symbols = Symbols::default();
    symbols
        .functions
        .insert(1, ("bad }}".into(), "panic".into()));
    symbols.modules.insert(2, "mod".into());
    symbols.records.insert(
        (1, 0),
        Record {
            fields: &[(0, U32, "price"), (4, U16, "tax")],
            ..RECORD
        },
    );
    let g = graph(symbols.clone());
    assert!(!g.source().contains("Cart"));
    assert!(!g.source().contains("pub mod"));
    symbols.records.insert((1, 0), RECORD);
    symbols.records.insert(
        (3, 0),
        Record {
            name: "Other",
            ..RECORD
        },
    );
    assert!(!graph(symbols).source().contains("Cart"));
}

#[test]
fn a_named_global_and_proven_range_supply_the_function_name() {
    let f = Function {
        inputs: vec![],
        body: Block {
            ops: vec![
                Op::Load {
                    address: 128u32.into(),
                    ty: U32,
                },
                Op::Binary(Ule, 3u32.into(), Slot(0)),
                Op::Binary(Ule, Slot(0), 8u32.into()),
                Op::Binary(And, Slot(1), Slot(2)),
                Op::Cast(oxidise::ir::Cast::ZeroExtend, Slot(3), U32),
            ],
            exit: Exit::Return(Slot(4)),
        },
    };
    let mut symbols = Symbols::default();
    symbols.globals.insert(128, (U32, "queue", "depth"));
    let g = Linker::default()
        .with_symbols(symbols)
        .link_named([7, 8], |_| Ok(Some((f.clone(), None))))
        .unwrap();
    assert_eq!(g.functions[&7].symbol, "queue::is_depth_in_range");
    assert!(!g.functions[&8].symbol.contains("::"));
    let src = g.source();
    assert!(src.contains("let depth = read("));
    common::compile_and_run(
        "depth",
        &format!(
            "{src}
fn main(){{
    assert_eq!(queue::is_depth_in_range(|a,w|{{assert_eq!((a,w),(128,4));Ok::<_,()>(4)}}),Ok(1));
    assert_eq!(queue::is_depth_in_range(|_,_|Err(())),Err(()));
}}"
        ),
    );
}

#[test]
fn returning_a_label_address_is_not_performing_the_action() {
    let mut symbols = Symbols::default();
    symbols.strings.insert(64, "cart-add-item".into());
    symbols.strings.insert(96, "../untrusted.rs".into());
    symbols.modules.insert(1, "cart".into());
    let g = Linker::default()
        .with_symbols(symbols)
        .link_named([1, 2], |id| {
            let addr = if id == 1 { 64u32 } else { 96u32 };
            Ok(Some((
                Function {
                    inputs: vec![],
                    body: Block::returning(addr.into()),
                },
                None,
            )))
        })
        .unwrap();
    assert_eq!(g.functions[&1].symbol, "cart::add_item_label_addr");
    assert!(!g.source().contains("untrusted"));
    common::compile_and_run(
        "labels",
        &format!(
            "{}\nfn main(){{assert_eq!(cart::add_item_label_addr(),64);}}",
            g.source()
        ),
    );
}

fn topics() -> StringIndex {
    let mut index = StringIndex::default();
    for (id, text) in [
        (1, "glacier/open.dat"),
        (2, "glacier/close.dat"),
        (3, "glacier/thaw.dat"),
        (4, "beacon/start.dat"),
        (5, "beacon/pulse.dat"),
        (6, "beacon/stop.dat"),
        (7, "ledger/free.dat"),
        (8, "ledger/add.dat"),
        (9, "ledger/check.dat"),
    ] {
        index.reference(id, text);
    }
    index
}

#[test]
fn masked_function_recovers_a_topic_from_independent_callers() {
    use oxidise::ir::ModuleScore;
    let mut index = topics();
    index.call(1, 2);
    index.call(3, 2);
    index.hide(2);
    let scores = index.neighbour_scores();
    let top = ModuleScore::supported(&scores[&2]).unwrap_or_else(|| panic!("{scores:?}"));
    assert_eq!(top.module, "glacier");
    assert_eq!(top.anchors, [1, 3]);
    assert_eq!(top.direct, 2);
    assert!(!top.bracketed);
    assert!(!scores.contains_key(&1));
}

#[test]
fn repeated_paths_to_one_anchor_and_tied_neighbours_abstain() {
    use oxidise::ir::ModuleScore;
    let mut index = topics();
    for (a, b) in [
        (1, 10),
        (1, 11),
        (10, 12),
        (11, 12),
        (2, 13),
        (3, 13),
        (4, 13),
        (5, 13),
        (13, 14),
        (14, 15),
    ] {
        index.call(a, b);
    }
    let scores = index.neighbour_scores();
    assert_eq!(scores[&12][0].anchors, [1]);
    assert!(ModuleScore::supported(&scores[&12]).is_none());
    assert!(ModuleScore::supported(&scores[&13]).is_none());
    assert!(!scores.contains_key(&15));
}

#[test]
fn physical_proximity_needs_support_on_both_sides() {
    use oxidise::ir::ModuleScore;
    let mut index = topics();
    index.function_order([11, 1, 2, 10, 3]);
    let scores = index.neighbour_scores();
    assert!(scores[&10][0].bracketed);
    assert!(!scores[&11][0].bracketed);
    assert!(ModuleScore::supported(&scores[&11]).is_none());
}

#[test]
fn no_probability_without_trials_or_automatic_names_from_tiny_samples() {
    use oxidise::ir::HitRate;
    assert_eq!(HitRate::default().estimate(), None);
    assert_eq!(HitRate { trials: 2, hits: 2 }.estimate(), Some(0.75));
    let mut index = topics();
    index.function_order([1, 10, 2, 3, 4, 5, 6, 7, 8, 9]);
    let scores = index.neighbour_scores();
    let calibration = index.calibrate();
    assert!(calibration.preferred(&scores[&10]).is_none());
}

// Neither the nouns nor the graph are used by train_topics. Every cluster
// shares the same actions, so learning action names would cross boundaries.
const DOMAINS: [&str; 8] = [
    "Lantern", "Harbour", "Meteor", "Velvet", "Prism", "Cipher", "HTTP", "Marble",
];
const SHARED: &str = "RuntimeUnavailable";

fn identifier_graph(flatten: bool) -> StringIndex {
    let mut index = StringIndex::default();
    for (group, domain) in DOMAINS.iter().enumerate() {
        let base = group as u32 * 7;
        // The last function in each group has only the shared diagnostic.
        for id in base..=base + 6 {
            index.reference(id, SHARED);
            for peer in base..id {
                index.call(id, peer);
            }
        }
        for (i, action) in ["Read", "Write", "Attach", "Detach", "Bind", "Flush"]
            .iter()
            .enumerate()
        {
            let mut symbol = format!("{domain}{action}");
            if flatten {
                symbol.make_ascii_lowercase();
            }
            index.reference(base + i as u32, &symbol);
        }
    }
    index
}

#[test]
fn held_out_identifiers_and_shared_diagnostics_recover_their_domains() {
    // The old representation flattened these to 48 unique tokens. Keep the
    // model, graph, thresholds, noise and labels fixed in this comparison.
    assert!(identifier_graph(true).suggest_modules().is_empty());
    let mut index = identifier_graph(false);
    let hints = index.suggest_modules();
    assert_eq!(hints.len(), 48);
    for (id, hint) in hints {
        assert!(id % 7 < 6);
        assert_eq!(hint.module, DOMAINS[id as usize / 7].to_ascii_lowercase());
    }
    // Hold out one full function per group before either scoring or
    // calibration. Hidden labels cannot inform the cut-off or the anchors.
    for id in (0..56).step_by(7) {
        index.hide(id);
    }
    let calibration = index.calibrate();
    let ranked = index.neighbour_scores();
    assert_eq!(ranked.len(), 16);
    for (group, domain) in DOMAINS.iter().enumerate() {
        let base = group as u32 * 7;
        for id in [base, base + 6] {
            let scores = &ranked[&id];
            let best = calibration
                .preferred(scores)
                .unwrap_or_else(|| panic!("{id}: {:?} {scores:?}", calibration.rate(scores)));
            assert_eq!(best.module, domain.to_ascii_lowercase());
            assert_eq!(best.anchors, (base + 1..base + 6).collect::<Vec<_>>());
        }
    }
}

#[test]
fn shared_diagnostics_cannot_override_local_evidence_or_break_ties() {
    use oxidise::ir::ModuleScore;
    let mut index = identifier_graph(false);
    for id in [100, 101, 102] {
        index.reference(id, SHARED);
        index.call(id, 0);
        index.call(id, 1);
    }
    index.reference(100, "IndependentLocalIdentifier");
    // A message repeated within just one module is not global noise.
    for id in [101, 0, 1] {
        index.reference(id, "isolated notice");
    }
    index.call(102, 7);
    index.call(102, 8);
    let scores = index.neighbour_scores();
    assert!(!scores.contains_key(&100));
    assert!(!scores.contains_key(&101));
    assert!(ModuleScore::supported(&scores[&102]).is_none());
}

#[test]
fn mixed_case_label_retains_acronym_boundaries_and_address_semantics() {
    let mut symbols = Symbols::default();
    symbols.strings.insert(64, "HTTPServerState".into());
    symbols.modules.insert(1, "http".into());
    let graph = Linker::default()
        .with_symbols(symbols)
        .link_named([1], |_| {
            Ok(Some((
                Function {
                    inputs: vec![],
                    body: Block::returning(64u32.into()),
                },
                None,
            )))
        })
        .unwrap();
    assert_eq!(graph.functions[&1].symbol, "http::server_state_label_addr");
}

// Two equally represented subsystems around an unlabelled function.
// The topic strings and the undirected graph stay fixed. Only edge
// direction changes, so the original context features cannot separate them.
fn conflicting_calls(
    group: u32,
    width: u32,
    incoming: bool,
    mixed: [bool; 2],
) -> Vec<oxidise::ir::ModuleScore> {
    let mut index = identifier_graph(false);
    for (side, change) in mixed.into_iter().enumerate() {
        let base = ((group + side as u32) % DOMAINS.len() as u32) * 7;
        for i in 0..width {
            if incoming ^ (change && i == 0) {
                index.call(base + i, 100);
            } else {
                index.call(100, base + i);
            }
        }
    }
    index.neighbour_scores().remove(&100).unwrap()
}

#[test]
fn direction_recovers_a_local_chain_among_external_helpers_or_clients() {
    use oxidise::ir::ModuleScore;
    for (group, domain) in DOMAINS.iter().enumerate() {
        for width in [2, 3] {
            for incoming in [true, false] {
                let ranked = conflicting_calls(group as u32, width, incoming, [true, false]);
                assert_eq!(ranked.len(), 2);
                assert_eq!(ranked[0].direct, ranked[1].direct);
                assert_eq!(ranked[0].two_hop, ranked[1].two_hop);
                let winner =
                    ModuleScore::supported(&ranked).unwrap_or_else(|| panic!("{ranked:?}"));
                assert_eq!(winner.module, domain.to_ascii_lowercase());
                // Small or uncalibrated corpora still don't auto-apply a name.
                assert!(
                    oxidise::ir::Calibration::default()
                        .preferred(&ranked)
                        .is_none()
                );
            }
        }
    }
}

#[test]
fn direction_abstains_on_shared_sinks_sources_and_conflicting_chains() {
    use oxidise::ir::ModuleScore;
    for group in 0..DOMAINS.len() as u32 {
        for incoming in [true, false] {
            for mixed in [[false, false], [true, true]] {
                let ranked = conflicting_calls(group, 2, incoming, mixed);
                assert_eq!(ranked.len(), 2);
                assert!(ModuleScore::supported(&ranked).is_none(), "{ranked:?}");
            }
        }
    }
}

#[test]
fn reciprocal_calls_to_a_single_anchor_cannot_break_a_tie() {
    let mut index = identifier_graph(false);
    for _ in 0..5 {
        index.call(100, 0);
        index.call(0, 100);
        index.call(100, 7);
    }
    let scores = index.neighbour_scores();
    assert_eq!(scores[&100].len(), 2);
    assert!(scores[&100].iter().all(|s| s.direct == 1));
    assert!(oxidise::ir::ModuleScore::supported(&scores[&100]).is_none());
}

#[test]
fn identical_terms_can_be_labels_in_one_function_and_prose_in_another() {
    let mut index = StringIndex::default();
    // Same words, number of references, degree, leading position and corpus.
    // A word filter would lose the four identifiers along with the prose.
    for (group, (term, prefix)) in [
        ("couldn", "couldn't find"),
        ("incorrect", "incorrect index"),
        ("this", "this entry has no record"),
        ("deferred", "deferred until frame"),
    ]
    .into_iter()
    .enumerate()
    {
        let base = group as u32 * 8;
        for i in 0..4 {
            index.reference(base + i, &format!("{term}_{i}"));
            index.reference(base + i + 4, &format!("{prefix} {i}"));
            index.call(base + i, base + (i + 1) % 4);
            index.call(base + i + 4, base + (i + 1) % 4 + 4);
        }
    }
    let hints = index.suggest_modules();
    assert_eq!(hints.len(), 16, "{hints:?}");
    for (id, hint) in hints {
        assert!(id % 8 < 4);
        assert_eq!(
            hint.module,
            ["couldn", "incorrect", "this", "deferred"][id as usize / 8]
        );
    }
}

#[test]
fn a_single_structured_reference_survives_surrounding_prose() {
    let mut index = StringIndex::default();
    for (group, term) in DOMAINS.iter().enumerate() {
        let base = group as u32 * 4;
        for n in 0..4 {
            let id = base + n;
            index.reference(id, &format!("dir/{term}/{n}.bin"));
            index.reference(id, &format!("{term} has no row {n}"));
            index.reference(id, &format!("{term} is out of sync at {n}"));
            index.call(id, base + (n + 1) % 4);
        }
    }
    let hints = index.suggest_modules();
    assert_eq!(hints.len(), 32, "{hints:?}");
    for (id, hint) in hints {
        assert_eq!(hint.module, DOMAINS[id as usize / 4].to_ascii_lowercase());
    }
}

#[test]
fn formatted_fields_can_corroborate_a_related_identifier() {
    let mut index = StringIndex::default();
    // A word shared by every function is deliberately weak evidence.
    // Hold the diagnostic format constant across unrelated groups.
    for (group, term) in DOMAINS.iter().enumerate() {
        let base = group as u32 * 3;
        for (i, suffix) in ["-cache", " insert: count=%d", " evict: size=%d"]
            .iter()
            .enumerate()
        {
            index.reference(base + i as u32, &format!("{term}{suffix}"));
            index.call(base + i as u32, base + (i as u32 + 1) % 3);
        }
    }
    let hints = index.suggest_modules();
    assert_eq!(hints.len(), 3 * DOMAINS.len(), "{hints:?}");
    for (id, hint) in hints {
        assert_eq!(hint.module, DOMAINS[id as usize / 3].to_ascii_lowercase());
    }
}

fn callback_groups() -> StringIndex {
    let mut index = StringIndex::default();
    for (group, term) in DOMAINS.iter().enumerate() {
        let start = group as u32 * 32;
        // The labels are spaced far enough apart for the original
        // four-function proximity pass to abstain on every held-out label.
        for n in 0..5 {
            index.reference(start + n * 5, &format!("{term}_state_{n}"));
        }
        let slots = (start..start + 24).collect::<Vec<_>>();
        index.callback_table(&slots);
    }
    index.function_order(0..(DOMAINS.len() as u32 * 32));
    index
}

#[test]
fn learns_from_unlabelled_table_peers_without_inventing_call_edges() {
    let index = callback_groups();
    let scores = index.neighbour_scores();
    let cal = index.calibrate();
    for (group, term) in DOMAINS.iter().enumerate() {
        let id = group as u32 * 32 + 21;
        let ranked = &scores[&id];
        let winner = cal
            .preferred(ranked)
            .unwrap_or_else(|| panic!("{cal:?} {ranked:?}"));
        assert!(winner.callback_table);
        assert_eq!(winner.module, term.to_ascii_lowercase());
        assert_eq!(winner.direct + winner.two_hop, 0);
        assert_eq!(winner.anchors.len(), 5);
        assert_eq!(cal.rate(ranked).unwrap().hits, 40);
    }
}

#[test]
fn table_evidence_abstains_on_conflicts_shared_slots_and_distant_helpers() {
    let mut index = topics();
    index.function_order([1, 2, 10, 11, 12].into_iter().chain(13..100));
    index.callback_table(&[1, 2, 10, 11, 12, 99]);
    index.callback_table(&[11, 50, 51]);
    index.reference(12, "unrelated message");
    let scores = index.neighbour_scores();
    let voted = |id| scores.get(&id).is_some_and(|s| s[0].callback_table);
    assert!(voted(10));
    assert!(!voted(11)); // multiple tables
    assert!(!voted(12)); // local string veto
    assert!(!voted(99)); // too far from the anchors

    for slots in [[1, 1, 10, 11], [1, 2, 4, 10]] {
        let mut index = topics();
        index.function_order([1, 2, 4, 10, 11]);
        index.callback_table(&slots);
        assert!(!index.neighbour_scores()[&10][0].callback_table);
    }
}
