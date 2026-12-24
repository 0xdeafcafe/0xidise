use oxidise::ir::StringIndex;

#[test]
fn callback_evidence_preserves_positions_repeats_and_gaps() {
    let mut index = StringIndex::default();
    index.callback_table(&[1, 2, 3]);
    assert_eq!(index.callback_slots().count(), 0, "don't invent addresses");
    index.callback_table_at(0x1080, &[4, 4]);
    index.callback_table_at(0x1000, &[2, 5, 2, 3]);
    index.callback_table_at(0x1004, &[5]);
    assert_eq!(
        index.callback_slots().collect::<Vec<_>>(),
        [
            (0x1000, 2),
            (0x1004, 5),
            (0x1008, 2),
            (0x100c, 3),
            (0x1080, 4),
            (0x1084, 4)
        ]
    );
    let mut ambiguous = index.clone();
    ambiguous.callback_table_at(0x1004, &[7]);
    ambiguous.callback_table_at(0x1004, &[5]);
    assert_eq!(ambiguous.callback_slots().count(), 5);
    assert!(!ambiguous.callback_slots().any(|(slot, _)| slot == 0x1004));
    assert_eq!(index.callback_slots().count(), 6);
}

#[test]
fn long_runs_keep_their_slots_and_ranges_cannot_wrap() {
    let mut index = StringIndex::default();
    index.callback_table_at(0x2000, &[9; 130]);
    assert_eq!(index.callback_slots().count(), 130);
    assert_eq!(index.callback_slots().last(), Some((0x2204, 9)));
    index.callback_table_at(0xffff_fffc, &[1, 2]);
    index.callback_table_at(0xffff_fffe, &[1]);
    assert_eq!(index.callback_slots().count(), 130);
    index.callback_table_at(0xffff_fffc, &[3]);
    assert_eq!(index.callback_slots().last(), Some((0xffff_fffc, 3)));
}

#[test]
fn local_reads_direct_callees_and_string_evidence_are_scoped_to_the_function() {
    let mut index = StringIndex::default();
    index.global_access(1, 7, false);
    index.global_access(1, 8, false);
    index.global_access(1, 9, true);
    index.global_access(1, 9, false);
    index.global_access(1, 8, true);
    index.global_access(2, 7, true);
    index.global_access(2, 6, false);
    assert_eq!(index.read_globals(1).collect::<Vec<_>>(), [7]);
    assert_eq!(index.read_globals(2).collect::<Vec<_>>(), [6]);
    let mut copy = index.clone();
    copy.global_access(1, 7, true);
    assert_eq!(copy.read_globals(1).count(), 0);
    assert_eq!(index.read_globals(1).count(), 1);
    index.call(1, 1);
    index.call(1, 7);
    index.call(1, 7);
    index.call(3, 1);
    index.call(1, u32::MAX);
    assert_eq!(index.callees(1).collect::<Vec<_>>(), [7, u32::MAX]);
    index.reference(1, "PortState");
    index.reference(1, "port_state");
    index.reference(2, "Unrelated");
    assert_eq!(
        index.referenced_strings(1).collect::<Vec<_>>(),
        ["port_state"]
    );
    index.hide(1);
    assert_eq!(index.referenced_strings(1).count(), 0);
    assert!(!index.is_excluded(1));
    index.exclude_from_grouping(1);
    assert!(index.is_excluded(1));
    assert!(!index.is_excluded(2));
}
