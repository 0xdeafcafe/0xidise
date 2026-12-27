use super::*;
use oxidise::binary::{BoundaryKind, BoundaryTier, Profile, translate_with_profile};

#[test]
fn separate_disconnected_calls_and_keep_excluded_starts_in_the_totals() {
    // The pointer at 1010 enters a disconnected caller. Its callee at
    // 1020 provides a real call site for 1030 in the second walk only.
    let mut image = fixture(&[0x1010, 0x1021, 0x1025, 0x1040, 0x1041]);
    image[0x100..0x200].fill(0xc3);
    image[0x110..0x115].copy_from_slice(&[0xe8, 11, 0, 0, 0]);
    image[0x120..0x12a].copy_from_slice(&[0xb8, 0xc3, 0xc3, 0xc3, 0xc3, 0xe8, 6, 0, 0, 0]);
    image[0x140] = 0xb8; // Alternate decode at 1041 is only a speculative overlap.
    let t = translate(&image).unwrap();
    assert_eq!(
        t.boundary(0x1030).unwrap().tier(),
        BoundaryTier::Disconnected
    );
    assert_eq!(
        t.coverage_report(),
        concat!(
            "tier\tcandidates\temitted\tbridged\tskipped\texternal\n",
            "image\t1\t1\t0\t0\t0\n",
            "disconnected\t1\t1\t0\t0\t0\n",
            "unanchored_call\t1\t1\t0\t0\t0\n",
            "control_flow\t1\t1\t0\t0\t0\n",
            "instruction_interior\t1\t1\t0\t0\t0\n",
            "data_overlap\t1\t1\t0\t0\t0\n",
            "data_only\t2\t2\t0\t0\t0\n",
        )
    );
    assert_eq!(t.coverage_blocker_report().lines().count(), 1);
    let config = Profile::from_toml("[analysis]\nexclude_instruction_interiors=true").unwrap();
    let strict = translate_with_profile(&image, &config).unwrap();
    assert_eq!(
        strict.coverage_report(),
        t.coverage_report().replace(
            "instruction_interior\t1\t1\t0\t0",
            "instruction_interior\t1\t0\t0\t1",
        )
    );
    let reason = strict.skipped[&0x1021];
    assert!(
        strict
            .coverage_blocker_report()
            .contains(&format!("instruction_interior\t{reason}\t{reason}\t1\n"))
    );
}

#[test]
fn attribute_the_first_blocker_to_the_callers_own_tier() {
    // Both 1000 -> 1020 -> 1040 and 1060 -> 1040 hit CPUID.
    let mut image = caller(&[0xe8, 27, 0, 0, 0, 0xc3], &[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x140..0x143].copy_from_slice(&[0x0f, 0x33, 0xc3]);
    image[0x160..0x165].copy_from_slice(&[0xe8, 0xdb, 0xff, 0xff, 0xff]);
    put(&mut image, 0x200, 0x1060);
    put(&mut image, 0x204, 0x1070);
    let strict = translate(&image).unwrap();
    assert_eq!(
        strict.coverage_blocker_report(),
        concat!(
            "tier\treason\troot_reason\tskipped\n",
            "image\tunsupported callee\tunsupported instruction\t2\n",
            "image\tunsupported instruction\tunsupported instruction\t1\n",
            "data_only\tunsupported callee\tunsupported instruction\t1\n",
        )
    );
    let config = Profile::from_toml("[analysis]\nbridge_calls=true").unwrap();
    let bridged = translate_with_profile(&image, &config).unwrap();
    assert_eq!(
        bridged.coverage_report(),
        concat!(
            "tier\tcandidates\temitted\tbridged\tskipped\texternal\n",
            "image\t3\t0\t2\t1\t0\n",
            "data_only\t2\t1\t1\t0\t0\n",
        )
    );
    assert_eq!(bridged.coverage_blocker_report().lines().count(), 2);

    let dir = std::env::temp_dir().join(format!("oxidise-coverage-{}", std::process::id()));
    bridged.write_project(&dir, false).unwrap();
    for (name, expected) in [
        ("coverage.tsv", bridged.coverage_report()),
        ("coverage_blockers.tsv", bridged.coverage_blocker_report()),
    ] {
        assert_eq!(std::fs::read_to_string(dir.join(name)).unwrap(), expected);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn disconnected_calls_cannot_override_a_conflicting_image_decode() {
    let mut image = fixture(&[0x1010, 0x1001]);
    image[0x100..0x200].fill(0xc3);
    image[0x100] = 0xb8;
    image[0x110..0x115].copy_from_slice(&[0xe8, 11, 0, 0, 0]); // call 1020
    image[0x120..0x125].copy_from_slice(&[0xe8, 0xdc, 0xff, 0xff, 0xff]); // call 1001
    let t = translate(&image).unwrap();
    let b = t.boundary(0x1001).unwrap();
    assert_eq!(b.kind, BoundaryKind::DirectCall);
    assert_eq!(b.image_kind, BoundaryKind::InstructionInterior);
    assert_eq!(b.tier(), BoundaryTier::InstructionInterior);
}

#[test]
fn callback_candidates_require_an_argument_or_called_register_and_do_not_reseed() {
    let mut image = fixture(&[]);
    image[0x100..0x200].fill(0xc3);
    let code = [
        0x68, 0x60, 0x10, 0, 0, // push 1060
        0x6a, 1, 0xff, 0xd1, // push 1, call ecx
        0xb8, 0x70, 0x10, 0, 0, 0xff, 0xd0, // mov eax,1070, call eax
        0xba, 0x80, 0x10, 0, 0, 0x52, 0xe8, 0x35, 0, 0, 0, // push via edx then direct call
        0xc3,
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x160..0x168].copy_from_slice(&[0x68, 0x90, 0x10, 0, 0, 0xff, 0xd1, 0xc3]);
    image[0x170..0x173].copy_from_slice(&[0x31, 0xc0, 0xc3]);
    let default = translate(&image).unwrap();
    assert!(default.boundary(0x1070).is_none());
    let config = Profile::from_toml("[analysis]\ncallback_immediates=true").unwrap();
    let t = translate_with_profile(&image, &config).unwrap();
    for target in [0x1060, 0x1070, 0x1080] {
        assert_eq!(t.boundary(target).unwrap().tier(), BoundaryTier::Callback);
    }
    assert!(
        t.candidate_report()
            .contains("00001070\tfalse\t\t\t\t00001009\n")
    );
    assert!(t.graph.functions.contains_key(&0x1070));
    assert!(t.skipped.contains_key(&0x1060));
    assert!(t.boundary(0x1090).is_none());
}

#[test]
fn discard_weak_immediates_padding_and_known_instruction_interiors() {
    let mut image = fixture(&[]);
    image[0x100..0x200].fill(0xc3);
    let code = [
        0xb8, 0xc3, 0xc3, 0xc3, 0xc3, // 1002 looks like a start after a ret
        0x68, 2, 0x10, 0, 0, 0xff, 0xd1, 0x68, 0x60, 0x10, 0, 0, 0x58, 0xff,
        0xd1, // pop discards value
        0xb8, 0x70, 0x10, 0, 0, 0xff, 0xd1, // call another register
        0x68, 0x80, 0x10, 0, 0, 0xff, 0xd1, 0x68, 0x90, 0x10, 0, 0, 0xff, 0xd1, 0x68, 0x80, 0x40,
        0, 0, 0xff, 0xd1, // data
        0x68, 0xa0, 0x10, 0, 0, 0xc3, // no call
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x180] = 0xcc;
    image[0x18f] = 0x42;
    let config = Profile::from_toml("[analysis]\ncallback_immediates=true").unwrap();
    let t = translate_with_profile(&image, &config).unwrap();
    assert_eq!(t.candidate_report().lines().count(), 2);
}

#[test]
fn isolated_data_requires_padding_or_a_frame_and_preserves_the_original_slot() {
    let mut image = fixture(&[0x1040, 0, 0x1050, 0, 0x1060, 0, 0x1070, 0, 0x1040]);
    image[0x100..0x200].fill(0xc3);
    image[0x13e..0x143].copy_from_slice(&[0xcc, 0xcc, 0x31, 0xc0, 0xc3]);
    image[0x150..0x155].copy_from_slice(&[0x55, 0x89, 0xe5, 0x5d, 0xc3]);
    image[0x15f] = 0xcc; // one padding byte is insufficient
    image[0x16e..0x171].fill(0xcc); // inside padding
    let callbacks = Profile::from_toml("[analysis]\ncallback_immediates=true").unwrap();
    let t = translate_with_profile(&image, &callbacks).unwrap();
    assert!(t.boundary(0x1040).is_none());
    let config = Profile::from_toml("[analysis]\nisolated_pointers=true").unwrap();
    let t = translate_with_profile(&image, &config).unwrap();
    for target in [0x1040, 0x1050] {
        assert_eq!(
            t.boundary(target).unwrap().tier(),
            BoundaryTier::IsolatedPointer
        );
        assert!(t.graph.functions.contains_key(&target));
    }
    assert!(t.candidate_report().contains("00001040\tfalse\t00004000\t"));
    assert!(t.boundary(0x1060).is_none());
    assert!(t.boundary(0x1070).is_none());
}

#[test]
fn a_refused_fragment_names_the_function_that_contains_it() {
    // test eax,eax; 1002: je +1; ret; inc eax; ret
    let mut image = fixture(&[0x1000, 0x1002]);
    image[0x100..0x107].copy_from_slice(&[0x85, 0xc0, 0x74, 1, 0xc3, 0x40, 0xc3]);
    let t = translate(&image).unwrap();
    assert_eq!(t.skipped[&0x1002], "unknown condition flags");
    assert_eq!(t.covered[&0x1002], [0x1000]);
}
