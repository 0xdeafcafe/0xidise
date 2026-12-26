use super::{common, compiled_leaf, profiled};

// Keep the whole guest transfer observable, even if only one lane is used.
// Inject an error before a write changes memory.
const BUS: &str = r#"
#[derive(Default)]
struct Ram {
    words: [u32; 16],
    events: Vec<(bool, u32, usize, u8)>,
    fail_at: usize,
}
impl Ram {
    fn access(&mut self, write: bool, addr: u32, size: usize, align: u8) -> Result<usize, usize> {
        self.events.push((write, addr, size, align));
        let n = self.events.len();
        if self.fail_at == n || addr % u32::from(align) != 0 { return Err(n); }
        Ok(addr as usize / 4)
    }
}
impl Memory for Ram {
    type Error = usize;
    fn read(&mut self, addr: u32, width: u8) -> Result<u32, usize> {
        assert_eq!(width, 4);
        let i = self.access(false, addr, 4, 1)?;
        Ok(self.words[i])
    }
    fn write(&mut self, addr: u32, width: u8, value: u32) -> Result<(), usize> {
        assert_eq!((addr, width, value), (60, 4, 0x1005));
        let i = self.access(true, addr, 4, 1)?;
        self.words[i] = value;
        Ok(())
    }
}
impl WideMemory for Ram {
    fn read_words<const N: usize>(&mut self, addr: u32, align: u8) -> Result<[u32; N], usize> {
        let i = self.access(false, addr, 4*N, align)?;
        Ok(self.words[i..i+N].try_into().unwrap())
    }
    fn write_words<const N: usize>(&mut self, addr: u32, align: u8, words: [u32; N]) -> Result<(), usize> {
        let i = self.access(true, addr, 4*N, align)?;
        self.words[i..i+N].copy_from_slice(&words);
        Ok(())
    }
}
"#;

fn packed(name: &str, code: &[u8], test: &str) {
    compiled_leaf(name, code, &format!("{BUS}\n{test}"));
}

#[test]
fn shuffle_uses_both_original_vectors_before_overlapping_store() {
    packed(
        "packed-shuffle",
        &[
            0x0f, 0x10, 0x00, // movups xmm0,[eax]
            0x0f, 0x10, 0x09, // movups xmm1,[ecx]
            0x0f, 0xc6, 0xc1, 0x1b, // shufps xmm0,xmm1,0x1b
            0x0f, 0x59, 0xc1, // mulps xmm0,xmm1
            0x0f, 0x58, 0xc1, // addps xmm0,xmm1
            0x0f, 0x11, 0x40, 4, // movups [eax+4],xmm0
            0xc3,
        ],
        r#"
fn main() {
    let events = [(false,4,16,1), (false,20,16,1), (true,8,16,1)];
    for fail_at in 1..=4 {
        let mut ram = Ram { fail_at, ..Ram::default() };
        ram.words[1..9].copy_from_slice(&[2., -3., 4., 5., 10., 20., 30., 40.].map(f32::to_bits));
        let mut expected = ram.words;
        let got = ROOT(4,20,&mut ram);
        if fail_at <= 3 {
            assert_eq!(got, Err(fail_at));
        } else {
            assert_eq!(got, Ok(4));
            // [5,4,20,10] * [10,20,30,40] + [10,20,30,40]
            expected[2..6].copy_from_slice(&[60., 100., 630., 440.].map(f32::to_bits));
        }
        assert_eq!(ram.words, expected);
        assert_eq!(ram.events, &events[..fail_at.min(3)]);
    }
}"#,
    );
}

#[test]
fn half_moves_swap_pairs_in_place_and_keep_prior_writes_on_fault() {
    packed(
        "packed-halves",
        &[
            0x0f, 0x12, 0x00, // movlps xmm0,[eax]
            0x0f, 0x16, 0x40, 8, // movhps xmm0,[eax+8]
            0x0f, 0x17, 0x00, // movhps [eax],xmm0
            0x0f, 0x13, 0x40, 8, // movlps [eax+8],xmm0
            0xc3,
        ],
        r#"
fn main() {
    let events = [(false,4,8,1), (false,12,8,1), (true,4,8,1), (true,12,8,1)];
    for fail_at in 1..=5 {
        let mut ram = Ram { fail_at, ..Ram::default() };
        ram.words[1..5].copy_from_slice(&[1,2,3,4]);
        let got = ROOT(4,&mut ram);
        assert_eq!(got, if fail_at <= 4 { Err(fail_at) } else { Ok(4) });
        let result = match fail_at { 5 => [3,4,1,2], 4 => [3,4,3,4], _ => [1,2,3,4] };
        assert_eq!(ram.words[1..5], result);
        assert_eq!(ram.events, &events[..fail_at.min(4)]);
    }
}"#,
    );
}

#[test]
fn aligned_load_and_store_require_sixteen_byte_alignment() {
    packed(
        "packed-alignment",
        &[
            0x0f, 0x28, 0x00, // movaps xmm0,[eax]
            0x0f, 0x29, 0x01, // movaps [ecx],xmm0
            0xc3,
        ],
        r#"
fn main() {
    for (a,b,expected) in [(4,32,Err(1)), (16,36,Err(2)), (16,32,Ok(16))] {
        let mut ram = Ram::default();
        ram.words[4..8].copy_from_slice(&[1,2,3,4]);
        assert_eq!(ROOT(a,b,&mut ram),expected);
        let events = [(false,a,16,16), (true,b,16,16)];
        assert_eq!(ram.events, &events[..expected.err().unwrap_or(2)]);
        assert_eq!(ram.words[8..12], if expected.is_ok() { [1,2,3,4] } else { [0;4] });
    }
}"#,
    );
}

#[test]
fn scalar_register_move_preserves_upper_lanes_but_memory_load_clears_them() {
    packed(
        "packed-scalar",
        &[
            0x0f, 0x10, 0x00, // movups xmm0,[eax]
            0xf3, 0x0f, 0x10, 0x09, // movss xmm1,[ecx]
            0xf3, 0x0f, 0x10, 0xc1, // movss xmm0,xmm1
            0x0f, 0x11, 0x02, // movups [edx],xmm0
            0xf3, 0x0f, 0x10, 0x01, // movss xmm0,[ecx]
            0x0f, 0x11, 0x42, 16, // movups [edx+16],xmm0
            0xc3,
        ],
        r#"
fn main() {
    let mut ram = Ram::default();
    ram.words[..5].copy_from_slice(&[1,0x80000000,3,4,0x7f800123]);
    assert_eq!(ROOT(0,16,32,&mut ram), Ok(0));
    assert_eq!(ram.words[8..12], [0x7f800123,0x80000000,3,4]);
    assert_eq!(ram.words[12..16], [0x7f800123,0,0,0]);
    assert_eq!(ram.events, [(false,0,16,1), (false,16,4,1), (true,32,16,1),
                            (false,16,4,1), (true,48,16,1)]);
}"#,
    );
}

#[test]
fn partial_or_clobbered_registers_cannot_supply_a_full_vector() {
    for code in [
        // Only the high half was loaded.
        &[0x0f, 0x16, 0x00, 0x0f, 0x11, 1, 0xc3][..],
        // A register-to-register scalar move leaves the upper lanes unknown.
        &[
            0xf3, 0x0f, 0x10, 9, 0xf3, 0x0f, 0x10, 0xc1, 0x0f, 0x11, 1, 0xc3,
        ],
        // With both recovery passes disabled, the call invalidates XMM0.
        &[0x0f, 0x10, 0, 0xe8, 24, 0, 0, 0, 0x0f, 0x11, 1, 0xc3],
    ] {
        let t = profiled(
            "[analysis]\nxmm_inputs=false\nmax_leaf_instructions=0",
            code,
            &[0xc3],
        );
        assert!(t.skipped.contains_key(&0x1000), "{code:x?}");
    }
}

#[test]
fn linked_read_only_callee_keeps_its_unused_vector_load_and_faults() {
    let t = profiled(
        "",
        &[0xe8, 27, 0, 0, 0, 0xc3], // call 1020; ret
        &[0x0f, 0x28, 0x00, 0xc3],  // movaps xmm0,[eax]; ret
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let root = &t.graph.functions[&0x1000];
    let callee = &t.graph.functions[&0x1020];
    assert!(root.uses_wide_memory && callee.uses_wide_memory);
    assert!(callee.reads_memory && !callee.writes_memory);
    let test = r#"
fn main() {
    let events = [(true,60,4,1), (false,16,16,16)];
    for fail_at in 1..=3 {
        let mut ram = Ram { fail_at, ..Ram::default() };
        assert_eq!(ROOT(16,64,&mut ram), if fail_at <= 2 { Err(fail_at) } else { Ok(16) });
        assert_eq!(ram.events, &events[..fail_at.min(2)]);
        assert_eq!(ram.words[15], if fail_at == 1 { 0 } else { 0x1005 });
    }
}"#;
    common::compile_and_run(
        "packed-linked-read",
        &(t.source() + BUS + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn packed_accumulator_carries_all_four_lanes() {
    packed(
        "packed-loop",
        &[
            0x0f, 0x57, 0xc0, // xorps xmm0,xmm0
            0x0f, 0x58, 0x00, // addps xmm0,[eax]
            0x83, 0xc0, 16, // add eax,16
            0x49, 0x75, 0xf7, // dec ecx; jnz addps
            0x0f, 0x11, 2, 0xc3, // movups [edx],xmm0; ret
        ],
        r#"
fn main() {
    let mut ram=Ram::default();
    ram.words[..8].copy_from_slice(&[1.,2.,3.,4.,5.,6.,7.,8.].map(f32::to_bits));
    assert_eq!(ROOT(0,2,32,&mut ram),Ok(32));
    assert_eq!(ram.words[8..12],[6.,8.,10.,12.].map(f32::to_bits));
    assert_eq!(ram.events,[(false,0,16,16),(false,16,16,16),(true,32,16,1)]);
}"#,
    );
}

#[test]
fn malformed_wide_groups_fail_before_emission() {
    use oxidise::ir::{Block, Exit, Function, Op, Value, Wide};
    let word = |address: u32, lane, store| Op::Wide {
        address: address.into(),
        width: Wide::Pair,
        lane,
        store,
    };
    let first = word(0, 0, None);
    for ops in [
        vec![first],
        vec![first, first],
        vec![word(0, 1, None), first],
        vec![first, word(4, 1, None)],
        vec![first, word(0, 1, Some(0u32.into()))],
        vec![first, Op::StoreFence, word(0, 1, None)],
    ] {
        let f = Function {
            inputs: vec![],
            body: Block {
                ops,
                exit: Exit::Return(Value::from(1u32)),
            },
        };
        assert!(f.compile().is_err());
    }
}

#[test]
fn non_default_modes_allow_moves_but_reject_packed_math() {
    let config = "[target.sse]\nflush_to_zero = true";
    let t = profiled(config, &[0x0f, 0x10, 0, 0x0f, 0x11, 1, 0xc3], &[]);
    assert!(t.graph.functions.contains_key(&0x1000));
    let t = profiled(config, &[0x0f, 0x10, 0, 0x0f, 0x59, 0xc0, 0xc3], &[]);
    assert_eq!(t.skipped[&0x1000], "unsupported SSE arithmetic mode");
}

#[test]
fn scalar_register_move_inherits_only_the_missing_high_words() {
    // movss xmm1,[eax]; movss xmm0,xmm1; movups [ecx],xmm0
    let code = [
        0xf3, 0x0f, 0x10, 8, 0xf3, 0x0f, 0x10, 0xc1, 0x0f, 0x11, 1, 0xc3,
    ];
    let t = profiled("", &code, &[]);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [0, 1, 9, 10, 11]);
    packed(
        "entry-lanes",
        &code,
        r#"
fn main() {
    let mut ram = Ram::default();
    ram.words[0] = 123;
    assert_eq!(ROOT(0, 16, 0x80000000, 0x7f801234, 17, &mut ram), Ok(0));
    assert_eq!(&ram.words[4..8], &[123,0x80000000,0x7f801234,17]);
}
"#,
    );
}

#[test]
fn direct_calls_forward_the_required_lane_or_use_a_local_definition() {
    // cvttss2si eax,xmm7; ret
    let leaf = [0xf3, 0x0f, 0x2c, 0xc7, 0xc3];
    for load in [false, true] {
        let mut code = vec![];
        if load {
            code.extend([0xf3, 0x0f, 0x10, 0x39]); // movss xmm7,[ecx]
        }
        // Keep the call at the same address for both continuations.
        code.resize(4, 0x90);
        code.extend([0xe8, 23, 0, 0, 0, 0xc3]);
        let t = profiled("", &code, &leaf);
        let root = &t.graph.functions[&0x1000];
        assert_eq!(t.graph.functions[&0x1020].used_inputs, [36]);
        assert_eq!(root.used_inputs, if load { [1, 4] } else { [4, 36] });
        let call = if load {
            "ROOT(0,64,&mut ram)"
        } else {
            "ROOT(64,(-23.5f32).to_bits(),&mut ram)"
        };
        let test = r#"
fn main() {
    let mut ram = Ram::default();
    ram.words[0] = (-23.5f32).to_bits();
    assert_eq!(CALL, Ok((-23i32) as u32));
}
"#
        .replace("CALL", call)
        .replace("ROOT", &root.symbol);
        let bus = BUS.replace("0x1005", "0x1009");
        common::compile_and_run("xmm-forward", &(t.source() + &bus + &test));
    }
    // A read-only callee leaves the original argument available at both calls.
    let twice = [0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xc3];
    let t = profiled("", &twice, &leaf);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [4, 36]);
    assert!(!root.calls_host);
    // A callee writing XMM7 invalidates that argument, even after its last read.
    let overwritten = [0xf3, 0x0f, 0x2c, 0xc7, 0x0f, 0x57, 0xff, 0xc3];
    let recovered = profiled("", &twice, &overwritten);
    let root = &recovered.graph.functions[&0x1000];
    assert!(!root.calls_host);
    let test = r#"
fn main() {
    let mut ram = Ram::default();
    assert_eq!(ROOT(64,&mut ram), Ok(0));
    assert_eq!(ram.words[15], 0x100a);
}
"#;
    let bus = BUS.replace("0x1005", "[0x1005,0x100a][self.events.len()]");
    common::compile_and_run(
        "xmm-overwritten",
        &(recovered.source() + &bus + &test.replace("ROOT", &root.symbol)),
    );
    let t = profiled("[analysis]\nmax_leaf_instructions=0", &twice, &overwritten);
    // Without inlining, the first call returns the lane it overwrote.
    assert_eq!(t.extra_registers[&0x1020], ["xmm7_0"]);
    common::compile_and_run(
        "xmm-overwritten-linked",
        &(t.source()
            + &bus
            + &test
                .replace("ROOT(64,", "ROOT(64,23.5f32.to_bits(),")
                .replace("ROOT", &t.graph.functions[&0x1000].symbol)),
    );
}

#[test]
fn legacy_compare_masks_cover_all_predicates_and_preserve_scalar_high_words() {
    for imm in 0..8 {
        packed(
            &format!("sse-comparison-{imm}"),
            &[
                0x0f,
                0x10,
                0x00, // movups xmm0,[eax]
                0x0f,
                0x28,
                0xc8, // movaps xmm1,xmm0
                0x0f,
                0xc2,
                0x01,
                imm, // cmpps xmm0,[ecx],imm
                0xf3,
                0x0f,
                0xc2,
                0x09,
                imm | 0xf8, // cmpss xmm1,[ecx],imm
                0x0f,
                0x11,
                0x40,
                32, // movups [eax+32],xmm0
                0x0f,
                0x11,
                0x48,
                48, // movups [eax+48],xmm1
                0x0f,
                0x50,
                0xc0, // movmskps eax,xmm0
                0xc3,
            ],
            &r#"
fn main() {
    // Truth tables for less, equal, greater and unordered, predicate 0 in bit 0.
    let cases = [
        (0x80000001, 0, 0x96u8),
        (0x80000000, 0, 0xa5),
        (0x7f800000, 0xff800000, 0xf0),
        (0x7f800001, 0, 0x78),
        (0, 0xffc00001, 0x78),
    ];
    let events = [(false,0,16,1),(false,16,16,16),(false,16,4,1),(true,32,16,1),(true,48,16,1)];
    for start in 0..cases.len() {
        for fail_at in 1..=6 {
            let mut ram = Ram { fail_at, ..Ram::default() };
            let mut masks = [0; 4];
            let mut bits = 0;
            for n in 0..4 {
                let (a,b,truth) = cases[(start+n)%cases.len()];
                ram.words[n] = a;
                ram.words[n+4] = b;
                if truth & (1 << PRED) != 0 {
                    masks[n] = u32::MAX;
                    bits |= 1 << n;
                }
            }
            let mut expected = ram.words;
            if fail_at > 4 { expected[8..12].copy_from_slice(&masks); }
            if fail_at > 5 {
                expected[12] = masks[0];
                expected.copy_within(1..4,13);
            }
            assert_eq!(ROOT(0,16,&mut ram), if fail_at <= 5 { Err(fail_at) } else { Ok(bits) });
            assert_eq!(ram.events, &events[..fail_at.min(5)]);
            assert_eq!(ram.words, expected);
        }
    }
}"#
            .replace("PRED", &imm.to_string()),
        );
    }
}

#[test]
fn mask_extraction_uses_raw_sign_bits_and_preserves_flags() {
    packed(
        "sse-signs",
        &[
            0x0f, 0x10, 0x00, // movups xmm0,[eax]
            0xf9, // stc
            0xf3, 0x0f, 0xc2, 0xc0, 0, // cmpeqss xmm0,xmm0
            0x0f, 0x50, 0xc0, // movmskps eax,xmm0
            0x0f, 0x92, 0xc4, // setc ah
            0xc3,
        ],
        r#"
fn main() {
    let mut ram = Ram::default();
    ram.words[..4].copy_from_slice(&[0x7fc00000,0x80000000,1,0xff800001]);
    assert_eq!(ROOT(0,&mut ram), Ok(0x10a));
}"#,
    );
}

#[test]
fn legacy_compare_rejects_unmodelled_exception_and_denormal_modes() {
    for code in [
        &[0x0f, 0xc2, 0xc1, 0, 0xc3][..],
        &[0xf3, 0x0f, 0xc2, 0xc1, 0, 0xc3],
    ] {
        for setting in ["exceptions='unmasked'", "denormals_are_zero=true"] {
            let t = profiled(&format!("[target.sse]\n{setting}"), code, &[]);
            assert_eq!(t.skipped[&0x1000], "unsupported SSE comparison mode");
        }
    }
}
