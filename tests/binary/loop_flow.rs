use super::*;

const GUEST: &str = "[analysis]\nbridge_calls=true";
const CDECL: &str = "[target]\nabi='cdecl'\n[analysis]\nbridge_calls=true";

#[test]
fn skipped_call_arm_and_host_arm_rejoin_with_the_same_stack() {
    // The branch that skips the call reaches the backedge first.
    let code = [
        0x85, 0xc0, 0x74, 3, // test eax,eax; jz latch
        0x53, 0xff, 0xd0, // push ebx; call eax
        0x49, 0x75, 0xf6, 0xc3, // latch: dec ecx; jnz start; ret
    ];
    for profile in ["", CDECL] {
        assert!(profiled(profile, &code, &[]).skipped.contains_key(&0x1000));
    }
    let t = profiled(GUEST, &code, &[]);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1005)), Some(&4));
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.calls_word_host);
    let test = r#"
struct Bus { step: usize, stop: usize }
impl Bus {
    fn record(&mut self) -> Result<(), usize> {
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, usize> { unreachable!() }
    fn write(&mut self, addr: u32, width: u8, value: u32) -> Result<(), usize> {
        assert_eq!((addr, width, value), [(0xffc, 4, 4), (0xff8, 4, 0x1007)][self.step % 3]);
        self.record()
    }
}
impl Host for Bus {
    fn dispatch(&mut self, _: Transfer, _: u32, _: &[u32]) -> Result<u32, usize> { unreachable!() }
}
impl WordHost for Bus {
    fn dispatch_words<const N: usize>(&mut self, target: u32, args: &[u32]) -> Result<[u32; N], usize> {
        let n = 3 - (self.step / 3) as u32;
        assert_eq!(target, 1);
        assert_eq!(args, [1, n, 3, 4, 0xff8, 6, 7, 8, 0x1007, 4, 0, 0x1005]);
        self.record()?;
        // Returning zero on the second call skips the third one.
        Ok([u32::from(n == 3), n, 3, 4, 6, 7, 8].as_slice().try_into().unwrap())
    }
}
fn main() {
    for stop in 1..=7 {
        let mut bus = Bus { step: 0, stop };
        let got = ROOT(1, 3, 3, 4, 0x1000, 6, 7, 8, &mut bus);
        assert_eq!(got, if stop <= 6 { Err(stop) } else { Ok(0) });
        assert_eq!(bus.step, stop.min(6));
    }
}"#;
    common::compile_and_run(
        "loop-indirect-join",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
}

#[test]
fn a_loop_backedge_can_determine_one_indirect_cleanup() {
    let code = [
        0x53, 0x52, 0xff, 0xd0, // push ebx; push edx; call eax
        0x49, 0x75, 0xf9, 0xc3, // dec ecx; jnz start; ret
    ];
    let t = profiled(GUEST, &code, &[]);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1002)), Some(&8));
    let balanced = [
        0x53, 0xff, 0xd0, 0x83, 0xc4, 4, // push ebx; call eax; add esp,4
        0x49, 0x75, 0xf7, 0xc3,
    ];
    let t = profiled(CDECL, &balanced, &[]);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1001)), Some(&0));
}

#[test]
fn ambiguous_or_conflicting_indirect_loop_cleanups_stay_rejected() {
    for code in [
        // A single outstanding push across two unknown calls.
        &[0x53, 0xff, 0xd0, 0xff, 0xd2, 0x49, 0x75, 0xf8, 0xc3][..],
        // A callee cannot clean up a negative number of bytes.
        &[0xff, 0xd0, 0x83, 0xc4, 4, 0x49, 0x75, 0xf8, 0xc3],
        // Both arms contain the same call but only one pops its argument.
        &[
            0x53, 0xff, 0xd0, 0x85, 0xc0, 0x74, 3, 0x83, 0xc4, 4, 0x49, 0x75, 0xf3, 0xc3,
        ],
    ] {
        let t = profiled(GUEST, code, &[]);
        assert!(t.skipped.contains_key(&0x1000), "{code:x?}");
        assert!(t.indirect_sites.is_empty());
    }
}

// Three nested countdowns. The inner header is discovered before the middle one.
const NESTED: &[u8] = &[
    0x31, 0xc0, 0x31, 0xdb, 0x31, 0xd2, // clear eax, ebx and edx
    0x85, 0xc9, 0x74, 15, // outer: test ecx,ecx; jz done
    0x89, 0xca, // mov edx,ecx
    0x89, 0xd3, // middle: mov ebx,edx
    0x01, 0xd8, 0x4b, 0x75, 0xfb, // inner: add eax,ebx; dec ebx; jnz inner
    0x4a, 0x75, 0xf6, // dec edx; jnz middle
    0x49, 0xeb, 0xed, 0xc3, // dec ecx; jmp outer; done: ret
];

#[test]
fn three_headers_reset_inner_counters_and_keep_outer_state() {
    compiled_leaf(
        "three-nested-countdowns",
        NESTED,
        r#"
fn main() {
    for n in [0u32, 1, 2, 5, 17, 100] {
        let mut sum = 0;
        for outer in (1..=n).rev() {
            for middle in (1..=outer).rev() {
                for inner in (1..=middle).rev() {
                    sum += inner;
                }
            }
        }
        assert_eq!(ROOT(n), sum);
    }
}
"#,
    );
}

#[test]
fn extra_loop_headers_require_balanced_stacks_fresh_flags_and_branch_budget() {
    for op in [[0x50, 0x90], [0x11, 0xd8]] {
        // push eax; nop drifts on the inner latch. ADC reads a stale carry.
        let mut code = NESTED.to_vec();
        code[14..16].copy_from_slice(&op);
        assert!(profiled("", &code, &[]).skipped.contains_key(&0x1000));
    }
    let limited = profiled("[analysis]\nmax_branch_depth=2", NESTED, &[]);
    assert_eq!(limited.skipped.get(&0x1000), Some(&"branch nesting limit"));
}
