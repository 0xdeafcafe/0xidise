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
fn cleanup_after_a_repeat_uses_the_exit_once_and_preserves_every_fault() {
    // rep movsd; push 42; call eax; ret
    let code = [0xf3, 0xa5, 0x6a, 42, 0xff, 0xd0, 0xc3];
    let t = profiled(GUEST, &code, &[]);
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.calls_word_host);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1004)], 4);
    assert!(t.cleanup_report().contains("00001000\t00001004\t4\tpaths"));
    for profile in [
        "",
        CDECL,
        "[analysis]\nbridge_calls=true\nmulti_call_cleanup='off'",
    ] {
        assert!(profiled(profile, &code, &[]).skipped.contains_key(&0x1000));
    }
    // One arm removes the argument itself. No contract satisfies both.
    let conflict = [
        0xf3, 0xa5, 0x6a, 42, 0xff, 0xd0, 0x85, 0xc0, 0x74, 3, 0x83, 0xc4, 4, 0xc3,
    ];
    assert!(
        profiled(GUEST, &conflict, &[])
            .skipped
            .contains_key(&0x1000)
    );
    let test = r#"
struct Bus { step: usize, stop: usize, count: usize }
impl Bus {
    fn event(&mut self) -> Result<(), usize> {
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        assert!(self.step < 2*self.count);
        assert_eq!((self.step % 2, a, w), (0, 0x200 + 2*self.step as u32, 4));
        self.event()?;
        Ok(a)
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        assert_eq!(w, 4);
        if self.step < 2*self.count {
            let offset = 4*(self.step/2) as u32;
            assert_eq!((self.step % 2, a, v), (1, 0x300 + offset, 0x200 + offset));
        } else {
            assert_eq!((a,v), [(0xffc,42),(0xff8,0x1006)][self.step-2*self.count]);
        }
        self.event()
    }
}
impl Host for Bus {
    fn dispatch(&mut self, _: Transfer, _: u32, _: &[u32]) -> Result<u32, usize> { unreachable!() }
}
impl WordHost for Bus {
    fn dispatch_words<const N: usize>(&mut self, target: u32, args: &[u32]) -> Result<[u32;N], usize> {
        assert_eq!((target, self.step), (1, 2*self.count+2));
        let n = 4*self.count as u32;
        assert_eq!(args, [1,0,3,4,0xff8,6,0x200+n,0x300+n,0x1006,4,0,0x1004]);
        self.event()?;
        Ok([9,0,3,4,6,7,8].as_slice().try_into().unwrap())
    }
}
fn main() {
    for count in [0, 1, 3] {
        let steps = 2*count+3;
        for stop in 1..=steps+1 {
            let mut bus = Bus { step:0, stop, count };
            let got = ROOT(1,count as u32,3,4,0x1000,6,0x200,0x300,&mut bus);
            assert_eq!(got, if stop<=steps {Err(stop)} else {Ok(9)});
            assert_eq!(bus.step,stop.min(steps));
        }
    }
}"#;
    common::compile_and_run(
        "cleanup-after-repeat",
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

// Even iterations leave the numeric interval from the header to the latch,
// store the new accumulator, then jump back to the common decrement.
const OUT_OF_LINE: &[u8] = &[
    0x85, 0xc9, 0x74, 9, // test ecx,ecx; jz done
    0xf6, 0xc1, 1, 0x74, 5,    // test cl,1; jz even
    0x40, // inc eax
    0x49, 0x75, 0xf3, 0xc3, // latch: dec ecx; jnz start; done: ret
    0x01, 0xd0, 0x89, 0x06, // even: add eax,edx; mov [esi],eax
    0x83, 0xc6, 4, 0xeb, 0xf3, // add esi,4; jmp latch
];

#[test]
fn out_of_line_arm_rejoins_with_live_values_and_preserves_store_faults() {
    let disabled = profiled("[analysis]\nshared_loop_exits=false", OUT_OF_LINE, &[]);
    assert_eq!(disabled.skipped.get(&0x1000), Some(&"cycle"));
    compiled_leaf(
        "out-of-line-loop",
        OUT_OF_LINE,
        r#"
struct Bus { step: usize, stop: usize }
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, usize> { unreachable!() }
    fn write(&mut self, addr: u32, width: u8, value: u32) -> Result<(), usize> {
        assert_eq!((addr, width, value), [(0x20, 4, 12), (0x24, 4, 23)][self.step]);
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(()) }
    }
}
fn main() {
    for stop in 1..=3 {
        let mut bus = Bus { step: 0, stop };
        assert_eq!(ROOT(1, 0, 10, 0x20, &mut bus), Ok(1));
        assert_eq!(ROOT(1, 5, 10, 0x20, &mut bus), if stop <= 2 { Err(stop) } else { Ok(24) });
        assert_eq!(bus.step, stop.min(2));
    }
}
"#,
    );
    let mut drift = OUT_OF_LINE.to_vec();
    drift[14..16].copy_from_slice(&[0x50, 0x90]); // push eax; nop
    assert!(profiled("", &drift, &[]).skipped.contains_key(&0x1000));
}

#[test]
fn restoring_esp_in_a_shared_earlier_epilogue_is_not_a_loop_update() {
    let code = [
        0x55, 0x89, 0xe5, // push ebp; mov ebp,esp
        0x85, 0xc9, 0x75, 5, // test ecx,ecx; jnz body
        0x89, 0xec, 0x5d, 0xeb, 6, // cleanup: mov esp,ebp; pop ebp; jmp done
        0x40, 0x49, 0x75, 0xf3, // body: inc eax; dec ecx; jnz header
        0xeb, 0xf5, 0xc3, // jmp cleanup; done: ret
    ];
    compiled_leaf(
        "shared-earlier-epilogue",
        &code,
        r#"
struct Bus(u32);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, addr: u32, width: u8) -> Result<u32, ()> {
        assert_eq!((self.0, addr, width), (1, 0xfc, 4));
        self.0 += 1;
        Ok(42)
    }
    fn write(&mut self, addr: u32, width: u8, value: u32) -> Result<(), ()> {
        assert_eq!((self.0, addr, width, value), (0, 0xfc, 4, 42));
        self.0 += 1;
        Ok(())
    }
}
fn main() {
    for n in [0u32, 1, 9] {
        let mut bus = Bus(0);
        assert_eq!(ROOT(7, n, 0x100, 42, &mut bus), Ok(7 + n));
        assert_eq!(bus.0, 2);
    }
}
"#,
    );
}

#[test]
fn matching_loop_exits_share_one_faulting_cleanup() {
    let code = [
        0x85, 0xc9, 0x74, 8, // test ecx,ecx; jz done
        0x85, 0xd2, 0x74, 4, // test edx,edx; jz done
        0x40, 0x49, 0xeb, 0xf4, // inc eax; dec ecx; jmp start
        0x89, 0x46, 4, 0xc3, // done: mov [esi+4],eax; ret
    ];
    let t = profiled("", &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert!(f.source.contains("break;"), "{}", f.source);
    assert_eq!(f.source.matches(".write(").count(), 1, "{}", f.source);
    compiled_leaf(
        "shared-faulting-exit",
        &code,
        r#"
struct Bus(Option<u32>,bool);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, _:u32,_:u8)->Result<u32,()> { unreachable!() }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()> {
        assert_eq!((a,w,Some(x)),(36,4,self.0.take()));
        if self.1 { Err(()) } else { Ok(()) }
    }
}
fn main(){
    for (count,run,x) in [(0,1,7),(4,0,7),(4,1,11)]{
        for fault in [true,false]{
            let mut bus=Bus(Some(x),fault);
            assert_eq!(ROOT(7,count,run,32,&mut bus),if fault {Err(())} else {Ok(x)});
            assert_eq!(bus.0,None);
        }
    }
}
"#,
    );
}
