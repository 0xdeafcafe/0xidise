use super::*;

// Copy a variable number of bytes, append a word, and repeat for each row.
const ROWS: &[u8] = &[
    0x89, 0xd9, // row: mov ecx,ebx
    0xf3, 0xa4, // rep movsb
    0xb9, 1, 0, 0, 0, // mov ecx,1
    0xf3, 0xab, // rep stosd
    0x4a, 0x75, 0xf2, // dec edx; jnz row
    0x89, 0xf8, 0xc3, // mov eax,edi; ret
];

#[test]
fn repeated_transfers_resume_the_outer_loop_and_keep_fault_order() {
    let disabled = profiled("[analysis]\nshared_loop_exits=false", ROWS, &[]);
    assert_eq!(disabled.skipped.get(&0x1000), Some(&"cycle"));
    compiled_leaf(
        "repeated-row-transfers",
        ROWS,
        r#"
struct Bus { step: usize, stop: usize, events: Vec<(bool, u32, u8, u32)> }
impl Bus {
    fn check(&mut self, event: (bool, u32, u8, u32)) -> Result<(), usize> {
        assert_eq!(self.events[self.step], event);
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        self.check((false, a, w, a))?;
        Ok(a)
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), usize> {
        self.check((true, a, w, value))
    }
}
fn main() {
    for width in [0u32, 1, 3] {
        let mut events = Vec::new();
        let (mut src, mut dst) = (10, 100);
        for _ in 0..3 {
            for _ in 0..width {
                events.push((false, src, 1, src));
                events.push((true, dst, 1, src));
                src += 1;
                dst += 1;
            }
            events.push((true, dst, 4, 0x1234));
            dst += 4;
        }
        for stop in 1..=events.len()+1 {
            let mut bus = Bus { step: 0, stop, events: events.clone() };
            let result = ROOT(0x1234, 3, width, 10, 100, &mut bus);
            assert_eq!(result, if stop > events.len() { Ok(dst) } else { Err(stop) });
            assert_eq!(bus.step, stop.min(events.len()));
        }
    }
}
"#,
    );
}

#[test]
fn repeat_headers_still_require_a_known_stack_and_fresh_flags() {
    for code in [
        // push eax; rep movsb; pop eax; dec edx; jnz start; ret
        &[0x50, 0xf3, 0xa4, 0x58, 0x4a, 0x75, 0xf9, 0xc3][..],
        // test eax,eax; rep movsb; adc eax,ebx; dec edx; jnz start; ret
        &[0x85, 0xc0, 0xf3, 0xa4, 0x11, 0xd8, 0x4a, 0x75, 0xf7, 0xc3],
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
    for limit in ["max_branch_depth=2", "max_expanded_instructions=6"] {
        let profile = format!("[analysis]\n{limit}");
        assert!(profiled(&profile, ROWS, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn guarded_cases_rejoin_a_loop_latch_using_each_live_target() {
    use oxidise::binary::{Profile, translate_with_profile};
    let mut image = caller(
        &[
            0x83, 0xf9, 1, 0x77, 0x1b, // cmp ecx,1; ja latch
            0xff, 0x24, 0x8d, 0xc0, 0x10, 0, 0, // jmp [ecx*4+10c0]
        ],
        &[0x4a, 0x75, 0xdd, 0xc3], // latch: dec edx; jnz start; ret
    );
    image[0x140..0x143].copy_from_slice(&[0x40, 0xeb, 0xdd]); // inc eax; jmp latch
    image[0x150..0x155].copy_from_slice(&[0x83, 0xc0, 3, 0xeb, 0xcb]); // add eax,3; jmp latch
    put(&mut image, 0x1c0, 0x1040);
    put(&mut image, 0x1c4, 0x1050);

    for setting in ["shared_loop_exits=false", "jump_tables=false"] {
        let config = Profile::from_toml(&format!("[analysis]\n{setting}")).unwrap();
        let disabled = translate_with_profile(&image, &config).unwrap();
        assert!(disabled.skipped.contains_key(&0x1000));
    }
    let t = translate(&image).unwrap();
    assert_eq!(t.graph.functions.len(), 1);
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    let test = r#"
#[derive(Debug, PartialEq)]
enum Fault { Access, Target(u32) }
impl From<TargetError> for Fault {
    fn from(e: TargetError) -> Self { Self::Target(e.actual) }
}
struct Bus { step: usize, second: Result<u32, Fault> }
impl Memory for Bus {
    type Error = Fault;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, Fault> {
        assert_eq!((a, w), (0x10c0, 4));
        self.step += 1;
        match self.step {
            1 | 3 => Ok(0x1040),
            2 => std::mem::replace(&mut self.second, Err(Fault::Access)),
            _ => panic!(),
        }
    }
    fn write(&mut self, _: u32, _: u8, _: u32) -> Result<(), Fault> { unreachable!() }
}
fn main() {
    for (second, expected, steps) in [
        (Ok(0x1050), Ok(15), 3),
        (Ok(0x1053), Err(Fault::Target(0x1053)), 2),
        (Err(Fault::Access), Err(Fault::Access), 2),
    ] {
        let mut bus = Bus { step: 0, second };
        assert_eq!(ROOT(10, 2, 3, &mut bus), Ok(10));
        assert_eq!(bus.step, 0);
        assert_eq!(ROOT(10, 0, 3, &mut bus), expected);
        assert_eq!(bus.step, steps);
    }
}
"#;
    common::compile_and_run(
        "loop-switch",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
    image[0x140] = 0x50; // push eax on just one arm
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
}

#[test]
fn three_loop_exits_share_one_tail_without_raising_the_instruction_limit() {
    let code = [
        0x85, 0xc9, 0x74, 8, // test ecx,ecx; jz done
        0x85, 0xd2, 0x74, 4, // test edx,edx; jz done
        0x40, 0x49, 0x75, 0xf4, // inc eax; dec ecx; jnz start
        0x83, 0xc0, 7, 0x89, 0x06, 0xc3, // done: add eax,7; mov [esi],eax; ret
    ];
    let limits = "[analysis]\nmax_expanded_instructions=10";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.source.matches(".write(").count(), 1);
    let test = r#"
struct Bus(Option<u32>, bool);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, _: u32, _: u8) -> Result<u32, ()> { unreachable!() }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), ()> {
        assert_eq!((a, w, Some(value)), (20, 4, self.0.take()));
        if self.1 { Err(()) } else { Ok(()) }
    }
}
fn main() {
    for (count, enabled, expected) in [(0, 1, 10), (4, 0, 10), (4, 1, 14)] {
        for fault in [false, true] {
            let mut bus = Bus(Some(expected), fault);
            let result = ROOT(3, count, enabled, 20, &mut bus);
            assert_eq!(result, if fault { Err(()) } else { Ok(expected) });
            assert!(bus.0.is_none());
        }
    }
}
"#;
    common::compile_and_run(
        "three-loop-exits",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    for cfg in [
        format!("{limits}\nshared_loop_exits=false"),
        limits.replace("10", "9"),
    ] {
        assert!(
            profiled(&cfg, &code, &[]).skipped.contains_key(&0x1000),
            "{cfg}"
        );
    }
}

#[test]
fn a_balanced_push_pop_branch_keeps_the_actual_read_and_both_faults() {
    let code = [
        0x85, 0xc9, 0x74, 2, // test ecx,ecx; jz tail
        0x50, 0x58, // push eax; pop eax
        0x40, 0xc3, // tail: inc eax; ret
    ];
    let limits = "[analysis]\nmax_expanded_instructions=6";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert!(!f.checks_frame);
    let test = r#"
struct Bus(u8, u8);
impl Memory for Bus {
    type Error = u8;
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), u8> {
        assert_eq!((self.0, a, w, v), (0, 96, 4, 10));
        self.0 += 1;
        if self.1 == 1 { Err(1) } else { Ok(()) }
    }
    fn read(&mut self, a: u32, w: u8) -> Result<u32, u8> {
        assert_eq!((self.0, a, w), (1, 96, 4));
        self.0 += 1;
        if self.1 == 2 { Err(2) } else { Ok(71) }
    }
}
fn main() {
    for stop in 1..=3 {
        let mut bus = Bus(0, stop);
        assert_eq!(ROOT(10, 0, 100, &mut bus), Ok(11));
        assert_eq!(bus.0, 0);
        let got = ROOT(10, 1, 100, &mut bus);
        assert_eq!(got, if stop <= 2 { Err(stop) } else { Ok(72) });
        assert_eq!(bus.0, stop.min(2));
    }
}
"#;
    common::compile_and_run(
        "balanced-push-pop-join",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    let mut drift = code;
    drift[5] = 0x90; // nop instead of pop
    assert!(profiled("", &drift, &[]).skipped.contains_key(&0x1000));
}

#[test]
fn only_dead_or_redefined_xmm_lanes_may_be_absent_at_a_join() {
    let mut code = vec![
        0x85, 0xc9, 0x74, 4, // test ecx,ecx; jz tail
        0xf3, 0x0f, 0x10, 0x00, // movss xmm0,[eax]
        0x40, 0xc3, // tail: inc eax; ret
    ];
    let cfg = "[analysis]\nxmm_inputs=false\nmax_expanded_instructions=5";
    let t = profiled(cfg, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    let test = r#"
fn main() {
    assert_eq!(ROOT(40, 0, |_, _| -> Result<u32, ()> { panic!() }), Ok(41));
    assert_eq!(ROOT(40, 1, |a, w| { assert_eq!((a,w), (40,4)); Err(1) }), Err(1));
}
"#;
    common::compile_and_run(
        "dead-xmm-join",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    code.splice(8..9, [0x66, 0x0f, 0x7e, 0xc0]); // movd eax,xmm0
    assert!(profiled(cfg, &code, &[]).skipped.contains_key(&0x1000));
}

#[test]
fn out_of_line_exit_adjustments_feed_the_shared_suffix_once() {
    let code = [
        0x85, 0xc9, 0x74, 8, // test ecx,ecx; jz exhausted
        0x85, 0xd2, 0x74, 7, // test edx,edx; jz cancelled
        0x40, 0x49, 0xeb, 0xf4, // inc eax; dec ecx; jmp start
        0x48, 0xeb, 3, // exhausted: dec eax; jmp done
        0x83, 0xc0, 2, // cancelled: add eax,2
        0x83, 0xc0, 7, 0xc3, // done: add eax,7; ret
    ];
    let limits = "[analysis]\nmax_expanded_instructions=12";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.source.matches("wrapping_add(7)").count(), 1);
    let test = r#"
fn main() {
    assert_eq!(ROOT(4, 0, 0), 10);
    assert_eq!(ROOT(4, 1, 0), 13);
    assert_eq!(ROOT(4, 5, 1), 15);
}
"#;
    common::compile_and_run(
        "adjusted-loop-exits",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    let mut drift = code;
    drift[12] = 0x50; // push eax on one exit only
    assert!(profiled(limits, &drift, &[]).skipped.contains_key(&0x1000));
}

#[test]
fn shared_loop_latch_after_an_optional_call_preserves_registers_and_faults() {
    let code = [
        0x85, 0xc9, 0x74, 16, // test ecx,ecx; jz done
        0x85, 0xd2, 0x74, 5, // test edx,edx; jz latch
        0xe8, 19, 0, 0, 0, // call 1020
        0x85, 0xdb, 0x74, 3, // latch: test ebx,ebx; jz done
        0x49, 0x75, 0xec, // dec ecx; jnz start
        0x83, 0xc0, 7, 0xc3, // done: add eax,7; ret
    ];
    let limits = "[analysis]\nmax_expanded_instructions=11";
    let t = profiled(limits, &code, &[0x40, 0xc3]); // inc eax; ret
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.linked_targets, [0x1020]);
    let test = r#"
struct Bus(usize, usize);
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, usize> { unreachable!() }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), usize> {
        assert_eq!((a, w, value), (96, 4, 0x100d));
        self.0 += 1;
        if self.0 == self.1 { Err(self.0) } else { Ok(()) }
    }
}
fn main() {
    for stop in 1..=4 {
        let mut bus = Bus(0, stop);
        assert_eq!(ROOT(2, 3, 0, 1, 100, &mut bus), Ok(9));
        assert_eq!(bus.0, 0);
        let got = ROOT(2, 3, 1, 1, 100, &mut bus);
        assert_eq!(got, if stop > 3 { Ok(12) } else { Err(stop) });
        assert_eq!(bus.0, stop.min(3));
    }
    assert_eq!(ROOT(2, 3, 1, 0, 100, &mut Bus(0, 2)), Ok(10));
}
"#;
    common::compile_and_run(
        "shared-call-latch",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}

#[test]
fn live_x87_value_stays_in_each_arm_until_the_balanced_exit() {
    let code = [
        0x85, 0xc9, 0x74, 13, // test ecx,ecx; jz done
        0xd9, 0x06, // fld dword [esi]
        0x85, 0xd2, 0x74, 2, // test edx,edx; jz store
        0xd9, 0xe0, // fchs
        0xd9, 0x1f, // store: fstp dword [edi]
        0x49, 0x75, 0xef, // dec ecx; jnz start
        0x83, 0xc0, 7, 0xc3, // done: add eax,7; ret
    ];
    // Both arms need their own store, decrement and latch. Only the
    // post-loop arithmetic and return can be shared.
    let limits = "[analysis]\nmax_expanded_instructions=14";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    let test = r#"
struct Bus(usize, u32);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        assert_eq!((a, w, self.0 % 2), (64, 4, 0));
        self.0 += 1;
        Ok(1.0f32.to_bits())
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), ()> {
        assert_eq!((a, w, self.0 % 2, value), (68, 4, 1, self.1));
        self.0 += 1;
        Ok(())
    }
}
fn main() {
    for negate in [0, 1] {
        let mut bus = Bus(0, (if negate == 0 { 1.0f32 } else { -1.0f32 }).to_bits());
        assert_eq!(ROOT(2, 3, negate, 64, 68, &mut bus), Ok(9));
        assert_eq!(bus.0, 6);
    }
}
"#;
    common::compile_and_run(
        "live-fp-loop-exit",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}

#[test]
fn retry_long_straight_line_body_respects_the_configured_cap() {
    // A linked caller and an unrolled leaf larger than the first pass.
    let mut image = fixture(&[]);
    let size = 0x20 + 2051;
    image.resize(0x100 + size, 0x90);
    image[0x100..].fill(0x90);
    put(&mut image, 44, 1);
    put(&mut image, 52 + 16, size as u32);
    put(&mut image, 52 + 20, size as u32);
    image[0x100..0x106].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x120 + 2049..].copy_from_slice(&[0x40, 0xc3]);
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020]);
    let mut profile = oxidise::binary::Profile::default();
    profile.analysis.max_expanded_instructions = 2050;
    let limited = oxidise::binary::translate_with_profile(&image, &profile).unwrap();
    assert_eq!(limited.skipped[&0x1020], "expanded instruction limit");
    assert_eq!(limited.skipped[&0x1000], "unsupported callee");
}
