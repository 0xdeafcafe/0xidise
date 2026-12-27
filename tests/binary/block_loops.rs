use super::*;
use oxidise::binary::{Profile, translate_with_profile};

fn block_form(name: &str, config: &str, code: &[u8], callee: &[u8], reason: &str, test: &str) {
    let off = profiled(&format!("[analysis]\n{config}"), code, callee);
    assert_eq!(off.skipped.get(&0x1000), Some(&reason));
    let t = profiled(
        &format!("[analysis]\nblock_loops=true\n{config}"),
        code,
        callee,
    );
    let entry = t.graph.functions.get(&0x1000);
    let entry = entry.unwrap_or_else(|| panic!("{:?}", t.skipped));
    common::compile_and_run(name, &(t.source() + &test.replace("ROOT", &entry.symbol)));
}

const BUS: &str = r#"
struct Bus { step: usize, stop: usize, events: Vec<(bool, u32, u8, u32)> }
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        let (write, at, width, value) = self.events[self.step];
        assert_eq!((write, at, width), (false, a, w));
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(value) }
    }
    fn write(&mut self, a: u32, w: u8, value: u32) -> Result<(), usize> {
        assert_eq!(self.events[self.step], (true, a, w, value));
        self.step += 1;
        if self.step == self.stop { Err(self.step) } else { Ok(()) }
    }
}
"#;

#[test]
fn nested_transfers_keep_every_access_and_fault_in_order() {
    // row: mov ecx,ebx; rep movsb; dec edx; jnz row; mov eax,edi; ret
    let code = [0x89, 0xd9, 0xf3, 0xa4, 0x4a, 0x75, 0xf9, 0x89, 0xf8, 0xc3];
    let test = r#"
fn main() {
    for width in [0u32, 1, 3] {
        let events: Vec<_> = (0..3 * width)
            .flat_map(|n| [(false, 10 + n, 1, n ^ 0x55), (true, 100 + n, 1, n ^ 0x55)])
            .collect();
        for stop in 1..=events.len() + 1 {
            let mut bus = Bus { step: 0, stop, events: events.clone() };
            let result = ROOT(3, width, 10, 100, &mut bus);
            assert_eq!(result, if stop > events.len() { Ok(100 + 3 * width) } else { Err(stop) });
            assert_eq!(bus.step, stop.min(events.len()));
        }
    }
}
"#;
    block_form(
        "block-transfers",
        "shared_loop_exits=false",
        &code,
        &[],
        "cycle",
        &(BUS.to_owned() + test),
    );
}

#[test]
fn flags_cross_a_repeated_transfer_into_the_next_block() {
    // test eax,eax; rep movsb; adc eax,ebx; dec edx; jnz start; ret
    // CF is clear at ADC on every row, whatever ECX was.
    let code = [0x85, 0xc0, 0xf3, 0xa4, 0x11, 0xd8, 0x4a, 0x75, 0xf7, 0xc3];
    let test = r#"
fn main() {
    for (count, rows) in [(0u32, 1u32), (2, 1), (2, 4)] {
        let events = (0..count)
            .flat_map(|n| [(false, 10 + n, 1, n), (true, 100 + n, 1, n)])
            .collect::<Vec<_>>();
        let n = events.len();
        let mut bus = Bus { step: 0, stop: 0, events };
        assert_eq!(ROOT(u32::MAX, count, rows, 7, 10, 100, &mut bus), Ok(u32::MAX.wrapping_add(7 * rows)));
        assert_eq!(bus.step, n);
    }
}
"#;
    let reason = profiled("", &code, &[]).skipped[&0x1000];
    block_form(
        "block-flags",
        "",
        &code,
        &[],
        reason,
        &(BUS.to_owned() + test),
    );
}

#[test]
fn a_comparison_resumes_after_its_first_element_with_live_flags() {
    // next: mov ecx,2; xor eax,eax; repe cmpsb; je out; dec edx; jnz next;
    // out: mov eax,edx; ret
    let code = [
        0xb9, 2, 0, 0, 0, 0x31, 0xc0, 0xf3, 0xa6, 0x74, 3, 0x4a, 0x75, 0xf2, 0x89, 0xd0, 0xc3,
    ];
    let test = r#"
fn main() {
    // The first pair differs, then a full match on the second attempt.
    let events = [
        (false, 10, 1, 1), (false, 100, 1, 2),
        (false, 11, 1, 5), (false, 101, 1, 5),
        (false, 12, 1, 6), (false, 102, 1, 6),
    ];
    for stop in 0..=6 {
        let mut step = 0;
        let got = ROOT(3, 10, 100, |a, w| {
            let (_, at, width, value) = events[step];
            assert_eq!((a, w), (at, width));
            step += 1;
            if step == stop { Err(stop) } else { Ok(value) }
        });
        assert_eq!(got, if stop == 0 { Ok(2) } else { Err(stop) });
    }
}
"#;
    let reason = profiled("", &code, &[]).skipped[&0x1000];
    block_form("block-compare", "", &code, &[], reason, test);
}

#[test]
fn unexplained_stack_drift_stays_refused_in_block_form() {
    for code in [
        // start: push eax; dec ecx; jnz start; ret
        &[0x50, 0x49, 0x75, 0xfc, 0xc3][..],
        // Two indirect calls whose cleanup nothing determines.
        &[0x53, 0xff, 0xd0, 0xff, 0xd2, 0x49, 0x75, 0xf8, 0xc3],
    ] {
        let t = profiled("[analysis]\nbridge_calls=true\nblock_loops=true", code, &[]);
        assert!(t.skipped.contains_key(&0x1000), "{code:x?}");
    }
}

#[test]
fn a_function_that_never_returns_still_links_to_its_caller() {
    // call 1020; ret / 1020: write [ecx] = eax; jmp 1020
    let code = [0xe8, 27, 0, 0, 0, 0xc3];
    let t = profiled(
        "[analysis]\nblock_loops=true",
        &code,
        &[0x89, 0x01, 0xeb, 0xfc],
    );
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.linked_targets, [0x1020]);
    let test = r#"
struct Bus(u32);
impl Memory for Bus {
    type Error = u32;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, u32> { unreachable!() }
    fn write(&mut self, a: u32, _: u8, v: u32) -> Result<(), u32> {
        assert_eq!((a, v), if self.0 == 0 { (0xffc, 0x1005) } else { (8, 42) });
        self.0 += 1;
        if self.0 == 5 { Err(5) } else { Ok(()) }
    }
}
fn main() { assert_eq!(ROOT(42, 8, 0x1000, &mut Bus(0)), Err(5)); }
"#;
    common::compile_and_run(
        "block-diverges",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}

#[test]
fn code_inside_a_frame_returns_its_registers_flags_and_stack_pointer() {
    // 1000: push ebx; cmp eax,ecx; 1003: jl 1007; mov eax,ecx; 1007: pop ebx; ret 4
    let mut image = fixture(&[0x1000, 0x1003]);
    image[0x100..0x10b].copy_from_slice(&[0x53, 0x39, 0xc8, 0x7c, 2, 0x89, 0xc8, 0x5b, 0xc2, 4, 0]);
    let parse = |text| Profile::from_toml(text).unwrap();
    let off = translate_with_profile(&image, &parse("")).unwrap();
    assert!(off.skipped.contains_key(&0x1003));
    let t = translate_with_profile(&image, &parse("[analysis]\nstack_results=true")).unwrap();
    assert!(t.stack_results.contains(&0x1003), "{:?}", t.skipped);
    assert!(!t.stack_results.contains(&0x1000));
    assert_eq!(t.extra_registers[&0x1003], ["ebx", "esp"]);
    let test = r#"
fn main() {
    let read = |a: u32, w: u8| {
        assert_eq!((a, w), (0x1000, 4));
        Ok::<_, ()>(77u32)
    };
    // JL tests SF != OF.
    for (flags, value) in [(0u32, 9), (0x80, 5), (0x800, 5), (0x880, 9), (0x41, 9)] {
        assert_eq!(ROOT(5, 9, 0x1000, flags, read), Ok((value, 77, 0x100c)));
    }
    assert_eq!(ROOT(5, 9, 0x1000, 0, |a, _| Err::<u32, _>(a)), Err(0x1000));
}
"#;
    common::compile_and_run(
        "stack-result",
        &(t.source() + &test.replace("ROOT", &t.graph.functions[&0x1003].symbol)),
    );
}

#[test]
fn a_bridge_takes_its_cleanup_from_a_return_beside_a_tail_jump() {
    let code = [0x53, 0xe8, 26, 0, 0, 0, 0xc3]; // push ebx; call 1020; ret
    // rdpmc; je 1026; jmp eax; 1026: ret 4
    let callee = [0x0f, 0x33, 0x74, 2, 0xff, 0xe0, 0xc2, 4, 0];
    let strict = profiled("[analysis]\nbridge_calls=true", &code, &callee);
    assert!(strict.skipped.contains_key(&0x1000));
    let t = profiled(
        "[analysis]\nbridge_calls=true\npartial_cleanup=true",
        &code,
        &callee,
    );
    assert_eq!(t.bridges.get(&0x1020), Some(&4));
    assert!(t.graph.functions[&0x1000].calls_word_host);
}

#[test]
fn blocks_replace_a_structured_form_that_repeats_too_much_code() {
    // tests times: shr eax,1; jnc skip; inc ecx; skip:   then mov eax,ecx; ret
    let source = |tests: usize, blocks: bool| {
        let mut code = [0xd1, 0xe8, 0x73, 0x01, 0x41].repeat(tests);
        code.extend([0x89, 0xc8, 0xc3]);
        let config = format!(
            "[analysis]\nbranch_joins=false\nmax_expanded_instructions=65536\nblock_loops={blocks}"
        );
        let t = profiled(&config, &code, &[]);
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        (t.source(), t.graph.functions[&0x1000].symbol.clone())
    };
    // A small function keeps its structure.
    assert_eq!(source(3, true), source(3, false));
    let (structured, _) = source(12, false);
    let (blocks, symbol) = source(12, true);
    assert!(blocks.len() * 4 < structured.len());
    let test = "
fn main() {
    for n in 0..1u32 << 13 {
        assert_eq!(ROOT(n, 7), 7 + (n & 0xfff).count_ones());
    }
}
";
    common::compile_and_run(
        "blocks-replace-repeated-code",
        &(blocks + &test.replace("ROOT", &symbol)),
    );
}

const PARTIAL: &str = "[analysis]\nbridge_calls=true\npartial_cleanup=true";

#[test]
fn a_bridge_reads_a_table_that_stands_right_before_its_cases() {
    let code = [0x53, 0xe8, 26, 0, 0, 0, 0xc3]; // push ebx; call 1020; ret
    let callee = [
        0x0f, 0x33, // rdpmc
        0xff, 0x24, 0x85, 0x2c, 0x10, 0, 0, // jmp [eax*4+102c]
        0xcc, 0xcc, 0xcc, //
        0x34, 0x10, 0, 0, 0x38, 0x10, 0, 0, // the table: 1034, 1038
        0xc2, 4, 0, 0xcc, 0xc2, 4, 0, // ret 4; int3; ret 4
    ];
    let t = profiled(PARTIAL, &code, &callee);
    assert_eq!(t.bridges.get(&0x1020), Some(&4), "{:?}", t.skipped);
}

#[test]
fn a_callee_that_only_jumps_away_gets_its_cleanup_at_each_call() {
    // push ebx; call 1020; ret
    let code = [0x53, 0xe8, 26, 0, 0, 0, 0xc3];
    // rdpmc; jmp eax
    let t = profiled(PARTIAL, &code, &[0x0f, 0x33, 0xff, 0xe0]);
    assert!(!t.bridges.contains_key(&0x1020));
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1001)), Some(&4));
    assert!(t.graph.functions[&0x1000].calls_word_host);
    // call 1020; ret
    let t = profiled(
        PARTIAL,
        &[0xe8, 27, 0, 0, 0, 0xc3],
        &[0x0f, 0x33, 0xff, 0xe0],
    );
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1000)), Some(&0));
}

#[test]
fn a_callee_that_never_returns_needs_no_cleanup() {
    let code = [0x53, 0xe8, 26, 0, 0, 0, 0x5b, 0xc3]; // push ebx; call 1020; pop ebx; ret
    let t = profiled(PARTIAL, &code, &[0x0f, 0x33, 0xcc]); // rdpmc; int3
    assert_eq!(t.bridges.get(&0x1020), Some(&0));
    assert!(t.graph.functions.contains_key(&0x1000));
}

const RECOVER: &str = "[analysis]\nbridge_calls=true\npartial_cleanup=true\nblock_loops=true";

#[test]
fn a_call_that_combines_two_floats_leaves_one() {
    // test eax,eax; je 1010; fld [ecx]; fld [ecx]; call 1020; fstp [ecx]; 1010: ret
    let code = [
        0x85, 0xc0, 0x74, 0x0c, 0xd9, 0x01, 0xd9, 0x01, 0xe8, 19, 0, 0, 0, 0xd9, 0x19, 0x90, 0xc3,
    ];
    let t = profiled(RECOVER, &code, &[0x0f, 0x33, 0xc3]); // rdpmc; ret
    let f = t.graph.functions.get(&0x1000);
    assert!(f.is_some_and(|f| f.calls_word_host), "{:?}", t.skipped);
}

#[test]
fn arguments_can_belong_to_a_later_call_or_to_the_caller() {
    let config = "[analysis]\nbridge_calls=true\nblock_loops=true";
    // L: push 1; push 2; push 3; call [esi]; call 1020; push 5; call [esi]
    //    dec edi; jnz L; ret.  1020: ret 8
    let split = [
        0x6a, 1, 0x6a, 2, 0x6a, 3, 0xff, 0x16, 0xe8, 0x13, 0, 0, 0, 0x6a, 5, 0xff, 0x16, 0x4f,
        0x75, 0xec, 0xc3,
    ];
    // L: push 1; call [esi]; push 2; call 1020; add esp,8; push 3; call [esi]
    //    dec edi; jnz L; ret.  1020: ret
    let shared = [
        0x6a, 1, 0xff, 0x16, 0x6a, 2, 0xe8, 0x15, 0, 0, 0, 0x83, 0xc4, 8, 0x6a, 3, 0xff, 0x16,
        0x4f, 0x75, 0xeb, 0xc3,
    ];
    for (code, callee, want) in [
        (&split[..], &[0xc2, 8, 0][..], [(0x1006, 4), (0x100f, 4)]),
        (&shared, &[0xc3], [(0x1002, 0), (0x1010, 4)]),
    ] {
        let t = profiled(config, code, callee);
        assert!(!t.skipped.contains_key(&0x1000), "{:?}", t.skipped);
        for (site, bytes) in want {
            assert_eq!(t.indirect_sites[&(0x1000, site)], bytes, "{site:x}");
        }
    }
}

#[test]
fn code_inside_a_frame_keeps_its_recounted_cleanups() {
    // 1000: push ebx; test eax,eax; 1003: push 1; call 1020; add esp,4
    // call [esi]; dec edi; jnz 1003; pop ebx; ret.  1020: ret
    // Only the count over whole paths shows that the second call has no
    // arguments. The last lift has to count the same way.
    let mut image = fixture(&[0x1000, 0x1003]);
    let code = [
        0x53, 0x85, 0xc0, 0x6a, 1, 0xe8, 0x16, 0, 0, 0, 0x83, 0xc4, 4, 0xff, 0x16, 0x4f, 0x75,
        0xf1, 0x5b, 0xc3,
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120] = 0xc3;
    let config = "[analysis]\nbridge_calls=true\nblock_loops=true\nstack_results=true";
    let t = translate_with_profile(&image, &Profile::from_toml(config).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.indirect_sites[&(0x1003, 0x100d)], 0);
}

#[test]
fn nothing_follows_a_call_that_never_returns() {
    // test eax,eax; je +3; ret 8; push 1; call 1020; ret.  1020: jmp 1020
    // The last RET belongs to another function, so its frame does not matter.
    let code = [
        0x85, 0xc0, 0x74, 3, 0xc2, 8, 0, 0x6a, 1, 0xe8, 0x12, 0, 0, 0, 0xc3,
    ];
    let t = profiled("[analysis]\nblock_loops=true", &code, &[0xeb, 0xfe]);
    assert!(!t.skipped.contains_key(&0x1000), "{:?}", t.skipped);
}

#[test]
fn blocks_learn_a_cleanup_that_the_repeated_form_never_needed() {
    // push ebp; mov ebp,esp; test cl,1; jz skip;
    // push 3; push 2; push 1; call [eax]; skip:
    // then tests times: shr eax,1; jnc next; inc ecx; next:
    // mov eax,ecx; leave; ret
    let translate = |blocks: bool| {
        let mut code = vec![0x55, 0x8b, 0xec, 0xf6, 0xc1, 1, 0x74, 8];
        code.extend([0x6a, 3, 0x6a, 2, 0x6a, 1, 0xff, 0x10]);
        code.extend([0xd1, 0xe8, 0x73, 0x01, 0x41].repeat(12));
        code.extend([0x89, 0xc8, 0xc9, 0xc3]);
        let config = format!(
            "[analysis]\nbridge_calls=true\nbranch_joins=false\nmax_expanded_instructions=65536\nblock_loops={blocks}"
        );
        let t = profiled(&config, &code, &[]);
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        t
    };
    // Paths that never meet can end with any stack depth before LEAVE.
    let repeated = translate(false);
    // They meet after the call here, so the callee must have removed 12 bytes.
    let blocks = translate(true);
    assert_eq!(blocks.indirect_sites.get(&(0x1000, 0x100e)), Some(&12));
    assert!(blocks.source().len() * 4 < repeated.source().len());
}

#[test]
fn cases_of_an_unguarded_table_share_the_code_behind_them() {
    let mut code = vec![
        0x83, 0xe0, 3, // and eax,3
        0xff, 0x24, 0x85, 0x54, 0x10, 0, 0, // jmp [eax*4+1054]
        0x41, 0xeb, 7, // 100a: inc ecx; jmp 1014
        0x41, 0x41, 0xeb, 3, // 100d: inc ecx; inc ecx; jmp 1014
        0x41, 0x41, 0x41, // 1011: three times inc ecx
    ];
    // 1014, twelve times: shr edx,1; jnc skip; inc ecx; skip:
    code.extend([0xd1, 0xea, 0x73, 0x01, 0x41].repeat(12));
    code.extend([0x89, 0xc8, 0xc3, 0xcc]); // mov eax,ecx; ret
    for case in [0x100au32, 0x100d, 0x1011, 0x1014] {
        code.extend(case.to_le_bytes());
    }
    let t = profiled(
        "[analysis]\nbranch_joins=false\nmax_expanded_instructions=65536\nblock_loops=true",
        &code,
        &[],
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let source = t.source();
    // One copy of each test, whichever case leads to it.
    let tests = source.matches("& 1u32) == 0u32").count();
    assert_eq!(tests, 12, "{source}");
    let test = "
struct Table;
impl Memory for Table {
    type Error = TargetError;
    fn read(&mut self, a: u32, _: u8) -> Result<u32, TargetError> {
        Ok([0x100a, 0x100d, 0x1011, 0x1014][((a - 0x1054) / 4) as usize])
    }
    fn write(&mut self, _: u32, _: u8, _: u32) -> Result<(), TargetError> { unreachable!() }
}
fn main() {
    for n in 0..1u32 << 14 {
        let case = n >> 12;
        let added = (case + 1) % 4;
        let answer = 7 + added + (n & 0xfff).count_ones();
        assert_eq!(ROOT(case, 7, n & 0xfff, &mut Table), Ok(answer));
    }
}
";
    let symbol = &t.graph.functions[&0x1000].symbol;
    common::compile_and_run(
        "cases-share-code",
        &(source + &test.replace("ROOT", symbol)),
    );
}
