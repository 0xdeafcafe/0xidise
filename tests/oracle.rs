//! The replay command on a small synthetic image.
use oxidise::binary::Profile;
use oxidise::binary::oracle::{Options, Report, Verdict, replay};
use oxidise::signatures::Table;

fn put(image: &mut [u8], offset: usize, value: u32) {
    image[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// An ELF32 with code at 0x1000 and writable data at 0x4000.
fn image(code: &[(usize, &[u8])]) -> Vec<u8> {
    let mut image = vec![0u8; 0x300];
    image[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    for (offset, value) in [
        (16, 0x0003_0002),
        (20, 1),
        (24, 0x1000),
        (28, 52),
        (40, 0x0020_0034),
        (44, 2),
    ] {
        put(&mut image, offset, value);
    }
    for (header, offset, addr, flags) in [(52, 0x100, 0x1000, 5), (84, 0x200, 0x4000, 6)] {
        let words = [1, offset, addr, addr, 0x100, 0x100, flags, 4];
        for (i, word) in words.into_iter().enumerate() {
            put(&mut image, header + 4 * i, word);
        }
    }
    image[0x100..0x200].fill(0xc3);
    for (at, bytes) in code {
        image[0x100 + at..0x100 + at + bytes.len()].copy_from_slice(bytes);
    }
    image
}

// add_score(this, points): this->score += points, clamped to 100, then
// notify(score) and return whether it was clamped.
const ADD_SCORE: &[u8] = &[
    0x8b, 0x41, 8, // mov eax,[ecx+8]
    0x03, 0x44, 0x24, 4, // add eax,[esp+4]
    0x32, 0xd2, // xor dl,dl
    0x83, 0xf8, 100, // cmp eax,100
    0x7e, 7, // jle +7
    0xb8, 100, 0, 0, 0, // mov eax,100
    0xb2, 1, // mov dl,1
    0x89, 0x41, 8,    // mov [ecx+8],eax
    0x52, // push edx
    0x50, // push eax
    0xe8, 0x05, 0, 0, 0,    // call 1024
    0x58, // pop eax
    0xc2, 4, 0,    // ret 4
    0xcc, // 1023
    // notify(score): [4000] = score * 2; ret 4
    0x8b, 0x44, 0x24, 4, 0x03, 0xc0, 0xa3, 0, 0x40, 0, 0, 0xc2, 4, 0,
];

fn run(
    image: &[u8],
    name: &str,
    source: &str,
    change: impl FnOnce(&mut Options),
) -> Result<Report, String> {
    let path = std::env::temp_dir().join(format!("oxidise-{name}-{}.rs", std::process::id()));
    std::fs::write(&path, source).unwrap();
    let mut profile = Profile::default();
    profile.analysis.bridge_calls = true;
    let mut options = Options {
        entry: 0x1000,
        profile,
        signatures: None,
        function: None,
        bind: None,
        root: None,
        cases: 64,
        inputs: None,
    };
    change(&mut options);
    let report = replay(image, &path, &options);
    std::fs::remove_file(path).unwrap();
    report
}

fn signatures(o: &mut Options) {
    let row = "entry\tmodule\tmangled\tsignature\n00001000\tgame\t?add_score@c_player@@QAE_NJ@Z\tpublic: bool __thiscall c_player::add_score(long)\n";
    o.signatures = Some(Table::from_tsv(row).unwrap());
}

const RIGHT: &str = "
pub struct Player(pub u32);
pub fn add_score<M: Memory>(this: &mut Player, points: i32, memory: &mut M) -> Result<bool, M::Error> {
    let score = (memory.read(this.0 + 8, 4)? as i32).wrapping_add(points);
    memory.write(this.0 + 8, 4, score.min(100) as u32)?;
    memory.write(0x4000, 4, score.min(100).wrapping_mul(2) as u32)?;
    Ok(score > 100)
}";

#[test]
fn an_equal_rewrite_matches_result_memory_and_callee_effects() {
    let image = image(&[(0, ADD_SCORE)]);
    let named = run(&image, "right", RIGHT, |_| ()).unwrap();
    assert_eq!(named.verdict, Verdict::Equal, "{}", named.text);
    let typed = run(&image, "typed", RIGHT, signatures).unwrap();
    assert_eq!(typed.verdict, Verdict::Equal, "{}", typed.text);
    assert!(!typed.text.contains("contradicts"), "{}", typed.text);
    // The original callee can also run.
    let call = RIGHT.replace("M: Memory", "M: Host").replace(
        "memory.write(0x4000, 4, score.min(100).wrapping_mul(2) as u32)?;",
        "memory.dispatch(Transfer::Call, 0x1024, &[score.min(100) as u32])?;",
    );
    let called = run(&image, "called", &call, |_| ()).unwrap();
    assert_eq!(called.verdict, Verdict::Equal, "{}", called.text);
}

#[test]
fn the_first_difference_names_what_changed_and_replays_from_its_record() {
    let image = image(&[(0, ADD_SCORE)]);
    for (name, from, to, expected) in [
        ("result", "score > 100", "score >= 100", None),
        (
            "memory",
            "this.0 + 8, 4, score",
            "this.0 + 12, 4, score",
            Some("memory 0x"),
        ),
        (
            "callee",
            "wrapping_mul(2)",
            "wrapping_mul(3)",
            Some("memory 0x00004000"),
        ),
        (
            "sign",
            "score > 100",
            "score as u32 > 100",
            Some("result: original 0x0, rewrite 0x1"),
        ),
        (
            "panic",
            "Ok(score",
            "assert!(score < 90); Ok(score",
            Some("the rewrite panicked"),
        ),
    ] {
        let source = RIGHT.replace(from, to);
        let first = run(&image, name, &source, |o| o.cases = 200).unwrap();
        let Some(expected) = expected else {
            // Only an exact hit on the limit tells these apart, so the
            // made-up cases miss it. A recorded one finds it.
            let case =
                "case 1\nregister ecx 5000\nmemory 5008 32000000\nmemory 70000004 32000000\n";
            let hit = run(&image, "hit", &source, |o| o.inputs = Some(case.into())).unwrap();
            assert_eq!(hit.verdict, Verdict::Different, "{}", hit.text);
            assert!(
                hit.text.contains("result: original 0x0, rewrite 0x1"),
                "{}",
                hit.text
            );
            continue;
        };
        assert_eq!(first.verdict, Verdict::Different, "{name}: {}", first.text);
        assert!(first.text.contains(expected), "{name}: {}", first.text);
        let record = first.record.clone();
        let again = run(&image, "again", &source, |o| o.inputs = Some(record)).unwrap();
        assert_eq!(again.verdict, Verdict::Different, "{name}: {}", again.text);
        let line = |r: &Report| r.text.lines().last().unwrap().to_owned();
        assert_eq!(line(&first), line(&again));
    }
}

#[test]
fn calls_without_a_lifted_body_are_compared_and_answered() {
    // push [esp+4]; mov ecx,7; call [4010]; add esp,4; inc eax; ret
    let code = [
        0xff, 0x74, 0x24, 4, 0xb9, 7, 0, 0, 0, 0xff, 0x15, 0x10, 0x40, 0, 0, 0x83, 0xc4, 4, 0x40,
        0xc3,
    ];
    let image = image(&[(0, &code)]);
    let source = r#"
pub fn ask(value: u32, guest: &mut Guest) -> Result<u32, Stop> {
    let target = guest.read(0x4010, 4)?;
    Ok(guest.call(target, &[("ecx", 7)], &[value])?.eax.wrapping_add(1))
}"#;
    let right = run(&image, "host", source, |_| ()).unwrap();
    assert_eq!(right.verdict, Verdict::Equal, "{}", right.text);
    for (from, to, expected) in [
        ("&[value]", "&[value ^ 1]", "stack argument 1"),
        (
            "(\"ecx\", 7)",
            "(\"ecx\", 8)",
            "ecx: original 0x7, rewrite 0x8",
        ),
    ] {
        let wrong = run(&image, "host-wrong", &source.replace(from, to), |_| ()).unwrap();
        assert_eq!(wrong.verdict, Verdict::Different);
        assert!(wrong.text.contains(expected), "{}", wrong.text);
    }
}

#[test]
fn floating_point_results_are_compared_as_numbers() {
    // fld [esp+4]; fmul [esp+8]; ret
    let image = image(&[(0, &[0xd9, 0x44, 0x24, 4, 0xd8, 0x4c, 0x24, 8, 0xc3])]);
    let source = "pub fn scale(a: f32, b: f32) -> f32 { a * b }";
    let extended = |o: &mut Options| o.profile.analysis.learned_reconstruction = true;
    let right = run(&image, "float", source, extended).unwrap();
    assert_eq!(right.verdict, Verdict::Equal, "{}", right.text);
    let wrong = run(&image, "float-wrong", &source.replace('*', "+"), extended).unwrap();
    assert_eq!(wrong.verdict, Verdict::Different);
    assert!(wrong.text.contains("result: original"), "{}", wrong.text);
}

#[test]
fn mistakes_are_reported_before_any_comparison() {
    let image = image(&[(0, ADD_SCORE)]);
    let fail = |source: &str, change: fn(&mut Options)| {
        run(&image, "mistake", source, change).err().unwrap()
    };
    assert!(fail("pub fn f(x: Vec<u8>) {}", |_| ()).contains("x: cannot bind this type"));
    assert!(fail("pub fn f() -> u32 { missing }", |_| ()).contains("does not compile"));
    assert!(fail("pub fn f(this: u32) {}", signatures).contains("the signature is (this: Player"));
    assert!(fail("pub fn f() {}", |o| o.entry = 0x9000).contains("outside"));
}

#[test]
fn locked_operations_update_memory_and_processor_state_is_left_out() {
    // mov eax,[esp+4]; lock xadd [ecx],eax; ret
    let add = image(&[(0, &[0x8b, 0x44, 0x24, 4, 0xf0, 0x0f, 0xc1, 0x01, 0xc3])]);
    let source = "pub struct Counter(u32);
        pub fn add<E>(this: Counter, n: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
            let old = memory.read(this.0, 4)?;
            memory.write(this.0, 4, old.wrapping_add(n))?;
            Ok(old)
        }";
    let right = run(&add, "locked", source, |_| ()).unwrap();
    assert_eq!(right.verdict, Verdict::Equal, "{}", right.text);
    let wrong = source.replace("wrapping_add", "wrapping_sub");
    let wrong = run(&add, "locked-wrong", &wrong, |_| ()).unwrap();
    assert_eq!(wrong.verdict, Verdict::Different, "{}", wrong.text);
    // rdtsc; ret
    let clock = image(&[(0, &[0x0f, 0x31, 0xc3])]);
    let clock = run(&clock, "clock", "pub fn clock() -> u32 { 0 }", |_| ()).unwrap();
    assert_eq!(clock.verdict, Verdict::Undecided, "{}", clock.text);
    assert!(clock.text.contains("processor state"), "{}", clock.text);
}

#[test]
fn an_adapter_binds_a_method_with_private_state() {
    let image = image(&[(0, ADD_SCORE)]);
    let source = "//! Scores.
pub struct Score { value: i32, reported: Option<i32> }
impl Score {
    pub fn add(&mut self, points: i32) -> bool {
        let total = self.value.wrapping_add(points);
        self.value = total.min(100);
        self.reported = Some(self.value.wrapping_mul(2));
        total > 100
    }
}";
    let adapter = "
pub fn bound(this: u32, points: i32, guest: &mut Guest) -> Result<bool, Stop> {
    let value = guest.read(this.wrapping_add(8), 4)? as i32;
    let mut score = Score { value, reported: None };
    let clamped = score.add(points);
    guest.write(this.wrapping_add(8), 4, score.value as u32)?;
    if let Some(value) = score.reported {
        guest.write(0x4000, 4, value as u32)?;
    }
    Ok(clamped)
}";
    let path = std::env::temp_dir().join(format!("oxidise-bind-{}.rs", std::process::id()));
    std::fs::write(&path, adapter).unwrap();
    let bind = |o: &mut Options| o.bind = Some(path.clone());
    let right = run(&image, "method", source, bind).unwrap();
    assert_eq!(right.verdict, Verdict::Equal, "{}", right.text);
    let wrong = source.replace("min(100)", "min(99)");
    let wrong = run(&image, "method-wrong", &wrong, bind).unwrap();
    assert_eq!(wrong.verdict, Verdict::Different);
    let unbound = run(&image, "method-unbound", source, |_| ());
    assert!(unbound.err().unwrap().contains("--bind"));
    std::fs::remove_file(path).unwrap();
}
