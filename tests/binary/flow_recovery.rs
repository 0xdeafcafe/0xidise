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
