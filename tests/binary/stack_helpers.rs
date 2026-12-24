use super::*;
use oxidise::binary::{Profile, translate_with_profile};

fn frame_pair() -> Vec<u8> {
    let mut image = caller(
        &[
            0x6a, 0, // reserve a word for EBP
            0xe8, 25, 0, 0, 0, // call 1020
            0xe8, 52, 0, 0, 0, // call 1040
            0xc3,
        ],
        &[
            0x89, 0x6c, 0x24, 4, // mov [esp+4],ebp
            0x8d, 0x6c, 0x24, 4, // lea ebp,[esp+4]
            0x2b, 0xe0, // sub esp,eax
            0x8b, 0x55, 0xfc, // mov edx,[ebp-4]
            0x52, 0xc3, // push edx; ret
        ],
    );
    image[0x140..0x144].copy_from_slice(&[0x59, 0xc9, 0x51, 0xc3]); // pop ecx; leave; push ecx; ret
    image
}

#[test]
fn frame_helpers_keep_memory_order_and_check_both_destinations() {
    let t = translate(&frame_pair()).unwrap();
    let f = &t.graph.functions[&0x1000];
    assert!(f.checks_target);
    assert!(!f.calls_host && !f.checks_frame);
    assert_eq!(f.used_inputs, [0, 4, 5]);
    let test = r#"
struct Bus { step:usize, bad:usize }
impl From<TargetError> for usize {
    fn from(e:TargetError)->Self { assert_eq!(e.actual, 0xbad); e.expected as usize }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        let (addr,value)=match self.step {3=>(0xff8,0x1007),6=>(0xfd4,0x100c),7=>(0xffc,42),_=>panic!()};
        assert_eq!((a,w),(addr,4));
        self.step+=1;
        Ok(if self.bad==self.step {0xbad} else {value})
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        let (addr,value)=match self.step {
            0=>(0xffc,0),1=>(0xff8,0x1007),2=>(0xffc,42),
            4=>(0xfd4,if self.bad==4 {0xbad} else {0x1007}),
            5=>(0xfd4,0x100c),8=>(0xffc,if self.bad==7 {0xbad} else {0x100c}),_=>panic!()
        };
        assert_eq!((a,w,v),(addr,4,value));
        self.step+=1;
        Ok(())
    }
}
fn main(){
    for (bad,steps,result) in [(0,9,Ok(32)),(4,5,Err(0x1007)),(7,9,Err(0x100c))] {
        let mut bus=Bus{step:0,bad};
        assert_eq!(ROOT(32,0x1000,42,&mut bus),result);
        assert_eq!(bus.step,steps);
    }
}"#;
    common::compile_and_run(
        "frame-pair",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}

#[test]
fn require_the_call_slot_and_respect_profile_limits() {
    for limits in [
        "stack_helpers=false",
        "max_call_depth=0",
        "max_expanded_instructions=13",
    ] {
        let profile = Profile::from_toml(&format!("[analysis]\n{limits}")).unwrap();
        let t = translate_with_profile(&frame_pair(), &profile).unwrap();
        assert!(!t.graph.functions.contains_key(&0x1000), "{limits}");
    }
    let mut wrong_slot = frame_pair();
    wrong_slot[0x12c] = 0; // load saved EBP instead of the continuation
    let t = translate(&wrong_slot).unwrap();
    assert!(!t.graph.functions.contains_key(&0x1000));
}

#[test]
fn shared_teardown_without_a_frame_still_requires_a_checked_host() {
    let image = caller(&[0xe8, 27, 0, 0, 0, 0xc3], &[0x59, 0xc9, 0x51, 0xc3]);
    assert!(
        !translate(&image)
            .unwrap()
            .graph
            .functions
            .contains_key(&0x1000)
    );
    let profile = Profile::from_toml("[analysis]\nbridge_calls=true").unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.graph.functions[&0x1000].calls_word_host);
}

#[test]
fn a_backward_jump_into_a_shared_teardown_is_not_a_loop() {
    let mut image = frame_pair();
    image[0x107..0x114].copy_from_slice(&[
        0x85, 0xc0, // test eax,eax
        0x74, 6, // je 1011
        0xe8, 48, 0, 0, 0, // call 1040
        0xc3, 0x40, // inc eax
        0xeb, 0xf7, // jmp 100b
    ]);
    let t = translate(&image).unwrap();
    let f = &t.graph.functions[&0x1000];
    assert!(f.checks_target && !f.calls_host);
}

#[test]
fn memory_pop_uses_advanced_esp_and_keeps_aliasing_faults() {
    // push 7; pop [esp+4]; push 9; pop [esp-4]; mov eax, 1; ret
    let bytes = [
        0x6a, 7, 0x8f, 0x44, 0x24, 4, 0x6a, 9, 0x8f, 0x44, 0x24, 0xfc, 0xb8, 1, 0, 0, 0, 0xc3,
    ];
    let t = translate(&caller(&bytes, &[])).unwrap();
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.used_inputs, [4]);
    let test = r#"
struct Bus { step: usize, fault: usize }
impl Bus {
    fn access(&mut self, a: u32, w: u8, v: Option<u32>) -> Result<(), usize> {
        let events = [
            (0xfffffffc, 4, Some(7)), (0xfffffffc, 4, None), (4, 4, Some(17)),
            (0xfffffffc, 4, Some(9)), (0xfffffffc, 4, None), (0xfffffffc, 4, Some(19)),
        ];
        assert_eq!((a, w, v), events[self.step]);
        self.step += 1;
        if self.fault == self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32, usize> {
        self.access(a, w, None)?;
        Ok(if self.step == 2 { 17 } else { 19 })
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        self.access(a, w, Some(v))
    }
}
fn main() {
    for fault in 1..=7 {
        let mut bus = Bus { step: 0, fault };
        assert_eq!(ROOT(0, &mut bus), if fault <= 6 { Err(fault) } else { Ok(1) });
        assert_eq!(bus.step, fault.min(6));
    }
}
"#;
    common::compile_and_run(
        "pop-memory",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    // A word-sized memory pop cannot consume a four-byte push.
    let narrow = [0x6a, 7, 0x66, 0x8f, 0x04, 0x24, 0xc3];
    assert!(
        translate(&caller(&narrow, &[]))
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
}

#[test]
fn resume_with_owners_stack_only_after_proving_both_directions() {
    // A data table points into a live frame. The suffix consumes the
    // word pushed by its owner and cannot be called as a guest function.
    let mut image = fixture(&[0x1000, 0x1001]);
    image[0x100..0x103].copy_from_slice(&[0x51, 0x58, 0xc3]);
    let strict = translate(&image).unwrap();
    assert!(strict.skipped.contains_key(&0x1001));
    let profile = Profile::from_toml("[analysis]\nframe_blocks=true").unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert_eq!(t.frame_blocks.get(&0x1001), Some(&(0x1000, 4)));
    assert!(t.report().contains("00001001\tframe_block\t"));
    assert!(
        t.coverage_report()
            .contains("control_flow\t1\t0\t0\t0\t0\t1\n")
    );
    let f = &t.graph.functions[&0x1001];
    assert_eq!(f.used_inputs, [4]);
    let test = r#"
fn main(){
    let read = |a:u32,w:u8| {
        assert_eq!(w,4);
        if a==0xffc { Ok(42u32) } else { Err(a) }
    };
    assert_eq!(BLOCK(0x1000,read),Ok(42));
    assert_eq!(BLOCK(0,read),Err(0xffff_fffc));
}"#;
    common::compile_and_run(
        "resume-frame",
        &(t.source() + &test.replace("BLOCK", &f.symbol)),
    );

    let paired =
        Profile::from_toml("[analysis]\nframe_blocks=true\n[target]\nresult='eax-edx'").unwrap();
    let pair = translate_with_profile(&image, &paired).unwrap();
    assert_eq!(pair.extra_registers[&0x1001], ["edx"]);

    // A second POP disagrees with the incoming depth. The continuation
    // must not change its initial stack to make that exit balance.
    image[0x102..0x104].copy_from_slice(&[0x5b, 0xc3]);
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.frame_blocks.is_empty());
    assert!(t.skipped.contains_key(&0x1001));
}
