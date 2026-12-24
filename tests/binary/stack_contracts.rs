use super::*;

fn aligned(reg: u8) -> (Vec<u8>, Vec<u8>) {
    let code = vec![
        0x50 + reg,
        0x89,
        0xe0 + reg, // push reg; mov reg,esp
        0x83,
        0xe4,
        0xf0, // and esp,-16
        0xe8,
        21,
        0,
        0,
        0, // call 1020
        0x89,
        0xc4 + 8 * reg, // mov esp,reg
        0x58 + reg,
        0xc3, // pop reg; ret
    ];
    let callee = vec![0x50 + reg, 0x31, 0xc0 + 9 * reg, 0x58 + reg, 0xc3];
    (code, callee)
}

#[test]
fn aligned_frames_follow_only_matching_nonvolatile_outputs() {
    for (reg, name) in [(3, "ebx"), (6, "esi"), (7, "edi")] {
        let (mut code, callee) = aligned(reg);
        let t = profiled("", &code, &callee);
        let root = &t.graph.functions[&0x1000];
        assert!(!root.calls_host && root.checks_frame);
        assert_eq!(t.extra_registers[&0x1020], [name]);
        let strict = profiled("[analysis]\nruntime_stack_checks=false", &code, &callee);
        assert!(strict.skipped.contains_key(&0x1000));
        code.insert(11, 0x40 + reg); // inc reg after the call
        assert!(profiled("", &code, &callee).skipped.contains_key(&0x1000));
    }
    let (code, callee) = aligned(1); // ECX is volatile
    assert!(profiled("", &code, &callee).skipped.contains_key(&0x1000));
}

#[test]
fn the_actual_spill_controls_memory_and_the_checked_return() {
    let (code, callee) = aligned(7);
    let t = profiled("", &code, &callee);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [0, 4, 7]);
    let test = r#"
struct Bus { step:usize, saved:u32, fault:bool }
impl From<FrameError> for u32 {
    fn from(e:FrameError) -> Self {
        assert_eq!(e.expected,0x1000);
        e.actual
    }
}
impl Memory for Bus {
    type Error=u32;
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),u32>{
        assert_eq!((a,w,x),[(0xffc,4,7),(0xfec,4,0x100b),(0xfe8,4,0xffc)][self.step]);
        self.step+=1;
        Ok(())
    }
    fn read(&mut self,a:u32,w:u8)->Result<u32,u32>{
        self.step+=1;
        match self.step {
            4=>{assert_eq!((a,w),(0xfe8,4));Ok(self.saved)}
            5=>{assert_eq!((a,w),(self.saved,4));if self.fault {Err(1)}else{Ok(7)}}
            _=>panic!()
        }
    }
}
fn main(){
    for (saved,fault,result) in [
        (0xffc,false,Ok(123)),(0xff8,false,Err(0xffc)),(0xff8,true,Err(1))
    ] {
        let mut bus=Bus{step:0,saved,fault};
        assert_eq!(ROOT(123,0x1000,7,&mut bus),result);
        assert_eq!(bus.step,5);
    }
}"#;
    common::compile_and_run(
        "aligned_frame",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );

    // Inlining removes the call boundary. The reloaded EDI still has to
    // carry the original frame, even when ESP was aligned before the call.
    let mut caller = code;
    caller.splice(11..11, [0xf3, 0x0f, 0x2c, 0xc0]); // cvttss2si eax,xmm0
    let leaf = [0x57, 0x31, 0xff, 0x0f, 0x57, 0xc0, 0x5f, 0xc3];
    let inline = profiled("", &caller, &leaf);
    let root = &inline.graph.functions[&0x1000];
    assert!(root.checks_frame && !root.calls_host);
    assert_eq!(root.used_inputs, [4, 7]);
    let test = test
        .replace("ROOT(123,", "ROOT(")
        .replace("Ok(123)", "Ok(0)");
    common::compile_and_run(
        "aligned_inline",
        &(inline.source() + &test.replace("ROOT", &root.symbol)),
    );
    let strict = profiled("[analysis]\nruntime_stack_checks=false", &caller, &leaf);
    assert_eq!(
        strict.skipped[&0x1000],
        "cannot establish entry stack pointer at return"
    );
}

#[test]
fn checked_host_frame_keeps_other_saved_registers_live_around_a_loop() {
    // push ebx; mov ebx,esp; call ecx; nop; test eax,eax; jne call;
    // mov esp,ebx; pop ebx; ret
    let mut code = [
        0x53, 0x89, 0xe3, 0xff, 0xd1, 0x90, 0x85, 0xc0, 0x75, 0xf9, 0x89, 0xdc, 0x5b, 0xc3,
    ];
    let profile = "[target]\npreserve_host_ebp=true\n[analysis]\nbridge_calls=true";
    let t = profiled(profile, &code, &[]);
    let root = &t.graph.functions[&0x1000];
    assert!(root.checks_frame && root.calls_word_host);
    code[5] = 0x43; // inc ebx before the back edge
    assert!(profiled(profile, &code, &[]).skipped.contains_key(&0x1000));
}
