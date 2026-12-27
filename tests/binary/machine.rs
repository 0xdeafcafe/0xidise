use super::*;

pub(super) const RAM: &str = r#"
#[derive(Default)]
struct Ram { data:std::collections::BTreeMap<u32,u32>, log:Vec<String>, fail:usize }
impl Ram {
    fn event(&mut self,text:String)->Result<(),usize>{
        self.log.push(text);
        if self.log.len()==self.fail {Err(self.fail)} else {Ok(())}
    }
}
impl Memory for Ram {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        self.event(format!("r{a:x}/{w}"))?;
        Ok(*self.data.get(&a).unwrap_or(&0))
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        self.event(format!("w{a:x}/{w}={v:x}"))?;
        self.data.insert(a,v);
        Ok(())
    }
}
"#;

const MACHINE: &str = r#"
impl Machine for Ram {
    fn timestamp(&mut self)->Result<u64,usize>{self.event("tsc".into())?;Ok(0x1_0000_0007)}
    fn breakpoint(&mut self,a:u32)->Result<(),usize>{self.event(format!("int3@{a:x}"))}
    fn x87(&mut self,f:X87Function,v:&[[u8;10]])->Result<[u8;10],usize>{
        self.event(format!("{f:?} {:02x?}",v.iter().map(|b|(b[9],b[7])).collect::<Vec<_>>()))?;
        Ok(v[0])
    }
    fn x87_status(&mut self,c:u16)->Result<u16,usize>{self.event(format!("sw{c:x}"))?;Ok(c|0x3800)}
    fn reciprocal(&mut self,root:bool,v:u32)->Result<u32,usize>{self.event(format!("rcp{root}{v:x}"))?;Ok(v+1)}
    fn x87_control(&mut self)->Result<u16,usize>{self.event("fnstcw".into())?;Ok(0x27f)}
    fn cpuid(&mut self,a:u32,c:u32)->Result<[u32;4],usize>{self.event(format!("cpuid{a:x}/{c:x}"))?;Ok([10,20,30,40])}
    fn interrupt(&mut self,n:u8,r:[u32;3])->Result<u32,usize>{self.event(format!("int{n:x}{r:x?}"))?;Ok(r[0]+r[1])}
    fn set_interrupts(&mut self,on:bool)->Result<(),usize>{self.event(if on {"sti"} else {"cli"}.into())}
    fn flags_word(&mut self,a:u32)->Result<u32,usize>{self.event(format!("pushf{a:x}"))?;Ok(a|0x202)}
    fn set_flags_word(&mut self,v:u32)->Result<(),usize>{self.event(format!("popf{v:x}"))}
    fn descriptor_table(&mut self)->Result<u64,usize>{self.event("sgdt".into())?;Ok(0x1234_5678_03ff)}
    fn flush_caches(&mut self)->Result<(),usize>{self.event("wbinvd".into())}
    fn set_x87_control(&mut self,v:u16)->Result<(),usize>{self.event(format!("fldcw{v:x}"))}
    fn clear_x87_exceptions(&mut self)->Result<(),usize>{self.event("fnclex".into())}
    fn save_x87(&mut self,a:u32)->Result<(),usize>{self.event(format!("fnsave{a:x}"))}
    fn restore_x87(&mut self,a:u32)->Result<(),usize>{self.event(format!("frstor{a:x}"))}
    fn x87_status_word(&mut self)->Result<u16,usize>{self.event("fnstsw".into())?;Ok(0x3821)}
    fn mxcsr(&mut self)->Result<u32,usize>{self.event("stmxcsr".into())?;Ok(0x1f80)}
    fn set_mxcsr(&mut self,v:u32)->Result<(),usize>{self.event(format!("ldmxcsr{v:x}"))}
    fn port_read(&mut self,p:u16,w:u8)->Result<u32,usize>{self.event(format!("in{p:x}/{w}"))?;Ok(5)}
    fn port_write(&mut self,p:u16,w:u8,v:u32)->Result<(),usize>{self.event(format!("out{p:x}/{w}={v:x}"))}
}
"#;

fn leaf(name: &str, code: &[u8], machine: bool, main: &str) {
    let t = translate(&caller(code, &[])).unwrap();
    assert!(t.skipped.is_empty(), "{name}: {:?}", t.skipped);
    let entry = &t.graph.functions[&0x1000];
    assert_eq!(entry.uses_machine, machine, "{name}");
    let main = main.replace("ROOT", &entry.symbol);
    let machine = if machine { MACHINE } else { "" };
    common::compile_and_run(name, &(t.source() + RAM + machine + &main));
}

#[test]
fn locked_operations_are_single_atomic_accesses() {
    // lock xadd [ecx],eax; ret
    let code = [0xf0, 0x0f, 0xc1, 0x01, 0xc3];
    leaf(
        "atomic-default",
        &code,
        false,
        r#"
fn main(){
    let mut m=Ram::default();
    m.data.insert(0x40,9);
    assert_eq!(ROOT(3,0x40,&mut m),Ok(9));
    assert_eq!(m.log,["r40/4","w40/4=c"]);
    for fail in 1..=2 {
        let mut m=Ram{fail,..Ram::default()};
        assert_eq!(ROOT(3,0x40,&mut m),Err(fail));
        assert!(m.data.is_empty());
    }
}"#,
    );
    // A host with threads overrides one method and sees the whole operation.
    let t = translate(&caller(&code, &[])).unwrap();
    let main = r#"
struct Bus(u32);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{panic!()}
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),()>{panic!()}
    fn atomic(&mut self,a:u32,w:u8,op:Atomic,v:u32)->Result<u32,()>{
        assert_eq!((a,w,v),(0x40,4,3));
        let old=self.0;
        self.0=op.apply(old,v);
        Ok(old)
    }
}
fn main(){
    let mut m=Bus(9);
    assert_eq!(ROOT(3,0x40,&mut m),Ok(9));
    assert_eq!(m.0,12);
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("atomic-host", &(t.source() + &main));
}

#[test]
fn exchange_compare_and_flags_match_the_processor() {
    // xchg [ecx],eax; ret. A memory operand implies LOCK.
    leaf(
        "xchg",
        &[0x87, 0x01, 0xc3],
        false,
        r#"
fn main(){
    let mut m=Ram::default();
    m.data.insert(0x40,9);
    assert_eq!(ROOT(3,0x40,&mut m),Ok(9));
    assert_eq!(m.data[&0x40],3);
}"#,
    );
    // lock cmpxchg [ecx],edx; ret
    leaf(
        "cmpxchg",
        &[0xf0, 0x0f, 0xb1, 0x11, 0xc3],
        false,
        r#"
fn main(){
    for (eax,after) in [(9,7),(8,9)] {
        let mut m=Ram::default();
        m.data.insert(0x40,9);
        assert_eq!(ROOT(eax,0x40,7,&mut m),Ok(9));
        assert_eq!(m.data[&0x40],after);
    }
}"#,
    );
    // xor eax,eax; lock dec [ecx]; setz al; ret
    leaf(
        "lock-dec",
        &[0x31, 0xc0, 0xf0, 0xff, 0x09, 0x0f, 0x94, 0xc0, 0xc3],
        false,
        r#"
fn main(){
    for (start,zero) in [(1,1),(2,0),(0,0)] {
        let mut m=Ram::default();
        m.data.insert(0x40,start);
        assert_eq!(ROOT(0x40,&mut m),Ok(zero));
        assert_eq!(m.data[&0x40],start.wrapping_sub(1));
    }
}"#,
    );
}

#[test]
fn processor_state_goes_through_the_host_in_guest_order() {
    // test eax,eax; jz over; int3; over: rdtsc; mov [ecx],edx; ret
    leaf(
        "tsc",
        &[0x85, 0xc0, 0x74, 1, 0xcc, 0x0f, 0x31, 0x89, 0x11, 0xc3],
        true,
        r#"
fn main(){
    let mut m=Ram::default();
    assert_eq!(ROOT(1,0x40,&mut m),Ok(7));
    assert_eq!(m.log,["int3@1004","tsc","w40/4=1"]);
    for fail in 1..=3 {
        let mut m=Ram{fail,..Ram::default()};
        assert_eq!(ROOT(1,0x40,&mut m),Err(fail));
        assert_eq!(m.log.len(),fail);
    }
}"#,
    );
    // fldz; fcomp dword [ecx]; fnstsw ax; ret
    leaf(
        "status-word",
        &[0xd9, 0xee, 0xd8, 0x19, 0xdf, 0xe0, 0x0f, 0xb7, 0xc0, 0xc3],
        true,
        r#"
fn main(){
    for (value,status) in [(1.0f32,0x3900),(0.0,0x7800),(-1.0,0x3800),(f32::NAN,0x7d00)] {
        let mut m=Ram::default();
        m.data.insert(0x40,value.to_bits());
        assert_eq!(ROOT(0x40,&mut m),Ok(status));
    }
}"#,
    );
}

#[test]
fn x87_constants_are_exact_and_functions_call_the_host() {
    // The constants round to nearest: fldXX; fstp dword [ecx]; ret
    for (opcode, bits) in [
        (0xe9u8, 0x4054_9a78u32), // log2(10)
        (0xea, 0x3fb8_aa3b),      // log2(e)
        (0xeb, 0x4049_0fdb),      // pi
        (0xec, 0x3e9a_209b),      // log10(2)
        (0xed, 0x3f31_7218),      // ln(2)
    ] {
        leaf(
            &format!("constant-{opcode:x}"),
            &[0xd9, opcode, 0xd9, 0x19, 0xc3],
            false,
            &format!(
                "fn main(){{let mut m=Ram::default();ROOT(0,0x40,&mut m).unwrap();assert_eq!(m.data[&0x40],{bits:#x});}}"
            ),
        );
    }
    // fld1; fldpi; fpatan; fstp dword [ecx]; ret
    leaf(
        "fpatan",
        &[0xd9, 0xe8, 0xd9, 0xeb, 0xd9, 0xf3, 0xd9, 0x19, 0xc3],
        true,
        r#"
fn main(){
    let mut m=Ram::default();
    ROOT(0,0x40,&mut m).unwrap();
    // ST(0) is pi and ST(1) is one.
    assert_eq!(m.log,["Arctangent [(40, c9), (3f, 80)]","w40/4=40490fdb"]);
}"#,
    );
}

#[test]
fn bit_scans_and_tests_follow_their_flags() {
    // bsf eax,ecx; ret. A zero source leaves the destination alone.
    compiled_leaf(
        "bsf",
        &[0x0f, 0xbc, 0xc1, 0xc3],
        "fn main(){assert_eq!([ROOT(5,8),ROOT(5,1),ROOT(5,0)],[3,0,5]);}",
    );
    // bt ecx,edx; setb al; movzx eax,al; ret
    compiled_leaf(
        "bt",
        &[0x0f, 0xa3, 0xd1, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3],
        "fn main(){for bit in 0..64 {assert_eq!(ROOT(0x8000_0101,bit),0x8000_0101u32>>(bit&31)&1);}}",
    );
}

const BRIDGED: &str = "[analysis]\nbridge_calls=true";

#[test]
fn a_jump_through_a_register_continues_in_the_host() {
    // add ecx,1; jmp eax
    let t = profiled(BRIDGED, &[0x83, 0xc1, 1, 0xff, 0xe0], &[]);
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x100,0x7777);
    assert!(matches!(ROOT(0x4455,2,3,4,0x100,6,7,8,&mut h),Err(HookError::MissingGuest(c)) if c.target==0x4455));
    h.bind_guest(0x4455,0,|_,_|panic!());
    assert!(matches!(ROOT(0x4455,2,3,4,0x100,6,7,8,&mut h),Err(HookError::UnhandledState(_))));
    h.bind_guest_state(0x4455,0,|_,call,state|{
        assert!(state.tail);
        assert_eq!((state.return_slot,call.esp,call.registers.ecx,call.site),(0x100,0x100,3,Some(0x1003)));
        Ok(call.returning(99))
    });
    assert_eq!(ROOT(0x4455,2,3,4,0x100,6,7,8,&mut h),Ok(99));
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("host-jump", &(t.source_with_hooks() + RAM + &main));
}

#[test]
fn vectors_and_x87_values_cross_a_host_call_explicitly() {
    // movss xmm1,[ecx]; call edx; addss xmm0,xmm1; movss [esi],xmm0; ret
    let code = [
        0xf3, 0x0f, 0x10, 0x09, 0xff, 0xd2, 0xf3, 0x0f, 0x58, 0xc1, 0xf3, 0x0f, 0x11, 0x06, 0xc3,
    ];
    let t = profiled(BRIDGED, &code, &[]);
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x40,2f32.to_bits());
    h.bind_guest_state(0x4455,0,|_,call,state|{
        let xmm=state.xmm.as_mut().unwrap();
        // MOVSS defines all four words of XMM1. The answer for the low word
        // of XMM0 is used, so the incoming one goes along.
        assert_eq!(xmm.present,0xf1);
        assert_eq!(xmm.words[1],[2f32.to_bits(),0,0,0]);
        xmm.words[0]=[5f32.to_bits(),0,0,0];
        xmm.words[1][0]=3f32.to_bits();
        Ok(call.registers)
    });
    ROOT(1,0x40,0x4455,4,0x100,6,0x80,8,0,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],8f32.to_bits());
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("host-vectors", &(t.source_with_hooks() + RAM + &main));

    // fldpi; call edx; faddp; fstp dword [esi]; ret. The callee returns ST(0).
    let code = [0xd9, 0xeb, 0xff, 0xd2, 0xde, 0xc1, 0xd9, 0x1e, 0xc3];
    let t = profiled(BRIDGED, &code, &[]);
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.bind_guest_state(0x4455,0,|_,call,state|{
        assert_eq!((state.x87.len(),state.x87_results),(1,2));
        let top=state.x87[0];
        state.x87.insert(0,top);
        Ok(call.registers)
    });
    ROOT(1,0x40,0x4455,4,0x100,6,0x80,8,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],0x40c90fdb);
    h.bind_guest_state(0x4455,0,|_,call,_|Ok(call.registers));
    assert_eq!(ROOT(1,0x40,0x4455,4,0x100,6,0x80,8,&mut h),Err(HookError::InvalidCall(0x4455)));
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("host-x87", &(t.source_with_hooks() + RAM + &main));
}

#[test]
fn a_linked_callee_returns_the_lanes_and_x87_values_its_caller_reads() {
    // call helper; addss xmm0,xmm0; movss [esi],xmm0; ret
    // helper: movss xmm0,[ecx]; mov eax,[edx+4*eax]; ret
    // Leaf recovery would inline the helper.
    let code = [
        0xe8, 27, 0, 0, 0, 0xf3, 0x0f, 0x58, 0xc0, 0xf3, 0x0f, 0x11, 0x06, 0xc3,
    ];
    let t = profiled(
        "[analysis]\nmax_leaf_instructions=0",
        &code,
        &[0xf3, 0x0f, 0x10, 0x01, 0x8b, 0x04, 0x82, 0xc3],
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020]);
    let symbol = &t.graph.functions[&0x1000].symbol;
    let inputs = &t.graph.functions[&0x1000].used_inputs;
    let args = inputs
        .iter()
        .map(|&n| ["1", "0x40", "0x60", "0", "0x100", "0", "0x80", "0"][n])
        .collect::<Vec<_>>()
        .join(",");
    let main = format!(
        "fn main(){{let mut m=Ram::default();m.data.insert(0x40,2f32.to_bits());let _={symbol}({args},&mut m).unwrap();assert_eq!(m.data[&0x80],4f32.to_bits());}}"
    );
    common::compile_and_run("linked-vectors", &(t.source() + RAM + &main));

    // call helper; fstp dword [esi]; ret. helper: fldpi; ret
    let t = profiled(
        "",
        &[0xe8, 27, 0, 0, 0, 0xd9, 0x1e, 0xc3],
        &[0xd9, 0xeb, 0xc3],
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
}

#[test]
fn a_linked_callee_takes_x87_arguments_from_its_caller() {
    // fldpi; call helper; ret. helper: dec edx; jnz helper; fstp dword [ecx]; ret
    let t = profiled(
        "",
        &[0xd9, 0xeb, 0xe8, 25, 0, 0, 0, 0xc3],
        &[0x4a, 0x75, 0xfd, 0xd9, 0x19, 0xc3],
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.linked_targets, [0x1020]);
    let args = f
        .used_inputs
        .iter()
        .map(|&n| ["1", "0x40", "3", "0", "0x100", "0", "0", "0"][n])
        .collect::<Vec<_>>()
        .join(",");
    let main = format!(
        "fn main(){{let mut m=Ram::default();let _={}({args},&mut m).unwrap();assert_eq!(m.data[&0x40],0x40490fdb);}}",
        f.symbol
    );
    common::compile_and_run("linked-x87-argument", &(t.source() + RAM + &main));
}

#[test]
fn x87_control_and_status_go_to_the_processor_in_order() {
    // sub esp,4; fnstsw [esp]; fnclex; fldcw [ecx]; pop eax; ret
    let code = [
        0x83, 0xec, 4, 0xdd, 0x3c, 0x24, 0xdb, 0xe2, 0xd9, 0x29, 0x58, 0xc3,
    ];
    let t = translate(&caller(&code, &[])).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let source = &t.graph.functions[&0x1000].source;
    let at = |s: &str| source.find(s).unwrap_or_else(|| panic!("{s} in {source}"));
    assert!(at("x87_status_word()") < at("clear_x87_exceptions()"));
    assert!(at("clear_x87_exceptions()") < at("set_x87_control("));

    // call 1020; fnstsw ax; ret. The helper compares, and nothing tells the
    // processor about it. fldz; ftst; fstp st0; push/pop past the inline limit.
    let helper = [
        &[0xd9, 0xee, 0xd9, 0xe4, 0xdd, 0xd8][..],
        &[0x90; 90],
        &[0xc3],
    ]
    .concat();
    let t = translate(&caller(&[0xe8, 27, 0, 0, 0, 0xdf, 0xe0, 0xc3], &helper)).unwrap();
    assert_eq!(t.skipped[&0x1000], "unknown x87 comparison");
    // call 1020; fnstsw ax; and ax,20h; ret. No comparison sets that bit.
    let code = [0xe8, 27, 0, 0, 0, 0xdf, 0xe0, 0x66, 0x83, 0xe0, 0x20, 0xc3];
    let t = translate(&caller(&code, &helper)).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
}

#[test]
fn processor_services_are_ordered_calls() {
    // cli; mov [ecx],eax; sti; wbinvd; cpuid; add eax,ebx; add eax,edx; ret
    leaf(
        "services",
        &[
            0xfa, 0x89, 0x01, 0xfb, 0x0f, 0x09, 0x0f, 0xa2, 0x01, 0xd8, 0x01, 0xd0, 0xc3,
        ],
        true,
        r#"fn main(){
    let mut ram=Ram::default();
    assert_eq!(ROOT(1,64,&mut ram),Ok(70));
    let events=ram.log.join(" ");
    let order=["cli","sti","wbinvd","cpuid1/40"].map(|s|events.find(s).expect(s));
    assert!(order.is_sorted(),"{events}");
}"#,
    );
}

#[test]
fn the_flags_register_goes_through_the_stack() {
    // sgdt [ecx]; cmp eax,5; pushfd; pop eax; or eax,200000h; push eax; popfd
    // pushfd; pop eax; jmp 8:1018; je +1; ret; inc eax; ret
    leaf(
        "flags-register",
        &[
            0x0f, 0x01, 0x01, 0x83, 0xf8, 5, 0x9c, 0x58, 0x0d, 0, 0, 0x20, 0, 0x50, 0x9d, 0x9c,
            0x58, 0xea, 0x18, 0x10, 0, 0, 8, 0, 0x74, 1, 0xc3, 0x40, 0xc3,
        ],
        true,
        r#"fn main(){
    for (eax,want) in [(5u32,0x247u32),(6,0x202),(0,0x293)] {
        let mut ram=Ram::default();
        assert_eq!(ROOT(eax,64,0x1000,&mut ram),Ok(want));
        let events=ram.log.join(" ");
        let order=["sgdt","pushf","popf"].map(|s|events.find(s).expect(s));
        assert!(order.is_sorted(),"{events}");
    }
}"#,
    );
}

#[test]
fn a_caller_can_test_the_flags_its_helper_leaves() {
    // call 1020; je +3; mov al,1; ret; mov al,2; ret
    let code = [0xe8, 27, 0, 0, 0, 0x74, 3, 0xb0, 1, 0xc3, 0xb0, 2, 0xc3];
    // cmp eax,5; je +1; ret; mov edx,[ecx]; test edx,edx; ret
    let helper = [0x83, 0xf8, 5, 0x74, 1, 0xc3, 0x8b, 0x11, 0x85, 0xd2, 0xc3];
    let t = translate(&caller(&code, &helper)).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let main = r#"fn main(){
    for (eax,at,want) in [(6u32,64u32,1u32),(5,64,2),(5,65,1)] {
        let mut ram=Ram::default();
        ram.data.insert(65,9);
        assert_eq!(ROOT(eax,at,0x1000,&mut ram).unwrap() & 0xff,want);
    }
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("helper-flags", &(t.source() + RAM + &main));
}

#[test]
fn a_floating_maximum_and_a_remainder_loop() {
    // fld [ecx]; fld [ecx+4]; fcomi st1; fcmovbe st0,st1; fstp st1; fstp [ecx]; ret
    let code = [
        0xd9, 0x01, 0xd9, 0x41, 4, 0xdb, 0xf1, 0xda, 0xd1, 0xdd, 0xd9, 0xd9, 0x19, 0xc3,
    ];
    let main = r#"fn main(){
    for (a,b) in [(1f32,2f32),(2.,1.),(-1.,-3.)] {
        let mut ram=Ram::default();
        ram.data.insert(64,a.to_bits()); ram.data.insert(68,b.to_bits());
        ROOT(0,64,&mut ram).unwrap();
        assert_eq!(f32::from_bits(ram.data[&64]),a.max(b));
    }
}"#;
    leaf("fcmov", &code, false, main);

    // fld [ecx]; fld [ecx+4]; L: fprem; fnstsw ax; sahf; jp L; fstp st1; fstp [ecx]; ret
    let code = [
        0xd9, 0x01, 0xd9, 0x41, 4, 0xd9, 0xf8, 0xdf, 0xe0, 0x9e, 0x7a, 0xf9, 0xdd, 0xd9, 0xd9,
        0x19, 0xc3,
    ];
    let mut profile = oxidise::binary::Profile::default();
    profile.analysis.block_loops = true;
    let t = oxidise::binary::translate_with_profile(&caller(&code, &[]), &profile).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let source = &t.graph.functions[&0x1000].source;
    let at = |s: &str| source.find(s).unwrap_or_else(|| panic!("{s} in {source}"));
    assert!(at("loop") < at("PartialRemainder"));
    assert!(at("PartialRemainder") < at("x87_status_word()"));
}

#[test]
fn a_debug_service_resumes_after_its_breakpoint() {
    // int 0f3h; ret. No other vector has a known meaning.
    let t = translate(&caller(&[0xcd, 0xf3, 0xc3], &[])).unwrap();
    assert_eq!(t.skipped[&0x1000], "unsupported instruction");
    // mov eax,1; int 2dh; int3; inc eax; ret
    leaf(
        "debug-service",
        &[0xb8, 1, 0, 0, 0, 0xcd, 0x2d, 0xcc, 0x40, 0xc3],
        true,
        r#"fn main(){
    let mut ram=Ram::default();
    assert_eq!(ROOT(2,3,&mut ram),Ok(4));
    assert_eq!(ram.log,["int2d[1, 2, 3]"]);
}"#,
    );
}

#[test]
fn saving_the_x87_state_needs_an_empty_stack() {
    // fnsave [ecx]; inc eax; frstor [ecx]; ret
    leaf(
        "x87-state",
        &[0xdd, 0x31, 0x40, 0xdd, 0x21, 0xc3],
        true,
        r#"fn main(){
    let mut ram=Ram::default();
    assert_eq!(ROOT(2,64,&mut ram),Ok(3));
    assert_eq!(ram.log,["fnsave40","frstor40"]);
}"#,
    );
    // fldz; fnsave [ecx]; ret
    let t = translate(&caller(&[0xd9, 0xee, 0xdd, 0x31, 0xc3], &[])).unwrap();
    assert_eq!(t.skipped[&0x1000], "live x87 stack at boundary");
}

#[test]
fn a_class_test_picks_from_a_table() {
    // fldz; fxam; fnstsw ax; fstp st0; movzx eax,ah; and al,7; xchg ebx,ecx; xlat; ret
    leaf(
        "class-table",
        &[
            0xd9, 0xee, 0xd9, 0xe5, 0xdf, 0xe0, 0xdd, 0xd8, 0x0f, 0xb6, 0xc4, 0x24, 7, 0x87, 0xd9,
            0xd7, 0x87, 0xd9, 0xc3,
        ],
        true,
        r#"fn main(){
    let mut ram=Ram::default();
    ram.data.insert(64,9);
    assert_eq!(ROOT(0,64,&mut ram),Ok(9));
    let events=ram.log.join(" ");
    assert!(events.starts_with("Examine"),"{events}");
    assert!(events.ends_with("fnstsw r40/1"),"{events}");
}"#,
    );
}

#[test]
fn a_lane_of_the_caller_survives_a_host_call_that_leaves_it_alone() {
    use oxidise::binary::{Profile, translate_with_profile};
    // 1000: test eax,eax; je done; call 1020; done: ret. 1020: call 1040; ret.
    // 1040: rdpmc; xorps xmm2,xmm2; ret. RDPMC has no translation. Tables name
    // the first two, so they return the lanes that 1040 can write.
    let code = [0x85, 0xc0, 0x74, 5, 0xe8, 23, 0, 0, 0, 0xc3];
    let mut image = fixture(&[0x1000, 0x1020]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x126].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x140..0x146].copy_from_slice(&[0x0f, 0x33, 0x0f, 0x57, 0xd2, 0xc3]);
    let t = translate_with_profile(&image, &Profile::from_toml(BRIDGED).unwrap()).unwrap();
    for id in [0x1000, 0x1020] {
        let names = &t.extra_registers[&id];
        let lanes: Vec<_> = (names.iter().enumerate())
            .filter(|(_, name)| name.starts_with("xmm"))
            .collect();
        let want = ["xmm2_0", "xmm2_1", "xmm2_2", "xmm2_3"];
        assert!(lanes.iter().map(|(_, name)| **name).eq(want), "{names:?}");
        // The host leaves the lanes alone the first time, then writes one.
        let mut main = String::from(
            r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    let mut calls=0;
    h.bind_guest_state(0x1040,0,move |_,call,state|{
        let xmm=state.xmm.as_mut().unwrap();
        assert_eq!((xmm.present,xmm.words[2]),(0xf00,[21,22,23,24]));
        calls+=1;
        if calls>1 { xmm.words[2][0]=7; }
        Ok(call.registers)
    });
"#,
        );
        for (eax, first) in [(0, 21), (1, if id == 0x1000 { 21 } else { 7 }), (1, 7)] {
            // Without the test at 1000 the first call already reaches the host.
            let first = if id == 0x1020 && eax == 0 { 21 } else { first };
            main += &format!("let out=ROOT({eax},2,3,4,0x100,6,7,8,21,22,23,24,&mut h).unwrap();");
            for (&(at, _), word) in lanes.iter().zip([first, 22, 23, 24]) {
                main += &format!("assert_eq!(out.{},{word});", at + 1);
            }
        }
        let main = main.replace("ROOT", &t.graph.functions[&id].symbol) + "}";
        common::compile_and_run("lane-around-host", &(t.source_with_hooks() + RAM + &main));
    }
}

#[test]
fn a_lane_that_nobody_uses_after_a_host_call_is_no_input() {
    // call [esi]; movss [edi],xmm1; ret. The answer for XMM1 is used, so the
    // host gets the incoming word. The other lanes stay out of the signature.
    let t = profiled(BRIDGED, &[0xff, 0x16, 0xf3, 0x0f, 0x11, 0x0f, 0xc3], &[]);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x40,0x4455);
    h.bind_guest_state(0x4455,0,|_,call,state|{
        assert_eq!(state.xmm.as_ref().unwrap().present,0x10);
        Ok(call.registers)
    });
    ROOT(1,2,3,4,0x100,6,0x40,0x80,9,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],9);
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("used-lane", &(t.source_with_hooks() + RAM + &main));
}

#[test]
fn a_comparison_stays_with_the_status_read_that_shared_code_makes() {
    // test eax,eax; je L; fld [ecx]; fcomp [edx]; jmp M
    // L: fld [edx]; fcomp [ecx]; M: fnstsw ax; test ah,1; je +3
    // mov al,1; ret; mov al,2; ret
    let code = [
        0x85, 0xc0, 0x74, 6, 0xd9, 0x01, 0xd8, 0x1a, 0xeb, 4, 0xd9, 0x02, 0xd8, 0x19, 0xdf, 0xe0,
        0xf6, 0xc4, 1, 0x74, 3, 0xb0, 1, 0xc3, 0xb0, 2, 0xc3,
    ];
    let main = r#"fn main(){
    for (eax,want) in [(1u32,1u32),(0,2)] {
        let mut ram=Ram::default();
        ram.data.insert(64,1f32.to_bits()); ram.data.insert(68,2f32.to_bits());
        assert_eq!(ROOT(eax,64,68,&mut ram).unwrap() & 0xff,want);
    }
}"#;
    leaf("shared-status-read", &code, true, main);
    let blocks = profiled(
        "[analysis]\nblock_loops=true\nbranch_joins=false",
        &code,
        &[],
    );
    assert!(blocks.skipped.is_empty(), "{:?}", blocks.skipped);
}

#[test]
fn a_call_exchanges_only_the_lanes_that_the_target_can_touch() {
    let narrow = "[analysis]\nbridge_calls=true\nnarrow_lanes=true";
    // movss xmm0,[ecx]; movss xmm1,[ecx]; call helper; addss xmm1,xmm2
    // movss [esi],xmm1; ret
    let code = [
        0xf3, 0x0f, 0x10, 0x01, 0xf3, 0x0f, 0x10, 0x09, 0xe8, 19, 0, 0, 0, 0xf3, 0x0f, 0x58, 0xca,
        0xf3, 0x0f, 0x11, 0x0e, 0xc3,
    ];
    // movss [eax],xmm0; rdpmc; movss xmm2,[eax]; ret. RDPMC has no translation.
    let helper = vec![
        0xf3, 0x0f, 0x11, 0x00, 0x0f, 0x33, 0xf3, 0x0f, 0x10, 0x10, 0xc3,
    ];
    // The same with a CALL EDX after RDPMC, which can lead anywhere.
    let mut open = helper.clone();
    open.splice(6..6, [0xff, 0xd2]);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x40,2f32.to_bits());
    h.bind_guest_state(0x1020,0,|_,call,state|{
        let xmm=state.xmm.as_mut().unwrap();
        assert_eq!(xmm.present,PRESENT);
        assert_eq!(xmm.words[0][0],2f32.to_bits());
        xmm.words=[[9f32.to_bits();4];8];
        xmm.words[2][0]=5f32.to_bits();
        Ok(call.registers)
    });
    ROOT(1,0x40,3,4,0x100,6,0x80,8,0,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],(5f32+OWN).to_bits());
}"#;
    for (config, helper, present, own) in [
        (narrow, &helper, "0x101", "2."),
        (BRIDGED, &helper, "0x1ff", "9."),
        (narrow, &open, "0x1ff", "9."),
    ] {
        let t = profiled(config, &code, helper);
        assert!(!t.skipped.contains_key(&0x1000), "{:?}", t.skipped);
        let main = main
            .replace("ROOT", &t.graph.functions[&0x1000].symbol)
            .replace("PRESENT", present)
            .replace("OWN", own);
        common::compile_and_run("narrow-lanes", &(t.source_with_hooks() + RAM + &main));
    }

    // movss xmm1,[ecx]; call helper; movss [esi],xmm1; ret
    // helper: rdpmc; ret. An ordinary call will do.
    let code = [
        0xf3, 0x0f, 0x10, 0x09, 0xe8, 23, 0, 0, 0, 0xf3, 0x0f, 0x11, 0x0e, 0xc3,
    ];
    let t = profiled(narrow, &code, &[0x0f, 0x33, 0xc3]);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x40,2f32.to_bits());
    h.bind_guest(0x1020,0,|_,call|Ok(call.registers));
    ROOT(1,0x40,3,4,0x100,6,0x80,8,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],2f32.to_bits());
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("no-lanes", &(t.source_with_hooks() + RAM + &main));
}

#[test]
fn a_narrow_call_between_two_wide_ones_becomes_wide() {
    // movss xmm0,[ecx]; call [esi]; call [esi]; call [esi]; movss [edi],xmm0; ret
    // The last answer for XMM0 is the old value if the target leaves it alone,
    // so the calls before it have to carry the lane as well.
    let code = [
        0xf3, 0x0f, 0x10, 0x01, 0xff, 0x16, 0xff, 0x16, 0xff, 0x16, 0xf3, 0x0f, 0x11, 0x07, 0xc3,
    ];
    let t = profiled(BRIDGED, &code, &[]);
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let main = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x40,2f32.to_bits());
    h.memory.data.insert(0x60,0x4455);
    let mut calls=0;
    h.bind_guest_state(0x4455,0,move |_,call,state|{
        let xmm=state.xmm.as_mut().unwrap();
        calls+=1;
        assert_eq!((xmm.present&1,xmm.words[0][0]),(1,(calls.min(2) as f32+1.).to_bits()));
        if calls==1 { xmm.words[0][0]=3f32.to_bits(); }
        Ok(call.registers)
    });
    ROOT(1,0x40,3,4,0x100,6,0x60,0x80,LANES,&mut h).unwrap();
    assert_eq!(h.memory.data[&0x80],3f32.to_bits());
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol)
    .replace("LANES", &["0"; 28].join(","));
    common::compile_and_run(
        "narrow-between-wide",
        &(t.source_with_hooks() + RAM + &main),
    );
}

#[test]
fn a_function_entered_by_address_keeps_a_lane_that_no_target_writes() {
    use oxidise::binary::{Profile, translate_with_profile};
    // test ecx,ecx; jne calls; xorps xmm0,xmm0; ret
    // calls: call [esi]; test eax,eax; jne over; call [esi]; over: call [esi]; ret
    // A table names it and its own code writes XMM0, so it returns that lane.
    let code = [
        0x85, 0xc9, 0x75, 4, 0x0f, 0x57, 0xc0, 0xc3, //
        0xff, 0x16, 0x85, 0xc0, 0x75, 2, 0xff, 0x16, 0xff, 0x16, 0xc3,
    ];
    let mut image = fixture(&[0x1000]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let t = translate_with_profile(&image, &Profile::from_toml(BRIDGED).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let names = &t.extra_registers[&0x1000];
    let at = 1 + names.iter().position(|name| *name == "xmm0_0").unwrap();
    let main = r#"
fn main(){
    for answer in [0u32,1] {
        let mut h=Hooks::with_log(Ram::default(),Vec::new());
        h.memory.data.insert(0x60,0x4455);
        h.bind_guest_state(0x4455,0,move |_,call,state|{
            let xmm=state.xmm.as_ref().unwrap();
            assert_eq!((xmm.present&1,xmm.words[0][0]),(1,40));
            let mut registers=call.registers;
            registers.eax=answer;
            Ok(registers)
        });
        assert_eq!(ROOT(1,2,3,4,0x100,6,0x60,8,LANES,&mut h).unwrap().AT,40);
    }
}"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol)
    .replace(
        "LANES",
        &(40..72)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(","),
    )
    .replace("AT", &at.to_string());
    common::compile_and_run("lane-by-address", &(t.source_with_hooks() + RAM + &main));
}
