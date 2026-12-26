use super::*;

const RAM: &str = r#"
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
        // MOVSS defines all four words of XMM1. Nothing defined XMM0.
        assert_eq!(xmm.present,0xf0);
        assert_eq!(xmm.words[1],[2f32.to_bits(),0,0,0]);
        xmm.words[0]=[5f32.to_bits(),0,0,0];
        xmm.words[1][0]=3f32.to_bits();
        Ok(call.registers)
    });
    ROOT(1,0x40,0x4455,4,0x100,6,0x80,8,&mut h).unwrap();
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
