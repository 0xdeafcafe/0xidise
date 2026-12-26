use super::*;

// call 1020; cvttss2si eax,xmm0; ret
const READ_LOW: &[u8] = &[0xe8, 27, 0, 0, 0, 0xf3, 0x0f, 0x2c, 0xc0, 0xc3];

#[test]
fn nested_preservation_keeps_entry_bits_and_fault_order() {
    let mut image = caller(READ_LOW, &[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x140..0x146].copy_from_slice(&[0x0f, 0x57, 0xc9, 0x31, 0xc0, 0xc3]); // xorps xmm1,xmm1; xor eax,eax
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.link_depth, 2);
    assert_eq!(root.used_inputs, [4, 8]);
    let test = r#"
struct Bus { step:usize, fail:usize }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((a,w,x),[(0xffc,4,0x1005),(0xff8,4,0x1025)][self.step]);
        self.step+=1;
        if self.step==self.fail { Err(self.fail) } else { Ok(()) }
    }
}
fn main(){
    for fail in 1..=3 {
        let mut bus=Bus{step:0,fail};
        let got=ROOT(0x1000,(-23.75f32).to_bits(),&mut bus);
        assert_eq!(got,if fail<=2 { Err(fail) } else { Ok((-23i32) as u32) });
        assert_eq!(bus.step,fail.min(2));
    }
}
"#
    .replace("ROOT", &root.symbol);
    common::compile_and_run("nested-xmm", &(t.source() + &test));

    // The branch that clears XMM0 must invalidate it through both callers.
    image[0x140..0x148].copy_from_slice(&[0x85, 0xc9, 0x74, 3, 0x0f, 0x57, 0xc0, 0xc3]);
    let t = translate(&image).unwrap();
    // Both callees then return the lane on every path.
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1020], ["xmm0_0"]);
    assert_eq!(t.extra_registers[&0x1040], ["xmm0_0"]);
    let test = r#"
struct Bus;
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{unreachable!()}
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),()>{Ok(())}
}
fn main(){
    for (ecx,value) in [(0,-23i32),(1,0)] {
        assert_eq!(ROOT(9,ecx,0x1000,(-23.75f32).to_bits(),&mut Bus),Ok(value as u32));
    }
}
"#
    .replace("ROOT", &t.graph.functions[&0x1000].symbol);
    common::compile_and_run("nested-xmm-result", &(t.source() + &test));
}

#[test]
fn computed_lane_keeps_the_call_store_before_the_helper_load() {
    // movss xmm0,[eax]; ret
    let t = profiled(
        "[analysis]\nxmm_inputs=false",
        READ_LOW,
        &[0xf3, 0x0f, 0x10, 0, 0xc3],
    );
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [0, 4]);
    let test = r#"
struct Bus { step:usize, fail:usize }
impl Memory for Bus {
    type Error=usize;
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((self.step,a,w,x),(0,0xffc,4,0x1005));
        self.step+=1;
        if self.fail==1 { Err(1) } else { Ok(()) }
    }
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((self.step,a,w),(1,0x2000,4));
        self.step+=1;
        if self.fail==2 { Err(2) } else { Ok((-23.75f32).to_bits()) }
    }
}
fn main(){
    for fail in 1..=3 {
        let mut bus=Bus{step:0,fail};
        let got=ROOT(0x2000,0x1000,&mut bus);
        assert_eq!(got,if fail<=2 { Err(fail) } else { Ok((-23i32) as u32) });
        assert_eq!(bus.step,fail.min(2));
    }
}
"#
    .replace("ROOT", &root.symbol);
    common::compile_and_run("leaf-xmm", &(t.source() + &test));
}

#[test]
fn leaf_budget_includes_return_and_frame_accesses_are_observable() {
    // push ebp; mov ebp,esp; and esp,-16; movss xmm0,[eax]; leave; ret
    let leaf = &[
        0x55, 0x89, 0xe5, 0x83, 0xe4, 0xf0, 0xf3, 0x0f, 0x10, 0x00, 0xc9, 0xc3,
    ];
    let limited = profiled("[analysis]\nmax_leaf_instructions=5", READ_LOW, leaf);
    // Above the budget the helper stays a linked call and returns the lane.
    assert_eq!(limited.extra_registers[&0x1020], ["xmm0_0"]);
    let t = profiled("[analysis]\nmax_leaf_instructions=6", READ_LOW, leaf);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [0, 4, 5]);
    let test = r#"
struct Bus(usize);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!((a,w),[(0x800,4),(0xff8,4)][self.0-2]);
        self.0+=1;
        Ok(if self.0==3 { 17.5f32.to_bits() } else { 77 })
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((a,w,x),[(0xffc,4,0x1005),(0xff8,4,123)][self.0]);
        self.0+=1;
        Ok(())
    }
}
fn main(){
    let mut bus=Bus(0);
    assert_eq!(ROOT(0x800,0x1000,123,&mut bus),Ok(17));
    assert_eq!(bus.0,4);
}
"#
    .replace("ROOT", &root.symbol);
    common::compile_and_run("leaf-frame", &(t.source() + &test));
}

#[test]
fn branch_uses_flags_produced_or_preserved_by_the_leaf() {
    // test eax,eax; call 1020; jz zero; mov eax,7; ret; zero: xor eax,eax; ret
    let caller_code = &[
        0x85, 0xc0, 0xe8, 25, 0, 0, 0, 0x74, 6, 0xb8, 7, 0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ];
    for (name, leaf, zero) in [
        ("leaf-preserved", &[0xc3][..], 0),
        ("leaf-computed", &[0x83, 0xf8, 3, 0xc3], 3),
    ] {
        let t = profiled("", caller_code, leaf);
        let root = &t.graph.functions[&0x1000];
        assert_eq!(root.used_inputs, [0, 4]);
        let test = r#"
struct Bus;
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((a,w,x),(0xffc,4,0x1007)); Ok(())
    }
}
fn main(){
    for x in [0,1,3,u32::MAX] {
        assert_eq!(ROOT(x,0x1000,&mut Bus),Ok(if x==ZERO {0} else {7}));
    }
}
"#
        .replace("ROOT", &root.symbol)
        .replace("ZERO", &zero.to_string());
        common::compile_and_run(name, &(t.source() + &test));
        let disabled = profiled("[analysis]\nmax_leaf_instructions=0", caller_code, leaf);
        assert_eq!(disabled.skipped[&0x1000], "unknown condition flags");
    }
}

#[test]
fn a_partial_write_only_invalidates_the_affected_words() {
    // call 1020; movhlps xmm1,xmm0; cvttss2si eax,xmm1; ret
    let high = [
        0xe8, 27, 0, 0, 0, 0x0f, 0x12, 0xc8, 0xf3, 0x0f, 0x2c, 0xc1, 0xc3,
    ];
    for (callee, low_ok, high_ok) in [
        (&[0xf3, 0x0f, 0x10, 0xc2, 0xc3][..], false, true), // movss xmm0,xmm2
        (&[0xf3, 0x0f, 0x10, 0x00, 0xc3], false, false),    // movss xmm0,[eax] zeroes upper lanes
        (&[0x0f, 0x12, 0x00, 0xc3], false, true),           // movlps xmm0,[eax]
        (&[0x0f, 0x16, 0x00, 0xc3], true, false),           // movhps xmm0,[eax]
    ] {
        for (code, slot, preserved) in [(READ_LOW, 8, low_ok), (&high[..], 10, high_ok)] {
            let t = profiled("[analysis]\nmax_leaf_instructions=0", code, callee);
            assert!(t.graph.functions.contains_key(&0x1020), "{:?}", t.skipped);
            if preserved {
                assert!(t.graph.functions[&0x1000].used_inputs.contains(&slot));
            } else {
                if slot == 8 {
                    assert_eq!(t.extra_registers[&0x1020], ["xmm0_0"]);
                } else {
                    // MOVHLPS moved the missing word to another register.
                    assert_eq!(t.skipped[&0x1000], "unknown XMM input");
                }
                let recovered = profiled("", code, callee);
                assert!(
                    !recovered.graph.functions[&0x1000]
                        .used_inputs
                        .contains(&slot)
                );
            }
        }
    }
}

#[test]
fn a_private_switch_arm_can_clobber_a_lane() {
    let mut image = caller(
        READ_LOW,
        &[
            0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85, 0x80, 0x10, 0, 0, 0xc3,
        ],
    );
    put(&mut image, 0x180, 0x1040);
    put(&mut image, 0x184, 0x1050);
    image[0x140..0x144].copy_from_slice(&[0x0f, 0x57, 0xc0, 0xc3]);
    let t = translate(&image).unwrap();
    // The helper returns the lane from both arms, cleared or not.
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1020], ["xmm0_0"]);
}

#[test]
fn a_nested_host_call_cannot_prove_xmm_preservation() {
    let t = profiled(
        "[analysis]\nbridge_calls=true",
        READ_LOW,
        &[0xff, 0xd0, 0xc3],
    );
    assert!(t.graph.functions[&0x1020].calls_word_host);
    // The host returns the vector state that the outer caller reads.
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1020], ["xmm0_0"]);
    assert!(t.source().contains("dispatch_words::<39>"));
}

#[test]
fn an_import_thunk_does_not_inherit_the_guest_registers() {
    use oxidise::binary::{Externals, Profile, translate_with_externals};
    let mut image = caller(READ_LOW, &[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x140..0x146].copy_from_slice(&[0xff, 0x25, 0x00, 0x40, 0, 0]); // jmp [4000]
    let hooks = Externals::from_toml(
        "[[external]]\nname='query'\nslot=0x4000\nabi='cdecl'\nargs=[]\nresult='u32'",
    )
    .unwrap();
    let t = translate_with_externals(&image, &Profile::default(), &hooks).unwrap();
    assert!(t.graph.functions[&0x1020].calls_host);
    assert_eq!(t.skipped[&0x1000], "unknown XMM input");
}
