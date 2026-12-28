use super::*;

// Keep the table in .text so the data-pointer scanner cannot pre-seed cases.
fn switch(dispatch: &[u8]) -> Vec<u8> {
    let mut image = caller(
        &[0x83, 0xf9, 2, 0x77, 0x1b], // cmp ecx,2; ja 1020
        &[0xb8, 99, 0, 0, 0, 0xc3],   // default
    );
    image[0x105..0x105 + dispatch.len()].copy_from_slice(dispatch);
    for (offset, value) in [(0x140, 11), (0x150, 22)] {
        image[offset..offset + 6].copy_from_slice(&[0xb8, value, 0, 0, 0, 0xc3]);
    }
    for (slot, pc) in [(0x1c0, 0x1040), (0x1c4, 0x1050), (0x1c8, 0x1040)] {
        put(&mut image, slot, pc);
    }
    image
}

const DIRECT: &[u8] = &[0xff, 0x24, 0x8d, 0xc0, 0x10, 0, 0]; // jmp [ecx*4+10c0]

#[test]
fn a_direct_callee_of_a_private_arm_is_lowered_with_the_batch() {
    let mut image = switch(DIRECT);
    // The discovery walk stops at the jump table. Only its first case calls
    // this function, and neither the case nor its callee is initially a seed.
    image[0x140..0x146].copy_from_slice(&[0xe8, 0x1b, 0, 0, 0, 0xc3]);
    image[0x160..0x166].copy_from_slice(&[0xb8, 37, 0, 0, 0, 0xc3]);
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert!(t.graph.boundaries.is_empty());
    assert!(t.graph.functions[&0x1000].linked_targets.contains(&0x1060));
    assert!(t.graph.functions.contains_key(&0x1060));
    assert!(!t.graph.functions.contains_key(&0x1040));
}

#[test]
fn explicit_stack_recovery_can_add_a_private_callee() {
    // At entry only the explicit-stack form can receive the flags for JZ.
    let mut image = switch(DIRECT);
    image[0x100..0x107].copy_from_slice(&[0x74, 30, 0x83, 0xf9, 2, 0x77, 25]);
    image[0x107..0x10e].copy_from_slice(DIRECT);
    image[0x140..0x146].copy_from_slice(&[0xe8, 0x1b, 0, 0, 0, 0xc3]);
    image[0x160..0x166].copy_from_slice(&[0xb8, 37, 0, 0, 0, 0xc3]);
    let profile = oxidise::binary::Profile::from_toml("[analysis]\nstack_results=true").unwrap();
    let t = oxidise::binary::translate_with_profile(&image, &profile).unwrap();
    assert!(t.stack_results.contains(&0x1000), "{:?}", t.skipped);
    assert!(t.graph.functions[&0x1000].linked_targets.contains(&0x1060));
    assert!(t.graph.functions.contains_key(&0x1060));
}

#[test]
fn a_private_call_cannot_claim_an_arm_or_code_without_a_return() {
    for (target, why) in [
        (0x1050, "call target is inside another function's body"),
        (0x1052, "call target is inside a decoded instruction"),
        (
            0x1060,
            "call target has no proven return within the instruction limit",
        ),
    ] {
        let mut image = switch(DIRECT);
        let offset = (target - 0x1045) as u8;
        image[0x140..0x146].copy_from_slice(&[0xe8, offset, 0, 0, 0, 0xc3]);
        image[0x160..0x162].copy_from_slice(&[0xeb, 0xfe]); // jump to itself
        let t = translate(&image).unwrap();
        assert_eq!(t.skipped[&target], why);
        assert!(t.graph.functions.is_empty());
    }
}

#[test]
fn dispatch_reads_the_live_target_once_and_never_guesses_an_unknown_case() {
    let t = translate(&switch(DIRECT)).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.graph.functions.len(), 1);
    let entry = &t.graph.functions[&0x1000];
    assert_eq!(entry.used_inputs, [1]);
    assert!(!entry.calls_host);
    assert!(
        t.report()
            .lines()
            .any(|row| row.starts_with("00001000\t") && row.ends_with("\ttrue"))
    );
    let test = r#"
#[derive(Debug,PartialEq)]
enum Fault { Access, Target(u32) }
impl From<TargetError> for Fault {
    fn from(e:TargetError)->Self { Self::Target(e.actual) }
}
struct Bus { read_at:Option<u32>, word:Option<u32> }
impl Memory for Bus {
    type Error=Fault;
    fn read(&mut self,a:u32,w:u8)->Result<u32,Fault>{
        assert_eq!(w,4);
        assert!(self.read_at.replace(a).is_none());
        self.word.ok_or(Fault::Access)
    }
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),Fault>{unreachable!()}
}
fn main(){
    for (index,word,expected) in [
        (0,Some(0x1040),Ok(11)),
        (1,Some(0x1050),Ok(22)),
        (2,Some(0x1040),Ok(11)),
        (0,Some(0x1050),Ok(22)), // changed to another known case
        (1,Some(0x1060),Err(Fault::Target(0x1060))),
        (2,None,Err(Fault::Access)),
        (3,None,Ok(99)),
        (u32::MAX,None,Ok(99)),
    ] {
        let mut bus=Bus{read_at:None,word};
        assert_eq!(ROOT(index,&mut bus),expected);
        assert_eq!(bus.read_at,(index<=2).then(||0x10c0+4*index));
    }
}"#;
    common::compile_and_run(
        "jump-table",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
}

#[test]
fn byte_map_and_stack_effects_keep_guest_order_even_when_the_table_faults() {
    let mut image = switch(&[
        0x51, // push ecx
        0x0f, 0xb6, 0x91, 0xd0, 0x10, 0, 0, // movzx edx,byte [ecx+10d0]
        0xff, 0x24, 0x95, 0xc0, 0x10, 0, 0, // jmp [edx*4+10c0]
    ]);
    image[0x1d0..0x1d3].copy_from_slice(&[1, 0, 1]);
    image[0x140..0x143].copy_from_slice(&[0x58, 0x40, 0xc3]); // pop eax; inc eax; ret
    image[0x150..0x155].copy_from_slice(&[0x58, 0x83, 0xc0, 32, 0xc3]);
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let entry = &t.graph.functions[&0x1000];
    assert_eq!(entry.used_inputs, [1, 4]);
    let test = r#"
struct Bus { step:usize, stop:usize, slot:u32 }
impl Bus {
    fn access(&mut self)->Result<(),()> {
        self.step+=1;
        if self.stop==self.step {Err(())} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        let (address,width,value)=match self.step {
            1=>(0x10d2,1,self.slot),
            2=>(0x10c0+4*self.slot,4,if self.slot==0 {0x1040} else {0x1050}),
            3=>(96,4,2),
            _=>unreachable!(),
        };
        assert_eq!((a,w),(address,width));
        self.access()?;
        Ok(value)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((self.step,a,w,x),(0,96,4,2));
        self.access()
    }
}
fn main(){
    for slot in [0,1] {
        for stop in 1..=5 {
            let mut bus=Bus{step:0,stop,slot};
            assert_eq!(ROOT(3,100,&mut bus),Ok(99));
            assert_eq!(bus.step,0);
            let result=ROOT(2,100,&mut bus);
            assert_eq!(bus.step,stop.min(4));
            assert_eq!(result,if stop<=4 {Err(())} else if slot==0 {Ok(3)} else {Ok(34)});
        }
    }
}"#;
    common::compile_and_run(
        "jump-byte-map",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
}

#[test]
fn every_path_needs_a_bound_and_every_table_slot_needs_executable_code() {
    let mut outside = switch(DIRECT);
    put(&mut outside, 0x1c8, 0x1100); // just beyond .text
    let mut data = switch(DIRECT);
    put(&mut data, 0x1c4, 0x4000);
    let mut truncated = switch(DIRECT);
    put(&mut truncated, 0x108, 0x10f8); // last table slot outside the image
    let mut huge = switch(DIRECT);
    huge[0x102] = 0xff; // cmp ecx,-1 leaves all 2^32 indices
    let mut wrong_index = switch(DIRECT);
    wrong_index[0x101] = 0xf8; // cmp eax,2
    let mut bypass = switch(DIRECT);
    put(&mut bypass, 24, 0x1080);
    // test eax,eax; jz 1005; jmp 1000. One arm skips the guard.
    bypass[0x180..0x184].copy_from_slice(&[0x85, 0xc0, 0x74, 0x81]);
    // The second jump needs a rel32 to reach 1000 from 1084.
    bypass[0x184..0x189].copy_from_slice(&[0xe9, 0x77, 0xff, 0xff, 0xff]);
    for image in [outside, data, truncated, huge, wrong_index, bypass] {
        let t = translate(&image).unwrap();
        assert!(t.skipped.contains_key(&t.entry), "{:?}", t.report());
        assert!(!t.graph.functions.contains_key(&t.entry));
    }
}

#[test]
fn exclusive_bound_covers_all_twelve_targets_and_propagates_through_a_call() {
    use oxidise::binary::{Profile, translate_with_profile};

    let mut image = switch(DIRECT);
    image[0x102..0x104].copy_from_slice(&[12, 0x73]); // cmp ecx,12; jae default
    for i in 0..12 {
        let start = 0x140 + 6 * i;
        image[start..start + 6].copy_from_slice(&[0xb8, i as u8, 0, 0, 0, 0xc3]);
        put(&mut image, 0x1c0 + 4 * (11 - i), 0x1040 + 6 * i as u32);
    }
    // A linked caller adds one to the selected result.
    put(&mut image, 24, 0x10a0);
    image[0x1a0..0x1a7].copy_from_slice(&[0xe8, 0x5b, 0xff, 0xff, 0xff, 0x40, 0xc3]);
    let off = Profile::from_toml("[analysis]\njump_tables=false").unwrap();
    let disabled = translate_with_profile(&image, &off).unwrap();
    assert!(disabled.skipped.contains_key(&0x1000));
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.graph.functions.len(), 2);
    let entry = &t.graph.functions[&0x10a0];
    assert_eq!(entry.used_inputs, [1, 4]);
    assert!(entry.checks_target);
    let test = r#"
struct Bus { index:u32, target:u32, step:usize }
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!((self.step,a,w),(1,0x10c0+4*self.index,4));
        self.step+=1;
        Ok(self.target)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((self.step,a,w,x),(0,96,4,0x10a5));
        self.step+=1;
        Ok(())
    }
}
fn main(){
    for index in 0..12 {
        let mut bus=Bus{index,target:0x1040+6*(11-index),step:0};
        assert_eq!(ROOT(index,100,&mut bus),Ok(12-index));
        assert_eq!(bus.step,2);
    }
    let mut bus=Bus{index:12,target:0,step:0};
    assert_eq!(ROOT(12,100,&mut bus),Ok(100));
    assert_eq!(bus.step,1);
    // An address inside a case must fail before reaching the caller's INC.
    let mut bus=Bus{index:5,target:0x1053,step:0};
    assert_eq!(ROOT(5,100,&mut bus),Err(()));
    assert_eq!(bus.step,2);
}"#;
    common::compile_and_run(
        "jump-table-linked",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
}

#[test]
fn scheduled_work_preserves_the_compare_and_index_or_rejects_the_table() {
    // cmp ecx,2; push ebx; ja default; xor edx,edx; jmp [ecx*4+10c0]
    let mut image = switch(DIRECT);
    image[0x103..0x108].copy_from_slice(&[0x53, 0x77, 0x1a, 0x31, 0xd2]);
    image[0x108..0x10f].copy_from_slice(DIRECT);
    for start in [0x120, 0x140, 0x150] {
        image[start..start + 3].copy_from_slice(&[0x58, 0x40, 0xc3]); // pop eax; inc eax; ret
    }
    let t = translate(&image).unwrap();
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    assert_eq!(entry.used_inputs, [1, 3, 4]);
    let test = r#"
struct Bus { step:usize, index:u32 }
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()> {
        assert_eq!(w,4);
        self.step+=1;
        if self.index<=2 && self.step==2 {
            assert_eq!(a,0x10c0+4*self.index);
            return Ok(0x1040);
        }
        assert_eq!((a,self.step),(96,2+usize::from(self.index<=2)));
        Ok(41)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()> {
        assert_eq!((self.step,a,w,x),(0,96,4,41));
        self.step+=1;
        Ok(())
    }
}
fn main(){
    for index in [1,3] {
        let mut bus=Bus{step:0,index};
        assert_eq!(ROOT(index,41,100,&mut bus),Ok(42));
        assert_eq!(bus.step,2+usize::from(index<=2));
    }
}"#;
    common::compile_and_run(
        "jump-table-scheduled",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
    for clobber in [[0xb5, 0], [0x31, 0xc9]] {
        // mov ch,0 or xor ecx,ecx
        image[0x106..0x108].copy_from_slice(&clobber);
        assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
    }
    // Before the guard even a write to unrelated EDX must preserve FLAGS.
    image[0x103..0x108].copy_from_slice(&[0x53, 0x31, 0xd2, 0x77, 0x18]);
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
}

#[test]
fn repeated_slots_still_cost_budget_but_share_one_checked_arm() {
    let mut image = switch(DIRECT);
    image[0x102] = 15;
    for offset in (0x1c0..0x200).step_by(4) {
        put(&mut image, offset, 0x1040);
    }
    let limited =
        oxidise::binary::Profile::from_toml("[analysis]\nmax_expanded_instructions=12").unwrap();
    let t = oxidise::binary::translate_with_profile(&image, &limited).unwrap();
    assert!(t.skipped.contains_key(&0x1000));
    let t = translate(&image).unwrap();
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    assert_eq!(entry.source.matches("return Err(TargetError").count(), 1);
    assert_eq!(entry.source.matches(".read(").count(), 1);
}

#[test]
fn byte_remaps_without_a_compare_check_the_live_destination() {
    // movzx ecx, byte [eax]; nop; nop; jmp [ecx*4+10c0]
    let mut image = switch(DIRECT);
    image[0x100..0x105].copy_from_slice(&[0x0f, 0xb6, 0x08, 0x90, 0x90]);
    let t = translate(&image).unwrap();
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    assert_eq!(t.graph.functions.len(), 1);
    let test = r#"
#[derive(Debug,PartialEq)]
enum Fault { Access, Target(u32) }
impl From<TargetError> for Fault {
    fn from(e:TargetError)->Self { Self::Target(e.actual) }
}
struct Bus { step:usize, stop:usize, index:u32, target:u32 }
impl Memory for Bus {
    type Error=Fault;
    fn read(&mut self,a:u32,w:u8)->Result<u32,Fault>{
        self.step+=1;
        let (addr,width,value)=match self.step {
            1=>(0x44,1,self.index),
            2=>(0x10c0+4*self.index,4,self.target),
            _=>unreachable!(),
        };
        assert_eq!((a,w),(addr,width));
        if self.stop==self.step {Err(Fault::Access)} else {Ok(value)}
    }
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),Fault>{unreachable!()}
}
fn main(){
    for index in [0,1,2,255] {
        for target in [0x1040,0x1050,0x1080] {
            for stop in 1..=3 {
                let mut bus=Bus{step:0,stop,index,target};
                let got=ROOT(0x44,&mut bus);
                assert_eq!(bus.step,stop.min(2));
                assert_eq!(got,if stop<3 {Err(Fault::Access)} else {match target {
                    0x1040=>Ok(11),0x1050=>Ok(22),_=>Err(Fault::Target(target)),
                }});
            }
        }
    }
}"#;
    common::compile_and_run(
        "remapped-switch",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
    image[0x103..0x105].copy_from_slice(&[0xb5, 0]); // partial write to CH
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
}

#[test]
fn narrow_and_rebased_selectors_check_the_live_target_at_the_actual_address() {
    let mut image = switch(DIRECT);
    // movsx ecx, ax. A negative case accesses memory before the table.
    image[0x100..0x105].copy_from_slice(&[0x0f, 0xbf, 0xc8, 0x90, 0x90]);
    let t = translate(&image).unwrap();
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    assert_eq!(entry.used_inputs, [0]);
    let test = r#"
#[derive(Debug,PartialEq)]
enum Fault { Access, Target(u32) }
impl From<TargetError> for Fault {
    fn from(e:TargetError)->Self { Self::Target(e.actual) }
}
struct Bus { read_at:Option<u32>, word:Option<u32> }
impl Memory for Bus {
    type Error=Fault;
    fn read(&mut self,a:u32,w:u8)->Result<u32,Fault>{
        assert_eq!(w,4);
        assert!(self.read_at.replace(a).is_none());
        self.word.ok_or(Fault::Access)
    }
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),Fault>{unreachable!()}
}
fn main(){
    for (input,word,expected) in [
        (0x1234_0001,Some(0x1040),Ok(11)),
        (0xffff,Some(0x1050),Ok(22)),
        (0x8000,Some(0x1060),Err(Fault::Target(0x1060))),
        (0x7fff,None,Err(Fault::Access)),
    ] {
        let mut bus=Bus{read_at:None,word};
        assert_eq!(ROOT(input,&mut bus),expected);
        let offset = (input as i16 as i32) * 4;
        assert_eq!(bus.read_at,Some(0x10c0u32.wrapping_add_signed(offset)));
    }
}"#;
    common::compile_and_run(
        "narrow-switch",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
    for selector in [
        [0x0f, 0xb7, 0x08, 0x90, 0x90], // movzx ecx,word [eax]
        [0x0f, 0xbe, 0xc8, 0x90, 0x90], // movsx ecx,al
        [0x83, 0xe9, 3, 0x90, 0x90],    // sub ecx,3
        [0x49, 0x90, 0x90, 0x90, 0x90], // dec ecx
    ] {
        image[0x100..0x105].copy_from_slice(&selector);
        assert!(translate(&image).unwrap().graph.functions[&0x1000].checks_target);
    }
    // A partial overwrite invalidates the narrow selector.
    image[0x100..0x105].copy_from_slice(&[0x0f, 0xbf, 0xc8, 0xb5, 1]);
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
}

#[test]
fn scheduled_scalar_moves_keep_their_side_of_the_switch_guard() {
    let mut image = switch(DIRECT);
    image[0x103..0x10d].copy_from_slice(&[
        0xf3, 0x0f, 0x10, 0x00, // movss xmm0,[eax]
        0x77, 0x17, // ja default
        0xf3, 0x0f, 0x11, 0x02, // movss [edx],xmm0
    ]);
    image[0x10d..0x114].copy_from_slice(DIRECT);
    let t = translate(&image).unwrap();
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target);
    assert_eq!(entry.used_inputs, [0, 1, 2]);
    let test = r#"
struct Bus { step:usize, fault:usize }
impl Bus {
    fn access(&mut self, a:u32, w:u8, value:Option<u32>)->Result<(),()> {
        let expected = [(3,None),(7,Some(0x7fc01234)),(0x10c4,None)];
        assert_eq!(w,4);
        assert_eq!((a,value),expected[self.step]);
        self.step+=1;
        if self.step==self.fault {Err(())} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()> {
        self.access(a,w,None)?;
        Ok(if a==3 {0x7fc01234} else {0x1050})
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{self.access(a,w,Some(v))}
}
fn main(){
    for index in [1,3] {
        let steps=if index==1 {3} else {1};
        for fault in 1..=4 {
            let mut bus=Bus{step:0,fault};
            let result=ROOT(3,index,7,&mut bus);
            assert_eq!(result,if fault<=steps {Err(())} else if index==1 {Ok(22)} else {Ok(99)});
            assert_eq!(bus.step,steps.min(fault));
        }
    }
}"#;
    common::compile_and_run(
        "scheduled-sse-switch",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );

    // Saving a register before CMP and restoring it before JA keeps
    // the comparison live, provided POP does not replace the selector.
    let mut image = switch(DIRECT);
    image[0x100..0x107].copy_from_slice(&[0x53, 0x83, 0xf9, 2, 0x5b, 0x77, 0x19]);
    image[0x107..0x10e].copy_from_slice(DIRECT);
    assert!(translate(&image).unwrap().graph.functions[&0x1000].checks_target);
    image[0x104] = 0x59; // pop ecx
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
}

#[test]
fn masked_switch_requires_every_slot_and_respects_the_budget() {
    let mut image = switch(DIRECT);
    image[0x100..0x105].copy_from_slice(&[0x83, 0xe1, 3, 0x90, 0x90]); // and ecx,3
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
    put(&mut image, 0x1cc, 0x1050);
    assert!(translate(&image).unwrap().graph.functions[&0x1000].checks_target);
    for switch in ["max_expanded_instructions=7", "jump_tables=false"] {
        let p = oxidise::binary::Profile::from_toml(&format!("[analysis]\n{switch}")).unwrap();
        assert!(
            oxidise::binary::translate_with_profile(&image, &p)
                .unwrap()
                .skipped
                .contains_key(&0x1000)
        );
    }
}

#[test]
fn sparse_entry_dispatch_can_call_a_private_helper_with_checked_cleanup() {
    // No compare. Slot 1 is null. Slot 2 calls a helper discovery has
    // never visited. Only the helper can be delegated, never the case.
    let mut image = switch(DIRECT);
    image[0x100..0x107].copy_from_slice(DIRECT);
    put(&mut image, 0x1c4, 0);
    put(&mut image, 0x1c8, 0x1050);
    let bare = translate(&image).unwrap();
    let f = &bare.graph.functions[&0x1000];
    assert!(f.checks_target);
    let test = r#"
#[derive(Debug,PartialEq)]
struct Fault(u32);
impl From<TargetError> for Fault {
    fn from(e:TargetError)->Self { Self(e.actual) }
}
struct Bus(u32,u32);
impl Memory for Bus {
    type Error=Fault;
    fn read(&mut self,a:u32,w:u8)->Result<u32,Fault>{assert_eq!((a,w),(0x10c0+4*self.0,4));Ok(self.1)}
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),Fault>{unreachable!()}
}
fn main(){
    for (index,destination,want) in [(0,0x1040,Ok(11)),(1,0,Err(Fault(0))),(2,0x1050,Ok(22)),(333,0x1060,Err(Fault(0x1060)))] {
        let got=ROOT(index,&mut Bus(index,destination));
        assert_eq!(got,want);
    }
}"#;
    common::compile_and_run(
        "sparse-entry",
        &(bare.source() + &test.replace("ROOT", &f.symbol)),
    );
    image[0x150..0x156].copy_from_slice(&[0xe8, 0x2b, 0, 0, 0, 0xc3]);
    image[0x180..0x183].copy_from_slice(&[0x0f, 0x33, 0xc3]); // rdpmc; ret
    assert!(translate(&image).unwrap().skipped.contains_key(&0x1000));
    let profile = oxidise::binary::Profile::from_toml("[analysis]\nbridge_calls=true").unwrap();
    let host = oxidise::binary::translate_with_profile(&image, &profile).unwrap();
    assert_eq!(host.bridges.get(&0x1080), Some(&0));
    assert!(host.graph.functions[&0x1000].calls_word_host);
    assert!(!host.graph.functions.contains_key(&0x1050));
    image[0x180..0x182].copy_from_slice(&[0xff, 0xe0]);
    assert!(
        oxidise::binary::translate_with_profile(&image, &profile)
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
}

const FOURTH: (usize, u32) = (0x1cc, 0x1050);

/// Compile the function at 1000 and compare its result for each input. The
/// table and the byte map are the only memory it can read.
fn selects(name: &str, image: &[u8], inputs: &[usize], cases: &[(&str, u32)]) {
    let t = translate(image).unwrap();
    assert!(t.skipped.is_empty(), "{name}: {:?}", t.skipped);
    let entry = &t.graph.functions[&0x1000];
    assert!(entry.checks_target, "{name}");
    assert!(!entry.calls_host, "{name}");
    assert_eq!(entry.used_inputs, inputs, "{name}");
    let bus = r#"
struct Bus;
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        match (a,w) {
            (0x10c0|0x10c8,4)=>Ok(0x1040),
            (0x10c4|0x10cc,4)=>Ok(0x1050),
            (0x10d0..=0x10d3,1)=>Ok([1,0,2,1][(a-0x10d0) as usize]),
            _=>panic!("{a:x} {w}"),
        }
    }
    fn write(&mut self,_:u32,_:u8,_:u32)->Result<(),()>{unreachable!()}
}
"#;
    let calls: String = cases
        .iter()
        .map(|(arguments, want)| {
            let root = &entry.symbol;
            format!("    assert_eq!({root}({arguments},&mut Bus),Ok({want}));\n")
        })
        .collect();
    let test = format!("{bus}fn main(){{\n{calls}}}");
    common::compile_and_run(name, &(t.source() + &test));
}

fn refused(image: &[u8]) {
    let t = translate(image).unwrap();
    assert!(t.skipped.contains_key(&0x1000), "{}", t.report());
}

/// The table has to be constant for a proof.
fn refused_when_writable(image: &[u8]) {
    let mut image = image.to_vec();
    put(&mut image, 52 + 24, 7);
    refused(&image);
}

fn dispatched(code: &[u8], words: &[(usize, u32)]) -> Vec<u8> {
    let mut image = switch(DIRECT);
    image[0x100..0x120].fill(0xc3);
    image[0x100..0x100 + code.len()].copy_from_slice(code);
    for &(at, word) in words {
        put(&mut image, at, word);
    }
    image
}

#[test]
fn a_biased_index_keeps_its_bound_on_either_side_of_the_compare() {
    let before = dispatched(
        &[
            0x8d, 0x41, 0xfd, // lea eax,[ecx-3]
            0x83, 0xf8, 2, 0x77, 0x18, // cmp eax,2; ja 1020
            0x8b, 0xd0, // mov edx,eax
            0xff, 0x24, 0x95, 0xc0, 0x10, 0, 0, // jmp [edx*4+10c0]
        ],
        &[],
    );
    let around_zero = [("2", 99), ("3", 11), ("4", 22), ("5", 11), ("6", 99)];
    selects("bias-before", &before, &[1], &around_zero);
    refused_when_writable(&before);

    let mut after = dispatched(
        &[
            0x83, 0xf9, 2, 0x77, 0x1b, // cmp ecx,2; ja 1020
            0x41, // inc ecx
            0xff, 0x24, 0x8d, 0xbc, 0x10, 0, 0, // jmp [ecx*4+10bc]
        ],
        &[],
    );
    let from_zero = [("0", 11), ("1", 22), ("2", 11), ("3", 99), ("u32::MAX", 99)];
    selects("bias-after", &after, &[1], &from_zero);
    // dec ecx reaches the word before the table.
    after[0x105] = 0x49;
    refused(&after);
}

#[test]
fn a_byte_map_can_widen_its_entry_in_a_cleared_register() {
    let mut image = dispatched(
        &[
            0x83, 0xf9, 3, 0x77, 0x1b, // cmp ecx,3; ja 1020
            0x33, 0xc0, // xor eax,eax
            0x8a, 0x81, 0xd0, 0x10, 0, 0, // mov al,[ecx+10d0]
            0xff, 0x24, 0x85, 0xc0, 0x10, 0, 0, // jmp [eax*4+10c0]
        ],
        &[(0x1d0, 0x0102_0001)],
    );
    let cases = [("0", 22), ("1", 11), ("2", 11), ("3", 22), ("4", 99)];
    selects("byte-map-cleared", &image, &[1], &cases);
    refused_when_writable(&image);
    // One byte selects a slot that holds no code address.
    image[0x1d2] = 3;
    refused(&image);
}

#[test]
fn a_bound_from_an_earlier_block_has_to_hold_on_every_path() {
    let image = dispatched(
        &[
            0x83, 0xf9, 2, 0x76, 6, // cmp ecx,2; jbe 100b
            0xb8, 99, 0, 0, 0, 0xc3, // mov eax,99; ret
            0x85, 0xd2, 0x74, 0x11, // test edx,edx; jz 1020
            0xff, 0x24, 0x8d, 0xc0, 0x10, 0, 0, // jmp [ecx*4+10c0]
        ],
        &[],
    );
    let cases = [
        ("0,1", 11),
        ("1,1", 22),
        ("2,7", 11),
        ("1,0", 99),
        ("3,1", 99),
    ];
    selects("bound-in-earlier-block", &image, &[1, 2], &cases);
    refused_when_writable(&image);

    refused(&dispatched(
        &[
            0x85, 0xd2, 0x74, 0x0b, // test edx,edx; jz 100f skips the bound
            0x83, 0xf9, 2, 0x76, 6, // cmp ecx,2; jbe 100f
            0xb8, 99, 0, 0, 0, 0xc3, // mov eax,99; ret
            0x90, // nop
            0xff, 0x24, 0x8d, 0xc0, 0x10, 0, 0, // jmp [ecx*4+10c0]
        ],
        &[],
    ));
}

#[test]
fn a_mask_from_an_earlier_block_needs_every_slot_and_all_low_bits() {
    let code = [
        0x83, 0xe1, 3, // and ecx,3
        0x85, 0xd2, 0x74, 0x19, // test edx,edx; jz 1020
        0xff, 0x24, 0x8d, 0xc0, 0x10, 0, 0, // jmp [ecx*4+10c0]
    ];
    let mut image = dispatched(&code, &[FOURTH]);
    let cases = [
        ("0,1", 11),
        ("5,1", 22),
        ("6,1", 11),
        ("7,1", 22),
        ("1,0", 99),
    ];
    selects("mask-in-earlier-block", &image, &[1, 2], &cases);
    refused_when_writable(&image);
    refused(&dispatched(&code, &[]));
    image[0x102] = 5; // and ecx,5
    refused(&image);
}

#[test]
fn a_byte_compare_bounds_only_a_zero_extended_index() {
    let mut image = dispatched(
        &[
            0x0f, 0xb6, 0xc1, // movzx eax,cl
            0x80, 0xf9, 2, 0x77, 0x18, // cmp cl,2; ja 1020
            0xff, 0x24, 0x85, 0xc0, 0x10, 0, 0, // jmp [eax*4+10c0]
        ],
        &[],
    );
    let cases = [
        ("0x100", 11),
        ("0x101", 22),
        ("2", 11),
        ("3", 99),
        ("0x1ff", 99),
    ];
    selects("byte-compare", &image, &[1], &cases);
    refused_when_writable(&image);
    image[0x100..0x103].copy_from_slice(&[0x8b, 0xc1, 0x90]); // mov eax,ecx; nop
    refused(&image);
}

#[test]
fn a_case_in_another_function_leaves_the_jump_unresolved() {
    let mut image = dispatched(
        &[
            0x83, 0xf9, 2, 0x77, 0x1b, // cmp ecx,2; ja 1020
            0x41, // inc ecx
            0xff, 0x24, 0x8d, 0xbc, 0x10, 0, 0, // jmp [ecx*4+10bc]
        ],
        &[],
    );
    // The default calls 1050, so a function starts there.
    image[0x120..0x126].copy_from_slice(&[0xe8, 0x2b, 0, 0, 0, 0xc3]);
    refused(&image);
}
