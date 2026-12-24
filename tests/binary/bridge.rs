use super::*;
use oxidise::binary::{Profile, translate_with_profile};
const OPT_IN: &str = "[analysis]\nbridge_calls=true";

#[test]
fn rejected_dependency_is_explicit_and_never_returns_a_default() {
    // Root calls a wrapper, which pushes an argument and calls a body
    // containing CPUID. The host must supply all seven register outputs.
    let mut image = caller(
        &[0xe8, 27, 0, 0, 0, 0x01, 0xd0, 0xc3],
        &[0x6a, 42, 0xe8, 25, 0, 0, 0, 0x01, 0xf0, 0xc3],
    );
    image[0x140..0x145].copy_from_slice(&[0x0f, 0xa2, 0xc2, 4, 0]);
    let strict = translate(&image).unwrap();
    assert_eq!(strict.skipped[&0x1000], "unsupported callee");
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert_eq!(t.bridges.get(&0x1040), Some(&4));
    assert!(t.bridge_report().contains("00001020\t00001040\t4\t"));
    assert!(t.bridge_target_report().contains("00001040\t2\t1\t"));
    assert_eq!(t.graph.boundaries.len(), 1);
    assert_eq!(t.graph.boundaries[0].caller, 0x1020);
    assert!(t.skipped.contains_key(&0x1040));
    for id in [0x1000, 0x1020] {
        assert!(t.graph.functions[&id].calls_word_host);
        assert!(t.report().contains(&format!("{id:08x}\tbridged\t")));
    }
    let test = r#"
struct Bus { step:usize, stop:usize }
impl Bus {
    fn record(&mut self)->Result<(),usize>{
        self.step+=1;
        if self.stop==self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((a,w,x),[(0xffc,4,0x1005),(0xff8,4,42),(0xff4,4,0x1027)][self.step]);
        self.record()
    }
}
impl Host for Bus {
    fn dispatch(&mut self,_:Transfer,_:u32,_:&[u32])->Result<u32,usize>{unreachable!()}
}
impl WordHost for Bus {
    fn dispatch_words<const N:usize>(&mut self,target:u32,args:&[u32])->Result<[u32;N],usize>{
        assert_eq!(target,0x1040);
        assert_eq!(args,[1,2,3,4,0xff4,6,7,8,0x1027,4]);
        self.record()?;
        Ok([10,20,30,40,60,70,80].as_slice().try_into().unwrap())
    }
}
fn main(){
    for stop in 1..=5 {
        let mut bus=Bus{step:0,stop};
        let got=ROOT(1,2,3,4,0x1000,6,7,8,&mut bus);
        assert_eq!(got,if stop<5{Err(stop)}else{Ok(110)});
        assert_eq!(bus.step,stop.min(4));
    }
}"#;
    common::compile_and_run(
        "bridge",
        &(t.source() + &test.replace("ROOT", &t.graph.functions[&0x1000].symbol)),
    );
}

#[test]
fn no_bridge_for_unknown_or_inconsistent_cleanup() {
    let code = [0xe8, 27, 0, 0, 0, 0xc3];
    for rejected in [
        &[0x0f, 0xa2, 0xff, 0xe0][..],
        &[0x0f, 0xa2, 0x74, 1, 0xc3, 0xc2, 4, 0],
        &[0x0f, 0xa2, 0xeb, 0xfe],
    ] {
        let t = profiled(OPT_IN, &code, rejected);
        assert!(!t.graph.functions.contains_key(&0x1000));
        assert!(t.graph.boundaries.is_empty());
    }
    let t = profiled(
        "[target]\nabi='cdecl'\n[analysis]\nbridge_calls=true",
        &code,
        &[0x0f, 0xa2, 0xc2, 4, 0],
    );
    assert!(t.skipped.contains_key(&0x1000));
}

#[test]
fn shared_and_repeated_dependencies_count_once_but_mixed_callers_do_not() {
    // Root calls wrapper and a second unsupported function. The wrapper
    // calls 1040 twice, but only needs one host implementation.
    let mut image = caller(
        &[0xe8, 27, 0, 0, 0, 0xe8, 86, 0, 0, 0, 0xc3],
        &[0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xc3],
    );
    for at in [0x140, 0x160] {
        image[at..at + 3].copy_from_slice(&[0x0f, 0xa2, 0xc3]);
    }
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    let report = t.bridge_target_report();
    let mut rows = report.lines().skip(1);
    assert!(rows.next().unwrap().starts_with("00001040\t1\t1\t"));
    assert!(rows.next().unwrap().starts_with("00001060\t0\t1\t"));
    assert!(rows.next().is_none());
}

#[test]
fn the_host_can_supply_one_call_without_replacing_the_rust_callee() {
    // Both calls can forward XMM7 unless the first writes to it. Then
    // the second needs state outside the word result contract.
    let twice = [0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xc3];
    let leaf = [0xf3, 0x0f, 0x2c, 0xc7, 0xc3]; // cvttss2si eax,xmm7
    let linked = profiled(OPT_IN, &twice, &leaf);
    assert!(!linked.graph.functions[&0x1000].calls_word_host);
    // xorps xmm7,xmm7 after the conversion invalidates the second argument.
    let overwritten = [0xf3, 0x0f, 0x2c, 0xc7, 0x0f, 0x57, 0xff, 0xc3];
    let recovered = profiled(OPT_IN, &twice, &overwritten);
    assert!(!recovered.graph.functions[&0x1000].calls_host);
    // Without leaf recovery, the second call still needs a host.
    let t = profiled(
        &format!("{OPT_IN}\nmax_leaf_instructions=0"),
        &twice,
        &overwritten,
    );
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.linked_targets, [0x1020]);
    assert!(root.calls_word_host);
    assert!(!t.graph.functions[&0x1020].calls_host);
    assert_eq!(root.used_inputs, [1, 2, 3, 4, 5, 6, 7, 36]);
    assert!(
        t.bridge_report()
            .contains("00001000\t00001020\t0\tunavailable XMM argument")
    );
    assert!(t.bridge_target_report().contains("00001020\t1\t1\t"));
    let test = r#"
struct Bus(usize,bool);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((a,w,x),(60,4,[0x1005,0x100a][self.0]));
        self.0+=1;
        Ok(())
    }
}
impl Host for Bus {
    fn dispatch(&mut self,_:Transfer,_:u32,_:&[u32])->Result<u32,()>{unreachable!()}
}
impl WordHost for Bus {
    fn dispatch_words<const N:usize>(&mut self,target:u32,args:&[u32])->Result<[u32;N],()>{
        assert_eq!(target,0x1020);
        assert_eq!(args,[23,1,2,3,60,5,6,7,0x100a,0]);
        assert_eq!(self.0,2);
        self.0+=1;
        if self.1 { Err(()) } else { Ok([77;N]) }
    }
}
fn main(){
    for stop in [false,true] {
        let mut bus=Bus(0,stop);
        let got=ROOT(1,2,3,64,5,6,7,23.5f32.to_bits(),&mut bus);
        assert_eq!(got,if stop { Err(()) } else { Ok(77) });
        assert_eq!(bus.0,3);
    }
}"#;
    common::compile_and_run(
        "bridge-lane",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn recursive_edges_require_a_checked_host_contract() {
    // A calls B, B calls A. The generated definitions remain acyclic.
    let a = [0xe8, 27, 0, 0, 0, 0xc3];
    let b = [0xe8, 0xdb, 0xff, 0xff, 0xff, 0xc3];
    let strict = profiled("", &a, &b);
    assert!(strict.graph.functions.is_empty());
    let t = profiled(OPT_IN, &a, &b);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020]);
    assert!(t.graph.functions[&0x1020].linked_targets.is_empty());
    assert!(
        t.bridge_report()
            .contains("00001020\t00001000\t0\trecursive call")
    );
    assert!(t.graph.functions.values().all(|f| f.calls_word_host));
    // A has no statically known continuation after B returns.
    let bad = profiled(OPT_IN, &[0xe8, 27, 0, 0, 0, 0xff, 0xe0], &b);
    assert!(!bad.bridges.contains_key(&0x1000));
}

#[test]
fn indirect_call_reads_before_push_and_checks_the_inferred_cleanup() {
    // push 42; call [esp]; ret. The callee must consume exactly four bytes.
    let code = [0x6a, 42, 0xff, 0x14, 0x24, 0xc3];
    assert!(profiled("", &code, &[]).skipped.contains_key(&0x1000));
    let t = profiled(OPT_IN, &code, &[]);
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1002)), Some(&4));
    assert!(
        t.bridge_report()
            .contains("00001000\tindirect\t4\tcall at 00001002")
    );
    let test = r#"
struct Bus { step:usize, stop:usize }
impl Bus {
    fn record(&mut self)->Result<(),usize>{
        self.step+=1;
        if self.stop==self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((self.step,a,w),(1,0xffc,4));
        self.record()?;
        Ok(42)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((self.step,a,w,x),if self.step==0 {(0,0xffc,4,42)}else{(2,0xff8,4,0x1005)});
        self.record()
    }
}
impl Host for Bus {
    fn dispatch(&mut self,_:Transfer,_:u32,_:&[u32])->Result<u32,usize>{unreachable!()}
}
impl WordHost for Bus {
    fn dispatch_words<const N:usize>(&mut self,target:u32,args:&[u32])->Result<[u32;N],usize>{
        assert_eq!(self.step,3);
        assert_eq!(target,42);
        assert_eq!(args,[1,2,3,4,0xff8,6,7,8,0x1005,4,0,0x1002]);
        self.record()?;
        Ok([10,20,30,40,60,70,80].as_slice().try_into().unwrap())
    }
}
fn main(){
    for stop in 1..=5 {
        let mut bus=Bus{step:0,stop};
        let got=ROOT(1,2,3,4,0x1000,6,7,8,&mut bus);
        assert_eq!(got,if stop<5{Err(stop)}else{Ok(10)});
        assert_eq!(bus.step,stop.min(4));
    }
}"#;
    common::compile_and_run(
        "indirect_bridge",
        &(t.source() + &test.replace("ROOT", &t.graph.functions[&0x1000].symbol)),
    );
}

#[test]
fn indirect_cleanup_rejects_ambiguous_or_inconsistent_stack_effects() {
    for code in [
        &[0x6a, 1, 0xff, 0xd0, 0xff, 0xd1, 0xc3][..],
        &[
            0x6a, 42, 0xff, 0xd0, 0x85, 0xc0, 0x74, 3, 0x83, 0xc4, 4, 0xc3,
        ],
    ] {
        assert!(profiled(OPT_IN, code, &[]).skipped.contains_key(&0x1000));
    }
    let cdecl = "[target]\nabi='cdecl'\n[analysis]\nbridge_calls=true";
    assert!(
        profiled(cdecl, &[0x6a, 1, 0xff, 0xd0, 0xc3], &[])
            .skipped
            .contains_key(&0x1000)
    );
}

#[test]
fn folded_indirect_call_keeps_its_guest_abi_even_for_a_known_function() {
    let mut image = caller(&[0xb8, 0x20, 0x10, 0, 0, 0xff, 0xd0, 0xc3], &[0xc3]);
    put(&mut image, 0x200, 0x1000);
    put(&mut image, 0x204, 0x1020);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert!(t.graph.functions.contains_key(&0x1020));
    assert!(t.graph.functions[&0x1000].calls_word_host);
    assert_eq!(
        t.graph.boundaries[0].target,
        oxidise::ir::HostTarget::Indirect
    );
    assert_eq!(t.bridge_report().lines().count(), 2);
}

#[test]
fn guarded_switch_checks_each_case_without_seeding_case_functions() {
    // cmp eax,1; ja default; jmp [eax*4+0x1080]; default: ret
    let mut image = caller(
        &[0xe8, 27, 0, 0, 0, 0xc3],
        &[
            0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0x85, 0x80, 0x10, 0, 0, 0xc3,
        ],
    );
    put(&mut image, 0x180, 0x1040);
    put(&mut image, 0x184, 0x1050);
    // Keep the first arm host-only even with bounded dispatch enabled.
    image[0x140..0x143].copy_from_slice(&[0x0f, 0xa2, 0xc3]); // cpuid; ret
    let p = Profile::from_toml(OPT_IN).unwrap();
    let t = translate_with_profile(&image, &p).unwrap();
    assert_eq!(t.bridges.get(&0x1020), Some(&0));
    assert_eq!(t.graph.functions.len() + t.skipped.len(), 2);
    assert!(t.skipped.contains_key(&0x1020));
    for case in [&[0xc2, 4, 0][..], &[0xff, 0xe0]] {
        image[0x150..0x150 + case.len()].copy_from_slice(case);
        assert!(
            translate_with_profile(&image, &p)
                .unwrap()
                .skipped
                .contains_key(&0x1000)
        );
    }
    image[0x150] = 0xc3;
    put(&mut image, 0x184, 0x4000);
    assert!(
        translate_with_profile(&image, &p)
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
    put(&mut image, 0x184, 0x1050);
    // Compare a different index, or enter the jump without the range check.
    image[0x121] = 0xf9;
    assert!(
        translate_with_profile(&image, &p)
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
    image[0x121] = 0xf8;
    image[0x123] = 0x76;
    assert!(
        translate_with_profile(&image, &p)
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
}

#[test]
fn separate_paths_can_require_different_indirect_cleanup() {
    // test eax,eax; jz second; push 1; call eax; ret; second: push 1; push 2; call ecx; ret
    let t = profiled(
        OPT_IN,
        &[
            0x85, 0xc0, 0x74, 5, 0x6a, 1, 0xff, 0xd0, 0xc3, 0x6a, 1, 0x6a, 2, 0xff, 0xd1, 0xc3,
        ],
        &[],
    );
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x1006)), Some(&4));
    assert_eq!(t.indirect_sites.get(&(0x1000, 0x100d)), Some(&8));
}

#[test]
fn restored_frame_is_checked_after_the_real_memory_accesses() {
    // save EBP and establish a frame; call a function which spills EBP;
    // leave; ret. A memory adapter can return a different saved value.
    let caller = [0x55, 0x89, 0xe5, 0xe8, 24, 0, 0, 0, 0xc9, 0xc3];
    let callee = [0x55, 0x31, 0xed, 0x5d, 0xc3];
    let strict = profiled("[analysis]\nruntime_stack_checks=false", &caller, &callee);
    assert!(strict.skipped.contains_key(&0x1000));
    let t = profiled("", &caller, &callee);
    assert!(
        t.report()
            .lines()
            .any(|row| row.starts_with("00001000\t") && row.split('\t').nth(13) == Some("true"))
    );
    let root = &t.graph.functions[&0x1000];
    assert!(root.checks_frame);
    assert!(!root.calls_host);
    assert_eq!(t.extra_registers[&0x1020], ["ebp"]);
    let test = r#"
#[derive(Debug,PartialEq)]
enum Fault { Access, Frame(FrameError) }
impl From<FrameError> for Fault {
    fn from(e: FrameError)->Self { Self::Frame(e) }
}
struct Bus { step:usize, corrupt:bool, fault:bool }
impl Memory for Bus {
    type Error=Fault;
    fn read(&mut self,a:u32,w:u8)->Result<u32,Fault>{
        self.step+=1;
        match self.step {
            4=>{assert_eq!((a,w),(0xff4,4));Ok(if self.corrupt {0xff8}else{0xffc})}
            5=>{assert_eq!((a,w),(if self.corrupt {0xff8}else{0xffc},4));if self.fault {Err(Fault::Access)}else{Ok(6)}}
            _=>panic!()
        }
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),Fault>{
        assert_eq!((a,w,x),[(0xffc,4,6),(0xff8,4,0x1008),(0xff4,4,0xffc)][self.step]);
        self.step+=1;
        Ok(())
    }
}
fn main(){
    for (corrupt,fault,expected) in [
        (false,false,Ok(1)),
        (true,false,Err(Fault::Frame(FrameError{expected:0x1000,actual:0xffc}))),
        (true,true,Err(Fault::Access)),
    ] {
        let mut bus=Bus{step:0,corrupt,fault};
        assert_eq!(ROOT(1,0x1000,6,&mut bus),expected);
        assert_eq!(bus.step,5);
    }
}"#;
    common::compile_and_run(
        "checked_frame",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn frame_check_needs_a_balanced_path_with_a_saved_frame() {
    let save = [0x55, 0x31, 0xed, 0x5d, 0xc3];
    // No original frame, or an extra word popped before returning.
    for caller in [
        &[0xe8, 27, 0, 0, 0, 0xc9, 0xc3][..],
        &[0x55, 0x89, 0xe5, 0xe8, 24, 0, 0, 0, 0xc9, 0x59, 0xc3],
    ] {
        let t = profiled("", caller, &save);
        assert_eq!(
            t.skipped[&0x1000],
            "cannot establish entry stack pointer at return"
        );
    }
}

#[test]
fn loop_carried_frame_must_survive_every_back_edge() {
    // push ebp; mov ebp,esp; call ecx; nop; test eax,eax; jne call; leave; ret
    let mut code = [
        0x55, 0x89, 0xe5, 0xff, 0xd1, 0x90, 0x85, 0xc0, 0x75, 0xf9, 0xc9, 0xc3,
    ];
    let t = profiled(OPT_IN, &code, &[]);
    assert!(t.graph.functions[&0x1000].checks_frame);
    assert!(t.graph.functions[&0x1000].calls_word_host);
    code[5] = 0x45; // inc ebp
    assert!(profiled(OPT_IN, &code, &[]).skipped.contains_key(&0x1000));
}

#[test]
fn shared_sites_use_constraints_from_other_returns() {
    // The taken arm requires x+y = 12. The other requires x = 4.
    let code = [
        0x6a, 1, 0xff, 0xd0, // push 1; call eax
        0x85, 0xc0, 0x74, 1, 0xc3, // test eax,eax; jz second; ret
        0x6a, 2, 0x6a, 3, 0xff, 0xd1, 0xc3, // push 2; push 3; call ecx; ret
    ];
    let paths = profiled(&format!("{OPT_IN}\nmulti_call_cleanup='paths'"), &code, &[]);
    assert_eq!(paths.indirect_sites[&(0x1000, 0x1002)], 4);
    assert_eq!(paths.indirect_sites[&(0x1000, 0x100d)], 8);
    assert!(
        paths
            .cleanup_report()
            .contains("00001000\t0000100d\t8\tpaths")
    );
    let off = profiled(&format!("{OPT_IN}\nmulti_call_cleanup='off'"), &code, &[]);
    assert!(off.skipped.contains_key(&0x1000));
}

const TWO_GROUPS: &[u8] = &[0x6a, 1, 0xff, 0xd0, 0x6a, 2, 0x6a, 3, 0xff, 0xd1, 0xc3];

#[test]
fn restored_registers_stay_out_of_indirect_argument_groups() {
    for trailing_call in [false, true] {
        let mut code = vec![0x56, 0x57]; // save esi, edi
        code.extend_from_slice(&TWO_GROUPS[..10]);
        if trailing_call {
            code.extend([0x8b, 0xcf, 0xff, 0x52, 0x10]); // mov ecx,edi; call [edx+16]
        }
        code.extend([0x5f, 0x5e, 0xc3]); // restore edi, esi
        let t = profiled(OPT_IN, &code, &[]);
        assert_eq!(t.indirect_sites[&(0x1000, 0x1004)], 4);
        assert_eq!(t.indirect_sites[&(0x1000, 0x100a)], 8);
        if trailing_call {
            assert_eq!(t.indirect_sites[&(0x1000, 0x100e)], 0);
        }
        let paths = profiled(&format!("{OPT_IN}\nmulti_call_cleanup='paths'"), &code, &[]);
        assert!(paths.skipped.contains_key(&0x1000));
    }
}

#[test]
fn nested_register_saves_only_affect_the_branch_with_calls() {
    let mut code = vec![0x53, 0x85, 0xc0, 0x74, 14, 0x56, 0x57]; // save ebx; test; jz; save esi,edi
    code.extend_from_slice(&TWO_GROUPS[..10]);
    code.extend([0x5f, 0x5e, 0x5b, 0xc3]); // restore edi,esi; shared pop ebx; ret
    let t = profiled(OPT_IN, &code, &[]);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1009)], 4);
    assert_eq!(t.indirect_sites[&(0x1000, 0x100f)], 8);
}

#[test]
fn matching_depth_alone_cannot_identify_saved_registers() {
    for tail in [
        &[0x5e, 0x5f, 0xc3][..],         // same order as the pushes
        &[0x5f, 0x5b, 0xc3],             // different register
        &[0x83, 0xc4, 8, 0xc3],          // caller cleanup
        &[0x5f, 0x83, 0xc4, 4, 0xc3],    // mixed
        &[0xff, 0xd2, 0x5f, 0x5e, 0xc3], // ungrounded zero
    ] {
        let mut code = vec![0x56, 0x57];
        code.extend_from_slice(&TWO_GROUPS[..10]);
        code.extend_from_slice(tail);
        let t = profiled(OPT_IN, &code, &[]);
        assert!(t.skipped.contains_key(&0x1000), "{tail:x?}");
        assert!(t.indirect_sites.is_empty());
    }
}

#[test]
fn two_argument_groups_keep_separate_guest_contracts_and_fault_order() {
    let t = profiled(OPT_IN, TWO_GROUPS, &[]);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1002)], 4);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1008)], 8);
    assert_eq!(t.cleanup_report().matches("\tpushes\n").count(), 2);
    let test = r#"
struct Bus { step:usize, stop:usize }
impl Bus {
    fn record(&mut self)->Result<(),usize>{
        self.step+=1;
        if self.stop==self.step { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        let expected=match self.step {
            0=>(0xffc,1),1=>(0xff8,0x1004),3=>(0xffc,2),
            4=>(0xff8,3),5=>(0xff4,0x100a),_=>panic!()
        };
        assert_eq!((a,x),expected);
        assert_eq!(w,4);
        self.record()
    }
}
impl Host for Bus {
    fn dispatch(&mut self,_:Transfer,_:u32,_:&[u32])->Result<u32,usize>{unreachable!()}
}
impl WordHost for Bus {
    fn dispatch_words<const N:usize>(&mut self,target:u32,args:&[u32])->Result<[u32;N],usize>{
        let (expected,sp,ret,cleanup,site)=match self.step {
            2=>(1,0xff8,0x1004,4,0x1002),6=>(20,0xff4,0x100a,8,0x1008),_=>panic!()
        };
        assert_eq!((target,args[4],args[8],args[9],args[11]),(expected,sp,ret,cleanup,site));
        self.record()?;
        Ok([self.step as u32,20,30,40,60,70,80].as_slice().try_into().unwrap())
    }
}
fn main(){
    for stop in 1..=8 {
        let mut bus=Bus{step:0,stop};
        let got=ROOT(1,2,3,4,0x1000,6,7,8,&mut bus);
        assert_eq!(got,if stop<8{Err(stop)}else{Ok(7)});
        assert_eq!(bus.step,stop.min(7));
    }
}"#;
    common::compile_and_run(
        "two_groups",
        &(t.source() + &test.replace("ROOT", &t.graph.functions[&0x1000].symbol)),
    );
}

#[test]
fn incomplete_or_contradictory_push_evidence_stays_skipped() {
    for profile in [
        "[target]\nabi='cdecl'\n[analysis]\nbridge_calls=true",
        "[analysis]\nbridge_calls=true\nmulti_call_cleanup='paths'",
        "[analysis]\nbridge_calls=true\nmulti_call_cleanup='off'",
        "",
    ] {
        assert!(
            profiled(profile, TWO_GROUPS, &[])
                .skipped
                .contains_key(&0x1000)
        );
    }
    let mut conflicting = TWO_GROUPS[..10].to_vec();
    conflicting.extend([0x83, 0xc4, 4, 0xc3]); // caller also discards a word
    let t = profiled(OPT_IN, &conflicting, &[]);
    assert!(t.skipped.contains_key(&0x1000));
    assert!(t.indirect_sites.is_empty());
}

#[test]
fn empty_argument_group_needs_adjacent_receiver_evidence() {
    // mov ecx,eax; call [edx+4]; push 1; call eax; ret
    let mut code = vec![0x89, 0xc1, 0xff, 0x52, 4, 0x6a, 1, 0xff, 0xd0, 0xc3];
    let t = profiled(OPT_IN, &code, &[]);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1002)], 0);
    assert_eq!(t.indirect_sites[&(0x1000, 0x1007)], 4);
    code.insert(2, 0x90);
    assert!(profiled(OPT_IN, &code, &[]).skipped.contains_key(&0x1000));
}
