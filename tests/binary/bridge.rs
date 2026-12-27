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
    image[0x140..0x145].copy_from_slice(&[0x0f, 0x33, 0xc2, 4, 0]);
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
        &[0x0f, 0x33, 0xff, 0xe0][..],
        &[0x0f, 0x33, 0x74, 1, 0xc3, 0xc2, 4, 0],
        &[0x0f, 0x33, 0xeb, 0xfe],
    ] {
        let t = profiled(OPT_IN, &code, rejected);
        assert!(!t.graph.functions.contains_key(&0x1000));
        assert!(t.graph.boundaries.is_empty());
    }
    let t = profiled(
        "[target]\nabi='cdecl'\n[analysis]\nbridge_calls=true",
        &code,
        &[0x0f, 0x33, 0xc2, 4, 0],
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
        image[at..at + 3].copy_from_slice(&[0x0f, 0x33, 0xc3]);
    }
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    let report = t.bridge_target_report();
    let mut rows = report.lines().skip(1);
    assert!(rows.next().unwrap().starts_with("00001040\t1\t1\t"));
    assert!(rows.next().unwrap().starts_with("00001060\t0\t1\t"));
    assert!(rows.next().is_none());
}

#[test]
fn a_lane_overwritten_by_one_linked_call_reaches_the_next() {
    // Both calls can forward XMM7 unless the first writes to it. Then the
    // first has to return the new value.
    let twice = [0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xc3];
    let leaf = [0xf3, 0x0f, 0x2c, 0xc7, 0xc3]; // cvttss2si eax,xmm7
    let linked = profiled(OPT_IN, &twice, &leaf);
    assert!(!linked.graph.functions[&0x1000].calls_word_host);
    // xorps xmm7,xmm7 after the conversion invalidates the second argument.
    let overwritten = [0xf3, 0x0f, 0x2c, 0xc7, 0x0f, 0x57, 0xff, 0xc3];
    let recovered = profiled(OPT_IN, &twice, &overwritten);
    assert!(!recovered.graph.functions[&0x1000].calls_host);
    // Without leaf recovery, both calls stay linked and need no host.
    let t = profiled(
        &format!("{OPT_IN}\nmax_leaf_instructions=0"),
        &twice,
        &overwritten,
    );
    let root = &t.graph.functions[&0x1000];
    // The first call returns the lane that the second reads.
    assert_eq!(root.linked_targets, [0x1020, 0x1020]);
    assert!(!root.calls_word_host);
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
    image[0x140..0x143].copy_from_slice(&[0x0f, 0x33, 0xc3]); // rdpmc; ret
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

#[test]
fn a_function_reached_by_address_returns_every_register_it_changes() {
    // 1000: call [esi]; mov eax,edx; ret.  1020: mov edx,5; ret
    let code = [0xff, 0x16, 0x8b, 0xc2, 0xc3];
    let method = [0xba, 5, 0, 0, 0, 0xc3];
    for drop in [false, true] {
        let config = format!("{OPT_IN}\ndrop_results={drop}");
        let profile = Profile::from_toml(&config).unwrap();
        // A table in the data holds the address of the method.
        let mut image = fixture(&[0x1020, 0x1020]);
        image[0x100..0x105].copy_from_slice(&code);
        image[0x120..0x126].copy_from_slice(&method);
        let t = translate_with_profile(&image, &profile).unwrap();
        assert_eq!(t.extra_registers[&0x1020], ["edx"]);
        let method = &t.graph.functions[&0x1020];
        assert_eq!(method.used_inputs, [0]);
        let test = r#"
fn main(){
    let mut h=Hooks::with_log(Ram::default(),Vec::new());
    h.memory.data.insert(0x80,0x1020);
    h.bind_guest(0x1020,0,|_,call|{
        let (eax,edx)=METHOD(call.registers.eax);
        Ok(GuestRegisters{eax,edx,..call.registers})
    });
    assert_eq!(ROOT(1,2,3,4,0x100,6,0x80,8,&mut h),Ok(5));
}"#
        .replace("ROOT", &t.graph.functions[&0x1000].symbol)
        .replace("METHOD", &method.symbol);
        common::compile_and_run(
            "by-address",
            &(t.source_with_hooks() + machine::RAM + &test),
        );

        // call 1020; ret. Every caller is known, and none reads EDX.
        let direct = caller(&[0xe8, 27, 0, 0, 0, 0xc3], &[0xba, 5, 0, 0, 0, 0xc3]);
        let t = translate_with_profile(&direct, &profile).unwrap();
        assert!(!t.extra_registers.contains_key(&0x1020));
        // push 1020; pop ecx in front of the call: now the code passes it on.
        let taken = caller(
            &[0x68, 0x20, 0x10, 0, 0, 0x59, 0xe8, 21, 0, 0, 0, 0xc3],
            &[0xba, 5, 0, 0, 0, 0xc3],
        );
        let t = translate_with_profile(&taken, &profile).unwrap();
        assert_eq!(t.extra_registers[&0x1020], ["edx"]);
    }
}

#[test]
fn the_result_table_gives_a_proof_for_every_register_left_out() {
    // 1000: call 1020; call [esi]; ret 8
    // 1020: push esi; mov esi,1; mov edx,5; pop esi; ret
    // 1040: push edi; mov edi,1; mov ecx,2; pop edi; ret 4
    let mut image = fixture(&[0x1000, 0x1040]);
    image[0x100..0x10a].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xff, 0x16, 0xc2, 8, 0]);
    let direct = [0x56, 0xbe, 1, 0, 0, 0, 0xba, 5, 0, 0, 0, 0x5e, 0xc3];
    image[0x120..0x120 + direct.len()].copy_from_slice(&direct);
    let method = [0x57, 0xbf, 1, 0, 0, 0, 0xb9, 2, 0, 0, 0, 0x5f, 0xc2, 4, 0];
    image[0x140..0x140 + method.len()].copy_from_slice(&method);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let mut rows = t.results.lines();
    assert_eq!(
        rows.next().unwrap(),
        "entry\tregister\tstatus\tcaller_count\tesp_delta_bytes"
    );
    let of = |entry: &str| -> Vec<String> {
        (t.results.lines().filter_map(|row| row.strip_prefix(entry)))
            .map(|row| row.trim_start_matches('\t').to_owned())
            .collect()
    };
    // The address is in a table, so EDI needs its proof and ECX is returned.
    assert_eq!(t.extra_registers[&0x1040], ["ecx"]);
    assert_eq!(
        of("00001040"),
        [
            "eax\treturned\t\t",
            "ecx\treturned\t\t",
            "edx\tunchanged\t\t",
            "ebx\tunchanged\t\t",
            "esi\tunchanged\t\t",
            "edi\trestored\t\t",
            "ebp\tunchanged\t\t",
            "esp\trestored\t\t8",
        ]
    );
    // One caller, which hands EDX and ESI to the host. A host call takes the
    // whole register file, so both are read.
    assert_eq!(of("00001020")[2], "edx\treturned\t\t");
    assert_eq!(of("00001000")[7], "esp\trestored\t\t12");

    // call 1020; ret. Nothing reads EDX here.
    let t = profiled(
        OPT_IN,
        &[0xe8, 27, 0, 0, 0, 0xc3],
        &[0xba, 5, 0, 0, 0, 0xc3],
    );
    assert!(
        t.results
            .contains("00001020\tedx\tdropped_all_callers_known\t1\t\n")
    );
    assert_eq!(t.results.lines().count(), 1 + 8 * t.graph.functions.len());
    assert!(profiled("", &[0xc3], &[]).results.is_empty());
    // jmp eax. The target decides what it removes.
    let t = profiled(OPT_IN, &[0xff, 0xe0], &[]);
    assert!(t.results.contains("00001000\tesp\tunproven\t\t\n"));
}

#[test]
fn a_function_reached_by_address_returns_every_lane_it_changes() {
    // 1000: call [esi]; cvttss2si eax,xmm3; ret.
    // 1020: cvtsi2ss xmm3,edx; ret
    let code = [0xff, 0x16, 0xf3, 0x0f, 0x2c, 0xc3, 0xc3];
    let method = [0xf3, 0x0f, 0x2a, 0xda, 0xc3];
    let profile = Profile::from_toml(OPT_IN).unwrap();
    let mut image = fixture(&[0x1020, 0x1020]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x120 + method.len()].copy_from_slice(&method);
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1020], ["xmm3_0"]);
    let of = |lane: &str| {
        let start = format!("00001020\t{lane}\t");
        let row = t.lanes.lines().find_map(|row| row.strip_prefix(&start));
        row.unwrap().to_owned()
    };
    assert_eq!(
        t.lanes.lines().next(),
        Some("entry\tlane\tstatus\tcaller_count")
    );
    assert_eq!(t.lanes.lines().count(), 1 + 32 * t.graph.functions.len());
    assert_eq!(of("xmm3_0"), "returned\t");
    // The conversion leaves the upper lanes alone.
    assert_eq!(of("xmm3_1"), "unchanged\t");
    assert_eq!(of("xmm0_0"), "unchanged\t");

    // call 1020; ret. Every caller is known, and none reads the register.
    let direct = caller(&[0xe8, 27, 0, 0, 0, 0xc3], &method);
    let t = translate_with_profile(&direct, &profile).unwrap();
    assert!(!t.extra_registers.contains_key(&0x1020));
    assert!((t.lanes).contains("00001020\txmm3_0\tdropped_all_callers_known\t1\n"));
}

#[test]
fn a_function_reached_by_address_returns_lanes_that_its_callee_changes() {
    // 1000: call 1020; ret.  1020: xorps xmm3,xmm3; ret. The table names 1000.
    let mut image = fixture(&[0x1000, 0x1000]);
    image[0x100..0x106].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xc3]);
    image[0x120..0x124].copy_from_slice(&[0x0f, 0x57, 0xdb, 0xc3]);
    let names = ["xmm3_0", "xmm3_1", "xmm3_2", "xmm3_3"];
    // With the callee inside the caller, and as a call of its own.
    for (leaf, linked) in [(32, false), (0, true)] {
        let config = format!("{OPT_IN}\nmax_leaf_instructions={leaf}");
        let profile = Profile::from_toml(&config).unwrap();
        let t = translate_with_profile(&image, &profile).unwrap();
        assert_eq!(t.extra_registers[&0x1000], names);
        let root = &t.graph.functions[&0x1000];
        assert_eq!(root.linked_targets.contains(&0x1020), linked);
        assert_eq!(t.extra_registers.contains_key(&0x1020), linked);
    }
}

#[test]
fn a_host_call_that_loses_several_registers_gives_back_all_of_them() {
    // 1000: xorps xmm0,xmm0; xorps xmm1,xmm1; test eax,eax; je over; call 1020; over: ret
    let code = [
        0x0f, 0x57, 0xc0, 0x0f, 0x57, 0xc9, 0x85, 0xc0, 0x74, 5, 0xe8, 17, 0, 0, 0, 0xc3,
    ];
    // 1020: rdpmc; xorps xmm2,xmm2; ret. The host runs it. The table names 1000.
    let refused = [0x0f, 0x33, 0x0f, 0x57, 0xd2, 0xc3];
    let mut image = fixture(&[0x1000, 0x1000]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x120 + refused.len()].copy_from_slice(&refused);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    for reg in 0..3 {
        for lane in 0..4 {
            let row = format!("00001000\txmm{reg}_{lane}\treturned\t\n");
            assert!(t.lanes.contains(&row), "{}", t.lanes);
        }
    }
}

#[test]
fn a_jump_table_without_vector_code_leaves_every_lane_alone() {
    // 1000: mov ecx,[edx]; add ecx,-2; cmp ecx,1; ja 1014; jmp [ecx*4+1020]
    // 1011: mov al,1; ret; 1014: ret. Tables name 1000 and the two cases.
    let code = [
        0x8b, 0x0a, 0x83, 0xc1, 0xfe, 0x83, 0xf9, 1, 0x77, 10, 0xff, 0x24, 0x8d, 0x20, 0x10, 0, 0,
        0xb0, 1, 0xc3, 0xc3,
    ];
    let mut image = fixture(&[0x1000, 0x1000]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x124].copy_from_slice(&0x1011u32.to_le_bytes());
    image[0x124..0x128].copy_from_slice(&0x1014u32.to_le_bytes());
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1000], ["ecx"]);
    assert_eq!(t.lanes.matches("00001000\t").count(), 32);
    assert_eq!(t.lanes.matches("\tunchanged\t").count(), 32);
}

#[test]
fn a_start_inside_an_instruction_calls_nobody() {
    // 1000: mov eax,1ae8h; add bl,al; call 1020; ret. From 1001 the same bytes
    // read call 1020; ret, and a table points there. 1020: inc ecx; ret
    let code = [0xb8, 0xe8, 0x1a, 0, 0, 0, 0xc3, 0xe8, 0x14, 0, 0, 0, 0xc3];
    let mut image = fixture(&[0x1001, 0x1001]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x122].copy_from_slice(&[0x41, 0xc3]);
    let key = "exclude_instruction_interiors=true";
    let profile = Profile::from_toml(&format!("{OPT_IN}\n{key}")).unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.skipped.contains_key(&0x1001));
    let row = "00001020\tecx\tdropped_all_callers_known\t1\t\n";
    assert!(t.results.contains(row), "{}", t.results);
}

#[test]
fn lane_access_covers_every_path_and_every_callee() {
    // 1000: test eax,eax; je over; movaps xmm1,xmm0; over: call 1020; ret
    // 1020: addss xmm1,xmm2; movss [ecx],xmm3; ret
    let code = [
        0x85, 0xc0, 0x74, 3, 0x0f, 0x28, 0xc8, 0xe8, 20, 0, 0, 0, 0xc3,
    ];
    let helper = [0xf3, 0x0f, 0x58, 0xca, 0xf3, 0x0f, 0x11, 0x19, 0xc3];
    let profile = Profile::from_toml(OPT_IN).unwrap();
    let t = translate_with_profile(&caller(&code, &helper), &profile).unwrap();
    // XMM0 is read on one path. XMM1 arrives at the helper on the other.
    let rows = "entry\treads\twrites\n00001000\t0000111f\t000000f0\n00001020\t00001110\t00000010\n";
    assert_eq!(t.lane_access, rows);
    // call [esi] in the helper leads anywhere, so neither has a row.
    let open = [0xf3, 0x0f, 0x58, 0xca, 0xff, 0x16, 0xc3];
    let t = translate_with_profile(&caller(&code, &open), &profile).unwrap();
    assert_eq!(t.lane_access, "entry\treads\twrites\n");
}

#[test]
fn a_saved_register_survives_a_call_by_address() {
    // 1000: call 1020; mov eax,ebx; add eax,esi; ret
    // 1020: push esi; mov esi,1; push edx; mov ecx,esi; call [eax]; pop esi; ret
    let code = [0xe8, 27, 0, 0, 0, 0x8b, 0xc3, 0x03, 0xc6, 0xc3];
    let method = [
        0x56, 0xbe, 1, 0, 0, 0, 0x52, 0x8b, 0xce, 0xff, 0x10, 0x5e, 0xc3,
    ];
    let mut image = fixture(&[0x1000, 0x1020]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    image[0x120..0x120 + method.len()].copy_from_slice(&method);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    // The caller goes on with its own EBX and ESI.
    assert_eq!(t.extra_registers[&0x1020], ["ecx", "edx"]);
    for register in ["ebx", "ebp", "esi", "edi"] {
        let row = format!("00001020\t{register}\trestored\t\t\n");
        assert!(t.results.contains(&row), "{}", t.results);
    }

    // mov [esp+4],edx in place of the push and pop leaves ESI changed.
    let method = [
        0xbe, 1, 0, 0, 0, 0x52, 0x8b, 0xce, 0xff, 0x10, 0x89, 0x54, 0x24, 4, 0xc3,
    ];
    image[0x120..0x120 + method.len()].copy_from_slice(&method);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    assert!(t.extra_registers[&0x1020].contains(&"esi"));
}

#[test]
fn a_saved_register_that_the_function_overwrites_is_a_result() {
    // push esi; mov esi,1; mov [esp+edx*4],eax; pop esi; ret. The index can
    // reach the saved word.
    let wild = [0x56, 0xbe, 1, 0, 0, 0, 0x89, 0x04, 0x94, 0x5e, 0xc3];
    // push esi; mov esi,1; mov [esp],eax; pop esi; ret
    let direct = [0x56, 0xbe, 1, 0, 0, 0, 0x89, 0x04, 0x24, 0x5e, 0xc3];
    // The same with a loop that writes the word on its later passes only.
    // push esi; mov ecx,esp; L: mov [ecx],esi; mov esi,1; dec edx; jne L; pop esi; ret
    let looped = [
        0x56, 0x8b, 0xcc, 0x89, 0x31, 0xbe, 1, 0, 0, 0, 0x4a, 0x75, 0xf6, 0x5e, 0xc3,
    ];
    for method in [&wild[..], &direct, &looped] {
        let mut image = fixture(&[0x1020, 0x1020]);
        image[0x100..0x106].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xc3]);
        image[0x120..0x120 + method.len()].copy_from_slice(method);
        let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        assert!(
            t.extra_registers[&0x1020].contains(&"esi"),
            "{method:x?} {}",
            t.results
        );
    }
}

/// Registers that a function at 1020 returns if only a table has its address.
fn returned(config: &str, method: &[u8]) -> Vec<&'static str> {
    let mut image = fixture(&[0x1020, 0x1020]);
    image[0x100..0x101].copy_from_slice(&[0xc3]);
    image[0x120..0x120 + method.len()].copy_from_slice(method);
    let profile = Profile::from_toml(&format!("{OPT_IN}\n{config}")).unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let names = t.extra_registers.get(&0x1020).cloned().unwrap_or_default();
    names
        .into_iter()
        .filter(|n| !n.starts_with("xmm"))
        .collect()
}

#[test]
fn a_loop_over_blocks_keeps_the_registers_saved_before_it() {
    // push esi; push edi; L: mov ecx,ebx; rep movsb; dec edx; jne L
    // pop edi; pop esi; ret
    let kept = [
        0x56, 0x57, 0x89, 0xd9, 0xf3, 0xa4, 0x4a, 0x75, 0xf9, 0x5f, 0x5e, 0xc3,
    ];
    let config = "shared_loop_exits=false\nblock_loops=true";
    let off = Profile::from_toml(&format!("{OPT_IN}\nshared_loop_exits=false")).unwrap();
    let t = translate_with_profile(&caller(&kept, &[0xc3]), &off).unwrap();
    assert_eq!(t.skipped.get(&0x1000), Some(&"cycle"));
    assert_eq!(returned(config, &kept), ["ecx", "edx"]);
    // The same with mov [esp+4],edx in the loop, over the word of ESI.
    let lost = [
        0x56, 0x57, 0x89, 0xd9, 0xf3, 0xa4, 0x89, 0x54, 0x24, 4, 0x4a, 0x75, 0xf5, 0x5f, 0x5e, 0xc3,
    ];
    assert_eq!(returned(config, &lost), ["ecx", "edx", "esi"]);
}

#[test]
fn an_aligned_frame_keeps_the_registers_saved_in_it() {
    // push ebp; mov ebp,esp; and esp,-16; sub esp,16; push esi; mov esi,1
    // STORE; pop esi; mov esp,ebp; pop ebp; ret
    let method = |store: &[u8]| {
        let mut code = vec![0x55, 0x8b, 0xec, 0x83, 0xe4, 0xf0, 0x83, 0xec, 0x10, 0x56];
        code.extend([0xbe, 1, 0, 0, 0]);
        code.extend(store);
        code.extend([0x5e, 0x8b, 0xe5, 0x5d, 0xc3]);
        code
    };
    // mov [esp+8],esi: a local above the saved word.
    let none: [&str; 0] = [];
    assert_eq!(returned("", &method(&[0x89, 0x74, 0x24, 8])), none);
    // mov [ebp-4],eax: too close to the entry for the saved word.
    assert_eq!(returned("", &method(&[0x89, 0x45, 0xfc])), none);
    // mov [ebp-24],eax: the saved word can be there, depending on the caller.
    assert_eq!(returned("", &method(&[0x89, 0x45, 0xe8])), ["esi"]);
    // mov [esp],eax
    assert_eq!(returned("", &method(&[0x89, 0x04, 0x24])), ["esi"]);
}

#[test]
fn an_interrupt_given_a_frame_address_keeps_the_saved_registers() {
    // push esi; mov esi,1; push ecx; mov ecx,esp; int 2dh; int3; pop ecx
    // pop esi; ret
    let code = [
        0x56, 0xbe, 1, 0, 0, 0, 0x51, 0x8b, 0xcc, 0xcd, 0x2d, 0xcc, 0x59, 0x5e, 0xc3,
    ];
    assert!(!returned("", &code).contains(&"esi"));
}

#[test]
fn a_counted_fill_keeps_the_registers_saved_above_it() {
    // push edi; sub esp,16; mov edi,esp; COUNT; rep stosd; add esp,16; pop edi; ret
    let method = |count: &[u8]| {
        let mut code = vec![0x57, 0x83, 0xec, 0x10, 0x8b, 0xfc];
        code.extend(count);
        code.extend([0xf3, 0xab, 0x83, 0xc4, 0x10, 0x5f, 0xc3]);
        code
    };
    // mov ecx,4 fills the local array and nothing else.
    assert_eq!(returned("", &method(&[0xb9, 4, 0, 0, 0])), ["ecx"]);
    // mov ecx,5 also fills the word that EDI comes back from.
    assert_eq!(returned("", &method(&[0xb9, 5, 0, 0, 0])), ["ecx", "edi"]);
    // mov ecx,edx can fill any number of words.
    assert_eq!(returned("", &method(&[0x8b, 0xca])), ["ecx", "edi"]);
}

#[test]
fn the_abi_tables_describe_the_emitted_signatures_and_calls() {
    // 1000: movss xmm1,[ecx]; mov eax,[esp+4]; push eax; call 1020; movss [esi],xmm0; ret 8
    // 1020: rdpmc; ret 4. The host runs it.
    let code = [
        0xf3, 0x0f, 0x10, 0x09, 0x8b, 0x44, 0x24, 4, 0x50, 0xe8, 18, 0, 0, 0, 0xf3, 0x0f, 0x11,
        0x06, 0xc2, 8, 0,
    ];
    let image = caller(&code, &[0x0f, 0x33, 0xc2, 4, 0]);
    let t = translate_with_profile(&image, &Profile::from_toml(OPT_IN).unwrap()).unwrap();
    let table = t.abi_report();
    let mut rows = table.lines().map(|row| row.split('\t').collect::<Vec<_>>());
    let header = rows.next().unwrap();
    let rows: Vec<_> = rows.collect();
    assert!(rows.iter().all(|row| row.len() == header.len()));
    let of = |name: &str| rows[0][header.iter().position(|h| *h == name).unwrap()];
    let f = &t.graph.functions[&0x1000];
    assert_eq!((of("entry"), of("form")), ("00001000", "bridged"));
    assert_eq!(of("reason"), "00001020:not converted");
    assert_eq!(of("symbol"), f.symbol);
    assert_eq!(of("context"), "word_host");
    assert_eq!((of("convention"), of("cleanup")), ("stdcall", "8"));
    assert_eq!(of("stack_arguments"), "4:4");
    assert!(of("arguments").contains("stack:esp:u32"));
    let arguments = of("arguments").split(',').count();
    assert_eq!(arguments, f.used_inputs.len());
    assert_eq!(of("context_position"), arguments.to_string());
    assert_eq!((of("results"), of("lanes_out")), ("eax:u32", "00000000"));
    assert_eq!((of("fallible"), of("by_address")), ("yes", "no"));

    let calls = t.abi_calls_report();
    let row: Vec<_> = calls.lines().nth(1).unwrap().split('\t').collect();
    assert_eq!(calls.lines().count(), 2);
    assert_eq!(
        row[..7],
        [
            "00001000", "00001009", "00001020", "call", "47", "39", "wide"
        ]
    );
    // RET 4, xmm1 and the lanes of xmm0 that the caller goes on with.
    assert_eq!((row[7], row[8]), ("4", "000000f1"));
    assert_eq!((row[9], row[10]), ("00000000", "00010000"));
    assert_eq!((row[11], row[12]), ("yes", "1"));
}

#[test]
fn a_function_entered_by_address_can_return_its_saved_registers() {
    // 1000: call 1020; ret. 1020: push esi; mov esi,1; call [eax]; pop esi; ret
    let mut image = fixture(&[0x1000, 0x1020]);
    image[0x100..0x106].copy_from_slice(&[0xe8, 27, 0, 0, 0, 0xc3]);
    let method = [0x56, 0xbe, 1, 0, 0, 0, 0xff, 0x10, 0x5e, 0xc3];
    image[0x120..0x120 + method.len()].copy_from_slice(&method);
    let key = "return_saved=true";
    let profile = Profile::from_toml(&format!("{OPT_IN}\n{key}")).unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert!(!t.results.contains("restored\t\t\n"), "{}", t.results);
    // The host changes the saved word, and both functions report it.
    for id in [0x1000, 0x1020] {
        let names = &t.extra_registers[&id];
        let at = 1 + names.iter().position(|name| *name == "esi").unwrap();
        let f = &t.graph.functions[&id];
        let values = ["0x40", "2", "3", "4", "0x100", "6", "7", "8"];
        let args: Vec<_> = f.used_inputs.iter().map(|&n| values[n]).collect();
        let slot = if id == 0x1000 { "0xf8" } else { "0xfc" };
        let main = r#"
fn main(){
    let mut h=Hooks::with_log(machine::Ram::default(),Vec::new());
    h.memory.data.insert(0x40,0x4455);
    h.bind_guest(0x4455,0,|memory,call|{
        memory.data.insert(SLOT,99);
        Ok(call.registers)
    });
    assert_eq!(ROOT(ARGS,&mut h).unwrap().AT,99);
}"#
        .replace("machine::", "")
        .replace("ROOT", &f.symbol)
        .replace("ARGS", &args.join(","))
        .replace("SLOT", slot)
        .replace("AT", &at.to_string());
        common::compile_and_run(
            "saved-by-address",
            &(t.source_with_hooks() + machine::RAM + &main),
        );
    }
}
