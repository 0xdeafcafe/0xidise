use super::*;

#[test]
fn branch_local_loads_feed_one_shared_write() {
    // The two loads have identical SSA slot numbers but different addresses.
    let code = [
        0x85, 0xc9, 0x74, 4, // test ecx,ecx; jz left
        0x8b, 0x02, 0xeb, 2, // mov eax,[edx]; jmp tail
        0x8b, 0x03, // left: mov eax,[ebx]
        0x40, 0x89, 0x06, 0xc3, // tail: inc eax; mov [esi],eax; ret
    ];
    let t = profiled("", &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.used_inputs, [1, 2, 3, 6]);
    assert_eq!(f.source.matches(".write(").count(), 1, "{}", f.source);
    let test = r#"
struct Bus { step:usize, fault:usize, expected:u32 }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((self.step,a,w),(0,self.expected,4));
        self.step+=1;
        if self.fault==1 {Err(1)} else {Ok(a)}
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!((self.step,a,w,v),(1,128,4,self.expected.wrapping_add(1)));
        self.step+=1;
        if self.fault==2 {Err(2)} else {Ok(())}
    }
}
fn main(){
    for (cond,expected) in [(0,48),(1,u32::MAX)] {
        for fault in 0..=2 {
            let mut bus=Bus{step:0,fault,expected};
            let got=ROOT(cond,u32::MAX,48,128,&mut bus);
            assert_eq!(got,if fault==0 {Ok(expected.wrapping_add(1))}else{Err(fault)});
            assert_eq!(bus.step,if fault==1 {1}else{2});
        }
    }
}
"#;
    common::compile_and_run(
        "join-reads",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}

#[test]
fn sequential_diamonds_pay_for_their_tail_once() {
    let mut code = [0x85, 0xc9, 0x74, 1, 0x40].repeat(12);
    code.extend_from_slice(&[0x83, 0xc0, 7, 0xc3]); // add eax,7; ret
    let limits = "[analysis]\nmax_branch_depth=1\nmax_expanded_instructions=38";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.used_inputs, [0, 1]);
    assert_eq!(
        f.source.matches("wrapping_add(7)").count(),
        1,
        "{}",
        f.source
    );
    common::compile_and_run(
        "join-series",
        &(t.source()
            + &"fn main(){assert_eq!(ROOT(2,0),9);assert_eq!(ROOT(u32::MAX,1),18);}"
                .replace("ROOT", &f.symbol)),
    );
    for cfg in [
        format!("{limits}\nbranch_joins=false"),
        limits.replace("38", "37"),
    ] {
        assert!(profiled(&cfg, &code, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn path_specific_flags_keep_independent_continuations() {
    let code = [
        0x85, 0xc9, 0x74, 3, // test ecx,ecx; jz dec
        0x40, 0xeb, 1, 0x48, // inc eax; jmp test; dec eax
        0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // sete al; movzx eax,al; ret
    ];
    let t = profiled("", &code, &[]);
    let f = &t.graph.functions[&0x1000];
    common::compile_and_run("join-flags",&(t.source()+&"fn main(){for x in [0u32,1,u32::MAX]{assert_eq!(ROOT(x,0),u32::from(x==1));assert_eq!(ROOT(x,1),u32::from(x==u32::MAX));}}".replace("ROOT",&f.symbol)));
}

#[test]
fn flat_calls_and_early_returns_do_not_use_up_nested_branch_depth() {
    // All three calls go to the same increment function at 1020.
    let calls = [
        0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xe8, 17, 0, 0, 0, 0xc3,
    ];
    let guards = [
        0x85, 0xc0, 0x74, 10, // test eax,eax; jz ret
        0x85, 0xc9, 0x74, 6, // test ecx,ecx; jz ret
        0x85, 0xd2, 0x74, 2, // test edx,edx; jz ret
        0x40, 0x40, 0xc3,
    ];
    let config = "[analysis]\nmax_branch_depth=1";
    for code in [&calls[..], &guards[..]] {
        let t = profiled(config, code, &[0x40, 0xc3]);
        assert!(t.graph.functions.contains_key(&0x1000), "{:?}", t.skipped);
        let old = profiled(
            &format!("{config}\nbranch_joins=false"),
            code,
            &[0x40, 0xc3],
        );
        assert_eq!(old.skipped[&0x1000], "branch nesting limit");
    }
    let t = profiled(config, &guards, &[]);
    let f = &t.graph.functions[&0x1000];
    common::compile_and_run("join-guards",&(t.source()+&"fn main(){assert_eq!(ROOT(7,8,9),9);assert_eq!(ROOT(0,8,9),0);assert_eq!(ROOT(7,0,9),7);assert_eq!(ROOT(7,8,0),7);}".replace("ROOT",&f.symbol)));
}

#[test]
fn a_join_cannot_mask_an_unbalanced_arm_or_an_invalid_prefix() {
    for arm in [&[0x50][..], &[0xf0, 0x40], &[0x66, 0x50]] {
        let mut bytes = vec![0x85, 0xc9, 0x74, arm.len() as u8];
        bytes.extend(arm);
        bytes.extend([0x40, 0xc3]);
        assert!(profiled("", &bytes, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn nested_branches_share_both_continuations_and_only_read_the_selected_address() {
    let code = [
        0x85, 0xc9, 0x74, 13, // test ecx,ecx; jz outer_else
        0x85, 0xd2, 0x74, 4, // test edx,edx; jz inner_else
        0x8b, 0x03, 0xeb, 2, // mov eax,[ebx]; jmp inner_tail
        0x8b, 0x06, // inner_else: mov eax,[esi]
        0x40, 0xeb, 2, // inner_tail: inc eax; jmp outer_tail
        0x8b, 0x07, // outer_else: mov eax,[edi]
        0x83, 0xc0, 7, 0xc3, // outer_tail: add eax,7; ret
    ];
    let limits = "[analysis]\nmax_branch_depth=2\nmax_expanded_instructions=12";
    let t = profiled(limits, &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.used_inputs, [1, 2, 3, 6, 7]);
    assert_eq!(
        f.source.matches("wrapping_add(7)").count(),
        1,
        "{}",
        f.source
    );
    let test = r#"
fn main(){
    for (x,y,addr,expected) in [(0,0,32,39),(0,1,32,39),(1,0,16,24),(1,1,u32::MAX,7)]{
        for fault in [false,true]{
            let mut pending = Some(addr);
            let result = ROOT(x,y,u32::MAX,16,32,|a,w| {
                assert_eq!((pending.take(),w),(Some(a),4));
                if fault { Err(a) } else { Ok(a) }
            });
            assert_eq!(result,if fault {Err(addr)} else {Ok(expected)});
            assert_eq!(pending,None);
        }
    }
}
"#;
    common::compile_and_run(
        "nested-loads",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
    for cfg in [
        format!("{limits}\nnested_joins=false"),
        limits.replace("12", "11"),
        limits.replace("depth=2", "depth=1"),
    ] {
        assert!(
            profiled(&cfg, &code, &[]).skipped.contains_key(&0x1000),
            "{cfg}"
        );
    }
}

#[test]
fn a_side_return_cannot_be_folded_into_the_shared_path() {
    let code = [
        0x85, 0xc9, 0x74, 6, // test ecx,ecx; jz tail
        0x85, 0xd2, 0x74, 2, // test edx,edx; jz tail
        0x40, 0xc3, // inc eax; ret
        0x83, 0xc0, 7, 0xc3, // tail: add eax,7; ret
    ];
    let t = profiled("", &code, &[]);
    let f = &t.graph.functions[&0x1000];
    let test = r#"
fn main(){
    for (x,y,result) in [(0,0,12),(0,1,12),(1,0,12),(1,1,6)]{
        assert_eq!(ROOT(5,x,y),result);
    }
}
"#;
    common::compile_and_run(
        "side-return",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}
