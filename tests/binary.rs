mod common;
use oxidise::binary::translate;

fn put(image: &mut [u8], offset: usize, value: u32) {
    image[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

// Stripped ELF32. Two segments, no symbols, three strings and some callbacks.
fn fixture(table: &[u32]) -> Vec<u8> {
    let mut image = vec![0u8; 0x300];
    image[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    for (offset, value) in [
        (16, 0x0003_0002),
        (20, 1),
        (24, 0x1000),
        (28, 52),
        (40, 0x0020_0034),
        (44, 2),
    ] {
        put(&mut image, offset, value);
    }
    for (header, offset, addr, flags) in [(52, 0x100, 0x1000, 5), (84, 0x200, 0x4000, 4)] {
        for (i, word) in [1, offset, addr, addr, 0x100, 0x100, flags, 4]
            .into_iter()
            .enumerate()
        {
            put(&mut image, header + 4 * i, word);
        }
    }
    image[0x100..0x200].fill(0xc3);
    let code = [
        0x89, 0xc8, // mov eax,ecx
        0xc7, 0x00, 255, 255, 255, 255, // [eax] = -1
        0xc7, 0x40, 4, 255, 255, 255, 255, // [eax+4] = -1
        0xc7, 0x40, 8, 255, 255, 255, 255, // [eax+8] = -1
        0xc3,
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    for (i, &word) in table.iter().enumerate() {
        put(&mut image, 0x200 + 4 * i, word);
    }
    for (offset, s) in [(0x280, "Station"), (0x290, "Harbour"), (0x2a0, "Orchard")] {
        image[offset..offset + s.len()].copy_from_slice(s.as_bytes());
    }
    image
}

const REGISTRY: [u32; 12] = [
    0x4080, 0, 0x1000, 0x1020, 0x4090, 0, 0x1030, 0x1040, 0x40a0, 0, 0x1050, 0x1060,
];

#[test]
fn registry_names_the_returned_view_and_preserves_fault_order() {
    let t = translate(&fixture(&REGISTRY)).unwrap();
    assert_eq!(
        t.graph.functions[&0x1000].symbol,
        "station::set_fields_to_max"
    );
    assert!(t.report().contains("StationView"));
    let source = t.source();
    common::compile_and_run(
        "binary-registry",
        &(source
            + r#"
struct Bus(Vec<u32>);
impl Memory for Bus {
    type Error = u32;
    fn read(&mut self, _:u32,_:u8)->Result<u32,u32>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),u32>{
        assert_eq!((w,v),(4,u32::MAX));
        self.0.push(a);
        if a==4 { return Err(a); }
        Ok(())
    }
}
fn main(){
    let mut b=Bus(vec![]);
    assert_eq!(station::set_fields_to_max(0,&mut b),Err(4));
    assert_eq!(b.0, [0,4]);
    b.0.clear();
    assert_eq!(station::set_fields_to_max(12,&mut b),Ok(12));
    assert_eq!(b.0, [12,16,20]);
}
"#),
    );
}

#[test]
fn ambiguous_callbacks_and_unreturned_bases_stay_anonymous() {
    let mut shared = REGISTRY;
    shared[6] = 0x1000;
    let mut other = fixture(&REGISTRY);
    other[0x116..0x119].copy_from_slice(&[0x31, 0xc0, 0xc3]); // xor eax,eax; ret
    for image in [fixture(&shared), fixture(&REGISTRY[..8]), other] {
        let t = translate(&image).unwrap();
        assert!(t.graph.functions.contains_key(&0x1000));
        assert!(!t.source().contains("StationView"));
    }
}

#[test]
fn field_names_require_a_complete_offset_match() {
    for shift in [0, 16] {
        let mut table = [
            0x4080,
            0,
            0x4090,
            4 << shift,
            0x40a0,
            8 << shift,
            0x1000,
            0x1020,
        ];
        let source = translate(&fixture(&table)).unwrap().source();
        for field in ["station", "harbour", "orchard"] {
            assert!(source.contains(&format!(".set_{field}(")));
        }
        table[5] = 12 << shift;
        assert!(
            !translate(&fixture(&table))
                .unwrap()
                .source()
                .contains(".set_station(")
        );
    }
}

#[test]
fn unsupported_caller_still_discovers_a_leaf() {
    let mut image = fixture(&[]);
    image[0x100..0x106].copy_from_slice(&[0xe8, 0x1b, 0, 0, 0, 0xcc]);
    let t = translate(&image).unwrap();
    assert!(t.skipped.contains_key(&0x1000));
    assert!(t.graph.functions.contains_key(&0x1020));
    assert!(!t.graph.functions.contains_key(&0x1000));
    assert!(translate(&image[..60]).is_err());
}

fn caller(code: &[u8], callee: &[u8]) -> Vec<u8> {
    let mut image = fixture(&[]);
    image[0x100..0x200].fill(0xc3);
    image[0x100..0x100 + code.len()].copy_from_slice(code);
    image[0x120..0x120 + callee.len()].copy_from_slice(callee);
    image
}

#[test]
fn nested_calls_forward_registers_stack_arguments_and_faults() {
    let mut image = caller(
        &[0x6a, 42, 0xe8, 25, 0, 0, 0, 0x01, 0xd0, 0xc3], // push 42; call 1020; add eax,edx; ret
        &[0xe8, 27, 0, 0, 0, 0xc2, 4, 0],                 // call 1040; ret 4
    );
    let leaf = [
        0x8b, 0x54, 0x24, 8, // mov edx,[esp+8]
        0xb9, 11, 0, 0, 0, // mov ecx,11 (dead)
        0xb8, 7, 0, 0, 0, // mov eax,7
        0xc3,
    ];
    image[0x140..0x140 + leaf.len()].copy_from_slice(&leaf);
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert!(t.graph.boundaries.is_empty());
    assert_eq!(t.graph.functions[&0x1000].link_depth, 2);
    assert_eq!(t.graph.functions[&0x1000].used_inputs, [4]);
    assert_eq!(t.extra_registers[&0x1020], ["edx"]);
    assert_eq!(t.extra_registers[&0x1040], ["edx"]);
    assert!(t.report().contains("\t1\t00001040\tedx"));
    let root = &t.graph.functions[&0x1000].symbol;
    let src = t.source()
        + &r#"
#[derive(Default)]
struct Ram { events: Vec<(u32,u32)>, fail: usize }
impl Memory for Ram {
    type Error = usize;
    fn read(&mut self, a:u32, w:u8)->Result<u32,usize>{
        assert_eq!((a,w),(96,4));
        self.events.push((a,0));
        if self.events.len()==self.fail { return Err(self.fail); }
        Ok(self.events[0].1)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!(w,4);
        self.events.push((a,v));
        if self.events.len()==self.fail {return Err(self.fail);}
        Ok(())
    }
}
fn main(){
    let expected = [(96,42),(92,0x1007),(88,0x1025),(96,0)];
    for fail in 1..=5 {
        let mut ram=Ram{fail,..Default::default()};
        let result=ROOT(100,&mut ram);
        assert_eq!(result,if fail<=4 {Err(fail)} else {Ok(49)});
        assert_eq!(ram.events,&expected[..fail.min(4)]);
    }
}
"#
        .replace("ROOT", root);
    common::compile_and_run("nested-call", &src);
}

#[test]
fn later_callee_can_be_the_only_consumer_of_a_changed_register() {
    let mut image = caller(
        &[0xe8, 27, 0, 0, 0, 0xe8, 54, 0, 0, 0, 0xc3], // call 1020; call 1040; ret
        &[0xba, 29, 0, 0, 0, 0xc3],                    // mov edx,29; ret
    );
    image[0x140..0x143].copy_from_slice(&[0x89, 0xd0, 0xc3]); // mov eax,edx; ret
    let t = translate(&image).unwrap();
    assert_eq!(t.extra_registers[&0x1020], ["edx"]);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020, 0x1040]);
    assert!(!t.graph.functions[&0x1000].used_inputs.contains(&2));
    image[0x140..0x143].copy_from_slice(&[0x31, 0xc0, 0xc3]); // xor eax,eax; ret
    assert!(translate(&image).unwrap().extra_registers.is_empty());
}

#[test]
fn unproven_transfers_cannot_leave_a_dangling_rust_call() {
    for (code, callee, reason) in [
        (
            &[0xe8, 27, 0, 0, 0, 0xc3][..],
            &[0xcc][..],
            "unsupported callee",
        ),
        (
            &[0xe8, 27, 0, 0, 0, 0xc3],
            &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc2, 4, 0],
            "inconsistent callee cleanup",
        ),
        (
            &[0xe8, 27, 0, 0, 0, 0xc3],
            &[0xc2, 4, 0],
            "cannot establish entry stack pointer at return",
        ),
        (
            &[0x85, 0xc0, 0xe8, 25, 0, 0, 0, 0x74, 0, 0xc3],
            &[0xc3],
            "unknown condition flags",
        ),
        (&[0xe8, 0xfb, 0xff, 0xff, 0xff], &[], "recursive call"),
        (&[0xe8, 0, 1, 0, 0], &[], "missing call target"),
        (&[0xff, 0xd0], &[], "indirect or unsupported call"),
    ] {
        let t = translate(&caller(code, callee)).unwrap();
        assert_eq!(t.skipped[&0x1000], reason);
        assert!(t.graph.boundaries.is_empty());
        assert!(!t.graph.functions.contains_key(&0x1000));
    }
}

fn compiled_leaf(name: &str, code: &[u8], test: &str) {
    let t = translate(&caller(code, &[])).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let entry = &t.graph.functions[&0x1000];
    common::compile_and_run(name, &(t.source() + &test.replace("ROOT", &entry.symbol)));
}

#[test]
fn forward_rep_copies_observe_overlap_zero_and_each_fault() {
    // rep movsd; mov eax,edi; ret
    compiled_leaf(
        "rep-copy",
        &[0xf3, 0xa5, 0x89, 0xf8, 0xc3],
        r#"
struct Bus { data:[u32;4], used:usize, stop:usize }
impl Bus {
    fn event(&mut self,addr:u32,w:u8,write:bool)->Result<(),usize>{
        let index=self.used;
        self.used+=1;
        assert_eq!((addr,w,write),((index as u32/2+u32::from(write))*4,4,index%2!=0));
        if index==self.stop{Err(index)}else{Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        self.event(a,w,false)?;
        Ok(self.data[a as usize/4])
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        self.event(a,w,true)?;
        self.data[a as usize/4]=v;
        Ok(())
    }
}
fn main(){
    for stop in 0..=6 {
        let mut b=Bus{data:[7,8,9,10],used:0,stop};
        assert_eq!(ROOT(0,0,4,&mut b),Ok(4));
        assert_eq!(b.used,0);
        let got=ROOT(3,0,4,&mut b);
        assert_eq!(got,if stop<6{Err(stop)}else{Ok(16)});
        assert_eq!(b.used,(stop+1).min(6));
        let mut expected=[7,8,9,10];
        expected[..=stop/2].fill(7);
        assert_eq!(b.data,expected);
    }
}
"#,
    );
}

#[test]
fn repeated_fill_preserves_the_low_byte_and_wrapping_addresses() {
    compiled_leaf(
        "rep-fill",
        &[0xf3, 0xaa, 0xc3],
        r#"
struct Bus(Vec<(u32,u8,u32)>);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{self.0.push((a,w,v));Ok(())}
}
fn main(){
    let mut ram=Bus(vec![]);
    assert_eq!(ROOT(0x1234,2,u32::MAX,&mut ram),Ok(0x1234));
    assert_eq!(ram.0,[(u32::MAX,1,0x34),(0,1,0x34)]);
}
"#,
    );
}

#[test]
fn conditional_backedge_and_loop_instruction_run_the_preheader_once() {
    // xor eax,eax; add eax,ecx; dec ecx; jnz back; ret
    // xor eax,eax; add eax,ecx; loop back; ret
    for code in [
        &[0x31, 0xc0, 0x01, 0xc8, 0x49, 0x75, 0xfb, 0xc3][..],
        &[0x31, 0xc0, 0x01, 0xc8, 0xe2, 0xfc, 0xc3],
    ] {
        compiled_leaf(
            "backedge",
            code,
            r#"
fn main(){ for n in [1u32,2,100,100000]{
    assert_eq!(ROOT(n),(1..=n).fold(0u32,u32::wrapping_add));
} }"#,
        );
    }
}

#[test]
fn scalar_math_needs_defined_lanes_and_keeps_word_widths() {
    // movss xmm0,[eax]; mulss xmm0,xmm0; sqrtss xmm1,xmm0; movss [ecx],xmm1
    let body = [
        0xf3, 0x0f, 0x10, 0x00, 0xf3, 0x0f, 0x59, 0xc0, 0xf3, 0x0f, 0x51, 0xc8, 0xf3, 0x0f, 0x11,
        0x09, 0xc3,
    ];
    compiled_leaf(
        "scalar",
        &body,
        r#"
struct Bus(u32);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{assert_eq!((a,w),(8,4));Ok((-3.25f32).to_bits())}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{assert_eq!((a,w),(12,4));self.0=v;Ok(())}
}
fn main(){
    let mut ram=Bus(0);
    assert_eq!(ROOT(8,12,&mut ram),Ok(8));
    assert_eq!(ram.0,3.25f32.to_bits());
}"#,
    );
    for code in [
        &body[4..],
        &[0x0f, 0x28, 0x00, 0xc3],
        &[0x67, 0xf3, 0xa5, 0xc3],
    ] {
        let t = translate(&caller(code, &[])).unwrap();
        assert!(t.skipped.contains_key(&0x1000));
        assert!(t.blocked_at.contains_key(&0x1000));
    }
}

#[test]
fn carry_sign_and_rotation_use_the_original_operand_width() {
    // cmp eax,ecx; sbb eax,eax; ret
    compiled_leaf(
        "sbb",
        &[0x39, 0xc8, 0x19, 0xc0, 0xc3],
        r#"
fn main(){assert_eq!(ROOT(3,4),u32::MAX);assert_eq!(ROOT(4,4),0);assert_eq!(ROOT(u32::MAX,1),0);}"#,
    );
    // cdq; xchg eax,edx; rol al,1; ret
    compiled_leaf(
        "cdq",
        &[0x99, 0x92, 0xd0, 0xc0, 0xc3],
        r#"
fn main(){assert_eq!(ROOT(1),0);assert_eq!(ROOT(0x80000000),u32::MAX);}"#,
    );
    // cmp eax,ecx; adc eax,ecx; ror eax,1; ret
    compiled_leaf(
        "adc",
        &[0x39, 0xc8, 0x11, 0xc8, 0xd1, 0xc8, 0xc3],
        r#"
fn main(){assert_eq!(ROOT(1,3),5u32.rotate_right(1));assert_eq!(ROOT(u32::MAX,1),0);}"#,
    );
}

#[test]
fn branchy_loop_carries_old_values_through_skipped_updates() {
    // while ecx != 0 { if ecx & 1 != 0 { eax += ecx } ecx -= 1 }
    compiled_leaf(
        "odd-sum",
        &[
            0x85, 0xc9, 0x74, 10, 0xf6, 0xc1, 1, 0x74, 2, 0x01, 0xc8, 0x49, 0xeb, 0xf2, 0xc3,
        ],
        r#"
fn main() {
    for n in [0u32,1,2,17,1000] {
        let start = u32::MAX - 2;
        let expected = (1..=n).filter(|i| i & 1 == 1).fold(start, u32::wrapping_add);
        assert_eq!(ROOT(start,n), expected);
    }
}"#,
    );
}

#[test]
fn return_in_the_middle_of_the_loop_is_an_exit() {
    // test ecx,ecx; jnz more; ret; more: add eax,ecx; dec ecx; jmp header
    compiled_leaf(
        "mid-return",
        &[0x85, 0xc9, 0x75, 1, 0xc3, 0x01, 0xc8, 0x49, 0xeb, 0xf6],
        r#"fn main(){ assert_eq!(ROOT(7,0),7); assert_eq!(ROOT(7,5),22); }"#,
    );
}

#[test]
fn separate_latches_and_early_exit_keep_the_right_state() {
    // dec ecx; jz exit; test cl,1; jz header; inc eax; jmp header
    compiled_leaf(
        "two-latches",
        &[
            0x49, 0x74, 8, 0xf6, 0xc1, 1, 0x74, 0xf8, 0x40, 0xeb, 0xf5, 0xc3,
        ],
        r#"fn main(){ for n in 1..100 { assert_eq!(ROOT(5,n),5+n/2); } }"#,
    );
}

#[test]
fn count_branches_preserve_the_condition_from_the_body() {
    // jecxz exit; inc eax; cmp eax,edx; loopne back; ret
    compiled_leaf(
        "loopne",
        &[0xe3, 5, 0x40, 0x39, 0xd0, 0xe0, 0xfb, 0xc3],
        r#"fn main(){
            assert_eq!(ROOT(1,0,9),1);
            assert_eq!(ROOT(1,3,9),4);
            assert_eq!(ROOT(1,100,9),9);
        }"#,
    );
}

fn float_leaf(name: &str, code: &[u8], checks: &str) {
    let bus = r#"
struct Bus {bits:u32, writes:Vec<u32>, fault:bool}
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!((a,w),(4,4));
        if self.fault {Err(())} else {Ok(self.bits)}
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{
        assert_eq!((a,w),(8,4));
        self.writes.push(v);
        Ok(())
    }
}
fn run(bits:u32)->Vec<u32>{
    let mut ram=Bus{bits,writes:vec![],fault:true};
    assert_eq!(ROOT(4,8,&mut ram),Err(()));
    assert!(ram.writes.is_empty());
    ram.fault=false;
    assert_eq!(ROOT(4,8,&mut ram),Ok(4));
    ram.writes
}
"#;
    compiled_leaf(name, code, &format!("{bus}\n{checks}"));
}

#[test]
fn x87_load_duplicate_exchange_and_pop_keep_bits_and_order() {
    // fld [eax]; fld st(0); fabs; fxch st(1); fchs; fstp [ecx]; fstp [ecx]
    float_leaf(
        "x87-move",
        &[
            0xd9, 0x00, 0xd9, 0xc0, 0xd9, 0xe1, 0xd9, 0xc9, 0xd9, 0xe0, 0xd9, 0x19, 0xd9, 0x19,
            0xc3,
        ],
        r#"
fn main(){
    for bits in [0u32,0x80000000,1,0xff800000,0x7f800001,0xffc12345,0x3f800000] {
        let quiet=if f32::from_bits(bits).is_nan(){bits|0x00400000}else{bits};
        assert_eq!(run(bits),[quiet^0x80000000,quiet&0x7fffffff]);
    }
}"#,
    );
}

#[test]
fn x87_arithmetic_rounds_at_the_store() {
    // fld [eax]; fdiv [eax]; fstp [ecx]. Invalid results keep the x87 sign.
    float_leaf(
        "x87-invalid",
        &[0xd9, 0, 0xd8, 0x30, 0xd9, 0x19, 0xc3],
        r#"
fn main() {
    assert_eq!(run(0), [0xffc00000]);
    assert_eq!(run(0x7f800000), [0xffc00000]);
    assert_eq!(run(0x7f800123), [0x7fc00123]);
    assert_eq!(run(0xffc00123), [0xffc00123]);
    assert_eq!(run(1), [1f32.to_bits()]);
}"#,
    );
    // fld1; fld [eax]; fsubp st(1),st(0); fstp [ecx]
    float_leaf(
        "x87-sub",
        &[0xd9, 0xe8, 0xd9, 0, 0xde, 0xe9, 0xd9, 0x19, 0xc3],
        r#"
fn main(){
    for x in [-3.5f32,1.0,12.25,f32::from_bits(1),f32::INFINITY] {
        assert_eq!(run(x.to_bits()),[(1.0-x).to_bits()]);
    }
}"#,
    );
    // fild dword [eax]; fstp [ecx]
    float_leaf(
        "x87-int",
        &[0xdb, 0, 0xd9, 0x19, 0xc3],
        r#"
fn main(){
    for x in [i32::MIN,-16777219,0,16777217,i32::MAX] {
        assert_eq!(run(x as u32),[(x as f32).to_bits()]);
    }
}"#,
    );
    float_leaf(
        "x87-sqrt",
        &[0xd9, 0, 0xd9, 0xfa, 0xd9, 0x19, 0xc3],
        r#"
fn main(){
    assert_eq!(run((-1.0f32).to_bits()),[0xffc00000]);
    for x in [-0.0f32,2.0,9.0,f32::from_bits(1)] {
        assert_eq!(run(x.to_bits()),[x.sqrt().to_bits()]);
    }
}"#,
    );
}

#[test]
fn x87_rejects_lost_precision_and_unmodelled_stack_effects() {
    for (code, reason) in [
        // (2^24 + 1) - 2^24 would be zero with an intermediate f32 rounding.
        (
            &[
                0xd9, 0, 0xd9, 0xe8, 0xde, 0xc1, 0xd8, 0x20, 0xd9, 0x19, 0xc3,
            ][..],
            "needs extended precision",
        ),
        (&[0xd9, 0x19, 0xc3], "unknown x87 input"),
        (&[0xd9, 0, 0xc3], "live x87 stack at boundary"),
        (
            &[0xd9, 0xe8, 0x49, 0x75, 0xfb, 0xd9, 0x19, 0xc3],
            "live x87 stack at boundary",
        ),
        (
            &[0xd9, 0xe8, 0xe8, 25, 0, 0, 0, 0xd9, 0x19, 0xc3],
            "live x87 stack at boundary",
        ),
        (&[0xd9, 0xe8].repeat(9), "x87 stack overflow"),
    ] {
        let t = translate(&caller(code, &[])).unwrap();
        assert_eq!(t.skipped[&0x1000], reason, "{code:x?}");
    }
}

fn profiled(config: &str, code: &[u8], callee: &[u8]) -> oxidise::binary::Translation {
    use oxidise::binary::{Profile, translate_with_profile};
    translate_with_profile(&caller(code, callee), &Profile::from_toml(config).unwrap()).unwrap()
}

#[test]
fn profiles_are_strict_and_defaults_preserve_existing_output() {
    use oxidise::binary::{Profile, translate_with_profile};
    for text in [
        "[target]\narchitecture='arm'",
        "[target]\nbits=64",
        "[analysis]\nmax_branch_depth=33",
        "[analysis]\nmax_expanded_instructions=0",
        "[target.sse]\nflush_to_zreo=true",
        "[target.x87]\nrounding='arbitrary'",
        "[verification]\nignore_faults=true",
    ] {
        assert!(Profile::from_toml(text).is_err(), "{text}");
    }
    let bytes = caller(&[0x01, 0xc8, 0xc3], &[]);
    let mut profile = Profile::from_toml(include_str!("../examples/x86.toml")).unwrap();
    assert_eq!(profile, Profile::default());
    let t = translate(&bytes).unwrap();
    assert_eq!(
        t.source(),
        translate_with_profile(&bytes, &profile).unwrap().source()
    );
    profile.target.bits = 64;
    assert!(translate_with_profile(&bytes, &profile).is_err());
}

#[test]
fn a_profile_constrains_cleanup_projected_registers_and_expansion() {
    let cdecl = "[target]\nabi='cdecl'";
    let t = profiled(cdecl, &[0xc2, 4, 0], &[]);
    assert_eq!(t.skipped[&0x1000], "callee cleanup conflicts with cdecl");
    assert!(profiled("", &[0xc2, 4, 0], &[]).skipped.is_empty());
    let t = profiled("[target]\nresult='eax-edx'", &[0x99, 0xc3], &[]);
    assert_eq!(t.extra_registers[&0x1000], ["edx"]);
    let name = &t.graph.functions[&0x1000].symbol;
    common::compile_and_run(
        "return-pair",
        &format!(
            "{}fn main(){{assert_eq!({name}(0x80000000),(0x80000000,u32::MAX));}}",
            t.source()
        ),
    );

    for (limit, code, why) in [
        (
            "max_expanded_instructions=1",
            &[0x90, 0xc3][..],
            "expanded instruction limit",
        ),
        (
            "max_call_depth=0",
            &[0xe8, 27, 0, 0, 0, 0xc3],
            "call depth limit",
        ),
        (
            "max_branch_depth=0",
            &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3],
            "branch nesting limit",
        ),
    ] {
        let t = profiled(&format!("[analysis]\n{limit}"), code, &[0xc3]);
        assert_eq!(t.skipped[&0x1000], why);
    }
}

#[test]
fn incompatible_float_modes_do_not_disable_integer_or_bitwise_paths() {
    let x87 = &[0xd9, 0, 0xd9, 0xfa, 0xd9, 0x19, 0xc3];
    let sse = &[0xf3, 0x0f, 0x51, 0, 0xf3, 0x0f, 0x11, 1, 0xc3];
    for key in [
        "precision='double'",
        "rounding='toward-zero'",
        "exceptions='unknown'",
    ] {
        let cfg = format!("[target.x87]\n{key}");
        assert!(profiled(&cfg, x87, &[]).skipped[&0x1000].contains("x87"));
        assert!(profiled(&cfg, sse, &[]).skipped.is_empty());
    }
    for key in [
        "flush_to_zero=true",
        "denormals_are_zero=true",
        "rounding='up'",
        "exceptions='unmasked'",
    ] {
        let cfg = format!("[target.sse]\n{key}");
        assert_eq!(
            profiled(&cfg, sse, &[]).skipped[&0x1000],
            "unsupported SSE arithmetic mode"
        );
        assert!(profiled(&cfg, x87, &[]).skipped.is_empty());
        assert!(
            profiled(&cfg, &[0xf3, 0x0f, 0x10, 0, 0xf3, 0x0f, 0x11, 1, 0xc3], &[])
                .skipped
                .is_empty()
        );
    }
    let cfg = "[target.x87]\nrounding='up'";
    assert!(
        profiled(cfg, &[0xd9, 0, 0xd9, 0x19, 0xc3], &[])
            .skipped
            .is_empty()
    );
    assert!(profiled(cfg, &[0x40, 0xc3], &[]).skipped.is_empty());
    assert_eq!(
        profiled(cfg, &[0xdb, 0, 0xd9, 0x19, 0xc3], &[]).skipped[&0x1000],
        "unsupported x87 conversion mode"
    );
}

#[test]
fn runtime_control_changes_are_reported_even_after_an_earlier_blocker() {
    let t = profiled("", &[0xd9, 0x28, 0x0f, 0xae, 0x10, 0xc3], &[]);
    assert_eq!(t.skipped[&0x1000], "runtime x87 control change");
    assert_eq!(t.controls.len(), 2);
    assert!(
        t.control_report()
            .contains("00001002\tLdmxcsr_m32\truntime MXCSR change")
    );
    let t = profiled("", &[0xe8, 27, 0, 0, 0, 0xc3], &[0x0f, 0xae, 0x10, 0xc3]);
    assert_eq!(t.skipped[&0x1020], "runtime MXCSR change");
    assert_eq!(t.skipped[&0x1000], "unsupported callee");
}

#[test]
fn direction_is_flow_sensitive_and_crosses_calls() {
    let unknown = "[target]\ndirection='unknown'";
    assert_eq!(
        profiled(unknown, &[0xa4, 0xc3], &[]).skipped[&0x1000],
        "unknown string direction"
    );
    assert!(
        profiled(unknown, &[0xfc, 0xa4, 0xc3], &[])
            .skipped
            .is_empty()
    );
    // callee sets DF on one path only, so the caller cannot guess a direction
    let caller_code = &[0xe8, 27, 0, 0, 0, 0xaa, 0xc3];
    assert_eq!(
        profiled("", caller_code, &[0x85, 0xc0, 0x74, 1, 0xfd, 0xc3]).skipped[&0x1000],
        "unknown string direction"
    );
    assert_eq!(
        profiled("", &[0xfd, 0xe8, 26, 0, 0, 0, 0xc3], &[0xaa, 0xc3]).skipped[&0x1000],
        "callee direction assumption differs"
    );
    for (cfg, code) in [
        ("[target]\ndirection='backward'", &[0xf3, 0xaa, 0xc3][..]),
        (unknown, &[0xfd, 0xf3, 0xaa, 0xc3]),
    ] {
        let t = profiled(cfg, code, &[]);
        let name = &t.graph.functions[&0x1000].symbol;
        common::compile_and_run(
            "reverse-fill",
            &format!(
                r#"{}
struct Bus(Vec<u32>);
impl Memory for Bus {{
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()> {{ unreachable!() }}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()> {{
        assert_eq!((w,x),(1,9)); self.0.push(a);Ok(())
    }}
}}
fn main(){{
    let mut ram=Bus(vec![]);
    assert_eq!({name}(9,3,1,&mut ram),Ok(9));
    assert_eq!(ram.0,[1,0,u32::MAX]);
}}"#,
                t.source()
            ),
        );
    }
}
