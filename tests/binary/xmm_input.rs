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
    assert!(t.graph.functions.contains_key(&0x1020));
    assert_eq!(t.skipped[&0x1000], "unknown XMM input");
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
            let t = profiled("", code, callee);
            assert!(t.graph.functions.contains_key(&0x1020), "{:?}", t.skipped);
            if preserved {
                assert!(t.graph.functions[&0x1000].used_inputs.contains(&slot));
            } else {
                assert_eq!(t.skipped[&0x1000], "unknown XMM input");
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
    assert!(t.graph.functions.contains_key(&0x1020), "{:?}", t.skipped);
    assert_eq!(t.skipped[&0x1000], "unknown XMM input");
}

#[test]
fn a_nested_host_call_cannot_prove_xmm_preservation() {
    let t = profiled(
        "[analysis]\nbridge_calls=true",
        READ_LOW,
        &[0xff, 0xd0, 0xc3],
    );
    assert!(t.graph.functions[&0x1020].calls_word_host);
    assert_eq!(t.skipped[&0x1000], "unknown XMM input");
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
