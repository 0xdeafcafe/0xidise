use super::{common, compiled_leaf, profiled};

#[test]
fn segment_bases_cross_calls_and_wrap_independently() {
    // The continuation uses FS after a callee consumes only GS.
    let code = [
        0xe8, 27, 0, 0, 0, // call 1020
        0x64, 0xa3, 0x20, 0, 0, 0, // mov fs:[32],eax
        0xc3,
    ];
    let leaf = [0x65, 0x0f, 0xb6, 0x44, 0x89, 0xf8, 0xc3]; // movzx eax,gs:[ecx+ecx*4-8]
    let t = profiled("[analysis]\nxmm_inputs=false", &code, &leaf);
    let root = &t.graph.functions[&0x1000];
    assert_eq!(root.used_inputs, [1, 4, 40, 41]);
    assert_eq!(t.graph.functions[&0x1020].used_inputs, [1, 41]);
    let test = r#"
struct Bus { step:usize, fault:usize }
impl Bus {
    fn check(&mut self, a:u32, width:u8, value:Option<u32>)->Result<(),usize>{
        let i=self.step;
        self.step+=1;
        assert_eq!((a,width,value),[(60,4,Some(0x1005)),(9,1,None),(16,4,Some(254))][i]);
        if self.fault==i {Err(i)} else {Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{self.check(a,w,None)?;Ok(254)}
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{self.check(a,w,Some(v))}
}
fn main(){
    for fault in 0..=3 {
        let mut bus=Bus{step:0,fault};
        let got=ROOT(4,64,0xfffffff0,0xfffffffd,&mut bus);
        assert_eq!(got, if fault==3 {Ok(254)} else {Err(fault)});
        assert_eq!(bus.step,(fault+1).min(3));
    }
}
"#;
    common::compile_and_run(
        "segment-call",
        &(t.source() + &test.replace("ROOT", &root.symbol)),
    );
}

#[test]
fn segment_overrides_do_not_change_lea_or_imports() {
    compiled_leaf(
        "lea-fs",
        &[0x64, 0x8d, 0x41, 4, 0xc3],
        "fn main() { assert_eq!(ROOT(7), 11); }",
    );
    let disabled = "[analysis]\nsegment_inputs=false";
    let fs = [0x64, 0x8b, 0x00, 0xc3]; // mov eax,fs:[eax]
    assert_eq!(
        profiled(disabled, &fs, &[]).skipped[&0x1000],
        "unknown segment base"
    );
    for code in [
        &[0x65, 0xff, 0x15, 0, 0, 0, 0, 0xc3][..], // indirect call through GS
        &[0x64, 0xa4, 0xc3],                       // implicit string source
        &[0x64, 0x67, 0x8b, 0x07, 0xc3],           // 16-bit address
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn xmm_and_segment_inputs_are_independent() {
    // addss xmm0,fs:[8]; cvttss2si eax,xmm0
    let code = [
        0x64, 0xf3, 0x0f, 0x58, 0x05, 8, 0, 0, 0, 0xf3, 0x0f, 0x2c, 0xc0, 0xc3,
    ];
    for key in ["xmm_inputs", "segment_inputs"] {
        assert!(
            profiled(&format!("[analysis]\n{key}=false"), &code, &[])
                .skipped
                .contains_key(&0x1000)
        );
    }
    compiled_leaf(
        "fs-xmm",
        &code,
        r#"
fn main() {
    let v = ROOT(2f32.to_bits(), 512, |addr, width| {
        assert_eq!((addr, width), (520,4));
        Ok::<_, ()>(3f32.to_bits())
    });
    assert_eq!(v, Ok(5));
}
"#,
    );
}
