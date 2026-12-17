use super::{compiled_leaf, profiled};

#[test]
fn hints_leave_flags_and_memory_alone_and_increments_inherit_carry() {
    // cmp eax,ecx / inc edx / prefetchnta [edi] / prefetcht0 [ebx]
    // dec edx / setbe al / movzx eax,al / ret
    compiled_leaf(
        "carry-hints",
        &[
            0x39, 0xc8, 0x42, 0x0f, 0x18, 7, 0x0f, 0x18, 0x0b, 0x4a, 0x0f, 0x96, 0xc0, 0x0f, 0xb6,
            0xc0, 0xc3,
        ],
        r#"
fn main() {
    for (a,b) in [(0,1),(1,1),(u32::MAX,0)] {
        for d in [0,1,u32::MAX] {
            assert_eq!(ROOT(a,b,d), u32::from(a < b || d == 0));
        }
    }
}
"#,
    );
    // No instruction supplied the incoming carry.
    let unknown = profiled("", &[0x41, 0x83, 0xd0, 0, 0xc3], &[]);
    assert_eq!(
        unknown.skipped[&0x1000],
        "carry inherited from earlier instruction"
    );
}

#[test]
fn unlocked_exchange_preserves_address_and_faults_on_failed_compare_writeback() {
    // cmpxchg [ecx],edx / adc eax,0 / ret
    compiled_leaf(
        "compare-exchange",
        &[0x0f, 0xb1, 0x11, 0x83, 0xd0, 0, 0xc3],
        r#"
struct Bus { step: usize, fault: usize, replacement: u32 }
impl Bus {
    fn event(&mut self, a: u32, w: u8, value: Option<u32>) -> Result<(), usize> {
        assert_eq!((a,w,value),(16,4,[None,Some(self.replacement)][self.step]));
        self.step += 1;
        if self.step == self.fault { Err(self.step) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, a: u32, w: u8) -> Result<u32,usize> {
        self.event(a,w,None)?;
        Ok(11)
    }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(),usize> {
        self.event(a,w,Some(v))
    }
}
fn main() {
    for a in [7,11,15] {
        for fault in 0..=2 {
            let mut bus = Bus { step: 0, fault, replacement: if a==11 { 29 } else { 11 } };
            let result = ROOT(a,16,29,&mut bus);
            assert_eq!(result,if fault==0 {Ok(11+u32::from(a<11))} else {Err(fault)});
            assert_eq!(bus.step,if fault==1 {1} else {2});
        }
    }
}
"#,
    );

    // XADD [ecx],ecx must use the original ECX for both memory events.
    compiled_leaf(
        "exchange-add",
        &[0x0f, 0xc1, 9, 0x89, 0xc8, 0x83, 0xd0, 0, 0xc3],
        r#"
struct Bus(bool);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a:u32, w:u8)->Result<u32,()> {
        assert_eq!((a,w,self.0),(7,4,false));
        self.0=true;
        Ok(u32::MAX)
    }
    fn write(&mut self, a:u32, w:u8, v:u32)->Result<(),()> {
        assert_eq!((a,w,v,self.0),(7,4,6,true));
        self.0=false;
        Ok(())
    }
}
fn main() {
    let mut bus = Bus(false);
    assert_eq!(ROOT(7,&mut bus),Ok(0));
    assert!(!bus.0);
}
"#,
    );

    for code in [
        &[0xf0, 0x0f, 0xc1, 9, 0xc3][..], // lock xadd
        &[0xf0, 0x0f, 0xb1, 0x11, 0xc3],  // lock cmpxchg
        &[0x87, 1, 0xc3],                 // implicitly locked memory xchg
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn byte_exchange_handles_both_aliases_and_preserves_upper_bits() {
    // cmpxchg al,cl / xadd al,ah / xadd ah,ah / ret
    compiled_leaf(
        "exchange-aliases",
        &[0x0f, 0xb0, 0xc8, 0x0f, 0xc0, 0xe0, 0x0f, 0xc0, 0xe4, 0xc3],
        "fn main() { assert_eq!(ROOT(0x1234ff07, 3), 0x12340602); }",
    );
}

#[test]
fn load_string_uses_the_old_pointer_and_obeys_direction_and_width() {
    // lodsb / std / lodsw / add eax,esi / ret
    compiled_leaf(
        "lods",
        &[0xac, 0xfd, 0x66, 0xad, 0x01, 0xf0, 0xc3],
        r#"
fn main() {
    for fault in 0..=2 {
        let mut step = 0;
        let result = ROOT(0x1234ffff,u32::MAX,|a,w| {
            assert_eq!((a,w),[(u32::MAX,1),(0,2)][step]);
            step += 1;
            if step == fault { Err(step) } else { Ok(if w == 1 { 7 } else { 0x4567 }) }
        });
        assert_eq!(result,if fault==0 {Ok(0x12344565)} else {Err(fault)});
        assert_eq!(step,if fault==1 {1} else {2});
    }
}
"#,
    );
    for code in [
        &[0x67, 0xad, 0xc3][..],
        &[0xf3, 0xad, 0xc3],
        &[0x64, 0xad, 0xc3],
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
    assert!(
        profiled("[target]\ndirection='unknown'", &[0xad, 0xc3], &[])
            .skipped
            .contains_key(&0x1000)
    );
}
