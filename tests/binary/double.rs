use super::{compiled_leaf, profiled};

const BUS: &str = r#"
struct Bus {
    data: [u64; 2],
    trace: Vec<(bool, u32)>,
    fault: usize,
    writes: Vec<u64>,
}
impl Bus {
    fn access(&mut self, write: bool, a: u32, n: usize, align: u8) -> Result<(), usize> {
        assert_eq!((n, align), (2, 1));
        self.trace.push((write, a));
        if self.trace.len() == self.fault { Err(self.fault) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, _:u32, _:u8) -> Result<u32,usize> { unreachable!() }
    fn write(&mut self, _:u32, _:u8, _:u32) -> Result<(),usize> { unreachable!() }
}
impl WideMemory for Bus {
    fn read_words<const N: usize>(&mut self, a: u32, align: u8) -> Result<[u32;N], usize> {
        self.access(false, a, N, align)?;
        let bits = self.data[match a { 3=>0, 11=>1, _=>panic!() }];
        Ok(std::array::from_fn(|i| (bits >> (32*i)) as u32))
    }
    fn write_words<const N: usize>(&mut self, a:u32, align:u8, words:[u32;N]) -> Result<(),usize> {
        self.access(true, a, N, align)?;
        self.writes.push(u64::from(words[0]) | (u64::from(words[1]) << 32));
        Ok(())
    }
}
"#;

#[test]
fn unaligned_double_access_is_one_event_and_store_keeps_extended_value() {
    // At 2^53, adding one changes ST(0) but rounds back down on FST.
    compiled_leaf(
        "x87-double-precision",
        &[
            0xdd, 0, // fld qword [eax]
            0xdc, 0x40, 8, // fadd qword [eax+8]
            0xdd, 0x11, // fst qword [ecx]
            0xdc, 0x20, // fsub qword [eax]
            0xdd, 0x59, 8, // fstp qword [ecx+8]
            0xc3,
        ],
        &(BUS.to_owned()
            + r#"
fn main() {
    let large = ((1u64 << 53) as f64).to_bits();
    let data = [large, 1f64.to_bits()];
    let trace = [(false,3),(false,11),(true,21),(false,3),(true,29)];
    for fault in 1..=6 {
        let mut bus = Bus { data, trace: vec![], fault, writes: vec![] };
        let result = ROOT(3,21,&mut bus);
        assert_eq!(result,if fault <= 5 { Err(fault) } else { Ok(3) });
        assert_eq!(bus.trace,&trace[..fault.min(5)]);
        assert_eq!(bus.writes,&data[..usize::from(fault>3)+usize::from(fault>5)]);
    }
}
"#),
    );
}

#[test]
fn comparison_uses_the_low_word_and_pops_the_operand() {
    compiled_leaf(
        "x87-double-compare",
        &[
            0xdd, 0, 0xdc, 0x58, 8, // fld qword [eax] / fcomp qword [eax+8]
            0xdf, 0xe0, 0x9e, // fnstsw ax / sahf
            0xb8, 0, 0, 0, 0, 0x0f, 0x97, 0xc0, 0xc3, // mov eax,0 / seta al / ret
        ],
        &(BUS.to_owned()
            + r#"
fn main() {
    let one = 1f64.to_bits();
    for (a,gt) in [(one+1,1),(one,0),(one-1,0),(0x7ff0_0000_0000_0001,0)] {
        let mut bus = Bus { data: [a,one], trace: vec![], fault: 0, writes: vec![] };
        assert_eq!(ROOT(3,&mut bus),Ok(gt));
        assert_eq!(bus.trace,[(false,3),(false,11)]);
        assert!(bus.writes.is_empty());
    }
}
"#),
    );
}

#[test]
fn exact_double_moves_are_independent_of_rounding_but_narrowing_is_not() {
    let up = "[target.x87]\nrounding='up'";
    let copy = &[0xdd, 0, 0xdd, 0x19, 0xc3];
    assert!(profiled(up, copy, &[]).skipped.is_empty());
    // FLD ST(0) and FCHS must retain the origin of the duplicated value.
    let narrow = &[
        0xdd, 0, 0xd9, 0xc0, 0xd9, 0xe0, 0xd9, 0x19, 0xdd, 0x19, 0xc3,
    ];
    assert_eq!(
        profiled(up, narrow, &[]).skipped[&0x1000],
        "unsupported x87 conversion mode"
    );
    assert_eq!(
        profiled("[target.x87]\nexceptions='unmasked'", copy, &[]).skipped[&0x1000],
        "unsupported x87 exception mode"
    );
    assert_eq!(
        profiled("", &[0xdd, 0x19, 0xc3], &[]).skipped[&0x1000],
        "unknown x87 input"
    );
    assert_eq!(
        profiled("", &[0xdd, 0, 0xdd, 0x11, 0xc3], &[]).skipped[&0x1000],
        "live x87 stack at boundary"
    );
}

#[test]
fn reverse_double_arithmetic_uses_memory_as_the_left_operand() {
    compiled_leaf(
        "x87-double-reverse",
        &[
            0xdd, 0, // fld [eax] = 6
            0xdc, 0x68, 8, // fsubr [eax+8] = 8 - 6
            0xdc, 8, // fmul [eax] = 2 * 6
            0xdc, 0x38, // fdivr [eax] = 6 / 12
            0xdc, 0x70, 8, // fdiv [eax+8] = 0.5 / 8
            0xdd, 0x19, 0xc3, // fstp [ecx] / ret
        ],
        &(BUS.to_owned()
            + r#"
fn main() {
    let mut bus = Bus { data: [6f64.to_bits(),8f64.to_bits()], trace: vec![], fault: 0, writes: vec![] };
    assert_eq!(ROOT(3,21,&mut bus),Ok(3));
    assert_eq!(bus.writes,[0.0625f64.to_bits()]);
    assert_eq!(bus.trace,[(false,3),(false,11),(false,3),(false,3),(false,11),(true,21)]);
}
"#),
    );
}

#[test]
fn x87_leaf_calls_keep_extended_values_and_real_stack_accesses() {
    // fld1, call empty helper, fstp [ecx]. A non-leaf or a change
    // of rounding mode may not silently inherit this assumption.
    let live = [0xd9, 0xe8, 0xe8, 25, 0, 0, 0, 0xd9, 0x19, 0xc3];
    assert!(
        profiled("", &live, &[0xc3])
            .graph
            .functions
            .contains_key(&0x1000)
    );
    for helper in [&[0xff, 0xd0, 0xc3][..], &[0xd9, 0x28, 0xc3], &[0x50, 0xc3]] {
        assert_eq!(
            profiled("", &live, helper).skipped[&0x1000],
            "live x87 stack at boundary"
        );
    }
    assert!(
        profiled("[analysis]\nmax_call_depth=0", &live, &[0xc3])
            .skipped
            .contains_key(&0x1000)
    );
    // The helper returns (2^24 + 1) in ST(0). Rounding at the boundary
    // would lose the 1 and produce zero after the caller's subtraction.
    let caller_code = [0xe8, 27, 0, 0, 0, 0xd8, 0x20, 0xd9, 0x19, 0xc3];
    let helper = [0xd9, 0x00, 0xd9, 0xe8, 0xde, 0xc1, 0xc3];
    let t = profiled("", &caller_code, &helper);
    assert_eq!(t.skipped[&0x1020], "live x87 stack at boundary");
    let entry = &t.graph.functions[&0x1000];
    let test = r#"
struct Bus(usize,usize);
impl Bus {
    fn step(&mut self)->Result<(),usize>{
        self.0+=1;
        if self.0==self.1 { Err(self.0) } else { Ok(()) }
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert!(self.0==1 || self.0==2);
        assert_eq!((a,w),(20,4));
        self.step()?;
        Ok(16777216f32.to_bits())
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!((self.0,a,w,v),if self.0==0 {(0,96,4,0x1005)}else{(3,40,4,1f32.to_bits())});
        self.step()
    }
}
fn main(){
    for stop in 1..=5{
        let mut bus=Bus(0,stop);
        let got=ROOT(20,40,100,&mut bus);
        assert_eq!(got,if stop<5{Err(stop)}else{Ok(20)});
        assert_eq!(bus.0,stop.min(4));
    }
}"#;
    super::common::compile_and_run(
        "x87-live-caller",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
}

#[test]
fn integer_quadword_moves_remain_exact_across_an_intermediate_double_store() {
    compiled_leaf(
        "x87-i64-roundtrip",
        &[
            0xdf, 0x28, // fild qword [eax]
            0xdd, 0x11, // fst qword [ecx]
            0xdf, 0x79, 8, // fistp qword [ecx+8]
            0xc3,
        ],
        &(BUS.to_owned()
            + r#"
fn main() {
    let events = [(false,3),(true,21),(true,29)];
    for n in [i64::MIN,i64::MIN+1,-1,0,1,(1i64<<53)+1,i64::MAX] {
        let writes = [(n as f64).to_bits(),n as u64];
        for fault in 1..=4 {
            let mut bus = Bus { data: [n as u64,0], trace: vec![], fault, writes: vec![] };
            let got = ROOT(3,21,&mut bus);
            assert_eq!(got,if fault <= 3 { Err(fault) } else { Ok(3) });
            assert_eq!(bus.trace,&events[..fault.min(3)]);
            assert_eq!(bus.writes,&writes[..fault.saturating_sub(2)]);
        }
    }
}
"#),
    );
}

#[test]
fn integer_quadword_stores_distinguish_ties_from_truncation() {
    compiled_leaf(
        "x87-i64-rounding",
        &[
            0xdd, 0, 0xd9, 0xc0, // fld qword [eax] / fld st(0)
            0xdf, 0x39, // fistp qword [ecx]
            0xdd, 0x49, 8, // fisttp qword [ecx+8]
            0xc3,
        ],
        &(BUS.to_owned()
            + r#"
fn main() {
    let invalid = i64::MIN;
    for (x,nearest,truncated) in [
        (1.5f64,2,1), (-1.5,-2,-1), (2.5,2,2), (-2.5,-2,-2),
        ((1u64<<63) as f64,invalid,invalid),
        (f64::INFINITY,invalid,invalid),
        (f64::NAN,invalid,invalid),
    ] {
        let mut bus = Bus { data: [x.to_bits(),0], trace: vec![], fault: 0, writes: vec![] };
        assert_eq!(ROOT(3,21,&mut bus),Ok(3));
        assert_eq!(bus.writes,[nearest as u64,truncated as u64]);
        assert_eq!(bus.trace,[(false,3),(true,21),(true,29)]);
    }
}
"#),
    );
}

#[test]
fn truncating_store_ignores_rounding_control_but_respects_exceptions() {
    let up = "[target.x87]\nrounding='up'";
    for opcode in [0xdf, 0xdb, 0xdd] {
        // fisttp word, dword, qword
        let code = [0xdd, 0, opcode, 9, 0xc3];
        assert!(profiled(up, &code, &[]).skipped.is_empty());
        assert!(
            profiled("[target.x87]\nexceptions='unknown'", &code, &[])
                .skipped
                .contains_key(&0x1000)
        );
    }
    for code in [
        &[0xdd, 0, 0xdf, 0x39, 0xc3][..], // fld m64fp / fistp m64int
        &[0xdf, 0x28, 0xdd, 0x19, 0xc3],  // fild m64int / fstp m64fp
    ] {
        assert_eq!(
            profiled(up, code, &[]).skipped[&0x1000],
            "unsupported x87 conversion mode"
        );
    }
}

#[test]
fn branching_float_helper_checks_every_frame_and_joins_once() {
    // fld [eax]; call 1020; inc eax; ret
    let caller = [0xd9, 0x00, 0xe8, 25, 0, 0, 0, 0x40, 0xc3];
    let mut helper = [
        0x55, 0x89, 0xe5, // save the unaligned pointer
        0x83, 0xe4, 0xf0, // align ESP
        0x85, 0xc9, 0x74, 0x09, // test ecx,ecx; jz second
        0xd9, 0x1a, 0xb8, 4, 0, 0, 0, 0xc9, // fstp [edx]; mov eax,4; leave
        0xc3, 0xd9, 0xe0, 0xd9, 0x1a, 0xb8, 9, 0, 0, 0, 0xc9, 0xc3,
    ];
    let t = profiled("", &caller, &helper);
    let entry = t
        .graph
        .functions
        .get(&0x1000)
        .unwrap_or_else(|| panic!("{:?}", t.skipped));
    let test = r#"
struct Bus(usize,usize,u32);
impl Bus {
    fn step(&mut self)->Result<(),usize>{
        self.0+=1;
        if self.0==self.1{Err(self.0)}else{Ok(())}
    }
}
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        let (addr,value)=match self.0 {0=>(20,3.5f32.to_bits()),4=>(92,6),_=>unreachable!()};
        assert_eq!((a,w),(addr,4));
        self.step()?;
        Ok(value)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        let (addr,value)=match self.0 {1=>(96,0x1007),2=>(92,6),3=>(40,self.2),_=>unreachable!()};
        assert_eq!((a,w,v),(addr,4,value));
        self.step()
    }
}
fn main(){
    for stop in 1..=6{
        for choice in [0,1]{
            let mut bus=Bus(0,stop,if choice==0 {(-3.5f32).to_bits()}else{3.5f32.to_bits()});
            let got=ROOT(20,choice,40,100,6,&mut bus);
            assert_eq!(got,if stop<6{Err(stop)}else if choice==0{Ok(10)}else{Ok(5)});
            assert_eq!(bus.0,stop.min(5));
        }
    }
}"#;
    super::common::compile_and_run(
        "x87-branch",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );
    helper[28] = 0x90; // one return no longer restores the frame
    assert!(profiled("", &caller, &helper).skipped.contains_key(&0x1000));
}

#[test]
fn backward_edge_to_a_float_epilogue_does_not_create_a_loop_dependency() {
    // Both branches end in the earlier arm. The helper consumes ST(0).
    let code = [
        0x85, 0xc0, 0x74, 8, // test eax,eax; jz 100c
        0xd9, 0x00, 0xe8, 21, 0, 0, 0, 0xc3, // fld [eax]; call 1020; ret
        0x40, 0xeb, 0xf5, // inc eax; jmp 1004
    ];
    let helper = [0xd9, 0x19, 0xc3]; // fstp [ecx]; ret
    let t = profiled("", &code, &helper);
    assert!(!t.graph.functions[&0x1000].calls_host);
    assert_eq!(t.skipped[&0x1020], "unknown x87 input");
}
