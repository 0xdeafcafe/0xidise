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
