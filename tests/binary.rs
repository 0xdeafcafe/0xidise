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

// A sectioned ELF32 with an uncalled second function. Only its FDE
// identifies the start. No code bytes, symbols or maps from a real program.
fn unwind_fixture() -> Vec<u8> {
    let mut image = fixture(&[]);
    image.resize(0x500, 0);
    put(&mut image, 28, 0);
    put(&mut image, 32, 0x300);
    put(&mut image, 44, 40 << 16);
    put(&mut image, 48, 5 | 4 << 16);
    let names = b"\0.text\0.eh_frame_hdr\0.eh_frame\0.shstrtab\0";
    image[0x280..0x280 + names.len()].copy_from_slice(names);
    for (i, name, kind, flags, addr, offset, size) in [
        (1, 1, 1, 6, 0x1000, 0x100, 0x100),
        (2, 7, 1, 2, 0x2000, 0x200, 20),
        (3, 21, 1, 2, 0x2100, 0x240, 16),
        (4, 31, 3, 0, 0, 0x280, names.len() as u32),
    ] {
        for (j, value) in [name, kind, flags, addr, offset, size]
            .into_iter()
            .enumerate()
        {
            put(&mut image, 0x300 + 40 * i + 4 * j, value);
        }
    }
    image[0x140..0x14b].fill(0x90);
    for (offset, value) in [
        (0x200, 0x3b031b01),
        (0x204, 0xfc),
        (0x208, 1),
        (0x20c, 0x1040u32.wrapping_sub(0x2000)),
        (0x210, 0x100),
        (0x240, 12),
        (0x248, 0x1040u32.wrapping_sub(0x2108)),
        (0x24c, 12),
    ] {
        put(&mut image, offset, value);
    }
    image
}

#[test]
fn unwind_discovery_is_independent_of_review_and_rejects_bad_records() {
    use oxidise::binary::{Profile, translate_with_profile};
    let mut image = unwind_fixture();
    let profile = Profile::from_toml("[analysis]\nunwind_entries=true").unwrap();
    let plain = translate(&image).unwrap();
    assert!(!plain.graph.functions.contains_key(&0x1040));
    let found = translate_with_profile(&image, &profile).unwrap();
    assert!(found.graph.functions.contains_key(&0x1040));
    let matches = oxidise::retrieval::compare(&image, &image).unwrap();
    assert_eq!(matches.candidates(), 1);
    assert_eq!(matches.suggestions(), 0); // No competing target.
    let dir = std::env::temp_dir().join(format!("oxidise-unwind-{}", std::process::id()));
    plain
        .write_project_with_matches(&dir, false, Some(&matches))
        .unwrap();
    let rows = std::fs::read_to_string(dir.join("matches.tsv")).unwrap();
    assert_eq!(rows.lines().nth(1), Some("00001040\tabstain\t-\t-\t\t\t\t"));
    assert!(
        !std::fs::read_to_string(dir.join("index.tsv"))
            .unwrap()
            .contains("00001040")
    );
    std::fs::remove_dir_all(dir).unwrap();

    put(&mut image, 0x240, 1000);
    assert!(translate_with_profile(&image, &profile).is_err());
    assert!(oxidise::retrieval::compare(&image, &image).is_err());
    assert!(translate(&image).is_ok());
}

#[test]
fn listed_entries_seed_starts_that_discovery_cannot_reach() {
    use oxidise::binary::{Externals, Profile, translate_with_externals};
    // 1006 follows a return and nothing refers to it.
    let mut image = fixture(&[0x1000]);
    image[0x100..0x10c].copy_from_slice(&[
        0xb8, 1, 0, 0, 0, 0xc3, // mov eax,1; ret
        0xb8, 2, 0, 0, 0, 0xc3, // mov eax,2; ret
    ]);
    let plain = translate(&image).unwrap();
    assert!(plain.boundary(0x1006).is_none());
    let mut known = Externals::default();
    known
        .add_entries("entry\tmodule\n# known starts\n\n00001006\tshell\n0x1000\n")
        .unwrap();
    let t = translate_with_externals(&image, &Profile::default(), &known).unwrap();
    assert!(t.graph.functions.contains_key(&0x1006));
    assert_eq!(
        t.graph.functions[&0x1000].source,
        plain.graph.functions[&0x1000].source
    );
    assert!(known.add_entries("1000\nentry\n").is_err());
    let mut outside = Externals::default();
    outside.add_entries("00900000\n").unwrap();
    assert!(translate_with_externals(&image, &Profile::default(), &outside).is_err());
}

#[test]
fn alignment_nops_ignore_segment_overrides_without_permitting_segmented_loads() {
    let code = [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0, 0, 0, 0, 0xc3];
    let t = profiled("", &code, &[]);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(
        f.source,
        profiled("", &[0xc3], &[]).graph.functions[&0x1000].source
    );
    let load = profiled("", &[0x2e, 0x8b, 0x00, 0xc3], &[]);
    assert_eq!(load.skipped[&0x1000], "unsupported prefix");
}

#[test]
fn candidate_sources_survive_overlapping_decodes() {
    // All four immediate bytes also decode as RET when entered separately.
    // 1001 is data only, 1002 is also called, 1005 is a true boundary.
    let mut image = fixture(&[0x1000, 0x1001, 0x1002, 0x1005, 0x1001]);
    image[0x100..0x10b].copy_from_slice(&[
        0xb8, 0xc3, 0xc3, 0xc3, 0xc3, // mov eax,imm32
        0xe8, 0xf8, 0xff, 0xff, 0xff, // call 1002
        0xc3,
    ]);
    let t = translate(&image).unwrap();
    assert_eq!(
        t.candidate_report(),
        concat!(
            "entry\timage_seed\tdata_slot\tcall_site\tinside_instructions\tcallback_site\n",
            "00001000\ttrue\t00004000\t\t\t\n",
            "00001001\tfalse\t00004004\t\t00001000\t\n",
            "00001002\tfalse\t00004008\t00001005\t00001000\t\n",
            "00001005\tfalse\t0000400c\t\t\t\n",
        )
    );
    assert!(t.graph.functions.contains_key(&0x1001));
    assert!(t.graph.functions.contains_key(&0x1002));
    use oxidise::binary::{BoundaryKind, Profile, translate_with_profile};
    assert_eq!(
        t.boundary(0x1001).unwrap().kind,
        BoundaryKind::InstructionInterior
    );
    assert_eq!(t.boundary(0x1002).unwrap().kind, BoundaryKind::DirectCall);
    assert!(
        t.boundary_report()
            .contains("00001002\tdirect_call\tdirect_call\t00001005\t00001000")
    );
    assert!(t.boundary(0x1234).is_none());
    let strict = Profile::from_toml("[analysis]\nexclude_instruction_interiors=true").unwrap();
    let filtered = translate_with_profile(&image, &strict).unwrap();
    assert_eq!(t.candidate_report(), filtered.candidate_report());
    assert_eq!(t.boundary_report(), filtered.boundary_report());
    assert!(!filtered.graph.functions.contains_key(&0x1001));
    assert_eq!(
        filtered.skipped[&0x1001],
        "data pointer inside a reachable instruction"
    );
    assert!(filtered.graph.functions.contains_key(&0x1002));
    assert!(filtered.graph.functions.contains_key(&0x1005));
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
fn unread_results_disappear_unless_other_code_can_see_them() {
    use oxidise::binary::{Externals, Profile, translate_with_externals};
    let extra = |code: &[u8], drop: bool, refused: bool| {
        // 1020: call 1040; ret. 1040: test ecx,ecx; je +3; xorps xmm0,xmm0; ret
        let mut image = caller(code, &[0xe8, 27, 0, 0, 0, 0xc3]);
        image[0x140..0x148].copy_from_slice(&[0x85, 0xc9, 0x74, 3, 0x0f, 0x57, 0xc0, 0xc3]);
        if refused {
            // 1080: call 1020; hlt
            image[0x180..0x186].copy_from_slice(&[0xe8, 0x9b, 0xff, 0xff, 0xff, 0xf4]);
        }
        let text = format!("[analysis]\ndrop_results={drop}");
        let profile = Profile::from_toml(&text).unwrap();
        let mut known = Externals::default();
        if refused {
            known.add_entries("1080\n").unwrap();
        }
        let t = translate_with_externals(&image, &profile, &known).unwrap();
        assert!(t.graph.functions.contains_key(&0x1000), "{:?}", t.skipped);
        t.extra_registers.clone()
    };
    // call 1020; cvttss2si eax,xmm0; ret
    let reads = [0xe8, 27, 0, 0, 0, 0xf3, 0x0f, 0x2c, 0xc0, 0xc3];
    // call 1020; movss xmm1,xmm0; xor eax,eax; ret
    let ignores = [0xe8, 27, 0, 0, 0, 0xf3, 0x0f, 0x10, 0xc8, 0x31, 0xc0, 0xc3];
    let both = [(0x1020, vec!["xmm0_0"]), (0x1040, vec!["xmm0_0"])];
    assert_eq!(extra(&reads, true, false), both.clone().into());
    assert_eq!(extra(&ignores, false, false), both.into());
    assert!(extra(&ignores, true, false).is_empty());
    // Nothing says what the refused caller does with the lane.
    assert_eq!(extra(&ignores, true, true)[&0x1020], ["xmm0_0"]);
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
            &[0xe8, 27, 0, 0, 0, 0xc3], // a helper with a call of its own
            "unknown condition flags",
        ),
        (&[0xe8, 0xfb, 0xff, 0xff, 0xff], &[], "recursive call"),
        (&[0xe8, 0, 1, 0, 0], &[], "missing call target"),
        (&[0xff, 0xd0], &[], "indirect or unsupported call"),
    ] {
        let t = translate(&caller(code, callee)).unwrap();
        assert_eq!(
            t.skipped.get(&0x1000),
            Some(&reason),
            "{code:x?} {callee:x?}"
        );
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
fn nested_loops_reset_the_inner_counter_and_keep_the_accumulator() {
    // Fold each descending word into a running checksum, four bits at a time.
    compiled_leaf(
        "nested-checksum",
        &[
            0x31, 0xc0, // xor eax,eax
            0x31, 0xc8, // outer: xor eax,ecx
            0xba, 4, 0, 0, 0, // mov edx,4
            0xa8, 1, 0x74, 9, // inner: test al,1; jz even
            0xd1, 0xe8, 0x35, 0x78, 0x3b, 0xf6, 0x82, // shr eax,1; xor eax,poly
            0xeb, 2, 0xd1, 0xe8, // jmp next; even: shr eax,1
            0x4a, 0x75, 0xee, // next: dec edx; jnz inner
            0x49, 0x75, 0xe4, 0xc3, // dec ecx; jnz outer; ret
        ],
        r#"
fn main(){
    for n in [1u32,2,5,17,256,10001] {
        let mut sum = 0u32;
        for word in (1..=n).rev() {
            sum ^= word;
            for _ in 0..4 {
                sum = (sum >> 1) ^ (0u32.wrapping_sub(sum & 1) & 0x82f63b78);
            }
        }
        assert_eq!(ROOT(n),sum);
    }
}"#,
    );
}

#[test]
fn nested_loops_preserve_zero_trips_and_every_store_fault() {
    compiled_leaf(
        "nested-stores",
        &[
            0x89, 0xcb, // outer: mov ebx,ecx
            0x85, 0xc9, 0x74, 13, // test ecx,ecx; jz exit
            0x01, 0xd8, 0x89, 0x02, // inner: add eax,ebx; mov [edx],eax
            0x83, 0xc2, 4, // add edx,4
            0x4b, 0x75, 0xf6, // dec ebx; jnz inner
            0x49, 0xeb, 0xed, 0xc3, // dec ecx; jmp outer; exit: ret
        ],
        r#"
struct Bus { fail:usize, attempts:Vec<(u32,u32)> }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,_:u32,_:u8)->Result<u32,usize>{ unreachable!() }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!(w,4);
        self.attempts.push((a,x));
        if self.attempts.len()==self.fail { Err(self.fail) } else { Ok(()) }
    }
}
fn main(){
    let start=u32::MAX-3;
    let expected=[(start,2),(0,4),(4,5),(8,7),(12,8),(16,9)];
    for fail in 1..=7 {
        let mut bus=Bus{fail,attempts:vec![]};
        assert_eq!(ROOT(u32::MAX,0,start,&mut bus),Ok(u32::MAX));
        assert!(bus.attempts.is_empty());
        let got=ROOT(u32::MAX,3,start,&mut bus);
        assert_eq!(got,if fail<=6 { Err(fail) } else { Ok(9) });
        assert_eq!(bus.attempts,expected[..fail.min(6)]);
    }
}"#,
    );
}

#[test]
fn nested_loops_reject_stack_drift_and_unknown_flags_at_the_inner_header() {
    for code in [
        // The outer iteration balances ESP, but each inner pass pushes.
        &[
            0xba, 3, 0, 0, 0, 0x50, 0x4a, 0x75, 0xfc, 0x5b, 0x49, 0x75, 0xf3, 0xc3,
        ][..],
        // The initial edge arrives with ESP-4 and the inner latch with ESP.
        &[
            0xba, 3, 0, 0, 0, 0x50, 0x5b, 0x4a, 0x75, 0xfc, 0x49, 0x75, 0xf3, 0xc3,
        ],
        // STC defines carry once. ADC cannot reuse it on subsequent passes.
        &[
            0xba, 3, 0, 0, 0, 0xf9, 0x11, 0xc8, 0x4a, 0x75, 0xfb, 0x49, 0x75, 0xf2, 0xc3,
        ],
    ] {
        let t = translate(&caller(code, &[])).unwrap();
        assert!(t.skipped.contains_key(&0x1000), "{code:x?}");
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
    let scalar = translate(&caller(&body[4..], &[])).unwrap();
    assert_eq!(scalar.graph.functions[&0x1000].used_inputs, [0, 1, 8]);
    for code in [&body[4..], &[0x67, 0xf3, 0xa5, 0xc3]] {
        let t = profiled("[analysis]\nxmm_inputs=false", code, &[]);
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
fn x87_never_rounds_a_live_stack_slot_at_a_store() {
    // (x + 1) - x. Storing the sum must leave its low bit on the stack.
    float_leaf(
        "x87-chain",
        &[
            0xd9, 0, 0xd9, 0xe8, 0xde, 0xc1, 0xd9, 0x11, 0xd8, 0x20, 0xd9, 0x19, 0xc3,
        ],
        r#"
fn main() {
    for power in [24, 53, 54, 63, 64] {
        let x = (power + 127) << 23;
        let result = if power == 64 { 0 } else { 1f32.to_bits() };
        assert_eq!(run(x), [x, result]);
    }
}"#,
    );
}

#[test]
fn x87_rejects_unmodelled_stack_effects() {
    for (code, reason) in [
        // fxch st(7) and three live results exceed the two-value contract.
        (&[0xd9, 0xcf, 0xc3][..], "unknown x87 input"),
        (
            &[0xd9, 0xe8, 0xd9, 0xe8, 0xd9, 0xe8, 0xc3],
            "live x87 stack at boundary",
        ),
        (
            &[0xd9, 0xe8, 0x49, 0x75, 0xfb, 0xd9, 0x19, 0xc3],
            "x87 depth changes in loop",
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
        "[analysis]\nmulti_call_cleanup='guess'",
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
    // rdpmc; fldcw [eax]; ldmxcsr [eax]; ret
    let code = [0x0f, 0x33, 0xd9, 0x28, 0x0f, 0xae, 0x10, 0xc3];
    let t = profiled("", &code, &[]);
    assert_eq!(t.skipped[&0x1000], "unsupported instruction");
    assert_eq!(t.controls.len(), 2);
    assert!(
        t.control_report()
            .contains("00001004\tLdmxcsr_m32\truntime MXCSR change")
    );
    // Both run through the host, which rejects an incompatible mode.
    for helper in [&[0x0f, 0xae, 0x10, 0xc3][..], &[0xd9, 0x28, 0xc3]] {
        let t = profiled("", &[0xe8, 27, 0, 0, 0, 0xc3], helper);
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        assert!(t.graph.functions[&0x1000].uses_machine);
    }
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

#[test]
fn float_comparisons_materialise_all_conditions_and_preserve_operands() {
    // All four forms compare [eax] to [ecx]. Clear XMM0 after COMISS
    // and pop the x87 operands before any consumer reads the flags.
    for (name, prefix) in [
        (
            "comiss",
            &[0xf3, 0x0f, 0x10, 0, 0x0f, 0x2f, 1, 0x0f, 0x57, 0xc0][..],
        ),
        (
            "ucomiss",
            &[0xf3, 0x0f, 0x10, 0, 0xf3, 0x0f, 0x10, 9, 0x0f, 0x2e, 0xc1],
        ),
        ("fcomip", &[0xd9, 1, 0xd9, 0, 0xdf, 0xf1, 0xdd, 0xd8]),
        (
            "fucomi",
            &[0xd9, 1, 0xd9, 0, 0xdb, 0xe9, 0xdd, 0xd8, 0xdd, 0xd8],
        ),
    ] {
        let mut code = prefix.to_vec();
        for n in 0..16 {
            code.extend([0x0f, 0x90 + n, 0x42, n]); // SETcc byte [edx+n]
        }
        code.push(0xc3);
        compiled_leaf(
            name,
            &code,
            r#"
struct Bus { a: u32, b: u32, writes: Vec<u32> }
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a:u32,w:u8)->Result<u32,()>{
        assert_eq!(w,4);
        match a { 4=>Ok(self.a), 8=>Ok(self.b), _=>panic!() }
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{
        assert_eq!((a,w),(16+self.writes.len() as u32,1));
        self.writes.push(v);
        Ok(())
    }
}
fn main(){
    let bits = [0,0x80000000,1,0x80000001,0x7f800000,0xff800000,0x7fc00123,0xff800123,1f32.to_bits()];
    for a in bits { for b in bits {
        let mut bus=Bus{a,b,writes:vec![]};
        assert_eq!(ROOT(4,8,16,&mut bus),Ok(4));
        let (x,y)=(f32::from_bits(a),f32::from_bits(b));
        let p=x.is_nan()||y.is_nan();
        let z=p||x==y;
        let c=p||x<y;
        let cc=[false,true,c,!c,z,!z,c||z,!(c||z),false,true,p,!p,false,true,z,!z];
        assert_eq!(bus.writes,cc.map(u32::from),"{a:x} {b:x}");
    }}
}"#,
        );
    }
}

#[test]
fn signed_sse_conversion_unlocks_a_linked_callee_and_respects_the_profile() {
    // Call a helper which converts EAX and compares it with [ecx].
    let code = [0xe8, 27, 0, 0, 0, 0xc3];
    let helper = [
        0xf3, 0x0f, 0x2a, 0xc0, // cvtsi2ss xmm0,eax
        0x0f, 0x2f, 1, // comiss xmm0,[ecx]
        0x0f, 0x97, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, // seta al; movzx eax,al; ret
    ];
    let t = profiled("", &code, &helper);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020]);
    let root = &t.graph.functions[&0x1000].symbol;
    common::compile_and_run(
        "sse-convert-call",
        &(t.source()
            + &r#"
struct Bus(Option<u32>);
impl Memory for Bus {
    type Error = u32;
    fn read(&mut self,a:u32,w:u8)->Result<u32,u32>{
        assert_eq!((a,w),(12,4)); self.0.ok_or(a)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),u32>{
        assert_eq!((a,w,v),(96,4,0x1005)); Ok(())
    }
}
fn main(){
    assert_eq!(ROOT(0,12,100,&mut Bus(None)),Err(12));
    for n in [i32::MIN,-1,0,1,16777217,16777219,i32::MAX] {
        for x in [-2.0,0.,16777216.,f32::NAN] {
            assert_eq!(ROOT(n as u32,12,100,&mut Bus(Some(x.to_bits()))),Ok(u32::from(n as f32>x)));
        }
    }
}"#
            .replace("ROOT", root)),
    );
    for setting in [
        "rounding='down'",
        "exceptions='unmasked'",
        "denormals_are_zero=true",
    ] {
        let t = profiled(&format!("[target.sse]\n{setting}"), &code, &helper);
        assert!(t.skipped[&0x1020].contains("unsupported SSE"));
        assert_eq!(t.skipped[&0x1000], "unsupported callee");
    }
    // sqrt(2) is larger than its nearest binary32 value. Premature
    // rounding would report equality here.
    compiled_leaf(
        "extended-compare",
        &[
            0xd9, 1, 0xd9, 0, 0xd9, 0xfa, 0xdf, 0xf1, 0xdd, 0xd8, 0x0f, 0x97, 0xc0, 0xc3,
        ],
        r#"
fn main() {
    assert_eq!(ROOT(0,4,|a,_|Ok::<_,()>(if a==0 {2f32.to_bits()} else {0x3fb504f3})), Ok(1));
}"#,
    );
}

#[test]
fn scalar_min_max_forward_the_second_operand_on_ties_and_nan() {
    // movss xmm0,[eax]; minss/maxss xmm0,[ecx]; movss [edx],xmm0
    for (op, min) in [(0x5d, true), (0x5f, false)] {
        let code = [
            0xf3, 0x0f, 0x10, 0, 0xf3, 0x0f, op, 1, 0xf3, 0x0f, 0x11, 2, 0xc3,
        ];
        compiled_leaf(
            "sse-extreme",
            &code,
            &r#"
struct Bus(u32,u32,Option<u32>);
impl Memory for Bus {
    type Error = ();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!(w,4);
        match a { 4=>Ok(self.0), 8=>Ok(self.1), _=>panic!() }
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{
        assert_eq!((a,w),(12,4));self.2=Some(v);Ok(())
    }
}
fn main(){
    let bits=[0,0x80000000,0x7f800123,0xffc00123,1f32.to_bits(),(-1f32).to_bits()];
    for a in bits { for b in bits {
        let mut bus=Bus(a,b,None);
        assert_eq!(ROOT(4,8,12,&mut bus),Ok(4));
        let (x,y)=(f32::from_bits(a),f32::from_bits(b));
        let first = if MIN {x<y} else {x>y};
        assert_eq!(bus.2,Some(if first {a} else {b}));
    }}
}"#
            .replace("MIN", &min.to_string()),
        );
    }
}

#[test]
fn direct_calls_inside_loops_preserve_each_stack_access() {
    // xor eax,eax; again: push ecx; call increment; pop edx; dec ecx; jnz again; ret
    let code = [
        0x31, 0xc0, 0x51, 0xe8, 0x18, 0, 0, 0, 0x5a, 0x49, 0x75, 0xf6, 0xc3,
    ];
    for (pop, leaf) in [(0x5a, &[0x40, 0xc3][..]), (0x90, &[0x40, 0xc2, 4, 0][..])] {
        let mut bytes = code;
        bytes[8] = pop;
        let t = translate(&caller(&bytes, leaf)).unwrap();
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        let f = &t.graph.functions[&0x1000];
        assert_eq!(f.linked_targets, [0x1020]);
        assert_eq!(f.used_inputs, [1, 4], "{}", f.source);
        let test = r#"
struct Bus(Vec<(u32,u32)>, usize);
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!((a,w),(96,4)); self.write(a,w,0)?; Ok(0)
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),usize>{
        assert_eq!(w,4);
        self.0.push((a,v));
        if self.0.len()==self.1 { Err(self.1) } else { Ok(()) }
    }
}
fn main(){
    let mut trace=vec![];
    for i in (1..=3).rev() {
        trace.extend([(96,i),(92,0x1008)]);
        if POP {trace.push((96,0));}
    }
    for stop in 1..=trace.len()+1 {
        let mut bus=Bus(vec![],stop);
        let result=ROOT(3,100,&mut bus);
        assert_eq!(result,if stop<=trace.len(){Err(stop)}else{Ok(3)});
        assert_eq!(bus.0,trace[..stop.min(trace.len())]);
    }
}"#
        .replace("ROOT", &f.symbol)
        .replace("POP", if pop == 0x5a { "true" } else { "false" });
        common::compile_and_run("loop-call", &(t.source() + &test));
    }
    let mut unbalanced = code;
    unbalanced[8] = 0x90;
    let t = translate(&caller(&unbalanced, &[0x40, 0xc3])).unwrap();
    assert!(t.skipped.contains_key(&0x1000));
}

#[test]
fn blocked_calls_retain_the_first_dependency_and_terminal_cause() {
    let first = [0xe8, 27, 0, 0, 0, 0xc3];
    let mut image = caller(&first, &first);
    image[0x140] = 0xcc;
    let t = translate(&image).unwrap();
    assert_eq!(
        t.blocked_by[&0x1000],
        oxidise::binary::BlockedCall {
            target: 0x1020,
            root: 0x1040,
            depth: 2
        }
    );
    assert_eq!(t.blocked_by[&0x1020].depth, 1);
    assert_eq!(t.blocked_by.len(), 2);
    assert!(
        t.blocker_report()
            .contains("00001040\t2\t1\t2\tunsupported instruction\t00001040\tInt3")
    );
    let report = t.report();
    assert!(report.lines().all(|line| line.split('\t').count() == 15));
    assert!(
        report
            .lines()
            .any(|line| line.ends_with("\t00001020\t00001040\t2\t\t"))
    );
    let cycle = translate(&caller(&first, &[0xe8, 0xdb, 0xff, 0xff, 0xff])).unwrap();
    assert_eq!(cycle.blocked_by[&0x1000].root, 0x1020);
    assert_eq!(cycle.skipped[&0x1020], "recursive call");
}

#[test]
fn widening_multiply_preserves_partial_registers_and_defines_only_carry_and_overflow() {
    for bits in [8, 16, 32] {
        for signed in [false, true] {
            let mut code = vec![0xba, 0, 0, 0x21, 0x43]; // mov edx,43210000h
            if bits == 16 {
                code.push(0x66);
            }
            code.extend([
                if bits == 8 { 0xf6 } else { 0xf7 },
                if signed { 0xe9 } else { 0xe1 },
            ]); // [i]mul cl/cx/ecx
            code.extend([
                0x0f, 0x92, 0x03, // setb [ebx]
                0x0f, 0x90, 0x43, 1, // seto [ebx+1]
                0x89, 0x53, 4, 0xc3, // mov [ebx+4],edx; ret
            ]);
            compiled_leaf(
                "widening-mul",
                &code,
                &r#"
#[derive(Default)]
struct Ram(Vec<(u32,u8,u32)>);
impl Memory for Ram {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{panic!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{self.0.push((a,w,x));Ok(())}
}
fn main(){
    let bits=BITS;
    let mask=(1i128<<bits)-1;
    let extend=|x:u32|{
        let n=i128::from(x)&mask;
        if SIGNED && n>(mask>>1){n-mask-1}else{n}
    };
    let values=[0,1,2,127,128,255,0x8000,0x8000_0000,0xffff_7fff,u32::MAX];
    for a in values { for b in values {
        let product=extend(a)*extend(b);
        let flag=u32::from(product!=extend(product as u32));
        let high=(product>>bits) as u32 & mask as u32;
        let edx=if bits==8{0x43210000}else{(0x43210000&!(mask as u32))|high};
        let m=if bits==8{0xffff}else{mask as u32};
        let mut ram=Ram::default();
        assert_eq!(ROOT(a,b,100,&mut ram),Ok((a&!m)|(product as u32&m)));
        assert_eq!(ram.0,[(100,1,flag),(101,1,flag),(104,4,edx)]);
    }}
}"#
                .replace("BITS", &bits.to_string())
                .replace("SIGNED", &signed.to_string()),
            );
        }
    }
    assert_eq!(
        profiled("", &[0xf7, 0xe1, 0x74, 0, 0xc3], &[]).skipped[&0x1000],
        "undefined multiply flags"
    );
    compiled_leaf(
        "mul-overflow",
        &[0x6b, 0xc1, 2, 0x0f, 0x90, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3],
        "fn main(){assert_eq!(ROOT(17),0);assert_eq!(ROOT(0x40000000),1);assert_eq!(ROOT(u32::MAX),0);}",
    );
}

#[test]
fn x87_status_masks_preserve_parity_and_ask_the_host_for_other_bits() {
    let compare = [0xd9, 0, 0xd8, 0x19, 0xdf, 0xe0]; // fld [eax]; fcomp [ecx]; fnstsw ax
    for mask in [1, 5, 0x41, 0x44] {
        let code = [
            &compare[..],
            &[0xf6, 0xc4, mask, 0xb8, 0, 0, 0, 0, 0x0f, 0x9a, 0xc0, 0xc3],
        ]
        .concat();
        compiled_leaf(
            "x87-status-mask",
            &code,
            &r#"
fn main(){
    for (x,status) in [(-1f32,1u8),(-0.,64),(0.,64),(1.,0),(f32::NAN,0x45)] {
        let mut reads=vec![];
        let got=ROOT(4,8,|a,w|{reads.push((a,w));Ok::<_,()>(if a==4{x.to_bits()}else{0})});
        assert_eq!(got, Ok(u32::from((status&MASK).count_ones()%2==0)));
        assert_eq!(reads,[(4,4),(8,4)]);
    }
}"#
            .replace("MASK", &mask.to_string()),
        );
    }
    let sahf = [
        &compare[..],
        &[0x9e, 0xb8, 0, 0, 0, 0, 0x0f, 0x92, 0xc0, 0xc3],
    ]
    .concat();
    compiled_leaf(
        "x87-sahf",
        &sahf,
        r#"
fn main(){
    for x in [-1f32,0.,1.,f32::NAN] {
        let got=ROOT(4,8,|a,_|Ok::<_,()>(if a==4{x.to_bits()}else{0}));
        assert_eq!(got,Ok(u32::from(x<0. || x.is_nan())));
    }
}"#,
    );
    // SAHF; JS consumes SF, the busy bit.
    let code = [&compare[..], &[0x9e, 0x78, 0, 0x31, 0xc0, 0xc3]].concat();
    assert_eq!(
        profiled("", &code, &[]).skipped[&0x1000],
        "unknown x87 status flags"
    );
    for tail in [
        &[0xc3][..],                           // return the whole word
        &[0x89, 0x02, 0xc3],                   // store EAX
        &[0xf6, 0xc4, 0x80, 0x31, 0xc0, 0xc3], // test AH busy bit
        &[0xe8, 21, 0, 0, 0, 0xc3],            // call before redefining AX
    ] {
        let code = [&compare[..], tail].concat();
        // Only the host knows TOP and the sticky bits.
        let t = profiled("", &code, &[0xc3]);
        assert!(t.skipped.is_empty(), "{tail:x?} {:?}", t.skipped);
        // XOR discards AX, so nothing observes the word in one of these.
        assert_eq!(
            t.graph.functions[&0x1000].uses_machine,
            !tail.contains(&0x31),
            "{tail:x?}"
        );
    }
}

#[test]
fn x87_moves_keep_the_condition_codes_of_a_comparison() {
    let compare = [0xd9, 0x00, 0xd8, 0x19]; // fld [eax]; fcomp [ecx]
    for (name, between) in [
        ("load", &[0xd9, 0x00, 0xdf, 0xe0, 0xdd, 0xd8][..]), // fld [eax]; fnstsw ax; fstp st0
        (
            "exchange",
            &[0xd9, 0x00, 0xd9, 0xee, 0xd9, 0xc9, 0xdf, 0xe0, 0xde, 0xd9],
        ),
    ] {
        let code = [
            &compare[..],
            between,
            &[0xf6, 0xc4, 0x41, 0xb8, 0, 0, 0, 0, 0x0f, 0x95, 0xc0, 0xc3],
        ]
        .concat();
        compiled_leaf(
            &format!("x87-status-after-{name}"),
            &code,
            r#"
fn main(){
    for (x,below) in [(-1f32,1),(0.,1),(1.,0),(f32::NAN,1)] {
        let got=ROOT(4,8,|a,_|Ok::<_,()>(if a==4{x.to_bits()}else{0}));
        assert_eq!(got,Ok(below));
    }
}"#,
        );
    }
    // Arithmetic leaves them undefined: fld1; faddp
    let code = [
        &compare[..],
        &[0xd9, 0xe8, 0xd9, 0xe8, 0xde, 0xc1, 0xdf, 0xe0, 0xc3],
    ]
    .concat();
    assert_eq!(
        profiled("", &code, &[]).skipped[&0x1000],
        "unknown x87 comparison"
    );
}

#[test]
fn float_lahf_replaces_only_ah_and_includes_the_fixed_bit() {
    // movss xmm0,[eax]; ucomiss xmm0,[ecx]; lahf; ret
    compiled_leaf(
        "float-lahf",
        &[0xf3, 0x0f, 0x10, 0, 0x0f, 0x2e, 1, 0x9f, 0xc3],
        r#"
fn main(){
    for (x,ah) in [(-1f32,3u32),(-0.,66),(0.,66),(1.,2),(f32::NAN,71)] {
        let got=ROOT(0x1234ff56,8,|a,_|Ok::<_,()>(if a==8{0}else{x.to_bits()}));
        assert_eq!(got,Ok(0x12340056|(ah<<8)));
    }
}"#,
    );
    assert_eq!(
        profiled("", &[0x9f, 0xc3], &[]).skipped[&0x1000],
        "unknown LAHF flags"
    );
}

#[test]
fn immediate_shifts_define_result_flags_and_zero_count_preserves_carry() {
    // sar ecx,2; setne al; sets ah; setp dl; movzx eax,ax; movzx edx,dl; shl edx,16; or eax,edx
    compiled_leaf(
        "shift-conditions",
        &[
            0xb8, 0, 0, 0, 0, // mov eax,0
            0xc1, 0xf9, 2, 0x0f, 0x95, 0xc0, 0x0f, 0x98, 0xc4, 0x0f, 0x9a, 0xc2, 0x0f, 0xb7, 0xc0,
            0x0f, 0xb6, 0xd2, 0xc1, 0xe2, 16, 0x09, 0xd0, 0xc3,
        ],
        r#"
fn main(){
    for n in [0u32,1,3,4,0x80000000,u32::MAX] {
        let x=(n as i32)>>2;
        let expected=u32::from(x!=0)|(u32::from(x<0)<<8)|(u32::from((x as u8).count_ones()%2==0)<<16);
        assert_eq!(ROOT(n),expected);
    }
}"#,
    );
    for (instruction, expected) in [(0xf8, 7), (0xf9, 8)] {
        // clc/stc; shr ecx,32; adc eax,0
        compiled_leaf(
            "zero-shift",
            &[instruction, 0xc1, 0xe9, 32, 0x83, 0xd0, 0, 0xc3],
            &format!("fn main(){{assert_eq!(ROOT(7),{expected}u32);}}"),
        );
    }
    assert!(
        profiled("", &[0xc1, 0xe9, 2, 0x70, 0, 0xc3], &[])
            .skipped
            .contains_key(&0x1000)
    );
}

#[test]
fn scalar_sse_nan_bits_survive_the_host_float_boundary() {
    // movss xmm0,[eax]; divss xmm0,[edx]; movss [ecx],xmm0; ret
    compiled_leaf(
        "sse-div-nan",
        &[
            0xf3, 0x0f, 0x10, 0x00, 0xf3, 0x0f, 0x5e, 0x02, 0xf3, 0x0f, 0x11, 0x01, 0xc3,
        ],
        r#"
struct Bus([u32;3]);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!(w,4);Ok(self.0[a as usize / 4])
    }
    fn write(&mut self,a:u32,w:u8,v:u32)->Result<(),()>{
        assert_eq!((a,w),(8,4));self.0[2]=v;Ok(())
    }
}
fn main(){
    for (x,y,expected) in [
        (0,0,0xffc00000),
        (0x7f800000,0x7f800000,0xffc00000),
        (0xff800123,0x7fc00456,0xffc00123),
        (0x7fc00456,0xff800123,0x7fc00456),
        (0,0xff800123,0xffc00123),
        (0x3f800000,0x80000000,0xff800000),
    ] {
        let mut bus=Bus([x,y,0]);
        assert_eq!(ROOT(0,8,4,&mut bus), Ok(0));
        assert_eq!(bus.0[2], expected);
    }
}"#,
    );
    float_leaf(
        "sse-sqrt-nan",
        &[0xf3, 0x0f, 0x51, 0, 0xf3, 0x0f, 0x11, 1, 0xc3],
        r#"
fn main() {
    assert_eq!(run((-1.0f32).to_bits()),[0xffc00000]);
    assert_eq!(run(0x7f800123),[0x7fc00123]);
    assert_eq!(run(0x80000000),[0x80000000]);
}"#,
    );
}

#[test]
fn shift_carry_reaches_adc_and_sbb_with_all_result_conditions() {
    for (name, opcode, subtract) in [("shift-adc", 0x10, false), ("shift-sbb", 0x18, true)] {
        // shr edx,1; adc/sbb al,cl; setcc [ebx+n]
        let mut code = vec![0xd1, 0xea, opcode, 0xc8];
        for n in 0..16 {
            code.extend([0x0f, 0x90 + n, 0x43, n]);
        }
        code.push(0xc3);
        compiled_leaf(
            name,
            &code,
            &r#"
#[derive(Default)]
struct Ram(Vec<u32>);
impl Memory for Ram {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{panic!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((a,w),(100+self.0.len() as u32,1));
        self.0.push(x);
        Ok(())
    }
}
fn main(){
    let mut ram=Ram::default();
    for a in 0..=255i32 { for b in 0..=255i32 { for input in 0..=1 {
        let eval=|x:i32,y:i32| if SUB {x-y-input} else {x+y+input};
        let raw=eval(a,b);
        let signed=eval(a as i8 as i32,b as i8 as i32);
        let byte=raw as u8;
        let (c,o)=(!(0..=255).contains(&raw),!(-128..=127).contains(&signed));
        let (s,z,p)=(byte>=128,byte==0,byte.count_ones()%2==0);
        let expected=[o,!o,c,!c,z,!z,c||z,!(c||z),s,!s,p,!p,s!=o,s==o,z||s!=o,!z&&s==o];
        ram.0.clear();
        assert_eq!(ROOT(a as u32,b as u32,input as u32,100,&mut ram),Ok(byte as u32));
        assert_eq!(ram.0,expected.map(u32::from),"{a} {b} {input}");
    }}}
}"#
            .replace("SUB", &subtract.to_string()),
        );
    }
}

#[test]
fn register_pairs_shift_across_the_boundary_in_both_directions() {
    for (name, code, left) in [
        (
            "double-left",
            &[0x0f, 0xa5, 0xc2, 0xd3, 0xe0, 0xc3][..],
            true,
        ), // shld edx,eax,cl; shl eax,cl
        ("double-right", &[0x0f, 0xad, 0xd0, 0xd3, 0xea, 0xc3], false), // shrd eax,edx,cl; shr edx,cl
    ] {
        let t = profiled("[target]\nresult='eax-edx'", code, &[]);
        assert!(t.skipped.is_empty(), "{:?}", t.skipped);
        let root = &t.graph.functions[&0x1000].symbol;
        common::compile_and_run(
            name,
            &(t.source()
                + &r#"
fn main(){
    let x=0x8123abcd_ef014567u64;
    for n in 0..=255 {
        let y=if LEFT {x<<(n&31)} else {x>>(n&31)};
        assert_eq!(ROOT(x as u32,n,(x>>32)as u32),(y as u32,(y>>32)as u32));
    }
}"#
                .replace("ROOT", root)
                .replace("LEFT", &left.to_string())),
        );
    }
    // shr edx,1; rcr eax,1. The low bit of EDX enters the high bit of EAX.
    compiled_leaf(
        "through-carry",
        &[0xd1, 0xea, 0xd1, 0xd8, 0xc3],
        "fn main(){ assert_eq!(ROOT(7,3),0x80000003); assert_eq!(ROOT(7,2),3); }",
    );
    for code in [
        &[0x66, 0x0f, 0xad, 0xd0, 0xc3][..], // SHRD AX,DX,CL might exceed 16
        &[0xd3, 0xe8, 0x72, 0, 0xc3],        // CL may be zero, so CF could be inherited
        &[0xd1, 0xd8, 0xc3],                 // RCR with no carry source
    ] {
        assert!(profiled("", code, &[]).skipped.contains_key(&0x1000));
    }
}

#[test]
fn xmm_loop_accumulator_keeps_each_read_and_stops_before_a_failed_store() {
    // xorps xmm0,xmm0; addss xmm0,[eax]; add eax,4; dec ecx; jnz addss; movss [edx],xmm0
    compiled_leaf(
        "xmm-loop",
        &[
            0x0f, 0x57, 0xc0, 0xf3, 0x0f, 0x58, 0, 0x83, 0xc0, 4, 0x49, 0x75, 0xf6, 0xf3, 0x0f,
            0x11, 2, 0xc3,
        ],
        r#"
struct Bus { fail:usize, reads:Vec<u32>, out:Option<u32> }
impl Memory for Bus {
    type Error=usize;
    fn read(&mut self,a:u32,w:u8)->Result<u32,usize>{
        assert_eq!(w,4);
        self.reads.push(a);
        if self.reads.len()==self.fail{return Err(self.fail)}
        Ok([1.25f32,4.0,-0.5][(a/4) as usize].to_bits())
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),usize>{
        assert_eq!((a,w),(20,4));
        if self.fail==4 { return Err(4); }
        assert!(self.out.replace(x).is_none());
        Ok(())
    }
}
fn main(){
    for fail in 1..=5 {
        let mut bus=Bus{fail,reads:vec![],out:None};
        let got=ROOT(0,3,20,&mut bus);
        assert_eq!(got,if fail<=4{Err(fail)}else{Ok(12)});
        assert_eq!(bus.reads,[0,4,8][..fail.min(3)]);
        assert_eq!(bus.out,(fail==5).then_some(4.75f32.to_bits()));
    }
}"#,
    );
}

#[test]
fn xmm_loop_lanes_update_together_and_require_known_initial_values() {
    // Save XMM0 to a scratch lane, then exchange XMM0 and XMM1 on each pass.
    compiled_leaf(
        "xmm-exchange",
        &[
            0xf3, 0x0f, 0x10, 0, 0xf3, 0x0f, 0x10, 0x48, 4, 0x0f, 0x28, 0xd0, 0x0f, 0x28, 0xc1,
            0x0f, 0x28, 0xca, 0x49, 0x75, 0xf4, 0xf3, 0x0f, 0x11, 2, 0xf3, 0x0f, 0x11, 0x4a, 4,
            0xc3,
        ],
        r#"
struct Bus(Vec<u32>);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,a:u32,w:u8)->Result<u32,()>{
        assert_eq!(w,4);Ok(a)
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()>{
        assert_eq!((a,w),(16+4*self.0.len() as u32,4));
        self.0.push(x);
        Ok(())
    }
}
fn main(){
    for n in 1..=8 {
        let mut bus=Bus(vec![]);
        assert_eq!(ROOT(4,n,16,&mut bus),Ok(4));
        assert_eq!(bus.0,if n%2==1 {[8,4]}else{[4,8]});
    }
}"#,
    );
    // A previous iteration may have called a helper that clobbers XMM0.
    let code = [
        0xf3, 0x0f, 0x10, 0, // movss xmm0,[eax]
        0xf3, 0x0f, 0x58, 2, // addss xmm0,[edx]
        0xe8, 19, 0, 0, 0, // call 1020
        0x49, 0x75, 0xf4, 0xc3,
    ];
    assert!(
        profiled("", &code, &[0xc3])
            .graph
            .functions
            .contains_key(&0x1000)
    );
    // The helper returns XMM0, and the loop carries it.
    let t = profiled("", &code, &[0x0f, 0x57, 0xc0, 0xc3]);
    assert_eq!(t.extra_registers[&0x1020], ["xmm0_0"]);
    let missing = [0xf3, 0x0f, 0x58, 2, 0x49, 0x75, 0xf9, 0xc3];
    assert_eq!(
        profiled("[analysis]\nxmm_inputs=false", &missing, &[]).skipped[&0x1000],
        "unknown XMM input"
    );
}

#[path = "binary/divide.rs"]
mod divide;
#[path = "binary/float_conversion.rs"]
mod float_conversion;
#[path = "binary/mmx.rs"]
mod mmx;
#[path = "binary/owners.rs"]
mod owners;
#[path = "binary/packed.rs"]
mod packed;
#[path = "binary/regions.rs"]
mod regions;
#[path = "binary/segments.rs"]
mod segments;
#[path = "binary/signatures.rs"]
mod signatures;

#[path = "binary/block_loops.rs"]
mod block_loops;
#[path = "binary/boundary_report.rs"]
mod boundary_report;
#[path = "binary/bridge.rs"]
mod bridge;
#[path = "binary/double.rs"]
mod double;
#[path = "binary/flow_recovery.rs"]
mod flow_recovery;
#[path = "binary/instructions.rs"]
mod instructions;
#[path = "binary/joins.rs"]
mod joins;
#[path = "binary/jump_table.rs"]
mod jump_table;
#[path = "binary/loop_flow.rs"]
mod loop_flow;
#[path = "binary/machine.rs"]
mod machine;
#[path = "binary/proposals.rs"]
mod proposals;
#[path = "binary/spoken.rs"]
mod spoken;
#[path = "binary/stack_contracts.rs"]
mod stack_contracts;
#[path = "binary/stack_helpers.rs"]
mod stack_helpers;
#[path = "binary/thunks.rs"]
mod thunks;
#[path = "binary/xmm_input.rs"]
mod xmm_input;

#[test]
fn loop_finds_the_call_even_when_the_first_arm_skips_it() {
    // The taken edge goes straight to the latch. Only odd counts call the leaf.
    let code = [
        0x31, 0xc0, // xor eax,eax
        0xf6, 0xc1, 1, 0x74, 5, // test cl,1; jz latch
        0xe8, 0x14, 0, 0, 0, // call 1020
        0x49, 0x75, 0xf3, 0xc3, // latch: dec ecx; jnz test; ret
    ];
    let t = translate(&caller(&code, &[0x40, 0xc3])).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let entry = &t.graph.functions[&0x1000];
    assert_eq!(entry.linked_targets, [0x1020]);
    assert_eq!(entry.used_inputs, [1, 4]);
    let test = r#"
struct Bus(usize, usize);
impl Memory for Bus {
    type Error = usize;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, usize> { unreachable!() }
    fn write(&mut self, a: u32, w: u8, v: u32) -> Result<(), usize> {
        assert_eq!((a,w,v), (96,4,0x100c));
        self.0 += 1;
        if self.0 == self.1 { Err(self.0) } else { Ok(()) }
    }
}
fn main() {
    for n in 1u32..=20 {
        let calls = n.div_ceil(2) as usize;
        for stop in 1..=calls+1 {
            let mut bus = Bus(0,stop);
            let result = ROOT(n,100,&mut bus);
            assert_eq!(bus.0, calls.min(stop));
            assert_eq!(result, if stop > calls {Ok(calls as u32)} else {Err(stop)});
        }
    }
}"#;
    common::compile_and_run(
        "loop-skip-call",
        &(t.source() + &test.replace("ROOT", &entry.symbol)),
    );

    // The two arms must agree on ESP at the latch.
    let drift = translate(&caller(&code, &[0x40, 0xc2, 4, 0])).unwrap();
    assert!(drift.skipped.contains_key(&0x1000));
    let blocked = translate(&caller(&code, &[0xcc, 0xc3])).unwrap();
    assert_eq!(blocked.blocked_by[&0x1000].target, 0x1020);
    assert_eq!(blocked.blocked_at[&0x1000].0, 0x1007);
}

#[test]
fn loop_can_restore_the_stack_with_a_constant_lea() {
    let mut code = [
        0x50, 0x8d, 0x64, 0x24, 4, // push eax; lea esp,[esp+4]
        0x49, 0x75, 0xf8, 0xc3, // dec ecx; jnz start; ret
    ];
    let t = translate(&caller(&code, &[])).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    code[4] = 8;
    assert!(
        translate(&caller(&code, &[]))
            .unwrap()
            .skipped
            .contains_key(&0x1000)
    );
}
