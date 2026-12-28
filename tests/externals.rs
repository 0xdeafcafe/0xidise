mod common;
use oxidise::binary::clean::{Binding, clean};
use oxidise::binary::{Externals, Profile, Translation, translate, translate_with_externals};

// A PE with one imported function and separate executable and data sections.
fn pe(code: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; 0x400];
    bytes[..2].copy_from_slice(b"MZ");
    for (offset, value) in [
        (0x3c, 0x80u32),
        (0x80, 0x4550),
        (0x84, 0x0002_014c),
        (0x94, 112),
        (0x98, 0x10b),
        (0xa8, 0x1000),
        (0xb4, 0x400000),
        (0xf4, 2),
        (0x100, 0x2000),
        (0x104, 40),
        (0x110, 0x100),
        (0x114, 0x1000),
        (0x118, 0x100),
        (0x11c, 0x200),
        (0x12c, 0x2000_0000),
        (0x138, 0x100),
        (0x13c, 0x2000),
        (0x140, 0x100),
        (0x144, 0x300),
        (0x300, 0x2040),
        (0x30c, 0x2060),
        (0x310, 0x2050),
        (0x340, 0x2070),
        (0x350, 0x2070),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    bytes[0x360..0x368].copy_from_slice(b"Test.DLL");
    bytes[0x372..0x377].copy_from_slice(b"Query");
    bytes[0x200..0x200 + code.len()].copy_from_slice(code);
    bytes
}

const CONFIG: &str = r#"
[[external]]
name = "query"
library = "test.dll"
symbol = "Query"
args = ["ptr", "i32"]
result = "i32"
abi = "stdcall"
"#;
const CALL: &[u8] = &[0x6a, 0xff, 0x6a, 0x20, 0xff, 0x15, 0x50, 0x20, 0x40, 0]; // push -1, push 32, call [iat]

fn compile(code: &[u8], config: &str) -> Result<Translation, String> {
    translate_with_externals(
        &pe(code),
        &Profile::default(),
        &Externals::from_toml(config)?,
    )
}

#[test]
fn missing_calls_are_explicit_and_fallbacks_are_per_hook() {
    let code = [CALL, &[0x40, 0xc3]].concat();
    let default = translate(&pe(&code)).unwrap();
    assert!(default.graph.functions.is_empty());
    let config = format!(
        r#"{CONFIG}
[[external]]
name = "next"
slot = 0x402080
abi = "cdecl"
args = []
result = "ptr"
"#
    );
    let t = compile(&code, &config).unwrap();
    assert!(t.report().contains("00401000\texternal\t"));
    assert!(t.coverage_report().contains("image\t1\t0\t0\t0\t1\n"));
    assert!(t.source().contains("trait Host"));
    assert!(!t.source().contains("struct Hooks"));
    let symbol = &t.graph.functions[&0x401000].symbol;
    let check = r#"
#[derive(Default)]
struct Ram {
    words: std::collections::BTreeMap<u32,u32>,
    fail: Option<(char,u32)>,
    events: Vec<(char,u32)>,
}
impl Memory for Ram {
    type Error = u32;
    fn read(&mut self, a:u32, width:u8) -> Result<u32,u32> {
        assert_eq!(width,4);
        self.events.push(('r',a));
        if self.fail == Some(('r',a)) { return Err(a); }
        Ok(self.words[&a])
    }
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),u32>{
        assert_eq!(w,4);
        self.events.push(('w',a));
        if self.fail == Some(('w',a)) { return Err(a); }
        self.words.insert(a,x);
        Ok(())
    }
    fn store_fence(&mut self)->Result<(),u32>{
        self.events.push(('f',0));
        Err(91)
    }
}
impl WideMemory for Ram {
    fn read_words<const N: usize>(&mut self,a:u32,align:u8)->Result<[u32;N],u32>{
        assert_eq!((a,align,N),(16,16,4));
        Ok([33;N])
    }
    fn write_words<const N: usize>(&mut self,a:u32,align:u8,v:[u32;N])->Result<(),u32>{
        assert_eq!((a,align,N),(9,1,2));
        assert_eq!(v.as_slice(), &[4,5]);
        Err(97)
    }
}
fn main(){
    let mut h = Hooks::with_log(Ram::default(),Vec::new());
    let frame = FrameError { expected: 100, actual: 96 };
    assert_eq!(HookError::<u32>::from(frame), HookError::Frame(frame));
    let target = TargetError { expected: 0x1040, actual: 0x1042 };
    assert_eq!(HookError::<u32>::from(target), HookError::Target(target));
    assert_eq!(h.read_words::<4>(16,16),Ok([33;4]));
    assert_eq!(h.write_words(9,1,[4,5]),Err(HookError::Host(97)));
    assert_eq!(GUEST(100,&mut h),Err(HookError::Missing("test.dll!Query")));
    assert_eq!(h.memory.events,[('w',96),('w',92),('w',88),('r',92),('r',96)]);
    assert_eq!(h.memory.words[&88],0x40100a);
    assert!(h.log.is_empty());
    h.on_query.fallback=Some(-1);
    assert_eq!(h.dispatch(Transfer::Call,0x402080,&[]),Err(HookError::Missing("next@0x00402080")));
    h.on_next.bind(|_,()| Ok(GuestPtr(0xf0000000)));
    assert_eq!(h.dispatch(Transfer::Call,0x402080,&[]),Ok(0xf0000000));
    assert_eq!(GUEST(100,&mut h),Ok(0));
    assert_eq!(h.log,b"missing test.dll!Query args=[00000020, ffffffff]\n");
    h.on_query.bind(|mem,(GuestPtr(ptr), delta)|{
        assert_eq!((ptr,delta),(32,-1));
        mem.write(ptr,4,42)?;
        Ok(11)
    });
    assert_eq!(GUEST(100,&mut h),Ok(12));
    assert_eq!(h.memory.words[&32],42);
    h.on_query.bind(|_,_|Ok(29));
    assert_eq!(GUEST(100,&mut h),Ok(30));
    h.on_query.bind(|_,_|Err(77));
    assert_eq!(GUEST(100,&mut h),Err(HookError::Host(77)));
    h.on_query.unbind();
    assert_eq!(h.dispatch(Transfer::Call,0x402050,&[]), Err(HookError::InvalidCall(0x402050)));
    assert_eq!(h.dispatch(Transfer::Tail,0x402050,&[0,0]), Err(HookError::InvalidCall(0x402050)));
    assert_eq!(h.dispatch(Transfer::Call,42,&[0,0]), Err(HookError::InvalidCall(42)));
    let trace = [('w',96),('w',92),('w',88),('r',92),('r',96)];
    for (i,&event) in trace.iter().enumerate() {
        h.memory.fail=Some(event);
        h.memory.events.clear();
        assert_eq!(GUEST(100,&mut h),Err(HookError::Host(event.1)));
        assert_eq!(h.memory.events,trace[..=i]);
    }
    assert_eq!(h.log.iter().filter(|&&b|b==10).count(),1);
    h.memory.fail=None;
    h.on_query.fallback=None;
    assert_eq!(GUEST(100,&mut h),Err(HookError::Missing("test.dll!Query")));
    assert_eq!(h.store_fence(), Err(HookError::Host(91)));
    assert_eq!(h.memory.events.last(),Some(&('f',0)));
}
"#
    .replace("GUEST", symbol);
    common::compile_and_run("external-hooks", &(t.source_with_hooks() + &check));
}

#[test]
fn signatures_require_exact_slots_abi_and_defined_registers() {
    let code = [CALL, &[0xc3]].concat();
    for config in [
        CONFIG.replace("Query", "query"),
        CONFIG.replace("stdcall", "cdecl").replace("ptr", "f32"),
        CONFIG.replace("query", "q()"),
        CONFIG.repeat(2),
    ] {
        assert!(compile(&code, &config).is_err());
    }
    let slot = CONFIG.replace(
        "library = \"test.dll\"\nsymbol = \"Query\"",
        "slot = 0x402050",
    );
    assert!(
        compile(&code, &slot)
            .unwrap()
            .graph
            .functions
            .contains_key(&0x401000)
    );
    assert!(compile(&code, &slot.replace("402050", "401000")).is_err());
    let cdecl = CONFIG.replace("stdcall", "cdecl");
    assert!(
        !compile(&code, &cdecl)
            .unwrap()
            .graph
            .functions
            .contains_key(&0x401000)
    );
    let caller_pop = [CALL, &[0x83, 0xc4, 8, 0xc3]].concat();
    assert!(
        compile(&caller_pop, &cdecl)
            .unwrap()
            .graph
            .functions
            .contains_key(&0x401000)
    );
    for op in [0xc1, 0xc2] {
        let stale = [CALL, &[0x03, op, 0xc3]].concat();
        assert_eq!(
            compile(&stale, CONFIG).unwrap().skipped[&0x401000],
            "unavailable volatile register after external call"
        );
    }
    for reset in [
        &[0xb9, 1, 0, 0, 0][..],       // mov ecx,1
        &[0x83, 0xe1, 0][..],          // and ecx,0
        &[0x81, 0xe1, 0, 0, 0, 0][..], // and ecx,0 with an imm32
    ] {
        let code = [CALL, reset, &[0x03, 0xc1, 0xc3]].concat();
        assert!(
            compile(&code, CONFIG)
                .unwrap()
                .graph
                .functions
                .contains_key(&0x401000)
        );
    }
}

#[test]
fn a_partial_zero_mask_does_not_define_the_full_volatile_register() {
    for mask in [&[0x80, 0xe1, 0][..], &[0x66, 0x83, 0xe1, 0]] {
        // and cl,0 / and cx,0; add eax,ecx; ret
        let code = [CALL, mask, &[0x03, 0xc1, 0xc3]].concat();
        assert_eq!(
            compile(&code, CONFIG).unwrap().skipped[&0x401000],
            "unavailable volatile register after external call"
        );
    }
}

#[test]
fn import_thunks_work_and_unknown_targets_stay_blocked() {
    let code = [
        &CALL[..4],
        &[0xe8, 1, 0, 0, 0, 0xc3, 0xff, 0x25, 0x50, 0x20, 0x40, 0],
    ]
    .concat();
    let t = compile(&code, CONFIG).unwrap();
    assert!(t.graph.functions[&0x401000].calls_host);
    assert_eq!(t.graph.boundaries.len(), 1);
    let mut other = code.clone();
    other[12] += 4;
    assert!(
        !compile(&other, CONFIG)
            .unwrap()
            .graph
            .functions
            .contains_key(&0x401000)
    );
}

const ENTRY_CONFIG: &str = r#"
[[external]]
name = "stamp_card"
entry = 0x401010
abi = "cdecl"
effects = "none"
args = []
result = "u32"
"#;

fn entry_fixture(caller: &[u8], body: &[u8]) -> Vec<u8> {
    let mut code = vec![0xcc; 0x10];
    code[..caller.len()].copy_from_slice(caller);
    code.extend_from_slice(body);
    code
}

#[test]
fn entry_cleanup_must_agree_with_the_body() {
    let cfg = ENTRY_CONFIG
        .replace("cdecl", "stdcall")
        .replace("[]", r#"["u32"]"#);
    let code = entry_fixture(&[0xc3], &[0xc3]);
    let why = compile(&code, &cfg).err().unwrap();
    assert!(why.contains("stamp_card entry 0x00401010"), "{why}");
    assert!(
        why.contains("declared cleanup 4 bytes, body cleanup 0"),
        "{why}"
    );
}

#[test]
fn cdecl_entry_argument_count_must_agree_with_the_body() {
    // mov eax,[esp+4]; ret
    let code = entry_fixture(&[0xc3], &[0x8b, 0x44, 0x24, 4, 0xc3]);
    let why = compile(&code, ENTRY_CONFIG).err().unwrap();
    assert!(why.contains("stamp_card entry 0x00401010"), "{why}");
    assert!(
        why.contains("declared 0 stack words") && why.contains("body uses 1 stack words"),
        "{why}"
    );
}

#[test]
fn entry_counts_register_inputs_carried_into_a_loop() {
    // xor eax,eax; again: add eax,ecx; dec ecx; jnz again; ret
    let code = entry_fixture(&[0xc3], &[0x31, 0xc0, 0x01, 0xc8, 0x49, 0x75, 0xfb, 0xc3]);
    let why = compile(&code, ENTRY_CONFIG).err().unwrap();
    assert!(
        why.contains("stamp_card") && why.contains("inputs ecx"),
        "{why}"
    );
}

#[test]
fn entry_counts_its_incoming_stack_words_read_by_a_helper() {
    // call helper; ret; helper: mov eax,[esp+8]; ret
    // The helper skips both return addresses to read the entry's first argument.
    let code = entry_fixture(
        &[0xc3],
        &[0xe8, 1, 0, 0, 0, 0xc3, 0x8b, 0x44, 0x24, 8, 0xc3],
    );
    let why = compile(&code, ENTRY_CONFIG).err().unwrap();
    assert!(
        why.contains("stamp_card") && why.contains("body uses 1 stack words"),
        "{why}"
    );
}

#[test]
fn entry_wide_loads_count_both_stack_words() {
    let cfg = ENTRY_CONFIG.replace("[]", r#"["u32"]"#);
    // fld qword [esp+4]; ret
    let code = entry_fixture(&[0xc3], &[0xdd, 0x44, 0x24, 4, 0xc3]);
    let why = compile(&code, &cfg).err().unwrap();
    assert!(
        why.contains("declared 1 stack words") && why.contains("body uses 2 stack words"),
        "{why}"
    );
}

#[test]
fn entry_declared_without_effects_cannot_write_memory() {
    let cfg = ENTRY_CONFIG.replace("[]", r#"["u32"]"#);
    for (cfg, body) in [
        (
            ENTRY_CONFIG,
            &[0xc7, 5, 0x80, 0x20, 0x40, 0, 7, 0, 0, 0, 0xc3][..],
        ), // mov dword [402080h],7; ret
        (&cfg, &[0x8b, 0x44, 0x24, 4, 0xc7, 0, 7, 0, 0, 0, 0xc3][..]), // mov eax,[esp+4]; mov dword [eax],7; ret
    ] {
        let code = entry_fixture(&[0xc3], body);
        let why = compile(&code, cfg).err().unwrap();
        assert!(
            why.contains("stamp_card") && why.contains("writes memory"),
            "{why}"
        );
    }
}

#[test]
fn entry_preserves_callee_saved_registers() {
    for (opcode, name) in [(0xbb, "ebx"), (0xbd, "ebp"), (0xbe, "esi"), (0xbf, "edi")] {
        let code = entry_fixture(&[0xc3], &[opcode, 7, 0, 0, 0, 0x31, 0xc0, 0xc3]);
        let why = compile(&code, ENTRY_CONFIG).err().unwrap();
        assert!(
            why.contains("clobbers callee-saved registers") && why.contains(name),
            "{why}"
        );
    }
    // push ebx; mov ebx,7; mov eax,ebx; pop ebx; ret
    let code = entry_fixture(&[0xc3], &[0x53, 0xbb, 7, 0, 0, 0, 0x89, 0xd8, 0x5b, 0xc3]);
    assert!(compile(&code, ENTRY_CONFIG).is_ok());
}

#[test]
fn entry_cannot_read_an_undeclared_register_input() {
    // mov eax,esi; ret
    let code = entry_fixture(&[0xc3], &[0x89, 0xf0, 0xc3]);
    let why = compile(&code, ENTRY_CONFIG).err().unwrap();
    assert!(why.contains("inputs esi"), "{why}");
}

#[test]
fn entry_float_results_are_refused() {
    for kind in ["f32", "f64"] {
        let cfg = ENTRY_CONFIG.replace(r#"result = "u32""#, &format!(r#"result = "{kind}""#));
        let why = Externals::from_toml(&cfg).unwrap_err();
        assert!(
            why.contains("stamp_card@0x00401010") && why.contains("unsupported float result"),
            "{why}"
        );
    }
}

#[test]
fn entry_pointer_words_without_memory_effects_must_be_opaque() {
    let cfg = ENTRY_CONFIG.replace("[]", r#"["ptr"]"#);
    let why = Externals::from_toml(&cfg).unwrap_err();
    assert!(
        why.contains("stamp_card") && why.contains(r#"pointer_args = "opaque""#),
        "{why}"
    );
}

fn entry_tables(test: &str, config: &str) -> std::path::PathBuf {
    use std::fs;

    let dir = std::env::temp_dir().join(format!("oxidise-{test}-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    for (name, header) in [
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\n",
        ),
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\n",
        ),
    ] {
        fs::write(dir.join(name), header).unwrap();
    }
    fs::write(dir.join("externals.toml"), config).unwrap();
    dir
}

fn checked_entry(
    test: &str,
    config: &str,
    caller: &[u8],
    body: &[u8],
) -> oxidise::binary::clean::Export {
    let dir = entry_tables(test, config);
    let binding = Binding::load(&dir).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    clean(
        &pe(&entry_fixture(caller, body)),
        &[0x401000, 0x401010].into(),
        &Profile::default(),
        None,
        &Default::default(),
        Some(&binding),
    )
    .unwrap()
}

fn external_report(export: &oxidise::binary::clean::Export) -> &str {
    &export
        .extra
        .iter()
        .find(|(path, _)| path == "externals-check.tsv")
        .unwrap()
        .1
}

#[test]
fn entry_result_mismatch_blocks_a_caller_without_aborting_the_export() {
    // fld1; ret
    let export = checked_entry(
        "entry-result",
        ENTRY_CONFIG,
        &[0xe8, 11, 0, 0, 0, 0xc3],
        &[0xd9, 0xe8, 0xc3],
    );
    let report = external_report(&export);
    assert!(
        report.contains("00401010\tstamp_card\trefused\t"),
        "{report}"
    );
    assert!(report.contains("result eax+st0"), "{report}");
    let why = &export.refused[&0x401000];
    assert!(why.contains("stamp_card") && why.contains("st0"), "{why}");
}

#[test]
fn unverified_entry_cannot_be_called() {
    // aam 10; ret
    let export = checked_entry(
        "entry-unverified",
        ENTRY_CONFIG,
        &[0xe8, 11, 0, 0, 0, 0xc3],
        &[0xd4, 10, 0xc3],
    );
    let report = external_report(&export);
    assert!(
        report.contains("00401010\tstamp_card\tunverified\t"),
        "{report}"
    );
    let why = &export.refused[&0x401000];
    assert!(
        why.contains("stamp_card") && why.contains("unverified"),
        "{why}"
    );
}

#[test]
fn unused_arguments_and_scratch_edx_are_compatible() {
    let cfg = ENTRY_CONFIG.replace("[]", r#"["u32"]"#);
    let export = checked_entry(
        "entry-scratch",
        &cfg,
        &[0x6a, 7, 0xe8, 9, 0, 0, 0, 0x83, 0xc4, 4, 0xc3],
        &[0xba, 17, 0, 0, 0, 0x31, 0xc0, 0xc3],
    );
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert!(
        export
            .functions
            .iter()
            .any(|f| f.source.contains(".stamp_card("))
    );
    let report = external_report(&export);
    assert!(
        report.contains("stamp_card\tverified\t") && report.contains("writes caller-saved edx"),
        "{report}"
    );
    assert!(
        report.contains("declared 1 stack words") && report.contains("body uses 0 stack words"),
        "{report}"
    );
}

#[test]
fn entry_with_memory_effects_refuses_its_clean_caller_by_name() {
    let cfg = ENTRY_CONFIG
        .replace("none", "memory")
        .replace("[]", r#"["u32"]"#);
    let dir = entry_tables("entry-memory", &cfg);
    let code = entry_fixture(
        &[
            0x68, 0x80, 0x20, 0x40, 0, // push 402080h
            0xe8, 6, 0, 0, 0, // call stamp_card
            0x83, 0xc4, 4, 0xc3, // add esp,4; ret
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0xc7, 0, 7, 0, 0, 0, // mov dword [eax],7
            0xc3,
        ],
    );
    let binding = Binding::load(&dir).unwrap();
    let export = clean(
        &pe(&code),
        &[0x401000, 0x401010].into(),
        &Profile::default(),
        None,
        &Default::default(),
        Some(&binding),
    )
    .unwrap();
    assert!(export.functions.is_empty());
    let why = &export.refused[&0x401000];
    assert!(
        why.contains("memory effects") && why.contains("stamp_card"),
        "{why}"
    );
    assert!(!export.refused.contains_key(&0x401010));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn opaque_entry_arguments_reject_owned_addresses() {
    use std::{fs, io::Write};

    let cfg = ENTRY_CONFIG
        .replace("0x401010", "0x401050")
        .replace("[]", r#"["ptr"]"#)
        + "pointer_args = \"opaque\"\n";
    let dir = entry_tables("entry-opaque-addresses", &cfg);
    for (file, row) in [
        (
            "owners.tsv",
            "Ticket\tTicket\t4\tsample\tguest\ttest\tembedded\t\n",
        ),
        (
            "owners.tsv",
            "TicketRoot\tTicketRoot\t4\tsample\tguest\ttest\tglobal\t\n",
        ),
        ("fields.tsv", "Ticket\tvalue\t0\t4\tu32\t\ttest\t\t\n"),
        (
            "fields.tsv",
            "TicketRoot\tticket\t0\t4\tTicket\t\ttest\t\t\n",
        ),
        (
            "globals.tsv",
            "00402080\t4\tTicketRoot\tticket\tscalar\t\t\tTicket\ttest\n",
        ),
    ] {
        fs::OpenOptions::new()
            .append(true)
            .open(dir.join(file))
            .unwrap()
            .write_all(row.as_bytes())
            .unwrap();
    }
    fs::write(
        dir.join("params.tsv"),
        "entry\tinput\ttype\n00401000\tecx\tTicket\n",
    )
    .unwrap();
    let binding = Binding::load(&dir).unwrap();
    fs::remove_dir_all(dir).unwrap();
    let mut code = vec![0xcc; 0x50];
    code[..10].copy_from_slice(&[
        0x51, // push ecx
        0xe8, 0x4a, 0, 0, 0, // call stamp_card
        0x83, 0xc4, 4, 0xc3, // add esp,4; ret
    ]);
    code[0x18..0x29].copy_from_slice(&[
        0x55, 0x89, 0xe5, 0x83, 0xec, 4, // push ebp; mov ebp,esp; sub esp,4
        0x8d, 0x45, 0xfc, 0x50, // lea eax,[ebp-4]; push eax
        0xe8, 0x29, 0, 0, 0, // call stamp_card
        0xc9, 0xc3, // leave; ret
    ]);
    code[0x30..0x3e].copy_from_slice(&[
        0x68, 0x80, 0x20, 0x40, 0, // push 402080h
        0xe8, 0x16, 0, 0, 0, // call stamp_card
        0x83, 0xc4, 4, 0xc3,
    ]);
    code.extend_from_slice(&[0x8b, 0x44, 0x24, 4, 0xc3]); // mov eax,[esp+4]; ret
    let export = clean(
        &pe(&code),
        &[0x401000, 0x401018, 0x401030].into(),
        &Profile::default(),
        None,
        &Default::default(),
        Some(&binding),
    )
    .unwrap();
    assert!(export.functions.is_empty());
    for id in [0x401000, 0x401030] {
        let why = &export.refused[&id];
        assert!(
            why.contains("opaque argument") && why.contains("stamp_card"),
            "{why}"
        );
    }
    assert!(export.refused.contains_key(&0x401018));
}

#[test]
fn clean_calls_and_tail_jumps_use_declared_entries() {
    use std::{fs, process::Command};

    let dir = entry_tables(
        "entry-hooks",
        r#"
[[external]]
name = "take_ticket"
entry = 0x401040
library = "example.dll"
symbol = "TakeTicket"
abi = "fastcall"
effects = "none"
pointer_args = "opaque"
args = [
    "u32", "i32", "ptr", "u32", "u32", "u32", "u32", "u32",
    "u32", "u32", "u32", "u32", "u32", "u32", "u32",
]
result = "ptr"

[[external]]
name = "ring_bell"
entry = 0x401050
abi = "stdcall"
effects = "none"
args = ["u32"]
result = "u32"
"#,
    );
    let mut caller = vec![
        0xb9, 17, 0, 0, 0, // mov ecx,17
        0xba, 29, 0, 0, 0, // mov edx,29
    ];
    for word in (31..=43).rev() {
        caller.extend([0x6a, word]); // push argument
    }
    let displacement = 0x40 - (caller.len() as i32 + 5);
    caller.push(0xe8); // call take_ticket
    caller.extend(displacement.to_le_bytes());
    caller.extend([0x40, 0xc3]); // inc eax; ret
    let mut code = vec![0xcc; 0x80];
    code[..caller.len()].copy_from_slice(&caller);
    code[0x30..0x32].copy_from_slice(&[0xeb, 0x1e]); // jmp ring_bell
    code[0x40..0x4b].copy_from_slice(&[
        0x8b, 0x44, 0x24, 52, // mov eax,[esp+52]
        0x01, 0xc8, 0x01, 0xd0, // add eax,ecx; add eax,edx
        0xc2, 52, 0, // ret 52
    ]);
    code[0x50..0x57].copy_from_slice(&[0x8b, 0x44, 0x24, 4, 0xc2, 4, 0]); // mov eax,[esp+4]; ret 4
    let indirect = [
        0x55, 0x89, 0xe5, // push ebp; mov ebp,esp
        0x6a, 19, // push 19
        0xb8, 0x50, 0x10, 0x40, 0, // mov eax,401050h
        0xff, 0xd0, // call eax
        0xc9, 0xc3, // leave; ret
    ];
    code[0x60..0x60 + indirect.len()].copy_from_slice(&indirect);
    let binding = Binding::load(&dir).unwrap();
    let export = clean(
        &pe(&code),
        &[0x401000, 0x401030, 0x401040, 0x401050, 0x401060].into(),
        &Profile::default(),
        None,
        &Default::default(),
        Some(&binding),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert!(export.outside.is_empty(), "{:?}", export.outside);
    let report = &export
        .extra
        .iter()
        .find(|(path, _)| path == "externals-check.tsv")
        .unwrap()
        .1;
    assert!(
        report.contains("00401040\ttake_ticket\tverified\t"),
        "{report}"
    );
    assert!(
        report.contains("00401050\tring_bell\tverified\t"),
        "{report}"
    );
    let [caller, tail, indirect] = &export.functions[..] else {
        panic!("expected only the three callers");
    };
    assert_eq!((caller.entry, tail.entry), (0x401000, 0x401030));
    assert!(caller.source.contains(".take_ticket("), "{}", caller.source);
    assert!(tail.source.contains(".ring_bell("), "{}", tail.source);
    assert!(
        indirect.source.contains(".ring_bell("),
        "{}",
        indirect.source
    );
    for (path, text) in &export.extra {
        let out = dir.join(path);
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        fs::write(out, text).unwrap();
    }
    let main = "replay/src/main.rs";
    let mut source = fs::read_to_string(dir.join(main)).unwrap();
    source.push_str(
        r#"
#[test]
fn records_platform_calls() {
    let (mut original, mut typed) = (Mem::new(), Mem::new());
    let mut rng = Rng::new(vec![], 1);
    let verdict = case_00401000(&mut rng, &mut original, &mut typed);
    assert!(matches!(verdict, Verdict::Same), "{verdict:?}");
    let expected: Vec<_> = [17, 29].into_iter().chain(31..=43).chain([MADE])
        .map(|word| (IMPORTS, word)).collect();
    assert_eq!(original.calls, expected);
    CALLS.with(|c| assert_eq!(*c.borrow(), original.calls));

    let (mut original, mut typed) = (Mem::new(), Mem::new());
    let verdict = case_00401030(&mut rng, &mut original, &mut typed);
    assert!(matches!(verdict, Verdict::Same), "{verdict:?}");
    assert_eq!(original.calls.len(), 2);
    assert_eq!(original.calls[0].0, IMPORTS + 1);
    assert_eq!(original.calls[1], (IMPORTS + 1, MADE));
    CALLS.with(|c| assert_eq!(*c.borrow(), original.calls));

    let (mut original, mut typed) = (Mem::new(), Mem::new());
    let verdict = case_00401060(&mut rng, &mut original, &mut typed);
    assert!(matches!(verdict, Verdict::Same), "{verdict:?}");
    assert_eq!(original.calls, [(IMPORTS + 1, 19), (IMPORTS + 1, MADE)]);
    CALLS.with(|c| assert_eq!(*c.borrow(), original.calls));
}
"#,
    );
    fs::write(dir.join(main), source).unwrap();
    let rustc = |from: &str, to: &str, args: &[&str]| {
        let output = Command::new("rustc")
            .current_dir(&dir)
            .args(["--edition", "2024"])
            .args(args)
            .args([from, "-o", to])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    rustc(
        "replay/lifted/src/lib.rs",
        "liblifted.rlib",
        &["--crate-type", "rlib", "--crate-name", "lifted"],
    );
    rustc(
        main,
        "replay-test",
        &["--test", "--extern", "lifted=liblifted.rlib"],
    );
    let output = Command::new(dir.join("replay-test")).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn nested_imports_do_not_leak_a_volatile_result_to_the_caller() {
    // The local callee calls Query and returns. Its caller reads EDX.
    let code = [&[0xe8, 3, 0, 0, 0, 0x03, 0xc2, 0xc3][..], CALL, &[0xc3]].concat();
    let t = compile(&code, CONFIG).unwrap();
    assert!(t.graph.functions[&0x401008].calls_host);
    assert_eq!(
        t.skipped[&0x401000],
        "unavailable volatile register after external call"
    );
    let profile = Profile::from_toml("[target]\nresult = 'eax-edx'").unwrap();
    let t = translate_with_externals(&pe(&code), &profile, &Externals::from_toml(CONFIG).unwrap())
        .unwrap();
    assert_eq!(
        t.skipped[&0x401008],
        "unavailable EDX result after external call"
    );
}

#[test]
fn binary_defaults_to_a_project_and_keeps_stdout_explicit() {
    use std::{fs, process::Command};
    let dir = std::env::temp_dir().join(format!("oxidise-cli-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let code = [CALL, &[0x40, 0xc3]].concat();
    fs::write(dir.join("client.dll"), pe(&code)).unwrap();
    fs::write(dir.join("calls.toml"), CONFIG).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_oxidise"))
            .current_dir(&dir)
            .args([
                "binary",
                "client.dll",
                "--externals",
                "calls.toml",
                "--hooks",
            ])
            .args(args)
            .output()
            .unwrap()
    };
    let result = run(&[]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.stdout.is_empty());
    let root = dir.join("client-rust");
    for path in [
        "Cargo.toml",
        "src/lib.rs",
        "entries.tsv",
        "candidates.tsv",
        "boundaries.tsv",
        "controls.tsv",
        "profile.txt",
        "index.tsv",
    ] {
        assert!(root.join(path).is_file(), "{path}");
    }
    let runtime = fs::read_to_string(root.join("crates/runtime/src/lib.rs")).unwrap();
    assert!(runtime.contains("struct Hooks"));
    assert!(!run(&[]).status.success());
    assert!(!run(&["--stdout", "--out", "other"]).status.success());
    assert!(!dir.join("other").exists());
    let result = run(&["--stdout"]);
    assert!(result.status.success());
    assert_eq!(
        result.stdout,
        compile(&code, CONFIG)
            .unwrap()
            .source_with_hooks()
            .as_bytes()
    );
    assert!(run(&["--out", "other"]).status.success());
    assert!(dir.join("other/Cargo.toml").is_file());
    fs::write(dir.join("guest.dll"), pe(&[0xff, 0xd0, 0xc3])).unwrap();
    let guest = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_oxidise"))
            .current_dir(&dir)
            .args(["binary", "guest.dll", "--hooks"])
            .args(args)
            .output()
            .unwrap()
    };
    assert!(!guest(&[]).status.success());
    let result = guest(&["--bridge-calls"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let runtime = fs::read_to_string(dir.join("guest-rust/crates/runtime/src/lib.rs")).unwrap();
    assert!(runtime.contains("pub fn bind_guest"));
    assert!(runtime.contains("impl<M: Memory, L: std::io::Write> WordHost for Hooks"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn declared_import_requirement_propagates_through_linked_callers() {
    let code = [&[0xe8, 1, 0, 0, 0, 0xc3][..], CALL, &[0xc3]].concat();
    let t = compile(&code, CONFIG).unwrap();
    assert!(t.report().contains("00401000\texternal\t"));
    assert!(t.report().contains("00401006\texternal\t"));
    assert!(t.coverage_report().contains("image\t2\t0\t0\t0\t2\n"));
}

#[test]
fn guest_and_typed_calls_share_memory_but_not_bindings() {
    // Call through EAX, then call a declared import via its IAT slot.
    let code = [&[0xff, 0xd0][..], CALL, &[0x40, 0xc3]].concat();
    let mut profile = Profile::default();
    profile.analysis.bridge_calls = true;
    let t = translate_with_externals(&pe(&code), &profile, &Externals::from_toml(CONFIG).unwrap())
        .unwrap();
    let entry = &t.graph.functions[&0x401000];
    assert!(entry.calls_word_host);
    let check = r#"
fn main() {
    let mut h = Hooks::with_log(Ram::default(), Vec::new());
    // Use the same number for the guest target and the import slot.
    let run = |h: &mut Hooks<Ram, Vec<u8>>| GUEST(0x402050, 0, 0, 0, 100, 0, 0, 0, h);
    h.on_query.bind(|mem, (GuestPtr(ptr), delta)| Ok(mem.read(ptr, 4)? as i32 + delta));
    assert!(matches!(run(&mut h), Err(HookError::MissingGuest(_))));
    h.bind_guest(0x402050, 0, |mem, call| {
        assert_eq!(call.site, Some(0x401000));
        mem.write(32, 4, 17)?;
        Ok(call.returning(0))
    });
    assert_eq!(run(&mut h), Ok(17));
    h.on_query.unbind();
    assert_eq!(run(&mut h), Err(HookError::Missing("test.dll!Query")));
}
"#
    .replace("GUEST", &entry.symbol);
    let source = t.source_with_hooks() + include_str!("../examples/hooks/ram.rs") + &check;
    common::compile_and_run("mixed-hooks", &source);
}

#[test]
fn reload_validates_both_namespaces_before_replacing_either() {
    let config = format!(
        r#"{CONFIG}
[[external]]
name = "next"
slot = 0x402080
abi = "cdecl"
args = []
result = "ptr"

[[external]]
name = "count"
slot = 0x402084
abi = "cdecl"
args = []
result = "u32"
"#
    );
    let t = compile(&[CALL, &[0xc3]].concat(), &config).unwrap();
    let check = r##"
fn main() {
    let mut h = Hooks::with_log(Ram::default(), Vec::new());
    let query = |h: &mut Hooks<Ram, Vec<u8>>| h.dispatch(Transfer::Call, 0x402050, &[32, 1]);
    // Same address, distinct namespaces. A guest fallback changes only EAX.
    h.memory.write(100, 4, 9).unwrap();
    let args = [1, 2, 3, 4, 100, 6, 7, 8, 9, 4];
    let guest = |h: &mut Hooks<Ram, Vec<u8>>| h.dispatch_words::<7>(0x402050, &args);
    h.reload_fallbacks("# offline\r\n import query -1  # signed\n\nimport next 0xffffffff\nimport count 42\nguest 0x402050 4 0xff").unwrap();
    assert_eq!(query(&mut h), Ok(u32::MAX));
    assert_eq!(h.dispatch(Transfer::Call, 0x402080, &[]), Ok(u32::MAX));
    assert_eq!(h.dispatch(Transfer::Call, 0x402084, &[]), Ok(42));
    assert_eq!(guest(&mut h), Ok([255, 2, 3, 4, 6, 7, 8]));
    let log = std::str::from_utf8(&h.log).unwrap();
    assert!(log.contains("missing test.dll!Query args=[00000020, 00000001]"));
    assert!(log.contains("fallback guest 0x00402050 args=[00000001, 00000002"));

    for bad in [
        "import missing 0", "import query 3", "import next -1", "import count 4294967296",
        "guest 2 4 -1", "guest 2 65536 0", "guest 2 -1 0", "guest 0x100000000 4 0",
        "guest 0x1 8 0", "guest 1 4", "import next 0x+1", "import next 0 extra", "something else",
    ] {
        let err = h.reload_fallbacks(&format!("import query 10\nguest 1 4 0\n{bad}")).unwrap_err();
        assert!(err.starts_with("line 3:"), "{err}");
        assert_eq!(query(&mut h), Ok(u32::MAX));
        assert_eq!(guest(&mut h), Ok([255, 2, 3, 4, 6, 7, 8]));
    }
    for bad in ["2147483648", "-2147483649", "foo"] {
        assert!(h.reload_fallbacks(&format!("import query {bad}")).is_err());
    }

    h.on_query.fallback = Some(6);
    h.fallback_guest(0x402050, 4, 7);
    h.reload_fallbacks("import query 8\nguest 0x402050 4 9").unwrap();
    assert_eq!(query(&mut h), Ok(6));
    assert_eq!(guest(&mut h).unwrap()[0], 7);
    assert!(matches!(h.dispatch(Transfer::Call, 0x402080, &[]), Err(HookError::Missing(_))));
    h.on_query.bind(|_, _| Err(22));
    h.bind_guest(0x402050, 4, |_, _| Err(23));
    h.reload_fallbacks("import query 10\nguest 0x402050 4 11").unwrap();
    assert_eq!(query(&mut h), Err(HookError::Host(22)));
    assert_eq!(guest(&mut h), Err(HookError::Host(23)));
    h.on_query.unbind();
    h.on_query.fallback = None;
    h.unbind_guest(0x402050);
    assert_eq!(query(&mut h), Ok(10));
    assert_eq!(guest(&mut h).unwrap()[0], 11);

    h.reload_fallbacks("guest 0x402050 0 42").unwrap();
    assert!(matches!(query(&mut h), Err(HookError::Missing(_))));
    assert_eq!(guest(&mut h), Err(HookError::CleanupMismatch { target: 0x402050, expected: 4, actual: 0 }));
    h.reload_fallbacks("").unwrap();
    assert!(matches!(guest(&mut h), Err(HookError::MissingGuest(_))));
}
"##;
    let source = t.source_with_hooks() + include_str!("../examples/hooks/ram.rs") + check;
    common::compile_and_run("reload-hooks", &source);
}

#[test]
fn stubs_cli_preserves_import_evidence_without_assuming_a_signature() {
    use std::{fs, process::Command};
    let dir = std::env::temp_dir().join(format!("oxidise-stubs-cli-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let code = [&CALL[4..], &[0xc3]].concat();
    let run = |name: &str, extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_oxidise"))
            .current_dir(&dir)
            .args(["binary", name, "--stubs"])
            .args(extra)
            .output()
            .unwrap()
    };
    fs::write(dir.join("app.exe"), pe(&code)).unwrap();
    assert!(!run("app.exe", &["--stdout"]).status.success());
    let export = run("app.exe", &[]);
    assert!(
        export.status.success(),
        "{}",
        String::from_utf8_lossy(&export.stderr)
    );
    let index = fs::read_to_string(dir.join("app-rust/stubs.tsv")).unwrap();
    assert_eq!(index.lines().count(), 2);
    assert!(
        index.contains(
            "site_00401000_pop0\tsite\t00401000\t00402050\tTest.DLL!Query\t0\tzero\t00401000\t"
        ),
        "{index}"
    );
    let mut dirty = pe(&code);
    dirty[0x372] = b'\n';
    fs::write(dir.join("other.exe"), dirty).unwrap();
    assert!(run("other.exe", &[]).status.success());
    let index = fs::read_to_string(dir.join("other-rust/stubs.tsv")).unwrap();
    assert_eq!(index.lines().count(), 2);
    assert!(index.contains(r"Test.DLL!\nuery"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn exported_stubs_are_live_and_keep_runtime_checks() {
    use std::{fs, process::Command};
    // Two calls to the same unsupported body, a register call, then a typed import.
    let mut code = [
        &[0xe8, 27, 0, 0, 0, 0xe8, 22, 0, 0, 0, 0xff, 0xd0][..],
        CALL,
        &[0x40, 0xc3],
    ]
    .concat();
    code.resize(32, 0xcc);
    code.extend_from_slice(&[0x0f, 0x33, 0xc3]); // rdpmc, ret
    let mut profile = Profile::default();
    profile.analysis.bridge_calls = true;
    let t = translate_with_externals(&pe(&code), &profile, &Externals::from_toml(CONFIG).unwrap())
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-live-stubs-{}", std::process::id()));
    t.write_project(&dir, true).unwrap();
    let index = fs::read_to_string(dir.join("stubs.tsv")).unwrap();
    assert!(dir.join("STUBS.md").is_file());
    assert_eq!(index.lines().count(), 4, "{index}");
    let file = |id: &str| {
        let row = index.lines().find(|r| r.starts_with(id)).unwrap();
        let fields = row.split('\t').collect::<Vec<_>>();
        assert_eq!(fields[7], "00401000");
        dir.join(fields[8])
    };
    assert!(index.contains("test.dll!Query\t8\tdeclared stdcall"));
    let entry = &t.graph.functions[&0x401000].symbol;
    let run = |checks: &str| {
        let src = format!(
            "use oxidised::*;\n{}\nfn main() {{\n    let mut h = Hooks::with_log(Ram::default(), Vec::new());\n    let run = |h: &mut Hooks<Ram, Vec<u8>>| {entry}(1,2,3,4,100,6,7,8,h);\n{checks}\n}}",
            include_str!("../examples/hooks/ram.rs")
        );
        fs::write(dir.join("src/main.rs"), src).unwrap();
        let out = Command::new(env!("CARGO"))
            .args(["run", "--offline", "--quiet"])
            .env("CARGO_TARGET_DIR", dir.join("target"))
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run(r#"
        assert!(matches!(run(&mut h), Err(HookError::MissingGuest(c)) if c.target == 0x401020 && c.site.is_none()));
        h.bind_guest(0x401020, 0, |_, c| Ok(c.returning(0x1234)));
        assert!(matches!(run(&mut h), Err(HookError::MissingGuest(c)) if c.site == Some(0x40100a)));
        h.bind_guest(0x1234, 0, |_, c| Ok(c.returning(0)));
        assert_eq!(run(&mut h), Err(HookError::Missing("test.dll!Query")));
    "#);
    let implement = |id, body| {
        let path = file(id);
        let source = fs::read_to_string(&path).unwrap();
        fs::write(path, source.replacen("Ok(None)", body, 1)).unwrap();
    };
    implement("direct_00401020", "Ok(Some(_call.returning(0x1234)))");
    implement(
        "site_0040100a_pop0",
        r#"
        if _call.target != 0x1234 { return Ok(None); }
        _memory.write(32, 4, 17)?;
        Ok(Some(_call.returning(0)))"#,
    );
    implement(
        "import_00402050",
        "Ok(Some(_memory.read(_args.0.0, 4)? as i32 + _args.1))",
    );
    run(r#"
        assert_eq!(run(&mut h), Ok(17));
        h.on_query.fallback = Some(8);
        assert_eq!(run(&mut h), Ok(9));
        h.bind_guest(0x401020, 0, |_, c| Ok(c.returning(0x4567)));
        assert!(matches!(run(&mut h), Err(HookError::MissingGuest(c)) if c.target == 0x4567));
        h.unbind_guest(0x401020);
        assert_eq!(run(&mut h), Ok(9));
    "#);
    let path = file("direct_00401020");
    let source = fs::read_to_string(&path)
        .unwrap()
        .replace("Ok(Some(", "_memory.write(_call.esp, 4, 0)?; Ok(Some(");
    fs::write(path, source).unwrap();
    run("assert!(matches!(run(&mut h), Err(HookError::Target(_))));");
    fs::remove_dir_all(dir).unwrap();
}
