use super::*;
use oxidise::binary::spoken::{Choice, Report, Verdict};
use oxidise::binary::{Profile, translate_with_profile};

/// Export one function, change its text, and compare it with the lifted form.
fn replayed(name: &str, code: &[u8], edit: impl Fn(&str) -> String) -> (Verdict, String) {
    let (report, text) = report(name, code, edit);
    (report.verdicts[&0x1000].clone(), text)
}

fn report(name: &str, code: &[u8], edit: impl Fn(&str) -> String) -> (Report, String) {
    report_with(name, code, edit, &[])
}

/// `more` holds files to add to the export.
fn report_with(
    name: &str,
    code: &[u8],
    edit: impl Fn(&str) -> String,
    more: &[(&str, &str)],
) -> (Report, String) {
    let bytes = caller(code, &[0xc3]);
    let config = "[analysis]\nblock_loops=true\nbridge_calls=true\nstructural_recovery=true\nreplay_text=true";
    let profile = Profile::from_toml(config).unwrap();
    let t = translate_with_profile(&bytes, &profile).unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-text-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    t.write_project(&dir, false).unwrap();
    let index = std::fs::read_to_string(dir.join("index.tsv")).unwrap();
    let row = index.lines().find(|l| l.starts_with("00001000")).unwrap();
    let file = dir.join(row.split('\t').nth(3).unwrap());
    let text = std::fs::read_to_string(&file).unwrap();
    let new = edit(&text);
    std::fs::write(&file, &new).unwrap();
    for (path, text) in more {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let choice = Choice {
        only: None,
        callees: true,
        machine_code: true,
    };
    let report = t.replay_text(&bytes, &dir, &choice).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    // The machine code runs only once the text agreed.
    if report.verdicts[&0x1000] == Verdict::Equal {
        assert_eq!(report.machine[&0x1000].different, None);
    }
    (report, new)
}

/// row: mov ecx,ebx; rep movsb; dec edx; jnz row; mov eax,edi; ret
const ROWS: [u8; 10] = [0x89, 0xd9, 0xf3, 0xa4, 0x4a, 0x75, 0xf9, 0x89, 0xf8, 0xc3];

#[test]
fn exported_text_runs_like_the_lifted_function() {
    let (verdict, text) = replayed("equal", &ROWS, str::to_owned);
    assert_eq!(verdict, Verdict::Equal, "{text}");
}

#[test]
fn a_changed_text_differs() {
    let edits = [
        ("wrapping_add(1)", "wrapping_add(2)"),
        ("wrapping_sub(1)", "wrapping_add(1)"),
        ("== 0u32", "!= 0u32"),
        ("!= 0u32", "== 0u32"),
        ("break", "continue"),
    ];
    let mut tried = 0;
    for (n, (old, new)) in edits.into_iter().enumerate() {
        let applied = std::cell::Cell::new(false);
        let (verdict, text) = replayed(&format!("edit{n}"), &ROWS, |s| {
            applied.set(s.contains(old));
            s.replacen(old, new, 1)
        });
        if !applied.get() {
            continue;
        }
        tried += 1;
        let caught = !matches!(verdict, Verdict::Equal);
        assert!(caught, "{old} -> {new}: {verdict:?}\n{text}");
    }
    assert!(tried >= 2);
}

#[test]
fn a_jump_leaves_the_loop_that_the_compiler_would_choose() {
    // Both compile. Only the name tells which loop the text leaves.
    let body = |jump: &str| {
        format!(
            "pub fn sub_00001000<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
    'rows: loop {{
        loop {{
            let byte = memory.read(eax, 1)? as u8;
            if byte != 0u8 {{
                {jump};
            }}
            return Ok(1u32);
        }}
        return Ok(2u32);
    }}
    Ok(0u32)
}}"
        )
    };
    // cmp byte [eax],0; je +6; mov eax,0; ret; mov eax,1; ret
    let code = [
        0x80, 0x38, 0, 0x74, 6, 0xb8, 0, 0, 0, 0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3,
    ];
    let edit = |jump: &'static str| {
        move |text: &str| {
            let start = text.find("pub fn ").unwrap();
            let end = start + text[start..].find("\n}").unwrap() + 2;
            format!("{}{}{}", &text[..start], body(jump), &text[end..])
        }
    };
    let (verdict, text) = replayed("named", &code, edit("break 'rows"));
    assert_eq!(verdict, Verdict::Equal, "{text}");
    let (verdict, text) = replayed("plain", &code, edit("break"));
    assert!(
        matches!(verdict, Verdict::Different(_)),
        "{verdict:?}\n{text}"
    );
}

#[test]
fn code_outside_the_language_of_exports_is_not_guessed_at() {
    let edit = |s: &str| s.replacen("wrapping_add", "strange_add", 1);
    let (verdict, text) = replayed("strange", &ROWS, edit);
    assert!(
        matches!(verdict, Verdict::NotRunnable(_)),
        "{verdict:?}\n{text}"
    );
}

fn covered(name: &str, code: &[u8]) -> (Verdict, usize, usize) {
    let (report, _) = report(name, code, str::to_owned);
    let (blocks, entered) = report.blocks[&0x1000];
    (report.verdicts[&0x1000].clone(), blocks, entered)
}

#[test]
fn inputs_are_found_for_a_tag_no_made_up_word_matches() {
    // cmp dword [eax],0x1234567; jne end; mov edx,[ecx+4]; lea edx,[edx*4+3];
    // cmp edx,0x5a7; jne end; mov byte [ebx],1; end: ret
    let code = [
        0x81, 0x38, 0x67, 0x45, 0x23, 0x01, 0x75, 0x15, 0x8b, 0x51, 0x04, 0x8d, 0x14, 0x95, 3, 0,
        0, 0, 0x81, 0xfa, 0xa7, 0x05, 0, 0, 0x75, 0x03, 0xc6, 0x03, 0x01, 0xc3,
    ];
    let (verdict, blocks, entered) = covered("tag", &code);
    assert_eq!(verdict, Verdict::Equal);
    assert_eq!(entered, blocks);
}

/// mov eax,[ecx]; sub eax,1000; cmp eax,20; ja end;
/// movzx eax,byte [eax+0x1040]; cmp al,`wanted`; jne end; mov byte [edx],1
/// end: ret. The table holds 0, and 0x5a once.
fn looks_up(wanted: u8) -> Vec<u8> {
    let mut code = vec![
        0x8b, 0x01, 0x2d, 0xe8, 0x03, 0, 0, 0x83, 0xf8, 20, 0x77, 14, 0x0f, 0xb6, 0x80, 0x40, 0x10,
        0, 0, 0x3c, wanted, 0x75, 3, 0xc6, 0x02, 0x01, 0xc3,
    ];
    code.resize(0x40, 0xc3);
    code.extend([0; 21]);
    code[0x40 + 11] = 0x5a;
    code
}

#[test]
fn inputs_are_found_through_a_constant_table() {
    let (verdict, blocks, entered) = covered("table", &looks_up(0x5a));
    assert_eq!(verdict, Verdict::Equal);
    assert_eq!(entered, blocks);
}

#[test]
fn a_block_for_a_value_the_table_does_not_hold_is_dead() {
    let (report, text) = report("absent", &looks_up(7), str::to_owned);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    let (blocks, entered) = report.blocks[&0x1000];
    assert_eq!((report.dead[&0x1000], entered), (1, blocks - 1), "{text}");
}

#[test]
fn a_loop_with_one_way_out_comes_to_an_end() {
    // l: add eax,4; cmp dword [eax],0x7654321; jne l; ret
    let code = [
        0x83, 0xc0, 0x04, 0x81, 0x38, 0x21, 0x43, 0x65, 0x07, 0x75, 0xf5, 0xc3,
    ];
    let (verdict, blocks, entered) = covered("exit", &code);
    assert_eq!(verdict, Verdict::Equal);
    assert_eq!(entered, blocks);
}

/// The text with its only function replaced.
fn with_body(text: &str, body: &str) -> String {
    let start = text.find("pub fn ").unwrap();
    let end = start + text[start..].find("\n}").unwrap() + 2;
    format!("{}{body}{}", &text[..start], &text[end..])
}

#[test]
fn a_branch_that_contradicts_the_one_around_it_counts_as_dead() {
    let body = |inner: &str| {
        format!(
            "pub fn sub_00001000<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {{
    let tag = memory.read(eax, 1)? as u8;
    match tag {{
        68u8 => {{
            if tag == {inner} {{
                return Ok(7u32);
            }}
            Ok(0u32)
        }}
        _ => Ok(1u32),
    }}
}}"
        )
    };
    // cmp byte [eax],68; mov eax,1; jne +2; xor eax,eax; ret
    let code = [0x80, 0x38, 68, 0xb8, 1, 0, 0, 0, 0x75, 2, 0x31, 0xc0, 0xc3];
    let edit = |text: &str| with_body(text, &body("84u8"));
    let (report, text) = report("dead", &code, edit);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    let (blocks, entered) = report.blocks[&0x1000];
    assert_eq!((report.dead[&0x1000], entered), (1, blocks - 1));
}

#[test]
fn a_name_that_moves_on_says_nothing_about_where_it_began() {
    let body =
        "pub fn sub_00001000<E>(eax: u32, memory: &mut impl Memory<Error = E>) -> Result<u32, E> {
    let mut word = eax.wrapping_add(4u32);
    word = memory.read(eax, 4)?;
    if word == 5u32 {
        if eax == 0x9000_u32 {
            return Ok(7u32);
        }
        return Ok(8u32);
    }
    Ok(0u32)
}";
    // cmp dword [eax],5; jne z; cmp eax,0x9000; jne e; mov eax,7; ret;
    // e: mov eax,8; ret; z: xor eax,eax; ret
    let code = [
        0x83, 0x38, 5, 0x75, 0x13, 0x3d, 0, 0x90, 0, 0, 0x75, 6, 0xb8, 7, 0, 0, 0, 0xc3, 0xb8, 8,
        0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ];
    let (report, text) = report("moves", &code, |text| with_body(text, body));
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    let (blocks, entered) = report.blocks[&0x1000];
    assert_eq!((report.dead[&0x1000], entered), (0, blocks));
}

#[test]
fn an_imported_type_is_the_one_of_its_crate() {
    // The comment names a type that this crate does not have.
    let body = "use ::ox_devices::handles::Device;

/// `unsigned long __stdcall next(struct Device *)`
pub fn sub_00001000(eax: u32) -> u32 {
    let device = Device(eax);
    device.next()
}";
    let device = |by: u32| {
        format!(
            "pub struct Device(pub u32);

impl Device {{
    pub fn next(self) -> u32 {{
        self.0.wrapping_add({by}u32)
    }}
}}
"
        )
    };
    let (right, wrong) = (device(1), device(2));
    let more = [
        ("crates/devices/src/handles.rs", right.as_str()),
        ("crates/another/src/handles.rs", wrong.as_str()),
    ];
    // inc eax; ret
    let edit = |text: &str| with_body(text, body);
    let (report, text) = report_with("imported", &[0x40, 0xc3], edit, &more);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
}

#[test]
fn a_function_that_always_writes_over_constants_is_still_compared() {
    // mov byte [0x1040],5; mov eax,[ecx]; ret
    let code = [0xc6, 0x05, 0x40, 0x10, 0, 0, 5, 0x8b, 0x01, 0xc3];
    let (report, text) = report("constants", &code, str::to_owned);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    // No real input does that, so it says nothing about the machine code.
    let machine = &report.machine[&0x1000];
    assert_eq!((machine.equal, machine.undecided.len()), (0, 1));
}

#[test]
fn a_function_that_loses_only_lanes_is_not_equal() {
    let row = |only_lanes| {
        let mut report = Report::default();
        let result = oxidise::binary::spoken::Original {
            equal: 3,
            different: Some("input 4: xmm0_1: code 1 / lifted 0".into()),
            lanes: 2,
            only_lanes,
            ..Default::default()
        };
        report.machine.insert(0x1000, result);
        report.machine_tsv().lines().nth(1).unwrap().to_owned()
    };
    let rest = "3\t2\t0\t\tinput 4: xmm0_1: code 1 / lifted 0";
    assert_eq!(row(true), format!("00001000\tlanes\t{rest}"));
    assert_eq!(row(false), format!("00001000\tdifferent\t{rest}"));
}

#[test]
fn blocks_before_a_write_over_constants_are_searched_and_counted() {
    // cmp ecx,12345678h; jne done; cmp edx,9abcdefh; jne done; inc eax;
    // done: mov byte [1040h],5; test eax,eax; jz end; mov [ecx],eax; end: ret
    let mut code = vec![0x81, 0xf9, 0x78, 0x56, 0x34, 0x12, 0x75, 0x09];
    code.extend([0x81, 0xfa, 0xef, 0xcd, 0xab, 0x09, 0x75, 0x01]);
    code.extend([0x40, 0xc6, 0x05, 0x40, 0x10, 0, 0, 5]);
    let (verdict, blocks, entered) = covered("before", &[&code[..], &[0xc3]].concat());
    assert_eq!((verdict, entered), (Verdict::Equal, blocks));
    // What follows the write says nothing.
    code.extend([0x85, 0xc0, 0x74, 0x02, 0x89, 0x01, 0xc3]);
    let (report, text) = report("after", &code, str::to_owned);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    let (blocks, entered) = report.blocks[&0x1000];
    assert!(entered < blocks, "{entered} of {blocks}\n{text}");
}

#[test]
fn a_search_leads_a_pointer_away_from_constants() {
    // cmp ecx,1040h; ja store; mov ecx,1040h; store: mov byte [ecx],5; ret
    let mut code = vec![0x81, 0xf9, 0x40, 0x10, 0, 0, 0x77, 0x05];
    code.extend([0xb9, 0x40, 0x10, 0, 0, 0xc6, 0x01, 5, 0xc3]);
    let (report, text) = report("steer", &code, str::to_owned);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    assert!(report.machine[&0x1000].equal > 0);
}

#[test]
fn a_block_that_the_lifted_code_leaves_to_the_host_is_undecided() {
    // int3; call ecx; ret
    let (report, text) = report("within", &[0xcc, 0xff, 0xd1, 0xc3], str::to_owned);
    assert_eq!(report.verdicts[&0x1000], Verdict::Equal, "{text}");
    let machine = &report.machine[&0x1000];
    assert_eq!(machine.equal, 0, "{text}");
    let why = "ends in code without a lifted form";
    assert!(machine.undecided.contains_key(why), "{machine:?}\n{text}");
}
