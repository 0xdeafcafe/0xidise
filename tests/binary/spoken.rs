use super::*;
use oxidise::binary::spoken::Verdict;
use oxidise::binary::{Profile, translate_with_profile};

/// Export one function, change its text, and compare it with the lifted form.
fn replayed(name: &str, code: &[u8], edit: impl Fn(&str) -> String) -> (Verdict, String) {
    replayed_with(name, code, edit, &[])
}

/// `more` holds files to add to the export.
fn replayed_with(
    name: &str,
    code: &[u8],
    edit: impl Fn(&str) -> String,
    more: &[(&str, &str)],
) -> (Verdict, String) {
    let bytes = caller(code, &[0xc3]);
    let config = "[analysis]\nblock_loops=true\nstructural_recovery=true\nreplay_text=true";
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
    let report = t.replay_text(&bytes, &dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    (report.verdicts[&0x1000].clone(), new)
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
    let edit = |text: &str| {
        let start = text.find("pub fn ").unwrap();
        let end = start + text[start..].find("\n}").unwrap() + 2;
        format!("{}{body}{}", &text[..start], &text[end..])
    };
    // inc eax; ret
    let (verdict, text) = replayed_with("imported", &[0x40, 0xc3], edit, &more);
    assert_eq!(verdict, Verdict::Equal, "{text}");
}
