//! Functions that only compute, exported as ordinary Rust.
use oxidise::binary::Profile;
use oxidise::binary::clean::{Binding, Export, clean};
use oxidise::binary::oracle::{Options, Verdict, replay};
use oxidise::signatures::Table;
use std::collections::BTreeMap;

/// An ELF32 with code at 0x1000.
fn image(code: &[(usize, &[u8])]) -> Vec<u8> {
    let mut image = vec![0u8; 0x300];
    image[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    let header = [
        (16, 0x0003_0002),
        (20, 1),
        (24, 0x1000),
        (28, 52),
        (40, 0x0020_0034),
        (44, 1),
    ];
    let segment = [1, 0x100, 0x1000, 0x1000, 0x200, 0x200, 5, 4u32];
    let segment = segment.iter().enumerate().map(|(i, &w)| (52 + 4 * i, w));
    for (at, word) in header.into_iter().chain(segment) {
        image[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    image[0x100..].fill(0xc3);
    for (at, bytes) in code {
        image[0x100 + at..0x100 + at + bytes.len()].copy_from_slice(bytes);
    }
    image
}

fn with_data(mut image: Vec<u8>, words: &[u32]) -> Vec<u8> {
    let offset = image.len() as u32;
    let size = words.len() as u32 * 4;
    let data = [1, offset, 0x3000, 0x3000, size, size, 4, 4];
    image[44..46].copy_from_slice(&2u16.to_le_bytes());
    for (n, word) in data.into_iter().enumerate() {
        let at = 84 + 4 * n;
        image[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    image.extend(words.iter().flat_map(|word| word.to_le_bytes()));
    image
}

/// Give an internal fixture a caller that only uses its primary result.
fn with_caller(mut image: Vec<u8>, target: u32, stack_words: usize) -> Vec<u8> {
    let entry = 0x11e0u32;
    let mut code = [0x6a, 0].repeat(stack_words); // push 0
    let next = entry + code.len() as u32 + 5;
    code.push(0xe8);
    code.extend_from_slice(&target.wrapping_sub(next).to_le_bytes());
    code.extend_from_slice(CLEAR_SCRATCH);
    code.extend_from_slice(&[0x0f, 0x57, 0xc0, 0xc3]); // xorps xmm0,xmm0; ret
    image[0x2e0..0x2e0 + code.len()].copy_from_slice(&code);
    image[24..28].copy_from_slice(&entry.to_le_bytes());
    image
}

// add(a, b) through a local and a frame pointer. ret 8
const ADD: &[u8] = &[
    0x55, // push ebp
    0x8b, 0xec, // mov ebp,esp
    0x51, // push ecx
    0x8b, 0x45, 8, // mov eax,[ebp+8]
    0x89, 0x45, 0xfc, // mov [ebp-4],eax
    0x8b, 0x4d, 12, // mov ecx,[ebp+12]
    0x03, 0x4d, 0xfc, // add ecx,[ebp-4]
    0x8b, 0xc1, // mov eax,ecx
    0xc9, // leave
    0xc2, 8, 0, // ret 8
];
// add_five(a) = add(a, 5), at 0x1020
const ADD_FIVE: &[u8] = &[
    0x6a, 5, // push 5
    0xff, 0x74, 0x24, 8, // push [esp+8]
    0xe8, 0xd5, 0xff, 0xff, 0xff, // call 1000
    0xc2, 4, 0, // ret 4
];
// Reads a global, at 0x1040.
const GLOBAL: &[u8] = &[0xa1, 0, 0x10, 0, 0, 0xc3];
// Passes the address of a local, at 0x1060, to a writer at 0x1080.
const ESCAPES: &[u8] = &[
    0x51, // push ecx
    0x8d, 0x04, 0x24, // lea eax,[esp]
    0x50, // push eax
    0xe8, 0x16, 0, 0, 0,    // call 1080
    0x58, // pop eax
    0xc3,
];
const WRITER: &[u8] = &[
    0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
    0xc7, 0, 7, 0, 0, 0, // mov dword [eax],7
    0x33, 0xc0, // xor eax,eax
    0xc2, 4, 0, // ret 4
];

const SYMBOLS: &str = "entry\tmodule\tmangled\tsignature
00001000\tmaths\t?add@@YGHHH@Z\tint __stdcall add(int, int)
00001020\tscore\t?add_five@@YGFF@Z\tshort __stdcall add_five(short)
";

fn export(symbols: bool) -> (Vec<u8>, Export) {
    let image = with_caller(
        image(&[
            (0, ADD),
            (0x20, ADD_FIVE),
            (0x40, GLOBAL),
            (0x60, ESCAPES),
            (0x80, WRITER),
        ]),
        0x1020,
        1,
    );
    let entries = [0x1000, 0x1020, 0x1040, 0x1060].into();
    let table = symbols.then(|| Table::from_tsv(SYMBOLS).unwrap());
    let export = clean(&image, &entries, &profile(), table, &BTreeMap::new(), None).unwrap();
    (image, export)
}

fn profile() -> Profile {
    let mut profile = Profile::default();
    profile.analysis.bridge_calls = true;
    profile
}

#[test]
fn frames_registers_and_words_become_typed_parameters() {
    let (_, export) = export(true);
    let [add, five] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    assert!(add.signature.starts_with("fn add("), "{}", add.signature);
    assert!(add.signature.ends_with("i32) -> i32"), "{}", add.signature);
    assert_eq!(
        (&*add.file, &*five.file),
        ("maths/add.rs", "score/add_five.rs")
    );
    assert!(
        five.signature.ends_with("i16) -> i16"),
        "{}",
        five.signature
    );
    assert!(
        five.source.contains("use crate::maths::add;"),
        "{}",
        five.source
    );
    for f in &export.functions {
        assert!(f.adapter.is_none());
        for word in ["stack", "memory", "esp", "ebp", "Result", "ox_runtime"] {
            assert!(!f.source.contains(word), "{word} in {}", f.source);
        }
    }
}

#[test]
fn anything_that_needs_memory_is_refused() {
    let (_, export) = export(true);
    assert_eq!(
        export.refused.keys().copied().collect::<Vec<_>>(),
        [0x1040, 0x1060, 0x1080]
    );
    assert_eq!(export.refused[&0x1040], "reads or writes memory");
}

#[test]
fn exported_functions_replay_equal_with_and_without_symbols() {
    for symbols in [true, false] {
        let (image, export) = export(symbols);
        let name = format!("oxidise-clean-{symbols}-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        let mut library = String::new();
        for f in &export.functions {
            let (module, name) = f.file.trim_end_matches(".rs").split_once('/').unwrap();
            std::fs::create_dir_all(root.join(module)).unwrap();
            std::fs::write(root.join(&f.file), &f.source).unwrap();
            let path = root.join(module).join("mod.rs");
            let old = std::fs::read_to_string(&path).unwrap_or_default();
            std::fs::write(
                &path,
                format!("{old}mod {name};\npub use {name}::{name};\n"),
            )
            .unwrap();
            if old.is_empty() {
                library += &format!("pub mod {module};\n");
            }
        }
        std::fs::write(root.join("lib.rs"), library).unwrap();
        assert_eq!(export.functions.len(), 2);
        for f in &export.functions {
            let bind = f.adapter.as_ref().map(|text| {
                let path = root.join("bind.txt");
                std::fs::write(&path, text).unwrap();
                path
            });
            assert_eq!(bind.is_none(), symbols);
            let options = Options {
                entry: f.entry,
                profile: profile(),
                signatures: symbols.then(|| Table::from_tsv(SYMBOLS).unwrap()),
                function: None,
                bind,
                root: Some(root.clone()),
                cases: 64,
                inputs: None,
            };
            let report = replay(&image, &root.join(&f.file), &options).unwrap();
            assert_eq!(
                report.verdict,
                Verdict::Equal,
                "{}\n{}",
                report.text,
                f.source
            );
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}

/// A callee that writes through a pointer to its caller's local returns the
/// value instead once every caller is known.
#[test]
fn a_pointer_only_written_through_becomes_a_result() {
    let (image, plain) = export(false);
    assert!(plain.refused.contains_key(&0x1060));
    let binding = Binding::default();
    let export = clean(
        &image,
        &[0x1060].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&binding),
    )
    .unwrap();
    let entries: Vec<_> = export.functions.iter().map(|f| f.entry).collect();
    assert!(entries.contains(&0x1060), "{:?}", export.refused);
    let caller = export.functions.iter().find(|f| f.entry == 0x1060).unwrap();
    let body = caller.source.replace(char::is_whitespace, "");
    assert!(!body.contains("memory"), "{body}");
}

/// Build the program that comes with an export and run it.
fn compared(export: &Export, name: &str) -> String {
    let root = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
    for (path, text) in &export.extra {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    if !export.replay_image.is_empty() {
        std::fs::write(root.join("replay/image.bin"), &export.replay_image).unwrap();
    }
    let program = root.join("replay.exe");
    let library = root.join("liblifted.rlib");
    let rustc = |from: &str, to: &std::path::Path, more: &[&str]| {
        let built = std::process::Command::new("rustc")
            .args(["--edition", "2024", "-O"])
            .args(more)
            .args([std::path::Path::new("-o"), to, &root.join(from)])
            .output()
            .unwrap();
        let why = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success(), "{why}");
    };
    let lifted = ["--crate-type", "rlib", "--crate-name", "lifted"];
    rustc("replay/lifted/src/lib.rs", &library, &lifted);
    let library_at = format!("lifted={}", library.display());
    rustc("replay/src/main.rs", &program, &["--extern", &library_at]);
    let output = std::process::Command::new(program).output().unwrap();
    let why = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{why}");
    let text = String::from_utf8(output.stdout).unwrap();
    std::fs::remove_dir_all(root).unwrap();
    text
}

#[test]
fn replay_harness_reports_original_marks_from_skipped_cases() {
    let image = image(&[(
        0,
        &[
            0x85, 0xc9, 0x74, 6, // test ecx,ecx; je zero
            0xb8, 7, 0, 0, 0, 0xc3, // mov eax,7; ret
            0xb8, 9, 0, 0, 0, 0xc3, // zero: mov eax,9; ret
        ],
    )]);
    let mut export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &[(0x1000, "choose".into())].into(),
        Some(&Binding::default()),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let (_, main) = export
        .extra
        .iter_mut()
        .find(|(p, _)| p == "replay/src/main.rs")
        .unwrap();
    *main = main.replacen("fn main()", "fn run_all()", 1);
    main.push_str(r#"
fn exercise(_: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use std::sync::atomic::{AtomicBool, Ordering};
    static FIRST: AtomicBool = AtomicBool::new(true);
    if FIRST.swap(false, Ordering::Relaxed) {
        let mut r = Rng::new(Vec::new(), 1);
        assert!(matches!(case_00001000(&mut r, a, b), Verdict::Same));
        Verdict::Skip
    } else {
        Verdict::Same
    }
}

fn main() {
    on_replay_stack(|| run(&[], "choose", 0x1000, 0, exercise));
}
"#);
    let report = compared(&export, "original-coverage");
    let result = report
        .lines()
        .find(|line| line.starts_with("choose\t"))
        .unwrap();
    let fields: Vec<_> = result.split('\t').collect();
    assert_eq!(fields.len(), 6, "{report}");
    assert!(fields[3].starts_with("original left memory 1,"), "{report}");
    assert_eq!(fields[5], "original 2/3", "{report}");
    assert!(
        report.contains("  choose original missed [1]\n")
            || report.contains("  choose original missed [2]\n"),
        "{report}"
    );
}

#[test]
fn replay_harness_reads_the_same_immutable_image_in_both_memories() {
    let mut image = with_data(
        image(&[
            (0, &[0xb8, 7, 0, 0, 0, 0xc3]),
            (0x80, &[0x78, 0x56, 0x34, 0x12]),
        ]),
        &[0x8877_6655],
    );
    // Put the read-only segment inside the harness's low memory.
    for at in [92, 96] {
        image[at..at + 4].copy_from_slice(&0x45_0100u32.to_le_bytes());
    }
    // A second read-only segment occupies the address of the first heap object.
    let heap = 0x1000_0000;
    let segment = [1, image.len() as u32, heap, heap, 4, 4, 4, 4];
    image[44..46].copy_from_slice(&3u16.to_le_bytes());
    for (n, word) in segment.into_iter().enumerate() {
        let at = 116 + 4 * n;
        image[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    image.extend_from_slice(&0xdead_beefu32.to_le_bytes());
    let mut export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&Binding::default()),
    )
    .unwrap();
    for (path, text) in &mut export.extra {
        if path == "replay/lifted/src/lib.rs" {
            text.push_str(r#"
pub fn read_choices(memory: &mut impl Memory<Error = ()>) -> Result<(u32, u32, u32), ()> {
    Ok((memory.read(0x1080, 4)?, memory.read(0x1081, 2)?, memory.read(0x45_0101, 1)?))
}
"#);
        }
        if path == "replay/src/main.rs" {
            *text = text.replacen("fn main()", "fn run_all()", 1);
            text.push_str(r#"
fn main() {
    let (mut original, mut rewritten) = (Mem::new(), Mem::new());
    for memory in [&mut original, &mut rewritten] {
        memory.arm(true);
        let expected = Ok((0x1234_5678, 0x3456, 0x66));
        assert_eq!(lifted::read_choices(memory), expected);
        assert_eq!(memory.write(0x1080, 4, 0), Err(()));
        assert_eq!(memory.write(0x45_00ff, 2, 0), Err(()));
        assert_eq!(memory.read(0x11ff, 2), Err(()));
        assert_eq!(memory.read(0x1200, 1), Err(()));
        assert_eq!(memory.read(HEAP, 4), Ok(0xdead_beef));
        assert_eq!(memory.take(4), HEAP);
        assert_eq!(memory.read(HEAP, 4), Ok(0));
        assert_eq!(memory.write(HEAP, 4, 123), Ok(()));
        assert_eq!(memory.read(HEAP, 4), Ok(123));
        memory.reset();
        assert_eq!(memory.read(HEAP, 4), Ok(0xdead_beef));
        assert_eq!(lifted::read_choices(memory), expected);
    }
    assert!(matches!(original.compare(&mut rewritten), Verdict::Same));
}
"#);
        }
    }
    compared(&export, "original-image");
}

#[test]
fn replay_detects_a_wrong_write_through_a_borrowed_local() {
    use quote::ToTokens;
    use syn::visit_mut::VisitMut;

    let caller = [
        0x83, 0xec, 8, // sub esp,8
        0x8d, 0x4c, 0x24, 4, // lea ecx,[esp+4]
        0xe8, 0x34, 0, 0, 0, // call 1040
        0x83, 0xc4, 8, // add esp,8
        0x31, 0xc0, 0xc3, // xor eax,eax; ret
    ];
    let writer = [0xc6, 0x41, 1, 37, 0x31, 0xc0, 0xc3]; // mov byte [ecx+1],37; xor eax,eax; ret
    let image = image(&[(0, &caller), (0x40, &writer)]);
    let mut export = clean(
        &image,
        &[0x1000, 0x1040].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&Binding::default()),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let caller = export.functions.iter().find(|f| f.entry == 0x1000).unwrap();
    let writer = export.functions.iter().find(|f| f.entry == 0x1040).unwrap();
    let caller_name = caller.name.clone();
    assert!(caller.source.contains("&mut"), "{}", caller.source);
    all_equal(&export, "borrowed-local");

    struct WrongWrite(usize);
    impl VisitMut for WrongWrite {
        fn visit_lit_int_mut(&mut self, n: &mut syn::LitInt) {
            if n.base10_parse::<u32>().ok() == Some(37) {
                *n = syn::LitInt::new(&format!("38{}", n.suffix()), n.span());
                self.0 += 1;
            }
        }
    }
    let path = format!("replay/src/{}.rs", writer.name);
    let (_, source) = export.extra.iter_mut().find(|(name, _)| *name == path).unwrap();
    let mut file = syn::parse_file(source).unwrap();
    let mut wrong = WrongWrite(0);
    wrong.visit_file_mut(&mut file);
    assert_eq!(wrong.0, 1, "{source}");
    *source = file.into_token_stream().to_string();
    let text = compared(&export, "borrowed-local-wrong");
    let case = format!("  {caller_name} case ");
    assert!(text.lines().any(|line| line.starts_with(&case) && line.contains("Memory(")), "{text}");
}

// Takes the next of eight rows of 12 bytes, or returns null, at 0x10a0.
const TAKE: &[u8] = &[
    0xa1, 0, 0, 0x46, 0, // mov eax,[460000]
    0x83, 0xf8, 8, // cmp eax,8
    0x7d, 0x1a, // jge 1c
    0x8d, 0x48, 1, // lea ecx,[eax+1]
    0x89, 0x0d, 0, 0, 0x46, 0, // mov [460000],ecx
    0x6b, 0xc0, 12, // imul eax,eax,12
    0x03, 0x05, 4, 0, 0x46, 0, // add eax,[460004]
    0xc7, 0x40, 4, 0, 0, 0, 0,    // mov dword [eax+4],0
    0xc3, // ret
    0x33, 0xc0, // xor eax,eax
    0xc3,
];

/// Addresses become fields of the owner that the tables declare there, and the
/// program that comes along agrees with the lifted code.
#[test]
fn globals_and_pointers_become_fields_of_their_owners() {
    let image = with_caller(image(&[(0xa0, TAKE)]), 0x10a0, 0);
    let globals = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource
00460000\t4\tRowList\tcount\tscalar\t\t\ti32\tt
00460004\t4\tRowList\trows\tpointer\t\t\tListRow\tt
";
    let owners = "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity
ListRow\tlist_row\t12\ta\tb\tt\t\t
";
    let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam
ListRow\tkey\t0\t4\tu32\t\tt\t\t
ListRow\tstate\t4\t4\ti32\t\tt\t\t
";
    let binding = Binding {
        owners: oxidise::owners::Table::from_tsv(owners, fields).unwrap(),
        globals: oxidise::binary::clean::bind::globals(globals).unwrap(),
        ..Binding::default()
    };
    let run = |binding: &Binding| {
        let names = [(0x10a0, "take_row".to_owned())].into();
        clean(
            &image,
            &[0x10a0].into(),
            &profile(),
            None,
            &names,
            Some(binding),
        )
        .unwrap()
    };
    let export = run(&binding);
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    let source = f.source.replace(char::is_whitespace, "");
    assert!(source.contains("row_list:&mutRowList"), "{source}");
    assert!(
        source.contains("->Result<Option<usize>,Outside>"),
        "{source}"
    );
    assert!(
        source.contains(".state=0") && !source.contains('['),
        "{source}"
    );
    assert!(
        !source.contains("memory") && !source.contains("0x46"),
        "{source}"
    );

    let text = compared(&export, "rows");
    assert!(text.contains("\t20000/20000\t"), "{text}");

    // Without the row's type the address stays an address.
    let mut untyped = binding;
    untyped.globals.pop();
    let export = run(&untyped);
    assert!(export.functions.is_empty());
    assert!(
        export.refused[&0x10a0].contains("no typed base"),
        "{:?}",
        export.refused
    );
}

// Clears every other byte of a buffer, from a position on, at 0x10e0.
const CLEAR: &[u8] = &[
    0x8b, 0x48, 8, // mov ecx,[eax+8]
    0x8b, 0x50, 4, // mov edx,[eax+4]
    0x85, 0xd2, // test edx,edx
    0x74, 9, // je 13
    0xc6, 1, 0, // mov byte [ecx],0
    0x83, 0xc1, 2,    // add ecx,2
    0x4a, // dec edx
    0xeb, 0xf3, // jmp 6
    0x89, 0x48, 8, // mov [eax+8],ecx
    0x33, 0xc0, // xor eax,eax
    0xc3,
];

/// A pointer that steps through an owned buffer is a position in it, and the
/// field that kept the pointer keeps that position.
#[test]
fn a_pointer_that_steps_through_a_buffer_becomes_a_position() {
    let image = with_caller(image(&[(0xe0, CLEAR)]), 0x10e0, 0);
    let owners = "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity
Cursor\tcursor\t12\ta\tb\tt\t\t
";
    let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam
Cursor\tbytes\t0\t4\tu32\t\tt\t\t
Cursor\tcount\t4\t4\tu32\t\tt\t\t
Cursor\tat\t8\t4\tu32\t\tt\t\t
";
    let key = |field: &str| ("Cursor".to_owned(), field.to_owned());
    let buffers = "type\tfield\telement\tlength\tsource\nCursor\tbytes\tu8\tcount\tt\n";
    let mut binding = Binding {
        owners: oxidise::owners::Table::from_tsv(owners, fields).unwrap(),
        inputs: [((0x10e0, "eax".into()), "Cursor".into())].into(),
        buffers: oxidise::binary::clean::bind::buffers(buffers).unwrap(),
        positions: [(key("at"), "bytes".into())].into(),
        ..Binding::default()
    };
    let run = |binding: &Binding| {
        let entries = [0x10e0].into();
        let names = BTreeMap::new();
        clean(&image, &entries, &profile(), None, &names, Some(binding)).unwrap()
    };
    let export = run(&binding);
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    let source = f.source.replace(char::is_whitespace, "");
    assert!(
        source.contains(".bytes") && source.contains(".at="),
        "{source}"
    );
    assert!(!source.contains("memory"), "{source}");
    let text = compared(&export, "position");
    // A count of billions is slow, so the time limit ends the replay early.
    let cases = text.split('\t').nth(1).and_then(|c| c.split_once('/'));
    let (same, all) = cases.unwrap();
    assert!(same == all && all.parse::<u32>().unwrap() > 100, "{text}");
    assert!(text.contains("missed []"), "{text}");

    // Without the buffer it is an address of nothing known.
    binding.positions.clear();
    let export = run(&binding);
    assert!(export.functions.is_empty());
}

/// A caller keeps the type of a result on the x87 stack, and a function that is
/// refused does not hide what its caller needs.
#[test]
fn a_survey_lists_every_function_with_a_reason_or_none() {
    let image = image(&[
        // mov eax,[460000]; ret
        (0xa0, &[0xa1, 0, 0, 0x46, 0, 0xc3]),
        // call 10a0; xor eax,eax; ret
        (0xb0, &[0xe8, 0xeb, 0xff, 0xff, 0xff, 0x33, 0xc0, 0xc3]),
        // mov eax,7; ret
        (0xc0, &[0xb8, 7, 0, 0, 0, 0xc3]),
    ]);
    let mut found = oxidise::binary::clean::survey::Survey {
        wanted: [0x10a0, 0x10b0, 0x10c0].into(),
        ..Default::default()
    };
    let names = Default::default();
    let binding = Binding::default();
    oxidise::binary::clean::survey(&image, &profile(), None, &names, &binding, &mut found).unwrap();
    assert!(found.own[&0x10a0].contains("no typed base"), "{:?}", found.own);
    assert_eq!(found.own.keys().collect::<Vec<_>>(), [&0x10a0]);
    let files: std::collections::BTreeMap<_, _> = found.report(&names).into_iter().collect();
    let first = &files["clean-first-reason.tsv"];
    assert!(
        first.contains("000010b0\tg000010a0\tcallee refused"),
        "{first}"
    );
    assert!(first.contains("000010c0\tg000010c0\taccepted"), "{first}");
}

/// Another function can start inside a body. What comes after that still
/// belongs to the first one.
#[test]
fn a_survey_sees_calls_behind_an_entry_inside_a_body() {
    let image = image(&[
        // xor ecx,ecx; 10a2: call 10b0; xor eax,eax; ret
        (0xa0, &[0x33, 0xc9, 0xe8, 9, 0, 0, 0, 0x33, 0xc0, 0xc3]),
        // mov eax,[460000]; ret
        (0xb0, &[0xa1, 0, 0, 0x46, 0, 0xc3]),
        // call 10a2; ret
        (0xc0, &[0xe8, 0xdd, 0xff, 0xff, 0xff, 0xc3]),
    ]);
    let mut found = oxidise::binary::clean::survey::Survey {
        wanted: [0x10a0, 0x10b0, 0x10c0].into(),
        ..Default::default()
    };
    let names = Default::default();
    let binding = Binding::default();
    oxidise::binary::clean::survey(&image, &profile(), None, &names, &binding, &mut found).unwrap();
    assert!(found.calls[&0x10a0].contains(&0x10b0), "{:?}", found.calls);
    let files: std::collections::BTreeMap<_, _> = found.report(&names).into_iter().collect();
    let first = &files["clean-first-reason.tsv"];
    assert!(!first.contains("accepted"), "{first}");
}

// Chooses a row of a shelf and keeps what it leads to, at 0x10a0.
const CHOOSE: &[u8] = &[
    0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
    0x89, 0x41, 4, // mov [ecx+4],eax
    0x0f, 0xb7, 0xc0, // movzx eax,ax
    0x8b, 0x15, 0, 0, 0x46, 0, // mov edx,[460000]
    0x8b, 0x44, 0xc2, 4, // mov eax,[edx+eax*8+4]
    0x89, 0x41, 8, // mov [ecx+8],eax
    0xc2, 4, 0, // ret 4
];
// Each finds one half of the chosen part, at 0x10c0 and 0x10d0.
const FIRST: &[u8] = &[0x8b, 0x41, 8, 0x8b, 0x40, 4, 0xc3];
const SECOND: &[u8] = &[0x8b, 0x41, 8, 0x8b, 0x40, 8, 0xc3];
// Calls both through the table of its object, at 0x10e0.
const THROUGH: &[u8] = &[
    0x56, // push esi
    0x8b, 0xf1, // mov esi,ecx
    0xff, 0x74, 0x24, 8, // push [esp+8]
    0x8b, 0x06, // mov eax,[esi]
    0xff, 0x50, 4, // call [eax+4]
    0x8b, 0x16, // mov edx,[esi]
    0x8b, 0xce, // mov ecx,esi
    0xff, 0x52, 8, // call [edx+8]
    0x8b, 0x00, // mov eax,[eax]
    0x5e, // pop esi
    0xc2, 4, 0, // ret 4
];

/// Calls through tables that are all known become calls of the functions in
/// them, and what an object keeps of a list is a reference into that list.
#[test]
fn an_object_with_known_tables_calls_its_own_functions() {
    let words = |words: [u32; 3]| words.map(u32::to_le_bytes).concat();
    let (one, two) = (words([0, 0x10a0, 0x10c0]), words([0, 0x10a0, 0x10d0]));
    let image = with_caller(
        image(&[
            (0xa0, CHOOSE),
            (0xc0, FIRST),
            (0xd0, SECOND),
            (0xe0, THROUGH),
            (0x140, &one),
            (0x150, &two),
        ]),
        0x10e0,
        1,
    );
    let files = [
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t4\tShelf\trows\tpointer\t\t\tShelfRow\tt\n",
        ),
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\nShelf\tshelf\t4\ta\tb\tt\t\t\nShelfRow\tshelf_row\t8\ta\tb\tt\t\t\nPart\tpart\t12\ta\tb\tt\t\t\nHalf\thalf\t4\ta\tb\tt\t\t\nThing\tthing\t12\ta\tb\tt\t\t\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\nShelfRow\tkey\t0\t4\tu32\t\tt\t\t\nShelfRow\tpart\t4\t4\tu32\tPart\tt\t\t\nPart\tkey\t0\t4\tu32\t\tt\t\t\nPart\tfirst\t4\t4\tu32\tHalf\tt\t\t\nPart\tsecond\t8\t4\tu32\tHalf\tt\t\t\nHalf\tsize\t0\t4\tu32\t\tt\t\t\nThing\tside\t0\t4\tu32\t\tt\t\t\nThing\trow\t4\t4\tu32\t\tt\t\t\nThing\tchosen\t8\t4\tu32\tPart\tt\t\t\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\nThing\t4\tchoose\t1\t\t\nThing\t8\thalf\t0\tHalf\t\n",
        ),
        ("params.tsv", "entry\tinput\ttype\n000010e0\tecx\tThing\n"),
        (
            "implementations.tsv",
            "owner\tfield\tkind\ttable\tvariant\tslot\tentry\nThing\tside\tSide\t00001140\tFirst\t4\t000010a0\nThing\tside\tSide\t00001150\tSecond\t4\t000010a0\nThing\tside\tSide\t00001140\tFirst\t8\t000010c0\nThing\tside\tSide\t00001150\tSecond\t8\t000010d0\n",
        ),
        (
            "loans.tsv",
            "owner\tfield\tlender\tlist\tpart\tindex\nThing\tchosen\tShelf\trows\tpart\trow\n",
        ),
    ];
    let dir = std::env::temp_dir().join(format!("oxidise-known-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let run = |binding: &Binding| {
        let entries = [0x10a0, 0x10c0, 0x10d0, 0x10e0].into();
        clean(
            &image,
            &entries,
            &profile(),
            None,
            &BTreeMap::new(),
            Some(binding),
        )
    };
    let export = run(&Binding::load(&dir).unwrap()).unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert_eq!(export.functions.len(), 5);
    let all = export.functions.iter().map(|f| f.source.as_str());
    let all = all.collect::<String>().replace(char::is_whitespace, "");
    assert!(all.contains("==Side::"), "{all}");
    assert!(all.contains(".chosen=Some(&"), "{all}");
    assert!(
        all.contains("shelf:&'tShelf,") && all.contains("&mutThing<'t>"),
        "{all}"
    );
    assert!(!all.contains("memory") && !all.contains("dyn"), "{all}");

    let text = compared(&export, "tables");
    let compared: Vec<_> = text
        .lines()
        .filter(|l| l.contains("\toriginal left"))
        .collect();
    assert_eq!(compared.len(), 5, "{text}");
    for line in compared {
        let (same, total) = line.split('\t').nth(1).unwrap().split_once('/').unwrap();
        assert!(same == total && total != "0", "{text}");
    }

    // A table that the image does not have is an error, not a guess.
    let wrong = files[5].1.replace("000010d0", "000010c0");
    std::fs::write(dir.join("implementations.tsv"), wrong).unwrap();
    let why = run(&Binding::load(&dir).unwrap()).err().unwrap();
    assert!(why.contains("does not have 000010c0"), "{why}");
    std::fs::remove_dir_all(dir).unwrap();
}

// Asks its object, keeps the answer and closes it, at 0x10a0.
const ASK: &[u8] = &[
    0x56, // push esi
    0x8b, 0xf1, // mov esi,ecx
    0xff, 0x76, 4, // push [esi+4]
    0x8b, 0x06, // mov eax,[esi]
    0xff, 0x50, 4, // call [eax+4]
    0x89, 0x46, 4, // mov [esi+4],eax
    0x8b, 0x16, // mov edx,[esi]
    0x8b, 0xce, // mov ecx,esi
    0xff, 0x52, 8, // call [edx+8]
    0x33, 0xc0, // xor eax,eax
    0x5e, // pop esi
    0xc3,
];
// What it asks: a number of the object and one that is given, at 0x10e0.
const CHECK: &[u8] = &[
    0x8b, 0x41, 8, // mov eax,[ecx+8]
    0x03, 0x44, 0x24, 4, // add eax,[esp+4]
    0x31, 0xc9, // xor ecx,ecx
    0xc2, 4, 0, // ret 4
];
// Clears the answer, at 0x10f0.
const CLOSE: &[u8] = &[
    0xc7, 0x41, 4, 0, 0, 0, 0, // mov dword [ecx+4],0
    0xc3,
];
// Does that with the object at a fixed address, at 0x10d0.
const ASK_FIXED: &[u8] = &[
    0xb9, 0, 0, 0x46, 0, // mov ecx,460000
    0xe8, 0xc6, 0xff, 0xff, 0xff, // call 10a0
    0x33, 0xc0, // xor eax,eax
    0xc3,
];

/// If the tables show the one function behind each virtual method, the calls
/// are plain ones and no trait is left. A field that nobody named has a name
/// without its offset, and only where a function uses it.
#[test]
fn virtual_methods_with_one_function_are_plain_methods() {
    let image = with_data(
        with_caller(
            image(&[(0xa0, ASK), (0xd0, ASK_FIXED), (0xe0, CHECK), (0xf0, CLOSE)]),
            0x10d0,
            0,
        ),
        &[0x10e0, 0x10f0],
    );
    let files = [
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t16\tHouse\tdoor\tscalar\t\t\tDoor\tt\n",
        ),
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\nDoor\tdoor\t16\ta\tb\tt\t\t\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\nDoor\tstate\t4\t4\tu32\t\tt\t\t\nDoor\to8\t8\t4\tu32\t\tt\t\t\nDoor\to12\t12\t4\tu32\t\tt\t\t\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\nDoor\t4\tcheck\t1\tu32\t\nDoor\t8\tclose\t0\t\t\n",
        ),
        ("params.tsv", "entry\tinput\ttype\n000010a0\tecx\tDoor\n"),
        (
            "door-returns.tsv",
            "entry\tresult\tsource\n000010e0\teax\tt\n",
        ),
        (
            "places.tsv",
            "entry\tfile\towner\tname\n000010a0\thouse/door\tDoor\task\n000010e0\thouse/door\tDoor\tcheck\n000010f0\thouse/door\tDoor\tclose\n",
        ),
    ];
    let dir = std::env::temp_dir().join(format!("oxidise-plain-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let binding = Binding::load(&dir).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let entries = [0x10a0, 0x10d0].into();
    let names = BTreeMap::new();
    let export = clean(&image, &entries, &profile(), None, &names, Some(&binding)).unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert_eq!(export.functions.len(), 4);
    let written = export.extra.iter().filter(|(path, _)| path.starts_with("src/"));
    let written: String = written.map(|(_, text)| text.as_str()).collect();
    let written = written.replace(char::is_whitespace, "");
    for call in [".check(", ".close("] {
        assert!(written.contains(call), "{written}");
    }
    assert_eq!(written.matches("fncheck(").count(), 1, "{written}");
    for gone in ["methods", "trait", "dyn", "gap_", "o8", "o12", "oxf", "unknown_2"] {
        assert!(!written.contains(gone), "{gone}: {written}");
    }
    assert!(written.contains("pub(crate)unknown_1:u32"), "{written}");
    let layout = export.extra.iter().find(|(path, _)| path == "types-layout.tsv");
    let (_, layout) = layout.unwrap();
    let want = "Door\t\t0\t16\nDoor\tstate\t4\t4\nDoor\tunknown_1\t8\t4\n";
    assert!(layout.contains(want), "{layout}");

    let text = compared(&export, "plain");
    let compared: Vec<_> = text
        .lines()
        .filter(|l| l.contains("\toriginal left"))
        .collect();
    assert_eq!(compared.len(), 4, "{text}");
    for line in compared {
        let (same, total) = line.split('\t').nth(1).unwrap().split_once('/').unwrap();
        assert!(same == total && total != "0", "{text}");
    }
}

/// An object with fields and functions of its own is a struct that holds its
/// virtual methods, wherever it is.
#[test]
fn a_struct_with_virtual_methods_calls_them_through_a_field() {
    let image = with_caller(image(&[(0xa0, ASK), (0xd0, ASK_FIXED)]), 0x10d0, 0);
    let files = [
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t12\tHouse\tdoor\tscalar\t\t\tDoor\tt\n",
        ),
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\nDoor\tdoor\t12\ta\tb\tt\t\t\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\nDoor\tstate\t4\t4\tu32\t\tt\t\t\nDoor\tkey\t8\t4\tu32\t\tt\t\t\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\nDoor\t4\tcheck\t1\tu32\t\nDoor\t8\tclose\t0\t\t\n",
        ),
        ("params.tsv", "entry\tinput\ttype\n000010a0\tecx\tDoor\n"),
    ];
    let places = "entry\tfile\towner\tname\n000010a0\thouse/door\tDoor\task\n";
    let dir = std::env::temp_dir().join(format!("oxidise-struct-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    for placed in [false, true] {
        if placed {
            std::fs::write(dir.join("places.tsv"), places).unwrap();
        }
        let binding = Binding::load(&dir).unwrap();
        let entries = [0x10a0, 0x10d0].into();
        let names = BTreeMap::new();
        let export = clean(&image, &entries, &profile(), None, &names, Some(&binding)).unwrap();
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        assert_eq!(export.functions.len(), 2);
        let sources = export.functions.iter().map(|f| f.source.as_str());
        let sources = sources.collect::<String>().replace(char::is_whitespace, "");
        assert!(sources.contains(".methods.check("), "{sources}");
        assert!(sources.contains(".methods.close();"), "{sources}");
        assert_eq!(sources.contains("implDoor{"), placed, "{sources}");

        let text = compared(&export, if placed { "struct-placed" } else { "struct" });
        let compared: Vec<_> = text
            .lines()
            .filter(|l| l.contains("\toriginal left"))
            .collect();
        assert_eq!(compared.len(), 2, "{text}");
        for line in compared {
            let (same, total) = line.split('\t').nth(1).unwrap().split_once('/').unwrap();
            assert!(same == total && total != "0", "{text}");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// With `all`, what is refused is written too, and nothing else changes.
#[test]
fn a_refused_function_keeps_its_lifted_body_in_its_place() {
    let image = with_caller(
        image(&[(0x80, WRITER), (0xa0, ASK), (0xd0, ASK_FIXED)]),
        0x10d0,
        0,
    );
    let files = [
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n00460000\t12\tHouse\tdoor\tscalar\t\t\tDoor\tt\n",
        ),
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\nDoor\tdoor\t12\ta\tb\tt\t\t\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\nDoor\tstate\t4\t4\tu32\t\tt\t\t\nDoor\tkey\t8\t4\tu32\t\tt\t\t\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\nDoor\t4\tcheck\t1\tu32\t\nDoor\t8\tclose\t0\t\t\n",
        ),
        ("params.tsv", "entry\tinput\ttype\n000010a0\tecx\tDoor\n"),
        (
            "places.tsv",
            "entry\tfile\towner\tname\n00001080\thouse/door\tDoor\tfill\n000010a0\thouse/door\tDoor\task\n",
        ),
    ];
    let dir = std::env::temp_dir().join(format!("oxidise-all-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let mut binding = Binding::load(&dir).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let run = |binding: &Binding| {
        let entries = [0x1080, 0x10a0, 0x10d0].into();
        let names = BTreeMap::new();
        clean(&image, &entries, &profile(), None, &names, Some(binding)).unwrap()
    };
    let plain = run(&binding);
    assert!(plain.lifted.is_empty());
    binding.all = true;
    let whole = run(&binding);
    assert_eq!(whole.refused, plain.refused);
    let entries = |e: &Export| e.functions.iter().map(|f| f.entry).collect::<Vec<_>>();
    assert_eq!(entries(&whole), entries(&plain));
    let [fill] = &whole.lifted[..] else {
        panic!("{:?}", whole.lifted);
    };
    assert_eq!(
        (&*fill.file, &*fill.owner, &*fill.name),
        ("house/door.rs", "Door", "fill")
    );
    assert_eq!(fill.why, whole.refused[&0x1080]);

    let text = |e: &Export, path: &str| {
        let found = e.extra.iter().find(|(p, _)| p == path);
        found
            .map(|(_, text)| text.replace(char::is_whitespace, ""))
            .unwrap_or_default()
    };
    let door = text(&whole, "src/house/door.rs");
    assert!(door.contains("NOTCLEAN:"), "{door}");
    assert!(door.contains("pubfnfill("), "{door}");
    assert!(door.contains("pubfnask(&mutself"), "{door}");
    assert!(!text(&plain, "src/house/door.rs").contains("NOTCLEAN:"));
    for (path, source) in &plain.extra {
        if !path.starts_with("src/") {
            let other = whole.extra.iter().find(|(p, _)| p == path);
            assert_eq!(other.map(|(_, text)| text), Some(source), "{path}");
        }
    }
}

/// Write the tables of a program and lift some of its functions with them.
fn bound(name: &str, image: &[u8], entries: &[u32], files: &[(&str, &str)]) -> Export {
    let headers = [
        (
            "globals.tsv",
            "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n",
        ),
        (
            "owners.tsv",
            "type\toriginal\tsize\tcrate\tside\tsource\tstorage\tcapacity\n",
        ),
        (
            "fields.tsv",
            "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\n",
        ),
        (
            "methods.tsv",
            "owner\tslot\tname\targuments\tresult\tparameters\n",
        ),
        ("params.tsv", "entry\tinput\ttype\n"),
        (
            "callbacks.tsv",
            "owner\tfield\tname\targuments\tconvention\tresult\n",
        ),
        (
            "dispatch.tsv",
            "table\trows\tcolumns\tname\targuments\tconvention\tresult\n",
        ),
        ("variants.tsv", "union\tvariant\n"),
        ("door-returns.tsv", "entry\tresult\tsource\n"),
    ];
    let dir = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, header) in headers {
        let rows = files.iter().find(|f| f.0 == name).map_or("", |f| f.1);
        std::fs::write(dir.join(name), format!("{header}{rows}")).unwrap();
    }
    let binding = Binding::load(&dir).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let entries = entries.iter().copied().collect();
    let names = BTreeMap::new();
    clean(image, &entries, &profile(), None, &names, Some(&binding)).unwrap()
}

#[test]
fn a_recursive_owner_method_calls_itself_in_the_export_and_replay() {
    // At most five calls. Each increments a field and returns the final value.
    let image = image(&[(
        0,
        &[
            0x83, 0xf9, 5, // cmp ecx,5
            0x77, 17, // ja base
            0x85, 0xc9, // test ecx,ecx
            0x74, 13, // jz base
            0xff, 0x05, 0, 0, 0x46, 0,    // inc dword [460000]
            0x49, // dec ecx
            0xe8, 0xeb, 0xff, 0xff, 0xff, // call 1000
            0xc3, 0xa1, 0, 0, 0x46, 0, // base: mov eax,[460000]
            0xc3,
        ],
    )]);
    let globals = "address\tbytes\towner\tfield\tkind\tstride\tcount\ttrust_type\tsource
00460000\t4\tGauge\tcount\tscalar\t\t\tu32\tt
";
    let tree = oxidise::binary::clean::tree::Tree::from_tsv(
        "entry\tfile\towner\tname\n00001000\tgauge/count\tGauge\twalk\n",
        "",
        "",
        "",
    )
    .unwrap();
    let binding = Binding {
        globals: oxidise::binary::clean::bind::globals(globals).unwrap(),
        tree,
        ..Binding::default()
    };
    let export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&binding),
    )
    .unwrap();
    let [walk] = &export.functions[..] else {
        panic!("{:?}", export.refused)
    };
    assert_eq!(walk.owner, "Gauge");
    assert!(walk.source.contains("self.walk("), "{}", walk.source);
    all_equal(&export, "recursive-method");
}

#[test]
fn mutual_recursion_passes_a_stack_argument_as_a_value() {
    let count = |offset: i32, base| {
        let mut code = [
            0x8b, 0x4c, 0x24, 4, // mov ecx,[esp+4]
            0x83, 0xf9, 5, // cmp ecx,5
            0x77, 15, // ja base
            0x85, 0xc9, // test ecx,ecx
            0x74, 11, // jz base
            0x49, 0x51, // dec ecx; push ecx
            0xe8, 0, 0, 0, 0, // call the other function
            0x40, // inc eax
            0xc2, 4, 0, // ret 4
            0xb8, base, 0, 0, 0, // base: mov eax,base
            0xc2, 4, 0,
        ];
        code[16..20].copy_from_slice(&offset.to_le_bytes());
        code
    };
    let image = image(&[(0, &count(44, 3)), (0x40, &count(-84, 5))]);
    let names = [(0x1000, "odd_step".into()), (0x1040, "even_step".into())].into();
    let export = clean(
        &image,
        &[0x1000].into(),
        &Profile::default(),
        None,
        &names,
        Some(&Binding::default()),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert_eq!(export.functions.len(), 2);
    assert!(export.functions[0].source.contains("even_step("));
    assert!(export.functions[1].source.contains("odd_step("));
    all_equal(&export, "mutual-recursion");
}

#[test]
fn replay_leaves_deep_recursion_out_and_continues() {
    // Recursion consumes only a register. The large case cannot return
    // within the replay budget, even without any reads of guest memory.
    let recursive = [
        0x85, 0xc9, // test ecx,ecx
        0x74, 8,    // jz base
        0x49, // dec ecx
        0xe8, 0xf6, 0xff, 0xff, 0xff, // call itself
        0x40, 0xc3, // inc eax; ret
        0x31, 0xc0, 0xc3, // base: return 0
    ];
    let image = image(&[(0, &recursive), (0x40, &[0xb8, 7, 0, 0, 0, 0xc3])]);
    let names = [(0x1000, "countdown".into())].into();
    let mut export = clean(
        &image,
        &[0x1000, 0x1040].into(),
        &profile(),
        None,
        &names,
        Some(&Binding::default()),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let source = &mut export
        .extra
        .iter_mut()
        .find(|(p, _)| p == "replay/src/countdown.rs")
        .unwrap()
        .1;
    let at = source.find('{').unwrap() + 1;
    source.insert_str(
        at,
        "\ncrate::CLEAN_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);",
    );

    let main = &mut export
        .extra
        .iter_mut()
        .find(|(p, _)| p == "replay/src/main.rs")
        .unwrap()
        .1;
    *main = main.replacen("fn main()", "fn run_all()", 1);
    main.push_str(
        r#"
static CLEAN_CALLS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

fn main() {
    use lifted::replay_limit::{Limit, run};
    use std::sync::atomic::Ordering::Relaxed;
    let why = run(|| countdown::countdown(u32::MAX)).unwrap_err();
    assert_eq!(why.downcast_ref::<Limit>(), Some(&Limit::Depth));
    assert_ne!(CLEAN_CALLS.swap(0, Relaxed), 0);

    let seed = (1..).find(|&seed| Rng::new(vec![seed; 8], 1).word() == u32::MAX).unwrap();
    let mut r = Rng::new(vec![seed; 8], 1);
    let (mut original, mut clean) = (Mem::new(), Mem::new());
    let verdict = case_00001000(&mut r, &mut original, &mut clean);
    assert!(matches!(verdict, Verdict::Limit(Limit::Depth)), "{verdict:?}");
    assert_eq!(CLEAN_CALLS.load(Relaxed), 0);

    original.reset();
    clean.reset();
    assert!(matches!(case_00001040(&mut r, &mut original, &mut clean), Verdict::Same));
}
"#,
    );
    compared(&export, "deep-recursion");
}

#[test]
fn a_clean_only_recursion_limit_counts_as_a_failed_comparison() {
    let image = image(&[(0, &[0xb8, 7, 0, 0, 0, 0xc3])]);
    let names = [(0x1000, "seven".into())].into();
    let mut export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &names,
        Some(&Binding::default()),
    )
    .unwrap();
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let source = &mut export
        .extra
        .iter_mut()
        .find(|(p, _)| p == "replay/src/seven.rs")
        .unwrap()
        .1;
    *source = r#"
pub fn seven() -> u32 {
    let _call = lifted::replay_limit::enter();
    std::hint::black_box(seven())
}
"#
    .into();

    let main = &mut export
        .extra
        .iter_mut()
        .find(|(p, _)| p == "replay/src/main.rs")
        .unwrap()
        .1;
    *main = main.replacen("fn main()", "fn run_all()", 1);
    main.push_str(
        r#"
fn main() {
    on_replay_stack(|| run(&[], "00001000", 0x1000, 0, case_00001000));
}
"#,
    );
    let report = compared(&export, "clean-recursion-difference");
    let summary = report
        .lines()
        .find(|line| line.starts_with("00001000\t"))
        .unwrap();
    let (equal, total) = summary.split('\t').nth(1).unwrap().split_once('/').unwrap();
    assert_eq!(equal, "0", "{report}");
    assert!(total.parse::<usize>().unwrap() > 0, "{report}");
    assert!(report.contains("LimitDifference(Depth)"), "{report}");
    assert!(!report.contains("left out at replay limits"), "{report}");
}

#[test]
fn unavailable_direct_targets_get_their_own_refusal() {
    let image = image(&[(0, &[0xe8, 0xfb, 0xf, 0, 0, 0xc3])]); // call 2000; ret
    let export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        None,
    )
    .unwrap();
    assert!(export.functions.is_empty());
    assert_eq!(export.refused[&0x2000], "call target is outside the image");
    assert_eq!(
        export.refused[&0x1000],
        "calls 00002000, which could not be lowered: call target is outside the image"
    );
}

#[test]
fn an_import_with_no_guest_body_is_listed_in_refusals() {
    let image = image(&[(0, &[0xff, 0x15, 0, 0x20, 0, 0, 0xc3])]); // call [2000]; ret
    let binding = Binding {
        externals: "[[external]]\nname = 'sample_hook'\nslot = 0x2000\nabi = 'cdecl'\nargs = []\nresult = 'u32'\n".into(),
        ..Binding::default()
    };
    let export = clean(
        &image,
        &[0x1000].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&binding),
    )
    .unwrap();
    assert!(export.functions.is_empty());
    assert_eq!(export.refused[&0x2000], "import has no guest body");
    assert_eq!(
        export.refused[&0x1000],
        "calls 00002000 through the host: import has no guest body"
    );
}

/// Every case of every function has to end the same on both sides.
fn all_equal(export: &Export, name: &str) {
    let text = compared(export, name);
    let lines: Vec<_> = text
        .lines()
        .filter(|l| l.contains("\toriginal left"))
        .collect();
    assert_eq!(lines.len(), export.functions.len(), "{text}");
    for line in lines {
        let (same, total) = line.split('\t').nth(1).unwrap().split_once('/').unwrap();
        assert!(same == total && total != "0", "{text}");
    }
}

/// What does not link has its calls recorded, in the order that they are made.
#[test]
fn an_unlinked_function_gets_a_reference_that_records_its_calls() {
    let caller = [
        0x51, // push ecx
        0x8d, 0x04, 0x24, // lea eax,[esp]
        0x50, // push eax
        0xe8, 0x36, 0, 0, 0, // call 1040
        0x83, 0xc4, 8, // add esp,8
        0x40, 0xc3, // inc eax; ret
    ];
    // mov ecx,[esp+4]; mov ecx,[ecx]; cpuid; add eax,ecx; ret
    let cpu = [0x8b, 0x4c, 0x24, 4, 0x8b, 0x09, 0x0f, 0xa2, 0x03, 0xc1, 0xc3];
    let image = image(&[(0, &caller), (0x40, &cpu), (0x80, &[0xb8, 7, 0, 0, 0, 0xc3])]);
    let mut export = bound("alone", &image, &[0x1000, 0x1040, 0x1080], &[]);
    let found = export.references.unwrap();
    assert_eq!((found.asked, found.linked, found.alone), (3, 1, 1));
    let text = |path: &str| &export.extra.iter().find(|(p, _)| p == path).unwrap().1;
    assert_eq!(
        text("not-linked.tsv"),
        "entry\treason\n00001040\tneeds `cpuid` of the processor\n"
    );
    let lifted = syn::parse_file(text("replay/lifted/src/lib.rs")).unwrap();
    let reference = lifted.items.iter().find_map(|item| match item {
        syn::Item::Fn(f) if f.sig.ident == "sub_00001000" => Some(f),
        _ => None,
    });
    let reference = quote::ToTokens::to_token_stream(reference.unwrap()).to_string();
    assert!(reference.contains(". dispatch"), "{reference}");

    // Call it with a stack of its own.
    let f: syn::ItemFn = syn::parse_str(&reference).unwrap();
    let inputs = f.sig.inputs.iter().map(|input| {
        let input = quote::ToTokens::to_token_stream(input).to_string();
        match input {
            _ if input.contains("dyn Memory") => "memory",
            _ if input.starts_with("stack") || input.starts_with("mut stack") => "stack",
            _ => "9",
        }
    });
    let inputs = inputs.collect::<Vec<_>>().join(", ");
    let (_, main) = export
        .extra
        .iter_mut()
        .find(|(path, _)| path == "replay/src/main.rs")
        .unwrap();
    *main = main.replacen("fn main()", "fn run_all()", 1);
    main.push_str(&format!(
        "fn main() {{
    let mut memory = Mem::new();
    let memory = &mut memory;
    let mut answers = std::collections::BTreeSet::new();
    for seed in 1..9 {{
        memory.reset();
        CALLS.with(|c| c.borrow_mut().clear());
        memory.local_seed = seed;
        LOCAL_SEED.with(|s| s.set(seed));
        let stack = memory.stack(&[]);
        lifted::sub_00001000({inputs}).unwrap();
        let (made, arguments) = memory.calls.split_last().unwrap();
        assert_eq!(*made, (0x1040, MADE));
        assert!(arguments.iter().all(|call| call.0 == 0x1040));
        let arguments: Vec<_> = arguments.iter().map(|call| call.1).collect();
        let [answer] = recorded::<1>(0x1040, &arguments);
        answers.insert(answer);
        CALLS.with(|c| assert_eq!(*c.borrow(), memory.calls));
    }}
    assert!(answers.len() > 1);
}}
"
    ));
    compared(&export, "alone");
}

// Returns eax at 0x1020, leaving other words in registers.
const SCRATCH: &[u8] = &[
    0x8d, 0x42, 1, // lea eax,[edx+1]
    0x8b, 0xca, // mov ecx,edx
    0x83, 0xc2, 2, // add edx,2
    0x8d, 0x68, 3, // lea ebp,[eax+3]
    0xc3,
];

const CALL_SCRATCH: &[u8] = &[0xe8, 0x1b, 0, 0, 0]; // call 1020
const CLEAR_SCRATCH: &[u8] = &[0x31, 0xc9, 0x31, 0xd2, 0x31, 0xed]; // clear ecx, edx and ebp

#[test]
fn overwritten_registers_are_left_out_of_clean_and_replay() {
    let caller = [CALL_SCRATCH, CLEAR_SCRATCH, &[0xc3]].concat();
    let image = image(&[(0, &caller), (0x20, SCRATCH)]);
    // The binding directory has no door-returns.tsv.
    let export = bound("unused-registers", &image, &[0x1020], &[]);
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    assert_eq!(f.entry, 0x1020);
    assert!(f.signature.ends_with("-> u32"), "{}", f.signature);
    all_equal(&export, "unused-registers-replay");
}

/// With OXIDISE_EXTRA_REGISTERS off, the default, edx still comes back beside
/// the result as the high word, but another register a caller reads is
/// refused. The on path is not tested here: the switch is the process's
/// environment, which the other tests share.
#[test]
fn a_register_that_a_caller_reads_comes_back_beside_the_result() {
    for (name, read, result) in [
        (
            "edx",
            &[0x01, 0xd0][..], // add eax,edx
            Ok("-> (u32, u32)"),
        ),
        (
            "edx-ebp",
            &[0x01, 0xd0, 0x01, 0xe8], // add eax,edx; add eax,ebp
            Err("also returns edx, ebp, read by 00001000"),
        ),
    ] {
        let caller = [CALL_SCRATCH, read, CLEAR_SCRATCH, &[0xc3]].concat();
        let image = image(&[(0, &caller), (0x20, SCRATCH)]);
        // The caller is an entry: its own registers are left to its word.
        let declared = [("door-returns.tsv", "00001000\teax\tt\n")];
        let export = bound(name, &image, &[0x1000, 0x1020], &declared);
        let callee = export.functions.iter().find(|f| f.entry == 0x1020);
        let result = match result {
            Ok(result) => result,
            Err(why) => {
                assert!(callee.is_none(), "{name}: {:?}", callee.map(|f| &f.signature));
                assert_eq!(export.refused[&0x1020], why, "{name}");
                assert_eq!(export.refused[&0x1000], "calls 00001020, which is refused");
                continue;
            }
        };
        let Some(callee) = callee else {
            panic!("{name}: {:?}", export.refused);
        };
        assert!(callee.signature.ends_with(result), "{name}: {}", callee.signature);
        assert!(
            export.functions.iter().any(|f| f.entry == 0x1000),
            "{name}: {:?}",
            export.refused
        );
        all_equal(&export, &format!("{name}-beside"));
    }
}

#[test]
fn a_declared_word_keeps_the_callee_and_refuses_a_reader_of_ecx() {
    let caller = [CALL_SCRATCH, &[0x01, 0xc8], CLEAR_SCRATCH, &[0xc3]].concat();
    let image = image(&[(0, &caller), (0x20, SCRATCH)]);
    let binding = Binding {
        results: [(0x1020, 32)].into(),
        ..Binding::default()
    };
    let export = clean(
        &image,
        &[0x1000, 0x1020].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&binding),
    )
    .unwrap();
    assert_eq!(
        export.refused[&0x1000],
        "reads another register from 00001020"
    );
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    assert_eq!(f.entry, 0x1020);
    assert!(f.signature.ends_with("-> u32"), "{}", f.signature);
}

#[test]
fn late_bridge_relinks_a_reader_of_ecx_after_binding_fails() {
    // Keep the switches local to this test, even when the suite runs in parallel.
    let Ok(words) = std::env::var("OXIDISE_TEST_LATE_WORDS") else {
        for words in ["no", "yes"] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "late_bridge_relinks_a_reader_of_ecx_after_binding_fails",
                ])
                .env("OXIDISE_TEST_LATE_WORDS", words)
                .env("OXIDISE_CALLEES_BY_SIGNATURE", "yes")
                .env("OXIDISE_BRIDGE_WORDS", words)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        return;
    };
    let caller = [CALL_SCRATCH, &[0x01, 0xc8], CLEAR_SCRATCH, &[0xc3]].concat();
    let callee = [
        0xa1, 0, 0, 0x46, 0, // mov eax,[460000] (no owner)
        0x8d, 0x48, 1, // lea ecx,[eax+1]
        0xc3,
    ];
    let image = image(&[(0, &caller), (0x20, &callee)]);
    let binding = Binding {
        results: [(0x1000, 32), (0x1020, 32)].into(),
        ..Binding::default()
    };
    for decorated in [false, true] {
        let rows = if decorated {
            ""
        } else {
            "00001020\tquery\t?peek@@YGIXZ\tunsigned int __stdcall peek(void)\n"
        };
        let names = if decorated {
            [(0x1020, "_peek@0".into())].into()
        } else {
            BTreeMap::new()
        };
        let export = clean(
            &image,
            &[0x1000, 0x1020].into(),
            &profile(),
            Some(Table::from_tsv(rows).unwrap()),
            &names,
            Some(&binding),
        )
        .unwrap();
        assert!(
            export.refused[&0x1020].contains("no typed base"),
            "{:?}",
            export.refused
        );
        if words == "no" {
            assert_eq!(
                export.refused[&0x1000],
                "reads another register from 00001020"
            );
            continue;
        }
        assert_eq!(export.todo, [(0x1020, 1)].into(), "{:?}", export.refused);
        // The raw return still uses the stack. The hook must not invent
        // that input, even when both result words are known.
        assert_eq!(
            export.unfinished[&0x1020],
            "its lifted code reads `stack`, which no parameter holds"
        );
        let caller = export.functions.iter().find(|f| f.entry == 0x1000).unwrap();
        assert!(
            caller.source.contains("wrapping_add") && !caller.source.contains("memory"),
            "{}",
            caller.source
        );
        let callee = export.functions.iter().find(|f| f.entry == 0x1020).unwrap();
        assert!(
            callee.signature.ends_with("-> (u32, u32)"),
            "{}",
            callee.source
        );
    }
}

/// A register that the callee saves and restores is the caller's own after
/// the call, whatever the callee says about itself: no word comes back for it.
#[test]
fn a_register_the_callee_saves_and_restores_stays_the_callers() {
    let callee: &[u8] = &[
        0x56, // push esi
        0x31, 0xf6, // xor esi,esi
        0x8d, 0x42, 1, // lea eax,[edx+1]
        0x5e, // pop esi
        0xc3,
    ];
    let read: &[u8] = &[0x01, 0xf0]; // add eax,esi
    let caller = [CALL_SCRATCH, read, CLEAR_SCRATCH, &[0xc3]].concat();
    let image = image(&[(0, &caller), (0x20, callee)]);
    let declared = [("door-returns.tsv", "00001000\teax\tt\n")];
    let export = bound("saved-esi", &image, &[0x1000, 0x1020], &declared);
    let callee = export.functions.iter().find(|f| f.entry == 0x1020);
    let Some(callee) = callee else {
        panic!("{:?}", export.refused);
    };
    assert!(callee.signature.ends_with("-> u32"), "{}", callee.signature);
    assert!(
        export.functions.iter().any(|f| f.entry == 0x1000),
        "{:?}",
        export.refused
    );
    all_equal(&export, "saved-esi");
}

/// With a declared calling convention, EBX, EBP, ESI and EDI are the caller's
/// after the call even where the lifted code cannot show it. ECX is not.
#[test]
fn a_declared_convention_keeps_esi_but_not_ecx_for_the_caller() {
    let callee: &[u8] = &[
        0x83, 0xc6, 1, // add esi,1
        0x83, 0xc1, 1, // add ecx,1
        0xb8, 7, 0, 0, 0, // mov eax,7
        0xc3,
    ];
    for (name, read, kept) in [
        ("esi", &[0x01, 0xf0][..], true), // add eax,esi
        ("ecx", &[0x01, 0xc8][..], false), // add eax,ecx
    ] {
        let caller = [CALL_SCRATCH, read, CLEAR_SCRATCH, &[0xc3]].concat();
        let image = image(&[(0, &caller), (0x20, callee)]);
        let head = "entry\tmodule\tmangled\tsignature";
        let caller = "00001000\tscratch\t?eight@@YGHXZ\tint __stdcall eight(void)";
        let row = "00001020\tscratch\t?seven@@YGHXZ\tint __stdcall seven(void)";
        let table = Table::from_tsv(&format!("{head}\n{caller}\n{row}\n")).unwrap();
        let binding = Binding::default();
        let entries = [0x1000, 0x1020].into();
        let export = clean(&image, &entries, &profile(), Some(table), &BTreeMap::new(), Some(&binding))
            .unwrap();
        // ECX is not kept: the declared callee gives it back as a word, and
        // the caller that reads it is clean.
        let lost = "reads another register from 00001020";
        let why = export.refused.get(&0x1000).map(String::as_str);
        assert_ne!(why, Some(lost), "{name}: {:?}", export.refused);
        if !kept {
            assert_eq!(why, None, "{name}: {:?}", export.refused);
        }
    }
}

#[test]
fn a_function_in_a_pointer_slot_keeps_its_single_word_interface() {
    let code = &[
        0x8d, 0x42, 1, // lea eax,[edx+1]
        0x31, 0xc9, 0xc3, // xor ecx,ecx; ret
    ];
    let pointer = with_data(image(&[(0x20, code)]), &[0x1020]);
    let export = bound("address-only-result", &pointer, &[0x1020], &[]);
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    assert!(f.signature.ends_with("-> u32"), "{}", f.signature);

    let code = &[0x8d, 0x42, 1, 0x31, 0xed, 0xc3]; // lea eax,[edx+1]; xor ebp,ebp; ret
    let image = with_data(image(&[(0x20, code)]), &[0x1020]);
    let export = bound("address-only-ebp", &image, &[0x1020], &[]);
    let why = &export.refused[&0x1020];
    assert_eq!(why, "returns ebp, and its callers through a pointer are unknown");
    assert_eq!(
        oxidise::binary::clean::survey::class(why),
        "possible integer register result through a pointer"
    );
}

#[test]
fn an_address_taken_integer_pair_needs_a_declared_result() {
    let code = &[0xb8, 7, 0, 0, 0, 0xba, 3, 0, 0, 0, 0xc3]; // eax=7; edx=3; ret
    let image = with_data(image(&[(0x20, code)]), &[0x1020]);
    let export = bound("address-only-pair", &image, &[0x1020], &[]);
    assert_eq!(
        export.refused[&0x1020],
        "returns edx:eax, and its callers through a pointer are unknown"
    );
}

#[test]
fn an_address_taken_fastcall_absolute_value_may_return_an_unchanged_high_half() {
    // Take EDX:ECX and return its absolute value in EDX:EAX.
    let code = &[
        0x89, 0xc8, // mov eax,ecx
        0x85, 0xd2, // test edx,edx
        0x79, 7, // jns to ret
        0xf7, 0xda, // neg edx
        0xf7, 0xd8, // neg eax
        0x83, 0xda, 0, // sbb edx,0
        0xc3, // ret
    ];
    let image = with_data(image(&[(0x20, code)]), &[0x1020]);
    let export = bound("address-only-absolute-pair", &image, &[0x1020], &[]);
    assert_eq!(
        export.refused[&0x1020],
        "returns edx:eax, and its callers through a pointer are unknown"
    );
}

#[test]
fn a_shared_block_epilogue_keeps_a_possible_integer_pair() {
    // Every path shifts EDX before the shared epilogue. Block dispatch
    // still carries incoming EDX in the same slot used at the return.
    let mut code = vec![0x31, 0xc0]; // xor eax,eax
    code.extend([0xd1, 0xea, 0x73, 1, 0x40].repeat(12)); // shr edx,1; jnc skip; inc eax
    code.extend([0x83, 0xc0, 7, 0xc3]); // add eax,7; ret
    let image = with_data(image(&[(0x20, &code)]), &[0x1020]);
    let profile = Profile::from_toml(
        "[analysis]\nbridge_calls=true\nbranch_joins=false\nmax_expanded_instructions=65536\nblock_loops=true",
    )
    .unwrap();
    let export = clean(
        &image,
        &[0x1020].into(),
        &profile,
        None,
        &BTreeMap::new(),
        Some(&Binding::default()),
    )
    .unwrap();
    assert_eq!(
        export.refused[&0x1020],
        "returns edx:eax, and its callers through a pointer are unknown"
    );
}

#[test]
fn address_taken_float_results_stay_even_when_direct_callers_ignore_them() {
    for (register, code, ignored, class) in [
        (
            "st0",
            &[0x8d, 0x42, 1, 0xd9, 0xe8, 0xc3][..], // lea eax,[edx+1]; fld1; ret
            &[0xdd, 0xd8][..],                      // fstp st(0)
            "possible x87 result through a pointer",
        ),
        (
            "xmm0_0",
            &[0x8d, 0x42, 1, 0x0f, 0x57, 0xc0, 0xc3],
            &[0x0f, 0x57, 0xc0], // xorps xmm0,xmm0
            "possible XMM result through a pointer",
        ),
    ] {
        let direct = [CALL_SCRATCH, ignored, &[0xc3]].concat();
        let stored = [
            &[0xc7, 0, 0x20, 0x10, 0, 0][..], // mov dword [eax],1020
            &[0xe8, 0x15, 0, 0, 0],           // call 1020
            ignored,
            &[0xc3],
        ]
        .concat();
        // A stored address can be used by another caller even if the visible
        // call overwrites the register or pops the unused x87 value.
        let cases = [
            ("slot", with_data(image(&[(0x20, code)]), &[0x1020])),
            (
                "slot-and-direct",
                with_data(image(&[(0, &direct), (0x20, code)]), &[0x1020]),
            ),
            ("store-and-direct", image(&[(0, &stored), (0x20, code)])),
        ];
        for (case, image) in cases {
            let export = bound(&format!("{case}-{register}"), &image, &[0x1020], &[]);
            let why = &export.refused[&0x1020];
            assert_eq!(
                why,
                &format!("returns {register}, and its callers through a pointer are unknown")
            );
            assert_eq!(oxidise::binary::clean::survey::class(why), class);
        }
        let declared = Binding {
            results: [(0x1020, 32)].into(),
            ..Binding::default()
        };
        let image = with_data(image(&[(0x20, code)]), &[0x1020]);
        let export = clean(
            &image,
            &[0x1020].into(),
            &profile(),
            None,
            &BTreeMap::new(),
            Some(&declared),
        )
        .unwrap();
        let [f] = &export.functions[..] else {
            panic!("{:?}", export.refused);
        };
        assert!(f.signature.ends_with("-> u32"), "{}", f.signature);
    }
}

#[test]
fn a_call_already_using_the_host_does_not_widen_the_linked_result() {
    // The first caller needs xmm2_0 after an import that invalidates it.
    let first = &[0xe8, 0x1b, 0, 0, 0, 0xf3, 0x0f, 0x2c, 0xc2, 0xc3];
    // The second needs the same lane and all of xmm0 at its next call.
    let second = &[0xe8, 0x0b, 0, 0, 0, 0xe8, 0x26, 0, 0, 0, 0xc3];
    let callee = &[0xff, 0x15, 0x04, 0x30, 0, 0, 0xc3];
    let consumer = &[
        0x0f, 0x11, 0x01, // movups [ecx],xmm0
        0xf3, 0x0f, 0x11, 0x11, // movss [ecx],xmm2
        0xc3,
    ];
    let image = with_data(
        image(&[(0, first), (0x10, second), (0x20, callee), (0x40, consumer)]),
        &[0x1020, 0],
    );
    let binding = Binding {
        externals: "[[external]]\nname='read_word'\nslot=0x3004\nabi='cdecl'\nargs=[]\nresult='u32'".into(),
        imports: [(0x3004, 0)].into(),
        ..Binding::default()
    };
    let mut settings = profile();
    settings.analysis.max_leaf_instructions = 0;
    let export = clean(
        &image,
        &[0x1000, 0x1010, 0x1020].into(),
        &settings,
        None,
        &[(0x1020, "_step@0".into())].into(),
        Some(&binding),
    )
    .unwrap();
    assert_eq!(
        export.refused[&0x1020],
        "cannot prove it returns xmm2_0 on every path"
    );
    assert!(export.refused.contains_key(&0x1010));
}

#[test]
fn an_import_can_leave_a_potential_xmm_result_unproven() {
    let callback = &[
        0x85, 0xc9, // test ecx,ecx
        0x74, 7, // jz the import path
        0xf3, 0x0f, 0x2a, 0xc2, // cvtsi2ss xmm0,edx
        0x31, 0xc0, 0xc3, // xor eax,eax; ret
        0xff, 0x15, 0x04, 0x30, 0, 0, // call [3004]
        0xc3,
    ];
    let image = with_data(image(&[(0x20, callback)]), &[0x1020, 0]);
    let binding = Binding {
        externals: "[[external]]\nname='read_word'\nslot=0x3004\nabi='cdecl'\nargs=[]\nresult='u32'".into(),
        imports: [(0x3004, 0)].into(),
        ..Binding::default()
    };
    let export = clean(
        &image,
        &[0x1020].into(),
        &profile(),
        None,
        &BTreeMap::new(),
        Some(&binding),
    )
    .unwrap();
    assert_eq!(
        export.refused[&0x1020],
        "cannot prove it returns xmm0_0 on every path"
    );
}

#[test]
fn an_interior_decode_cannot_supply_a_caller_for_clean_results() {
    let target = &[0x8d, 0x42, 1, 0x31, 0xc9, 0xc3]; // lea eax,[edx+1]; xor ecx,ecx; ret
    let mut profile = profile();
    profile.analysis.exclude_instruction_interiors = true;
    // At 1001 the bytes decode as call 1020; ret. The accepted entry at 1000
    // instead starts with mov eax,1ae8h.
    let only_interior = &[0xb8, 0xe8, 0x1a, 0, 0, 0x90, 0xc3];
    let also_direct = &[
        0xb8, 0xe8, 0x1a, 0, 0, 0, 0xc3, // mov eax,1ae8h; add bl,al
        0xe8, 0x14, 0, 0, 0, // call 1020
        0x31, 0xc9, 0xc3, // xor ecx,ecx; ret
    ];
    for (root, known) in [(&only_interior[..], false), (&also_direct[..], true)] {
        let image = with_data(image(&[(0, root), (0x20, target)]), &[0x1001, 0x1001]);
        let export = clean(
            &image,
            &[0x1020].into(),
            &profile,
            None,
            &BTreeMap::new(),
            Some(&Binding::default()),
        )
        .unwrap();
        if known {
            assert_eq!(export.functions.len(), 1, "{:?}", export.refused);
        } else {
            assert_eq!(export.refused[&0x1020], "also returns ecx");
        }
    }
}

#[test]
fn an_unread_xmm_lane_and_x87_value_are_left_out() {
    let callee = &[
        0xeb, 0x00, // keep the x87 leaf in a separate block
        0x8d, 0x42, 1, // lea eax,[edx+1]
        0xf3, 0x0f, 0x2a, 0xc2, // cvtsi2ss xmm0,edx
        0xd9, 0xe8, // fld1
        0xc3,
    ];
    let export = |after: &[u8]| {
        let pop = &[0xdd, 0xd8, 0xc3]; // fstp st(0); ret
        let caller = [CALL_SCRATCH, after, pop].concat();
        let image = image(&[(0, &caller), (0x20, callee)]);
        // Keep the call visible to result recovery.
        let mut settings = profile();
        settings.analysis.max_leaf_instructions = 0;
        let binding = Binding {
            results: [(0x1000, 32)].into(),
            ..Binding::default()
        };
        clean(
            &image,
            &[0x1000, 0x1020].into(),
            &settings,
            None,
            &BTreeMap::new(),
            Some(&binding),
        )
        .unwrap()
    };
    // Overwrite xmm0 before using it. Popping st(0) does not use its value.
    let unread = &[0x0f, 0x57, 0xc0, 0xf3, 0x0f, 0x2c, 0xc0];
    let clean = export(unread);
    let Some(f) = clean.functions.iter().find(|f| f.entry == 0x1020) else {
        panic!("{:?}", clean.refused);
    };
    assert!(f.signature.ends_with("-> u32"), "{}", f.signature);
    all_equal(&clean, "unused-float-registers-replay");
    // cvttss2si eax,xmm0; xorps xmm0,xmm0
    let read = export(&[0xf3, 0x0f, 0x2c, 0xc0, 0x0f, 0x57, 0xc0]);
    let Some(single) = read.functions.iter().find(|f| f.entry == 0x1020) else {
        panic!("{:?}", read.refused)
    };
    assert!(single.signature.ends_with("-> f32"), "{}", single.signature);
    all_equal(&read, "read-xmm");
}

#[test]
fn a_callerless_entry_keeps_potential_float_and_integer_results() {
    for (code, register) in [
        (&[0xd9, 0xe8, 0xc3][..], "st0"),          // fld1; ret
        (&[0x0f, 0x57, 0xc0, 0xc3][..], "xmm0_0"), // xorps xmm0,xmm0; ret
        (&[0x8d, 0x42, 1, 0x31, 0xd2, 0xc3][..], "edx"), // lea eax,[edx+1]; xor edx,edx; ret
    ] {
        let image = image(&[(0x20, code)]);
        for profile in [profile(), Profile::default()] {
            for binding in [None, Some(Binding::default())] {
                let export = clean(
                    &image,
                    &[0x1020].into(),
                    &profile,
                    None,
                    &BTreeMap::new(),
                    binding.as_ref(),
                )
                .unwrap();
                assert!(export.functions.is_empty());
                let why = &export.refused[&0x1020];
                assert!(why.contains(register), "{why}");
            }
        }
    }
}

#[test]
fn an_image_entry_keeps_registers_even_with_an_observed_caller() {
    let caller = [CALL_SCRATCH, CLEAR_SCRATCH, &[0xc3]].concat();
    let mut image = image(&[(0, &caller), (0x20, SCRATCH)]);
    image[24..28].copy_from_slice(&0x1020u32.to_le_bytes());
    let export = bound("image-entry-results", &image, &[0x1000, 0x1020], &[]);
    let why = &export.refused[&0x1020];
    assert!(why.starts_with("also returns ") && why.contains("ecx"), "{why}");
}

#[test]
fn a_refused_caller_a_tail_caller_and_undecoded_code_keep_results() {
    let reach = &[0xe8, 0x36, 0, 0, 0]; // call 1040 from 1005
    for (name, reach, other) in [
        (
            "refused-caller",
            &reach[..],
            &[0xe8, 0xdb, 0xff, 0xff, 0xff, 0x0f, 0x0b][..],
        ),
        (
            "tail-caller",
            &reach[..],
            &[0xe9, 0xdb, 0xff, 0xff, 0xff][..],
        ),
        (
            "undecoded-caller",
            &[][..],
            &[0xe8, 0xdb, 0xff, 0xff, 0xff, 0xc3][..],
        ),
    ] {
        let caller = [CALL_SCRATCH, reach, CLEAR_SCRATCH, &[0xc3]].concat();
        let image = image(&[(0, &caller), (0x20, SCRATCH), (0x40, other)]);
        let export = bound(name, &image, &[0x1020], &[]);
        let why = &export.refused[&0x1020];
        assert!(
            why.starts_with("also returns ") && why.contains("ecx"),
            "{name}: {why}"
        );
    }
}

#[test]
fn recursion_stays_conservative_alongside_an_unread_direct_call() {
    // Recurse once when ecx is nonzero, then set the ordinary result and ecx.
    let prefix = &[
        0x85, 0xc9, 0x74, 7, 0x31, 0xc9, 0xe8, 0xf5, 0xff, 0xff, 0xff,
    ][..];
    let recursive = [prefix, SCRATCH].concat();
    let caller = [CALL_SCRATCH, CLEAR_SCRATCH, &[0xc3]].concat();
    let image = image(&[(0, &caller), (0x20, &recursive)]);
    let export = bound("recursive-caller", &image, &[0x1020], &[]);
    let why = &export.refused[&0x1020];
    assert!(why.contains("host") || why.contains("recursive"), "{why}");
}

/// The files to publish are a crate that compiles.
fn compiles(export: &Export, name: &str) {
    let root = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
    let mut modules = BTreeMap::<&str, String>::new();
    std::fs::create_dir_all(&root).unwrap();
    for f in &export.functions {
        let (module, name) = f.file.trim_end_matches(".rs").split_once('/').unwrap();
        std::fs::create_dir_all(root.join(module)).unwrap();
        std::fs::write(root.join(&f.file), &f.source).unwrap();
        *modules.entry(module).or_default() += &format!("mod {name};\npub use {name}::{name};\n");
    }
    let mut library = String::from("pub mod owners;\n");
    for (module, text) in modules {
        std::fs::write(root.join(module).join("mod.rs"), text).unwrap();
        library += &format!("pub mod {module};\n");
    }
    let owners = export
        .extra
        .iter()
        .find(|(path, _)| path == "src/owners.rs");
    std::fs::write(root.join("owners.rs"), &owners.unwrap().1).unwrap();
    std::fs::write(root.join("lib.rs"), library).unwrap();
    let built = std::process::Command::new("rustc")
        .args(["--edition", "2024", "--crate-type", "rlib", "-o"])
        .args([root.join("plain.rlib"), root.join("lib.rs")])
        .output()
        .unwrap();
    let why = String::from_utf8_lossy(&built.stderr);
    assert!(built.status.success(), "{why}");
    std::fs::remove_dir_all(root).unwrap();
}

fn squeezed(export: &Export) -> String {
    let all = export.functions.iter().map(|f| f.source.as_str());
    all.collect::<String>().replace(char::is_whitespace, "")
}

// Calls the function that a door holds with the door's size, at 0x10a0.
const OPEN: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x85, 0xc0, // test eax,eax
    0x74, 5, // jz c
    0xff, 0x31, // push dword [ecx]
    0xff, 0xd0, // call eax
    0xc3, // ret
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Gives it the function at 0x10d0, at 0x10c0.
const SET: &[u8] = &[0xc7, 0x41, 4, 0xd0, 0x10, 0, 0, 0xc3];
const TWICE: &[u8] = &[
    0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
    0x03, 0xc0, // add eax,eax
    0xc2, 4, 0, // ret 4
];
// Gives it whatever the caller passes, at 0x10e0.
const SET_ANY: &[u8] = &[
    0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
    0x89, 0x41, 4, // mov [ecx+4],eax
    0xc2, 4, 0, // ret 4
];

/// A call through a declared field becomes a call of what the field holds. A
/// function stored there is known by name, anything else is refused.
#[test]
fn a_field_that_holds_a_function_is_called_and_set() {
    let image = image(&[(0xa0, OPEN), (0xc0, SET), (0xd0, TWICE), (0xe0, SET_ANY)]);
    let entries = [0x10a0, 0x10c0, 0x10d0, 0x10e0];
    let mut files = [
        ("owners.tsv", "Door\tdoor\t8\ta\tb\tt\t\t\n"),
        (
            "fields.tsv",
            "Door\tsize\t0\t4\tu32\t\tt\t\t\nDoor\ton_open\t4\t4\tu32\t\tt\t\t\n",
        ),
        (
            "params.tsv",
            "000010a0\tecx\tDoor\n000010c0\tecx\tDoor\n000010e0\tecx\tDoor\n",
        ),
        ("callbacks.tsv", "Door\ton_open\topened\t1\tstdcall\tu32\n"),
    ];
    let export = bound("callbacks", &image, &entries, &files);
    let refused: Vec<_> = export.refused.iter().collect();
    let [(0x10e0, why)] = refused[..] else {
        panic!("{refused:?}");
    };
    let unknown = "sets the function in Door.on_open to something unknown";
    assert!(why.contains(unknown), "{why}");
    let all = squeezed(&export);
    let call = ".on_open.as_mut().ok_or(Outside::Tag)?.opened(";
    assert!(all.contains(call), "{all}");
    let store = ".on_open=Some(Box::new(|argument_1:u32|";
    assert!(all.contains(store), "{all}");
    assert!(!all.contains("memory") && !all.contains("Held"), "{all}");
    all_equal(&export, "callbacks-replay");
    compiles(&export, "callbacks-plain");

    // Without the row the word is a number, and a number cannot be called.
    files[3].1 = "";
    let export = bound("no-callbacks", &image, &entries, &files);
    let why = &export.refused[&0x10a0];
    assert!(why.contains("calls through a pointer"), "{why}");
}

// Calls the function in row ECX and column EDX of a table, at 0x10a0.
const STEP: &[u8] = &[
    0x6b, 0xc9, 3, // imul ecx,ecx,3
    0x03, 0xca, // add ecx,edx
    0x52, // push edx
    0xff, 0x14, 0x8d, 0, 0, 0x46, 0, // call [ecx*4+460000]
    0xc3,
];

// The same without a result.
const STEP_ONLY: &[u8] = &[
    0x6b, 0xc9, 3, // imul ecx,ecx,3
    0x03, 0xca, // add ecx,edx
    0x52, // push edx
    0xff, 0x14, 0x8d, 0, 0, 0x46, 0, // call [ecx*4+460000]
    0x33, 0xc0, // xor eax,eax
    0xc3,
];

/// A table of functions that the program can write is one object, and a call
/// through it says which function by its index.
#[test]
fn a_call_through_a_table_in_memory_passes_the_index() {
    let cases = [("u32", "dispatch", STEP), ("", "dispatch-only", STEP_ONLY)];
    for (result, name, code) in cases {
        let image = with_caller(image(&[(0xa0, code)]), 0x10a0, 0);
        let row = format!("00460000\t4\t3\tstep\t1\tstdcall\t{result}\n");
        let export = bound(name, &image, &[0x10a0], &[("dispatch.tsv", &row)]);
        assert!(export.refused.is_empty(), "{:?}", export.refused);
        let all = squeezed(&export);
        assert!(all.contains(".dispatch.step("), "{all}");
        assert!(all.contains("wrapping_mul(3"), "{all}");
        assert!(!all.contains("memory") && !all.contains("0x46"), "{all}");
        all_equal(&export, &format!("{name}-replay"));
        compiles(&export, &format!("{name}-plain"));
    }

    let export = bound("no-dispatch", &image(&[(0xa0, STEP)]), &[0x10a0], &[]);
    let why = &export.refused[&0x10a0];
    assert!(why.contains("calls through a pointer"), "{why}");
}

/// Exports the function at 0x1000, with three floats and a word as globals.
fn machine(code: &[u8], signature: Option<&str>) -> Export {
    let image = with_caller(image(&[(0, code)]), 0x1000, 0);
    let globals = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource
00460000\t4\tPanel\tdepth\tscalar\t\t\tf32\tt
00460004\t4\tPanel\tlimit\tscalar\t\t\tf32\tt
00460008\t4\tPanel\ttotal\tscalar\t\t\tf32\tt
0046000c\t4\tPanel\tcount\tscalar\t\t\tu32\tt
00460010\t16\tPanel\tfrom\tarray\t4\t4\tf32\tt
00460020\t16\tPanel\tto\tarray\t4\t4\tf32\tt
";
    let binding = Binding {
        globals: oxidise::binary::clean::bind::globals(globals).unwrap(),
        ..Binding::default()
    };
    let table = signature.map(|signature| {
        let head = "entry\tmodule\tmangled\tsignature";
        Table::from_tsv(&format!("{head}\n00001000\tpanel\t{signature}\n")).unwrap()
    });
    let names = [(0x1000, "panel_step".to_owned())].into();
    let entries = [0x1000].into();
    clean(&image, &entries, &profile(), table, &names, Some(&binding)).unwrap()
}

/// Its source without spaces, after a replay against the lifted code.
fn accepted(export: &Export, name: &str) -> String {
    let [f] = &export.functions[..] else {
        panic!("{:?}", export.refused);
    };
    let text = compared(export, name);
    assert!(text.contains("\t20000/20000\t"), "{text}\n{}", f.source);
    f.source.replace(char::is_whitespace, "")
}

fn refused(export: &Export, why: &str) {
    assert!(
        export.functions.is_empty(),
        "{}",
        export.functions[0].source
    );
    let reason = &export.refused[&0x1000];
    assert!(reason.contains(why), "{reason}");
}

#[test]
fn sixteen_bytes_at_once_are_the_fields_they_cover() {
    let copy = |to: u8| {
        [
            0x0f, 0x10, 0x05, 0x10, 0, 0x46, 0, // movups xmm0,[460010]
            0x0f, 0x11, 0x05, to, 0, 0x46, 0, // movups [4600..],xmm0
            0xc3,
        ]
    };
    let source = accepted(&machine(&copy(0x20), None), "vector");
    assert!(source.contains(".to"), "{source}");
    // Past the end of the last field.
    refused(&machine(&copy(0x24), None), "");
}

#[test]
fn a_locked_increment_is_a_read_and_a_write() {
    let code = [0xf0, 0xff, 0x05, 0x0c, 0, 0x46, 0, 0xc3]; // lock inc [46000c]
    let source = accepted(&machine(&code, None), "locked");
    assert!(source.contains(".count"), "{source}");
    // rdtsc; mov [46000c],eax; ret
    let code = [0x0f, 0x31, 0xa3, 0x0c, 0, 0x46, 0, 0xc3];
    refused(&machine(&code, None), "Timestamp");
}

#[test]
fn an_x87_comparison_needs_only_the_bits_that_are_tested() {
    let code = |mask: u8| {
        [
            0xd9, 0x05, 0, 0, 0x46, 0, // fld dword [460000]
            0xd8, 0x1d, 4, 0, 0x46, 0, // fcomp dword [460004]
            0xdf, 0xe0, // fnstsw ax
            0xf6, 0xc4, mask, // test ah,mask
            0x75, 10, // jne 1d
            0xc7, 0x05, 0x0c, 0, 0x46, 0, 1, 0, 0, 0, // mov dword [46000c],1
            0xc3,
        ]
    };
    let nothing = Some("?step@@YGXXZ\tvoid __stdcall step(void)");
    let source = accepted(&machine(&code(0x41), nothing), "status");
    assert!(source.contains(".count=1"), "{source}");
    // The top of the stack is in the word as well.
    refused(&machine(&code(0x30), nothing), "X87Status");
    // Here the whole word is returned.
    let word = Some("?step@@YGIXZ\tunsigned int __stdcall step(void)");
    refused(&machine(&code(0x41), word), "X87Status");
}

#[test]
fn a_loaded_float_is_returned_as_one() {
    let float = Some("?depth@@YGMXZ\tfloat __stdcall depth(void)");
    // fld dword [460000]; ret
    let code = [0xd9, 0x05, 0, 0, 0x46, 0, 0xc3];
    let export = machine(&code, float);
    accepted(&export, "float");
    let signature = &export.functions[0].signature;
    assert!(signature.ends_with("-> f32"), "{signature}");
    // fld dword [460000]; fadd dword [460004]; ret
    let code = [0xd9, 0x05, 0, 0, 0x46, 0, 0xd8, 0x05, 4, 0, 0x46, 0, 0xc3];
    refused(&machine(&code, float), "may not fit its type");
}

#[test]
fn a_float_becomes_a_number_as_sse_does_it() {
    let code = [
        0xf3, 0x0f, 0x2c, 0x05, 0, 0, 0x46, 0, // cvttss2si eax,[460000]
        0xa3, 0x0c, 0, 0x46, 0, // mov [46000c],eax
        0xc3,
    ];
    let source = accepted(&machine(&code, None), "truncated");
    assert!(source.contains("Float32::trunc_i32("), "{source}");
}

#[test]
fn x87_arithmetic_keeps_its_precision() {
    let code = [
        0xd9, 0x05, 0, 0, 0x46, 0, // fld dword [460000]
        0xd8, 0x05, 4, 0, 0x46, 0, // fadd dword [460004]
        0xd9, 0x1d, 8, 0, 0x46, 0, // fstp dword [460008]
        0xc3,
    ];
    let source = accepted(&machine(&code, None), "extended");
    assert!(source.contains("Extended::from_f32("), "{source}");
    // fld dword [460000]; fsin; fstp dword [460008]; ret
    let code = [
        0xd9, 0x05, 0, 0, 0x46, 0, 0xd9, 0xfe, 0xd9, 0x1d, 8, 0, 0x46, 0, 0xc3,
    ];
    refused(&machine(&code, None), "Sine");
}

// Finds the size of the leaf above it, at 0x10a0.
const ABOVE: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x8b, 0x00, // mov eax,[eax]
    0xc3,
];
// Gives its stem its own size, if there is one, at 0x10b0.
const GROW: &[u8] = &[
    0x8b, 0x41, 12, // mov eax,[ecx+12]
    0x85, 0xc0, // test eax,eax
    0x74, 4, // jz b
    0x8b, 0x11, // mov edx,[ecx]
    0x89, 0x10, // mov [eax],edx
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Makes that leaf the one beside it, at 0x10c0.
const COPY: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x89, 0x41, 8, // mov [ecx+8],eax
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Whether both are the same leaf, at 0x10d0.
const SAME: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x3b, 0x41, 8, // cmp eax,[ecx+8]
    0x0f, 0x94, 0xc0, // sete al
    0x0f, 0xb6, 0xc0, // movzx eax,al
    0xc3,
];
// Lets the leaf above it grow its stem, at 0x10e0.
const GROW_ABOVE: &[u8] = &[
    0x8b, 0x49, 4, // mov ecx,[ecx+4]
    0xe8, 0xc8, 0xff, 0xff, 0xff, // call 10b0
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Puts nothing above it, at 0x10f0.
const CUT: &[u8] = &[
    0xc7, 0x41, 4, 0, 0, 0, 0, // mov dword [ecx+4],0
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Puts itself above it, at 0x1100.
const LOOP_BACK: &[u8] = &[
    0x89, 0x49, 4, // mov [ecx+4],ecx
    0x33, 0xc0, // xor eax,eax
    0xc3,
];

// Adds the size of the leaf above it to that of the one beside it.
const BOTH: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x8b, 0x51, 8, // mov edx,[ecx+8]
    0x8b, 0x00, // mov eax,[eax]
    0x03, 0x02, // add eax,[edx]
    0xc3,
];
// Gives the leaf above it its own size, which can be itself.
const GROW_LEAF: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x8b, 0x11, // mov edx,[ecx]
    0x89, 0x10, // mov [eax],edx
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Gives the left leaf of a twig the size of the right one.
const EVEN: &[u8] = &[
    0x8b, 0x01, // mov eax,[ecx]
    0x8b, 0x51, 4, // mov edx,[ecx+4]
    0x8b, 0x12, // mov edx,[edx]
    0x89, 0x10, // mov [eax],edx
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// Gives the leaf at a fixed address the size of the one above.
const GROW_FIRST: &[u8] = &[
    0x8b, 0x41, 4, // mov eax,[ecx+4]
    0x8b, 0x00, // mov eax,[eax]
    0xa3, 0, 0, 0x46, 0, // mov [460000],eax
    0x33, 0xc0, // xor eax,eax
    0xc3,
];
// The size of a leaf, or 0 without one, at 0x1160.
const SIZE_OF: &[u8] = &[
    0x33, 0xc0, // xor eax,eax
    0x85, 0xc9, // test ecx,ecx
    0x74, 2, // jz b
    0x8b, 0x01, // mov eax,[ecx]
    0xc3,
];
// The same for the leaf above it, at 0x1170.
const SIZE_ABOVE: &[u8] = &[
    0x8b, 0x49, 4, // mov ecx,[ecx+4]
    0xe8, 0xe8, 0xff, 0xff, 0xff, // call 1160
    0xc3,
];

const LEAF: [(&str, &str); 2] = [
    (
        "owners.tsv",
        "Leaf\tleaf\t16\ta\tb\tt\t\t\nStem\tstem\t4\ta\tb\tt\t\t\nTwig\ttwig\t8\ta\tb\tt\t\t\n",
    ),
    (
        "fields.tsv",
        "Leaf\tsize\t0\t4\tu32\t\tt\t\t\nLeaf\tparent\t4\t4\tu32\tLeaf\tt\t\t\nLeaf\tsibling\t8\t4\tu32\tLeaf\tt\t\t\nLeaf\tstem\t12\t4\tu32\tStem\tt\t\t\nStem\twidth\t0\t4\tu32\t\tt\t\t\nTwig\tleft\t0\t4\tu32\tLeaf\tt\t\t\nTwig\tright\t4\t4\tu32\tLeaf\tt\t\t\n",
    ),
];

/// A field that leads to an object of another owner is a handle, so a type can
/// lead to itself. A function that follows one takes the object as well.
#[test]
fn a_field_that_leads_to_another_object_is_a_handle() {
    let image = image(&[
        (0xa0, ABOVE),
        (0xb0, GROW),
        (0xc0, COPY),
        (0xd0, SAME),
        (0xe0, GROW_ABOVE),
        (0xf0, CUT),
    ]);
    let entries = [0x10a0, 0x10b0, 0x10c0, 0x10d0, 0x10e0, 0x10f0];
    let inputs: String = entries.map(|at| format!("{at:08x}\tecx\tLeaf\n")).concat();
    let files = [LEAF[0], LEAF[1], ("params.tsv", inputs.as_str())];
    let export = bound("handles", &image, &entries, &files);
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    assert_eq!(export.functions.len(), entries.len());
    let source = |entry: u32| {
        let f = export.functions.iter().find(|f| f.entry == entry).unwrap();
        f.source.replace(char::is_whitespace, "")
    };
    let owners = export.extra.iter().find(|(path, _)| path == "src/owners.rs");
    let owners = owners.unwrap().1.replace(char::is_whitespace, "");
    assert!(owners.contains("pubparent:LeafHandle,"), "{owners}");
    assert!(owners.contains("pubsibling:LeafHandle,"), "{owners}");

    // It reads through one, and writes through one that it tests first.
    let above = source(0x10a0);
    assert!(above.contains("parent:Option<&Leaf>"), "{above}");
    assert!(above.contains("parent.ok_or(Outside::Null)?.size"), "{above}");
    let grow = source(0x10b0);
    assert!(grow.contains("mutstem:Option<&mutStem>"), "{grow}");
    assert!(grow.contains("StemHandle::NULL"), "{grow}");
    // Its caller has to know that stem too.
    let grow_above = source(0x10e0);
    assert!(
        grow_above.contains("mutparent_stem:Option<&mutStem>"),
        "{grow_above}"
    );
    // The rest needs no other object.
    for entry in [0x10c0, 0x10d0, 0x10f0] {
        assert!(!source(entry).contains("Option<"), "{}", source(entry));
    }
    assert!(source(0x10c0).contains(".sibling="), "{}", source(0x10c0));
    assert!(source(0x10d0).contains("=="), "{}", source(0x10d0));
    assert!(
        source(0x10f0).contains(".parent=LeafHandle::NULL"),
        "{}",
        source(0x10f0)
    );
    compiles(&export, "handles-plain");
    all_equal(&export, "handles-replay");
}

/// Two handles can lead to one object, which nothing changes here.
#[test]
fn objects_that_are_only_read_can_be_one() {
    let image = image(&[(0x120, BOTH)]);
    let files = [LEAF[0], LEAF[1], ("params.tsv", "00001120\tecx\tLeaf\n")];
    let export = bound("one-object", &image, &[0x1120], &files);
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let source = &export.functions[0].source;
    assert!(source.contains("parent: Option<&Leaf>"), "{source}");
    assert!(source.contains("sibling: Option<&Leaf>"), "{source}");
    compiles(&export, "one-object-plain");
    let text = compared(&export, "one-object-replay");
    assert!(text.contains("one object twice"), "{text}");
    all_equal(&export, "one-object-equal");
}

/// Nothing can change an object that the function may have a second time.
#[test]
fn an_object_that_may_be_another_stays_unchanged() {
    let globals = "00460000\t16\tGrove\tfirst\tscalar\t\t\tLeaf\tt\n";
    let refused = |name: &str, code: &[u8], ty: &str, pair: [&str; 2]| {
        let image = image(&[(0x140, code)]);
        let input = format!("00001140\tecx\t{ty}\n");
        let files = [
            LEAF[0],
            LEAF[1],
            ("globals.tsv", globals),
            ("params.tsv", input.as_str()),
        ];
        let export = bound(name, &image, &[0x1140], &files);
        assert!(export.functions.is_empty(), "{}", export.functions[0].source);
        let why = &export.refused[&0x1140];
        assert!(why.contains("can be the same object"), "{why}");
        for one in pair {
            assert!(why.contains(&format!("`{one}`")), "{why}");
        }
    };
    refused("with-itself", GROW_LEAF, "Leaf", ["ecx", "parent"]);
    refused("two-handles", EVEN, "Twig", ["left", "right"]);
    refused("with-global", GROW_FIRST, "Leaf", ["grove", "parent"]);
}

/// A function that only hands a handle on does not stop where it is null.
#[test]
fn null_gets_to_the_function_that_tests_it() {
    let image = image(&[(0x160, SIZE_OF), (0x170, SIZE_ABOVE)]);
    let files = [LEAF[0], LEAF[1], ("params.tsv", "00001170\tecx\tLeaf\n")];
    let export = bound("null", &image, &[0x1160, 0x1170], &files);
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let source = |entry: u32| {
        let f = export.functions.iter().find(|f| f.entry == entry).unwrap();
        f.source.replace(char::is_whitespace, "")
    };
    let size_of = source(0x1160);
    assert!(size_of.contains(":LeafHandle,"), "{size_of}");
    assert!(size_of.contains("leaf:Option<&Leaf>"), "{size_of}");
    let above = source(0x1170);
    assert!(above.contains("parent:Option<&Leaf>"), "{above}");
    assert!(!above.contains("ok_or"), "{above}");
    compiles(&export, "null-plain");
    all_equal(&export, "null-replay");
}

const PEAR: [(&str, &str); 3] = [
    (
        "owners.tsv",
        "Pear\tpear\t8\ta\tb\tt\t\t\nSeed\tseed\t8\ta\tb\tt\t\t\n",
    ),
    (
        "fields.tsv",
        "Pear\tseed\t0\t4\tu32\tSeed\tt\t\t\nPear\tsize\t4\t4\tu32\t\tt\t\t\nSeed\twidth\t0\t4\tu32\t\tt\t\t\nSeed\tweight\t4\t4\tu32\t\tt\t\t\n",
    ),
    ("variants.tsv", "Fruit\tPear\n"),
];

/// The seed of a pear can be another object that the function has too.
#[test]
fn what_a_tag_leads_to_stays_unchanged_beside_it() {
    // At 0x1160: mov eax,[ecx]; mov eax,[eax]; ret
    let read: &[u8] = &[0x8b, 0x01, 0x8b, 0x00, 0xc3];
    let export = |name: &str, code: &[u8]| {
        let image = image(&[(0x160, read), (0x170, code)]);
        let inputs = "00001160\tecx\tPear\n00001170\tecx\tPear\n00001170\tedx\tSeed\n";
        let globals = "00460000\t8\tOrchard\tfirst\tscalar\t\t\tSeed\tt\n";
        let files = [
            PEAR[0],
            PEAR[1],
            PEAR[2],
            ("params.tsv", inputs),
            ("globals.tsv", globals),
        ];
        bound(name, &image, &[0x1160, 0x1170], &files)
    };
    // mov eax,[ecx]; mov eax,[eax]; add eax,[edx]; ret
    let both = export("tag-read", &[0x8b, 0x01, 0x8b, 0x00, 0x03, 0x02, 0xc3]);
    assert!(both.refused.is_empty(), "{:?}", both.refused);
    compiles(&both, "tag-read-plain");
    all_equal(&both, "tag-read-replay");
    // mov dword [edx],5; mov eax,[ecx]; mov eax,[eax]; ret
    let beside: &[u8] = &[0xc7, 0x02, 5, 0, 0, 0, 0x8b, 0x01, 0x8b, 0x00, 0xc3];
    // mov dword [edx],5; call 1160; ret
    let callee: &[u8] = &[
        0xc7, 0x02, 5, 0, 0, 0, 0xe8, 0xe5, 0xff, 0xff, 0xff, 0xc3,
    ];
    // mov dword [460000],5; mov eax,[ecx]; mov eax,[eax]; ret
    let global: &[u8] = &[
        0xc7, 0x05, 0, 0, 0x46, 0, 5, 0, 0, 0, 0x8b, 0x01, 0x8b, 0x00, 0xc3,
    ];
    let cases = [
        ("tag-beside", beside, "`edx`"),
        ("tag-callee", callee, "`edx`"),
        ("tag-global", global, "`orchard`"),
    ];
    for (name, code, other) in cases {
        let export = export(name, code);
        let why = &export.refused[&0x1170];
        assert!(why.contains("can be the same object"), "{why}");
        assert!(why.contains(other), "{why}");
        // What only reads is as before.
        assert_eq!(export.functions.len(), 1);
    }
}

/// A tag has no null, so a function has to fail on one in the original.
#[test]
fn an_address_in_a_tag_is_followed_on_every_way() {
    let export = |name: &str, code: &[u8]| {
        let image = image(&[(0x160, code)]);
        let inputs = ("params.tsv", "00001160\tecx\tPear\n");
        let files = [PEAR[0], PEAR[1], PEAR[2], inputs];
        bound(name, &image, &[0x1160], &files)
    };
    // mov eax,[ecx]; cmp dword [ecx+4],0; jz b; mov eax,[eax]; ret;
    // b: xor eax,eax; ret
    let some = [
        0x8b, 0x01, 0x83, 0x79, 4, 0, 0x74, 3, 0x8b, 0x00, 0xc3, 0x33, 0xc0, 0xc3,
    ];
    let some = export("tag-some", &some);
    assert!(some.functions.is_empty(), "{}", some.functions[0].source);
    let why = &some.refused[&0x1160];
    assert!(why.contains("a tag has no null there"), "{why}");
    // The same with b: mov eax,[eax+4]; ret
    let every = [
        0x8b, 0x01, 0x83, 0x79, 4, 0, 0x74, 3, 0x8b, 0x00, 0xc3, 0x8b, 0x40, 4, 0xc3,
    ];
    let every = export("tag-every", &every);
    assert!(every.refused.is_empty(), "{:?}", every.refused);
    compiles(&every, "tag-every-plain");
    all_equal(&every, "tag-every-replay");
}

/// A reference does not say which object it is.
#[test]
fn an_address_is_no_handle() {
    let image = image(&[(0x100, LOOP_BACK)]);
    let files = [LEAF[0], LEAF[1], ("params.tsv", "00001100\tecx\tLeaf\n")];
    let export = bound("no-handle", &image, &[0x1100], &files);
    assert!(export.functions.is_empty());
    let why = &export.refused[&0x1100];
    assert!(why.contains("does not tell which Leaf"), "{why}");
}

#[test]
fn timestamp_returns_one_sample_through_the_typed_host() {
    let ticks = machine(
        &[0x0f, 0x31, 0xc3], // rdtsc; ret
        Some("?ticks@@YG_KXZ\tunsigned __int64 __stdcall ticks(void)"),
    );
    let source = accepted(&ticks, "clock-pair");
    assert!(source.contains("->u64"), "{source}");
    assert_eq!(
        source.matches("Unfinished::read_ticks()").count(),
        1,
        "{source}"
    );
    assert!(!source.contains("dynMemory"), "{source}");
    let elapsed = machine(
        // rdtsc; mov ecx,eax; rdtsc; sub eax,ecx; ret
        &[0x0f, 0x31, 0x89, 0xc1, 0x0f, 0x31, 0x29, 0xc8, 0xc3],
        Some("?elapsed@@YGKXZ\tunsigned long __stdcall elapsed(void)"),
    );
    let source = accepted(&elapsed, "clock-elapsed");
    assert_eq!(
        source.matches("Unfinished::read_ticks()").count(),
        2,
        "{source}"
    );
}

#[test]
fn an_observed_pair_survives_an_indirect_caller() {
    // The caller adds EDX to EAX. A second call through the table may
    // use either half, so keep both on the target.
    let caller = [CALL_SCRATCH, &[0x01, 0xd0], CLEAR_SCRATCH, &[0xc3]].concat();
    let callee = &[0x8d, 0x42, 1, 0x83, 0xc2, 2, 0xc3];
    let bytes = with_data(image(&[(0, &caller), (0x20, callee)]), &[0x1020]);
    let declared = [("door-returns.tsv", "00001000\teax\tt\n")];
    let export = bound("pair-reader", &bytes, &[0x1000, 0x1020], &declared);
    assert!(export.refused.is_empty(), "{:?}", export.refused);
    let f = export
        .functions
        .iter()
        .find(|f| f.entry == 0x1020)
        .unwrap_or_else(|| panic!("{:?}", export.refused));
    assert!(
        f.signature.contains("(u32, u32)") || f.signature.ends_with("u64"),
        "{}",
        f.signature
    );
    all_equal(&export, "observed-pair");
}

#[test]
fn a_float_reader_can_take_xmm0_only_when_eax_is_dead() {
    // lea eax,[edx+1]; cvtsi2ss xmm0,edx; ret
    let callee = &[0x8d, 0x42, 1, 0xf3, 0x0f, 0x2a, 0xc2, 0xc3];
    let run = |after: &[u8]| {
        let caller = [CALL_SCRATCH, after, &[0x0f, 0x57, 0xc0, 0xc3]].concat();
        let image = image(&[(0, &caller), (0x20, callee)]);
        let declared = Binding {
            results: [(0x1000, 32)].into(),
            ..Binding::default()
        };
        let mut settings = profile();
        settings.analysis.max_leaf_instructions = 0;
        clean(
            &image,
            &[0x1000, 0x1020].into(),
            &settings,
            None,
            &BTreeMap::new(),
            Some(&declared),
        )
        .unwrap()
    };
    // cvttss2si eax,xmm0
    let single = run(&[0xf3, 0x0f, 0x2c, 0xc0]);
    let target = |e: &Export| {
        e.functions
            .iter()
            .find(|f| f.entry == 0x1020)
            .map(|f| f.signature.clone())
    };
    assert!(
        target(&single).is_some_and(|s| s.ends_with("-> f32")),
        "{:?} {:?}",
        target(&single),
        single.refused
    );
    assert!(single.refused.is_empty(), "{:?}", single.refused);
    all_equal(&single, "read-single");
    // cvttss2si ecx,xmm0; add eax,ecx
    let both = run(&[0xf3, 0x0f, 0x2c, 0xc8, 0x01, 0xc8]);
    assert!(!target(&both).is_some_and(|s| s.ends_with("-> f32")));
}

#[test]
fn a_double_is_not_a_pair_or_a_single() {
    // fld1 leaves an exactly representable constant but the caller has
    // declared double precision. Never substitute a float or EDX:EAX.
    let export = machine(
        &[0xd9, 0xe8, 0xc3],
        Some("?wide@@YGNXZ\tdouble __stdcall wide(void)"),
    );
    refused(&export, "floating-point value of 64 bits");
}
