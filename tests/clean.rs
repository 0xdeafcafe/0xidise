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
    let image = image(&[
        (0, ADD),
        (0x20, ADD_FIVE),
        (0x40, GLOBAL),
        (0x60, ESCAPES),
        (0x80, WRITER),
    ]);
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
    let binding = Binding {
        owners: Default::default(),
        globals: Vec::new(),
        methods: Default::default(),
        inputs: BTreeMap::new(),
        names: BTreeMap::new(),
        variants: BTreeMap::new(),
    };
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
    let image = image(&[(0xa0, TAKE)]);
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
        methods: Default::default(),
        inputs: BTreeMap::new(),
        names: BTreeMap::new(),
        variants: BTreeMap::new(),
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

    let root = std::env::temp_dir().join(format!("oxidise-bound-{}", std::process::id()));
    for (path, text) in &export.extra {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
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
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("\t20000/20000\t"), "{text}");
    std::fs::remove_dir_all(root).unwrap();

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
