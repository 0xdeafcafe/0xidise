use oxidise::binary::{Externals, Profile, translate_linux};
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

// One RX load, no section headers. The byte before the entry would consume
// the first four bytes of the program as a MOV immediate in a linear sweep.
fn image(code: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; 0x100];
    bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    for (offset, value) in [
        (16, 0x0003_0002u32),
        (20, 1),
        (24, 0x1001),
        (28, 52),
        (40, 0x0020_0034),
        (44, 1),
        (52, 1),
        (56, 0x100),
        (60, 0x1000),
        (68, code.len() as u32 + 1),
        (72, code.len() as u32 + 1),
        (76, 5),
        (80, 4),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    bytes.push(0xb8);
    bytes.extend_from_slice(code);
    bytes
}

#[test]
fn rejects_pie_dynamic_and_writable_code() {
    for (index, value) in [(16, 3), (76, 7), (44, 2)] {
        let mut bytes = image(&[0xc3]);
        bytes[index] = value;
        bytes[84] = 3; // PT_INTERP if the count is two
        assert!(translate_linux(&bytes, &Profile::default(), &Externals::default()).is_err());
    }
}

#[test]
fn executable_works_even_with_no_structured_entry_and_traps_only_on_taken_paths() {
    let bytes = image(&[
        0x8b, 0x04, 0x24, // argc
        0x83, 0xf8, 1, 0x75, 2, 0x0f, 0x0b, // no argument => UD2
        0x83, 0xf8, 2, 0x74, 17, // one argument => echo
        0x83, 0xf8, 3, 0x75, 5, 0xa3, 0, 0x10, 0, 0, // RX store
        0xb8, 255, 255, 255, 255, 0xcd, 0x80, // unknown syscall
        0x83, 0xec, 8, 0x89, 0xe1, // reserve eight bytes on the guest stack
        0x31, 0xdb, 0xba, 8, 0, 0, 0, 0xb8, 3, 0, 0, 0, 0xcd, 0x80, // read
        0x85, 0xc0, 0x74, 12, // end of input
        0x89, 0xc2, 0x43, 0xb8, 4, 0, 0, 0, 0xcd, 0x80, // write
        0xeb, 0xe2, // repeat
        0xbb, 7, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0xcd, 0x80, // exit(7)
    ]);
    let dir = std::env::temp_dir().join(format!("oxidise-runner-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let input = dir.join("echo.elf");
    let out = dir.join("rust");
    fs::write(&input, bytes).unwrap();
    let export = Command::new(env!("CARGO_BIN_EXE_oxidise"))
        .arg("binary")
        .arg(&input)
        .arg("--linux-runner")
        .arg("--out")
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        export.status.success(),
        "{}",
        String::from_utf8_lossy(&export.stderr)
    );
    assert!(
        fs::read_to_string(out.join("runner_traps.tsv"))
            .unwrap()
            .contains("Ud2")
    );
    assert_eq!(
        fs::read_to_string(out.join("index.tsv"))
            .unwrap()
            .lines()
            .count(),
        1
    );
    let exe = build(&dir, &out);
    let mut child = Command::new(&exe)
        .arg("echo")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let payload = b"multiple\0chunks\nwith binary bytes\xff";
    child.stdin.take().unwrap().write_all(payload).unwrap();
    let result = child.wait_with_output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(7),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, payload);
    assert!(result.stderr.is_empty());
    for (n, fault) in [(0, "Unsupported"), (2, "Address"), (3, "System")] {
        let result = Command::new(&exe).args(vec!["arg"; n]).output().unwrap();
        assert_eq!(result.status.code(), Some(125));
        assert!(String::from_utf8_lossy(&result.stderr).contains(fault));
    }
    fs::remove_dir_all(dir).unwrap();
}

fn build(dir: &std::path::Path, out: &std::path::Path) -> std::path::PathBuf {
    let exe = dir.join("build/debug/oxidised");
    assert!(
        Command::new(env!("CARGO"))
            .arg("build")
            .arg("--offline")
            .arg("--quiet")
            .arg("--manifest-path")
            .arg(out.join("Cargo.toml"))
            .arg("--target-dir")
            .arg(dir.join("build"))
            .status()
            .unwrap()
            .success()
    );
    exe
}

#[test]
fn replay_catches_a_wrong_return_in_a_real_call() {
    // push 41, call 0x1020, exit(eax). The callee adds one to its argument.
    let mut code = vec![
        0x6a, 41, 0xe8, 24, 0, 0, 0, 0x89, 0xc3, 0xb8, 1, 0, 0, 0, 0xcd, 0x80,
    ];
    code.resize(31, 0x90);
    code.extend_from_slice(&[0x8b, 0x44, 0x24, 4, 0x40, 0xc3]);
    let dir = std::env::temp_dir().join(format!("oxidise-replay-{}", std::process::id()));
    let out = dir.join("rust");
    let result =
        translate_linux(&image(&code), &Profile::default(), &Externals::default()).unwrap();
    assert!(result.graph.functions.contains_key(&0x1020));
    result.write_project(&out, false).unwrap();
    let run = || {
        Command::new(build(&dir, &out))
            .env("OX_CHECK", "1")
            .output()
            .unwrap()
    };
    let original = run();
    let log = String::from_utf8_lossy(&original.stderr);
    assert_eq!(original.status.code(), Some(42), "{log}");
    assert!(log.contains("checked 00001020 1"), "{log}");
    let file = out.join("src/blocks/p4.rs");
    let source = fs::read_to_string(&file).unwrap();
    assert!(source.contains("m.unary(Inc, EAX)"));
    fs::write(
        file,
        source.replace("m.unary(Inc, EAX)", "m.unary(Dec, EAX)"),
    )
    .unwrap();
    let altered = run();
    assert_eq!(altered.status.code(), Some(125));
    assert!(String::from_utf8_lossy(&altered.stderr).contains("Mismatch(4128, \"eax\")"));
    fs::remove_dir_all(dir).unwrap();
}
