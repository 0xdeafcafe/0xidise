use super::*;
use oxidise::binary::{Profile, translate_with_profile};

#[test]
fn accesses_are_counted_by_region_and_globals_by_reference() {
    let code = [
        0x53, // push ebx
        0xa1, 0x00, 0x40, 0, 0, // mov eax,[4000]
        0x8b, 0x50, 8, // mov edx,[eax+8]
        0x89, 0x15, 0x10, 0x40, 0, 0, // mov [4010],edx
        0x8b, 0x0c, 0x88, // mov ecx,[eax+ecx*4]
        0x8b, 0x0c, 0x8d, 0x20, 0x40, 0, 0, // mov ecx,[ecx*4+4020]
        0x68, 0x30, 0x40, 0, 0, // push 4030
        0x68, 0x30, 0x40, 0, 0, // push 4030
        0x83, 0xc4, 8, // add esp,8
        0xe8, 0xd5, 0, 0, 0,    // call 1100
        0x5b, // pop ebx
        0xc3,
    ];
    let mut image = fixture(&[]);
    // Lengthen the code to 0x180 bytes and make the data writable.
    image.splice(0x200..0x200, [0xc3; 0x80]);
    put(&mut image, 52 + 16, 0x180);
    put(&mut image, 52 + 20, 0x180);
    put(&mut image, 84 + 4, 0x280);
    put(&mut image, 84 + 24, 6);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let profile = Profile::from_toml("[analysis]\naccess_sites=true").unwrap();
    let t = translate_with_profile(&image, &profile).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let report = t.regions.function_report(&t.graph);
    let rows: Vec<Vec<_>> = report.lines().map(|l| l.split('\t').collect()).collect();
    let row = rows.iter().find(|r| r[0] == "00001000").unwrap();
    let seen: Vec<_> = rows[0][1..]
        .iter()
        .zip(&row[1..])
        .filter(|(_, n)| **n != "0")
        .map(|(region, n)| (*region, *n))
        .collect();
    assert_eq!(
        seen,
        [
            ("frame_return_address", "1"),
            ("frame_saved_register", "1"),
            ("frame_other", "3"), // two pushes and one pop
            ("global_written", "2"),
            ("global_computed", "1"),
            ("object_field", "1"),
            ("object_element", "1"),
            ("host", "Memory"),
        ]
    );
    let dir = std::env::temp_dir().join(format!("oxidise-sites-{}", std::process::id()));
    t.write_project(&dir, false).unwrap();
    let sites = std::fs::read_to_string(dir.join("region_sites.tsv")).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let first: Vec<_> = sites
        .lines()
        .filter(|l| l.starts_with("00001000"))
        .collect();
    assert_eq!(first.len(), 10);
    assert_eq!(first[0], "00001000\t00001000\tframe\t\t-4\t4\tw\t0");
    assert_eq!(first[1], "00001000\t00001001\tglobal\t\t16384\t4\tr\t0");
    // One access is too little evidence for a view, so there is no field.
    assert_eq!(first[2], "00001000\t00001006\tobject\t\t\t4\tr\t0");
    assert_eq!(first[3], "00001000\t00001009\tglobal\t\t16400\t4\tw\t0");
    let globals = t.regions.global_report();
    let status = |at: &str| {
        let row = globals.lines().find(|l| l.starts_with(at)).unwrap();
        row.rsplit('\t').next().unwrap()
    };
    assert_eq!(status("00004000"), "ownable");
    assert_eq!(status("00004010"), "ownable");
    assert_eq!(status("00004020"), "computed access");
    assert_eq!(status("00004030"), "address taken");
}

#[test]
fn a_locked_operation_is_one_access() {
    // mov eax,1; lock xadd [4000],eax; lock xadd [ecx+4],eax; ret
    let code = [
        0xb8, 1, 0, 0, 0, 0xf0, 0x0f, 0xc1, 0x05, 0x00, 0x40, 0, 0, 0xf0, 0x0f, 0xc1, 0x41, 4, 0xc3,
    ];
    let mut image = fixture(&[]);
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let t = translate(&image).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let report = t.regions.function_report(&t.graph);
    let mut rows = report.lines().map(|l| l.split('\t').collect::<Vec<_>>());
    let head = rows.next().unwrap();
    let row = rows.find(|r| r[0] == "00001000").unwrap();
    let count = |name: &str| row[head.iter().position(|h| *h == name).unwrap()];
    let globals = [
        "global_written",
        "global_read_only",
        "absolute_outside_image",
    ];
    assert_eq!(globals.map(count).iter().filter(|n| **n == "1").count(), 1);
    assert_eq!(count("object_field"), "1");
}
