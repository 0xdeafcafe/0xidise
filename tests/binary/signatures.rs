use super::*;
use oxidise::{
    binary::{
        Externals, Profile, Translation, translate_with_knowledge, translate_with_signatures,
    },
    facts::{Facts, annotations},
    signatures::Table,
};
use std::fs;

const ROWS: &str = "\
entry\tmodule\tmangled\tsignature
00001000\tshop\t?checkout\tint __cdecl checkout(struct Cart *, struct Item *)
00001020\tcart\t?add\tpublic: int __thiscall Cart::Add(struct Item *)
00001040\tshop\t?reset\tvoid __stdcall reset_totals(long, long)
";

fn image() -> Vec<u8> {
    let mut image = caller(
        &[
            0x8b, 0x44, 0x24, 8, // mov eax,[esp+8]
            0x8b, 0x4c, 0x24, 4,    // mov ecx,[esp+4]
            0x50, // push eax
            0xe8, 18, 0, 0, 0,    // call 1020
            0xc3, // ret
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x10, // mov edx,[eax]
            0x89, 0x51, 4, // mov [ecx+4],edx
            0x8b, 0x50, 8, // mov edx,[eax+8]
            0x89, 0x51, 12, // mov [ecx+12],edx
            0x8b, 0x41, 4, // mov eax,[ecx+4]
            0xc2, 4, 0, // ret 4
        ],
    );
    image[0x140..0x143].copy_from_slice(&[0x31, 0xc0, 0xc3]); // xor eax,eax; ret
    for (i, entry) in [0x1000, 0x1040, 0x1020, 0x1040, 0x1000]
        .into_iter()
        .enumerate()
    {
        put(&mut image, 0x200 + 4 * i, entry);
    }
    image
}

fn translate_with(rows: &str) -> Translation {
    translate_with_signatures(
        &image(),
        &Profile::default(),
        &Externals::default(),
        Table::from_tsv(rows).unwrap(),
    )
    .unwrap()
}

const PLAIN: u64 = 0xbedd_7c06_1377_00a8;
const LEARNED: u64 = 0x8609_d27a_936e_6ae8;

const BUS: &str = r#"
#[derive(Default, Clone, PartialEq, Debug)]
struct Bus { words: std::collections::BTreeMap<u32, u32>, log: Vec<(u32, Option<u32>)> }
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        assert_eq!(w, 4);
        self.log.push((a, None));
        Ok(self.words.get(&a).copied().unwrap_or(0))
    }
    fn write(&mut self, a: u32, w: u8, x: u32) -> Result<(), ()> {
        assert_eq!(w, 4);
        self.log.push((a, Some(x)));
        self.words.insert(a, x);
        Ok(())
    }
}
"#;

#[test]
fn symbols_name_and_type_code_without_changing_it() {
    let plain = translate(&image()).unwrap();
    let typed = translate_with(ROWS);
    assert_eq!(plain.graph.functions.len(), typed.graph.functions.len());
    for (id, f) in &plain.graph.functions {
        let other = &typed.graph.functions[id];
        assert_eq!(f.used_inputs, other.used_inputs);
        assert_eq!(f.linked_targets, other.linked_targets);
    }
    let method = &typed.graph.functions[&0x1020];
    assert_eq!(method.symbol, "cart::add");
    assert!(method.source.contains("this: Cart"), "{}", method.source);
    assert_eq!(typed.graph.functions[&0x1000].symbol, "shop::checkout");

    let run = |t: &Translation| {
        let test = r#"
fn main() {
    let mut bus = Bus::default();
    for (a, x) in [(0x9004, 0x100), (0x9008, 0x200), (0x200, 7), (0x208, 9)] {
        bus.words.insert(a, x);
    }
    let result = ROOT(0x9000, &mut bus).unwrap();
    let text = format!("{result:?} {:x?} {:x?}", bus.words, bus.log);
    std::fs::write(std::env::temp_dir().join("NAME"), text).unwrap();
}"#;
        let name = format!(
            "oxidise-sig-{}-{}",
            t.graph.contracts.len(),
            std::process::id()
        );
        let test = test
            .replace("ROOT", &t.graph.functions[&0x1000].symbol)
            .replace("NAME", &name);
        common::compile_and_run(&name, &(t.source() + BUS + &test));
        let out = std::env::temp_dir().join(&name);
        let text = fs::read_to_string(&out).unwrap();
        fs::remove_file(out).unwrap();
        text
    };
    let expected = run(&plain);
    assert!(expected.contains("104"), "{expected}");
    assert_eq!(expected, run(&typed));
}

#[test]
fn contradicted_symbols_are_reported_and_left_out_of_the_interface() {
    let t = translate_with(ROWS);
    assert_eq!(
        t.graph.contracts.keys().copied().collect::<Vec<_>>(),
        [0x1000, 0x1020]
    );
    let conflict = &t.graph.conflicts[&0x1040];
    assert!(conflict.symbol.contains("8 bytes"), "{}", conflict.symbol);
    assert!(conflict.code.contains("ret 0"), "{}", conflict.code);
    assert_eq!(conflict.resolution, None);
    let plain = translate(&image()).unwrap();
    let body = |t: &Translation| {
        let source = &t.graph.functions[&0x1040].source;
        source.split_once(") ").unwrap().1.to_owned()
    };
    assert_eq!(body(&plain), body(&t));
}

#[test]
fn repeated_names_gain_the_address_only_on_collision() {
    let rows = ROWS.replace("reset_totals(long, long)", "checkout(void)");
    let rows = rows.replace("?reset\tvoid __stdcall", "?again\tvoid __cdecl");
    let t = translate_with(&rows);
    let mut names: Vec<_> = [0x1000, 0x1040]
        .map(|id| t.graph.functions[&id].symbol.clone())
        .to_vec();
    names.sort();
    assert_eq!(names[0], "shop::checkout");
    assert!(names[1].starts_with("shop::checkout_000010"), "{names:?}");
}

#[test]
fn a_workspace_groups_methods_by_class_and_runs_typed_entries() {
    let t = translate_with(ROWS);
    let dir = std::env::temp_dir().join(format!("oxidise-signed-{}", std::process::id()));
    t.write_project(&dir, false).unwrap();
    let read = |file: &str| fs::read_to_string(dir.join(file)).unwrap();
    let rows = read("conflicts.tsv");
    assert_eq!(rows.lines().count(), 2);
    assert!(rows.contains("\n00001040\t"), "{rows}");
    assert!(read("signatures.tsv").contains("00001020\tapplied\tcart::add"));
    let renames = read("renames.tsv");
    assert!(
        renames.contains("function\tCart::Add\tcart::add\t00001020"),
        "{renames}"
    );
    let placed = read("placement.tsv");
    assert!(placed.contains("00001020\tcart\t"), "{placed}");
    assert!(dir.join("crates/misc/src/misc/cart.rs").exists());
    let types = read("types.tsv");
    assert!(types.contains("Cart\tCart\thandle"), "{types}");
    assert!(types.contains("Item\tItem\thandle"), "{types}");
    fs::create_dir(dir.join("examples")).unwrap();
    let test = r#"
use ox_runtime::{Frame, Memory, types::Item};
use oxidised::Cart;
fn main() {
    let mut raw = Bus::default();
    for (a, x) in [(0x9004, 0x100), (0x9008, 0x200), (0x200, 7), (0x208, 9)] {
        raw.words.insert(a, x);
    }
    let mut typed = Bus::default();
    typed.words = raw.words.clone();
    typed.words.remove(&0x9004);
    typed.words.remove(&0x9008);
    raw.words.insert(0x9000, 0x1234);
    let expected = oxidised::shop::checkout(0x9000, &mut raw).unwrap();
    let frame = Frame { stack: 0x900c, return_address: 0x1234, ..Default::default() };
    let result = oxidised::shop_api::checkout(&mut Cart(0x100), &mut Item(0x200), &frame, &mut typed).unwrap();
    assert_eq!(result as u32, expected);
    assert_eq!(raw.words, typed.words);
}"#;
    fs::write(dir.join("examples/check.rs"), BUS.to_owned() + test).unwrap();
    assert!(
        std::process::Command::new(env!("CARGO"))
            .args(["run", "--quiet", "--offline", "--example", "check"])
            .env("CARGO_TARGET_DIR", dir.join("target"))
            .current_dir(&dir)
            .status()
            .unwrap()
            .success()
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn renaming_every_symbol_changes_no_learned_output() {
    let words = [
        ("Cart", "Tram"),
        ("Item", "Fare"),
        ("item", "fare"),
        ("cart", "tram"),
        ("shop", "yard"),
        ("checkout", "dispatch"),
    ];
    let swap = |text: &str| {
        words
            .iter()
            .fold(text.to_owned(), |text, (a, b)| text.replace(a, b))
    };
    let (a, b) = (translate_with(ROWS), translate_with(&swap(ROWS)));
    for (id, f) in &a.graph.functions {
        assert_eq!(swap(&f.source), b.graph.functions[id].source);
    }
}

fn digest(dir: &std::path::Path, root: &std::path::Path, hash: &mut u64) {
    let mut paths: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            digest(&path, root, hash);
            continue;
        }
        let name = path.strip_prefix(root).unwrap().to_str().unwrap();
        for &byte in name.as_bytes().iter().chain(&fs::read(&path).unwrap()) {
            *hash = (*hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3);
        }
    }
}

#[test]
fn without_signatures_an_export_is_unchanged() {
    // Digests of the exports written without signatures. Update
    // them only with a deliberate change to the tool's own recovery.
    // Last updated for abi.tsv, abi-calls.tsv, their lines in README.md, narrow_lanes and return_saved.
    for (config, expected) in [
        ("", PLAIN),
        ("[analysis]\nstructural_recovery=true", LEARNED),
    ] {
        let t =
            oxidise::binary::translate_with_profile(&image(), &Profile::from_toml(config).unwrap())
                .unwrap();
        let dir = std::env::temp_dir().join(format!(
            "oxidise-plain-{}-{}",
            config.len(),
            std::process::id()
        ));
        t.write_project(&dir, false).unwrap();
        let mut hash = 0xcbf2_9ce4_8422_2325;
        digest(&dir, &dir, &mut hash);
        fs::remove_dir_all(dir).unwrap();
        assert_eq!(hash, expected, "{hash:#x} for {config:?}");
    }
}

#[test]
fn facts_name_code_with_or_without_signatures() {
    let translate = |rows: Option<&str>| {
        let mut facts = Facts::default();
        let table = annotations(
            "entry\tname\tmodule\n1000\tKiln_Open\tdoor\n1020\tkiln_heat\t\n1040\tkiln_close_00001040\tdoor\n",
            "notes",
        );
        facts.add(&table.unwrap()).unwrap();
        translate_with_knowledge(
            &image(),
            &Profile::default(),
            &Externals::default(),
            rows.map(|r| Table::from_tsv(r).unwrap()),
            None,
            facts,
        )
        .unwrap()
    };
    let alone = translate(None);
    let name = |t: &Translation, id| t.graph.functions[&id].symbol.clone();
    assert_eq!(name(&alone, 0x1000), "kiln_open");
    assert_eq!(name(&alone, 0x1040), "kiln_close");
    // A signature wins, and the rest take a name from the facts.
    let rows: String = ROWS.lines().take(3).map(|l| format!("{l}\n")).collect();
    let both = translate(Some(&rows));
    assert_eq!(name(&both, 0x1000), "shop::checkout");
    assert_eq!(name(&both, 0x1040), "door::kiln_close");
    let plain = super::translate(&image()).unwrap();
    for (id, f) in &plain.graph.functions {
        assert_eq!(f.linked_targets, alone.graph.functions[id].linked_targets);
    }
}

#[test]
fn a_layout_makes_one_package_per_crate_and_lists_wrong_uses() {
    let mut table = Table::from_tsv(ROWS).unwrap();
    table
        .lay_out("module\tcrate\tside\tfolder\nshop\ttill\trenderer\tcounter/front\ncart\tstock\tsimulation\t\n")
        .unwrap();
    let t = translate_with_signatures(&image(), &Profile::default(), &Externals::default(), table)
        .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-layout-{}", std::process::id()));
    t.write_project(&dir, false).unwrap();
    let mut crates: Vec<_> = fs::read_dir(dir.join("crates"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    crates.sort();
    assert_eq!(crates, ["runtime", "stock", "till"]);
    assert!(dir.join("crates/till/src/counter/front/shop.rs").exists());
    assert!(dir.join("crates/stock/src/cart.rs").exists());
    let read = |file: &str| fs::read_to_string(dir.join(file)).unwrap();
    assert_eq!(read("layout-conflicts.tsv").lines().count(), 1);
    assert_eq!(read("unplaced.tsv").lines().count(), 1);
    oxidise::ir::check_project(&dir).unwrap();
    assert!(
        std::process::Command::new(env!("CARGO"))
            .args(["check", "--quiet", "--offline", "--workspace"])
            .current_dir(&dir)
            .status()
            .unwrap()
            .success()
    );
    fs::remove_dir_all(&dir).unwrap();
}

/// A typed entry takes the same host as its body, also for processor state.
#[test]
fn a_typed_entry_that_needs_a_machine_imports_it() {
    let image = caller(&[0x0f, 0x31, 0xc3], &[0xc3]); // rdtsc; ret
    let t = translate_with_signatures(
        &image,
        &Profile::default(),
        &Externals::default(),
        Table::from_tsv(ROWS).unwrap(),
    )
    .unwrap();
    let dir = std::env::temp_dir().join(format!("oxidise-typed-machine-{}", std::process::id()));
    t.write_project(&dir, false).unwrap();
    let entry = walk(&dir.join("crates"))
        .into_iter()
        .filter(|f| f.ends_with("shop_api.rs"))
        .map(|f| fs::read_to_string(f).unwrap())
        .collect::<String>();
    assert!(entry.contains("use ::ox_runtime::Machine;"), "{entry}");
    assert!(
        std::process::Command::new(env!("CARGO"))
            .args(["check", "--quiet", "--offline", "--workspace"])
            .env("CARGO_TARGET_DIR", dir.join("target"))
            .current_dir(&dir)
            .status()
            .unwrap()
            .success()
    );
    fs::remove_dir_all(&dir).unwrap();
}

fn walk(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            out.extend(walk(&path));
        } else {
            out.push(path);
        }
    }
    out
}

#[test]
fn uses_that_assume_the_old_size_of_a_widened_field_are_listed() {
    let image = caller(
        &[
            0x6a, 3, // push 3
            0xe8, 25, 0, 0, 0, // call 1020
            0x66, 0x83, 0xf8, 0xff, // cmp ax,-1
            0x0f, 0x94, 0xc0, // sete al
            0x0f, 0xb6, 0xc0, // movzx eax,al
            0xc3, // ret
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x49, 4, // mov ecx,[ecx+4]
            0x0f, 0xb7, 0x44, 0xc1, 2, // movzx eax,word ptr [ecx+eax*8+2]
            0xc2, 4, 0, // ret 4
        ],
    );
    let rows = "00001020\tshelf\t?a\tpublic: int __thiscall Shelf::Tile(long)\n\
                00001000\tshelf\t?b\tpublic: int __thiscall Shelf::Ends(void)\n";
    let widened = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\textension\tparam\n\
                   BigTile\tindex\t2\t2\tu32\t\toverride:widen tile.rs:1\ttiles\tLimits::Index\n";
    let translate = |extra: &str| {
        let mut facts = Facts::default();
        let types = "type\toriginal\tsize\tsource\nBigTile\ttile\t8\tnotes\nShelf\t\t16\tnotes\n";
        facts.add(types).unwrap();
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n\
                      Shelf\ttiles\t4\t4\tpointer\ttile\tnotes\n";
        facts.add(fields).unwrap();
        if !extra.is_empty() {
            facts.add(extra).unwrap();
        }
        let mut profile = Profile::default();
        profile.analysis.access_sites = true;
        let table = Some(Table::from_tsv(rows).unwrap());
        translate_with_knowledge(&image, &profile, &Externals::default(), table, None, facts)
            .unwrap()
    };
    let report = |t: &Translation, name: &str| {
        let dir = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
        t.write_project(&dir, false).unwrap();
        let read = |file| fs::read_to_string(dir.join(file)).unwrap();
        let rows = read("widen-sites.tsv") + &read("generic-functions.tsv");
        fs::remove_dir_all(&dir).unwrap();
        rows
    };
    let t = translate(widened);
    let text = report(&t, "widened");
    for row in [
        "00001020\t00001027\tTile.index\tread as 16 bits\tdirect\t\t\tcore\tLimits::Index\n",
        "00001020\t\tTile.index\tzero extended from 16 bits\tdirect\t00001020\t00001027\tcore\tLimits::Index\n",
        "00001000\t\tTile.index\tcompared as 16 bits\tcall\t00001020\t00001027\tcore\tLimits::Index\n",
        "00001020\tTile\tLimits::Index\textended_field\n",
    ] {
        assert!(text.contains(row), "missing {row}in\n{text}");
    }
    // Other fields list nothing. The program never names the extension, and
    // still reads the field at its original size.
    let plain = translate("");
    assert_eq!(report(&plain, "narrow").lines().count(), 2);
    assert!(!t.source().contains("BigTile"));
    let source = &t.graph.functions[&0x1020].source;
    assert!(
        source.contains(".read_index(") && source.contains("u32::from(index)"),
        "{source}"
    );
}

#[test]
fn a_pointer_into_a_record_still_finds_its_fields() {
    let image = caller(
        &[
            0x8d, 0x49, 8, // lea ecx,[ecx+8]
            0xe8, 0x18, 0, 0, 0,    // call 1020
            0xc3, // ret
        ],
        &[
            0x8b, 0x41, 4, // mov eax,[ecx+4]
            0x0f, 0xb7, 0x40, 2,    // movzx eax,word ptr [eax+2]
            0xc3, // ret
        ],
    );
    let rows = "00001000\tshelf\t?b\tpublic: int __thiscall Shelf::Ends(void)\n";
    let mut facts = Facts::default();
    let types = "type\toriginal\tsize\tsource\nshelf_tile\t\t8\tnotes\nShelf\t\t32\tnotes\n";
    facts.add(types).unwrap();
    // The length and the list go by one name.
    let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n\
                  Shelf\ttiles\t8\t4\tu32\t\tnotes\nShelf\ttiles\t12\t4\tpointer\tshelf_tile\tnotes\n\
                  shelf_tile\tindex\t2\t2\tu16\t\tnotes\n";
    facts.add(fields).unwrap();
    let table = Some(Table::from_tsv(rows).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let t = translate_with_knowledge(&image, &profile, &external, table, None, facts).unwrap();
    let report = t.graph.owners.as_ref().unwrap();
    let text = report.accesses_tsv();
    for row in [
        "00001020\tShelf\t12\t4\tr\targument\n",
        "00001020\tShelfTile\t2\t2\tr\tfield\n",
    ] {
        assert!(text.contains(row), "missing {row}in\n{text}");
    }
    assert_eq!(report.sites[&0x1020].interior, 1);
    let source = &t.graph.functions[&0x1020].source;
    assert!(source.contains(".read_index("), "{source}");
}

#[test]
fn a_stride_made_of_sums_still_moves_by_whole_records() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x49, 4, // mov ecx,[ecx+4]
            0x8d, 0x04, 0x40, // lea eax,[eax+eax*2]
            0x0f, 0xb7, 0x44, 0x81, 2, // movzx eax,word ptr [ecx+eax*4+2]
            0xc2, 4, 0, // ret 4
        ],
        &[0xc3],
    );
    let rows = "00001000\tshelf\t?a\tpublic: int __thiscall Shelf::Tile(long)\n";
    let accesses = |size: u32| {
        let mut facts = Facts::default();
        facts
            .add(&format!(
                "type\toriginal\tsize\tsource\nshelf_tile\t\t{size}\tnotes\nShelf\t\t32\tnotes\n"
            ))
            .unwrap();
        let fields = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\n\
                      Shelf\ttiles\t4\t4\tpointer\tshelf_tile\tnotes\n";
        facts.add(fields).unwrap();
        let table = Some(Table::from_tsv(rows).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let t = translate_with_knowledge(&image, &profile, &external, table, None, facts).unwrap();
        t.graph.owners.as_ref().unwrap().accesses_tsv()
    };
    let row = "00001000\tShelfTile\t2\t2\tr\telement\n";
    assert!(accesses(12).contains(row), "{}", accesses(12));
    // It would land inside a larger record.
    assert!(!accesses(24).contains("ShelfTile"), "{}", accesses(24));
}

#[test]
fn a_check_refuses_an_export_with_a_function_over_the_limit() {
    use std::process::Command;
    let limited = |lines: usize| {
        let text = format!("[analysis]\nmax_function_lines={lines}");
        let profile = Profile::from_toml(&text).unwrap();
        let t = oxidise::binary::translate_with_profile(&image(), &profile).unwrap();
        let dir = std::env::temp_dir().join(format!("oxidise-long-{lines}-{}", std::process::id()));
        t.write_project(&dir, false).unwrap();
        let check = Command::new(env!("CARGO_BIN_EXE_oxidise"))
            .arg("check")
            .arg(&dir)
            .output()
            .unwrap();
        let rows = fs::read_to_string(dir.join("lengths.tsv")).unwrap();
        fs::remove_dir_all(dir).unwrap();
        let message = String::from_utf8(check.stderr).unwrap();
        let lines = |f: &oxidise::ir::RustFunction| f.source.trim_end().lines().count();
        let lengths: Vec<_> = (t.graph.functions.values())
            .map(|f| (lines(f), f.symbol.clone()))
            .collect();
        (check.status.success(), message, rows, lengths)
    };

    let (passed, message, rows, mut lengths) = limited(30_000);
    assert!(passed, "{message}");
    assert_eq!(rows.lines().count(), 2, "{rows}");
    let last = rows.lines().last().unwrap();
    assert!(last.starts_with("crate\tox_"), "{rows}");
    assert!(last.ends_with("\t100000"), "{rows}");

    // A function as long as the limit still passes. One line more does not.
    lengths.sort();
    let (longest, name) = lengths.pop().unwrap();
    assert!(limited(longest).0);
    let (passed, message, rows, _) = limited(longest - 1);
    assert!(!passed);
    let limit = longest - 1;
    let line = format!("{name} has {longest} lines, over the limit of {limit} (crates/");
    assert!(message.contains(&line), "{message}");
    assert!(message.contains("analysis.max_function_lines"), "{message}");
    assert!(
        rows.contains(&format!("function\t{name}\tcrates/")),
        "{rows}"
    );

    assert!(Profile::from_toml("[analysis]\nmax_function_lines=0").is_err());
}

#[test]
fn a_register_that_comes_back_from_a_call_is_still_the_callers() {
    let mut image = caller(
        &[
            0xe8, 0x3b, 0, 0, 0, // call 1040
            0x8b, 0x46, 4,    // mov eax,[esi+4]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let helper = [
        0x56, // push esi
        0xbe, 3, 0, 0, 0, // mov esi,3
        0xe8, 0x35, 0, 0, 0,    // call 1080
        0x4e, // dec esi
        0x75, 0xf8, // jnz the call
        0x5e, // pop esi
        0xc3, // ret
    ];
    image[0x140..0x140 + helper.len()].copy_from_slice(&helper);
    let rows = "entry\tmodule\tmangled\tsignature\n\
        00001000\tshop\t?total\tint __cdecl total(struct s_cart *)\n";
    let signatures = Some(signatures::Table::from_tsv(rows).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Default::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, None, known).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let conflict = &t.graph.conflicts[&0x1000];
    assert!(conflict.code.contains("incoming ESI"), "{conflict:?}");
}
