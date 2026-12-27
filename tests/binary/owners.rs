//! Owner tables name accesses. They must never change one.
use super::*;
use oxidise::binary::{Externals, Profile, Translation, translate_with_knowledge};
use oxidise::facts::Facts;
use oxidise::{owners, signatures};

const ROWS: &str = "\
entry\tmodule\tmangled\tsignature
00001000\tshop\t?checkout\tint __cdecl checkout(struct s_cart *, long)
";
const OWNERS: &str = "\
type\toriginal\tsize\tcrate\tside\tsource
Cart\ts_cart\t64\tshop\tshared\tsymbol
Item\t\t16\tshop\tshared\ttest
";
const FIELDS: &str = "\
type\tfield\toffset\twidth\trust_type\tpointee\tsource
Cart\tfirst\t4\t4\tu32\tItem\ttest
Cart\ttotal\t12\t4\tu32\t\ttest
Item\tnext\t0\t4\tu32\tItem\ttest
Item\tprice\t8\t4\tf32\t\ttest
";

fn image() -> Vec<u8> {
    caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0xff, 0x76, 4, // push [esi+4]
            0xe8, 19, 0, 0, 0, // call 1020
            0x89, 0x46, 12, // mov [esi+12],eax
            0x8b, 0x46, 16, // mov eax,[esi+16]
            0xeb, 0x2b, // jmp 1040
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x50, 8, // mov edx,[eax+8]
            0x8b, 0x00, // mov eax,[eax]
            0x85, 0xc0, // test eax,eax
            0x75, 0xf7, // jnz 1024
            0x89, 0xd0, // mov eax,edx
            0xc2, 4, 0, // ret 4
        ],
    )
}

fn translate_with(owners: &str, fields: &str) -> Translation {
    let mut image = image();
    let tail = [
        0x8b, 0x4e, 4, // mov ecx,[esi+4]
        0x8b, 0x44, 0x24, 12, // mov eax,[esp+12]
        0xc1, 0xe0, 4, // shl eax,4
        0x8b, 0x44, 0x01, 8,    // mov eax,[ecx+eax+8]
        0x5e, // pop esi
        0xc3,
    ];
    image[0x140..0x140 + tail.len()].copy_from_slice(&tail);
    translate_with_knowledge(
        &image,
        &Profile::default(),
        &Externals::default(),
        Some(signatures::Table::from_tsv(ROWS).unwrap()),
        Some(owners::Table::from_tsv(owners, fields).unwrap()),
        Facts::default(),
    )
    .unwrap()
}

const BUS: &str = r#"
#[derive(Default)]
struct Bus { words: std::collections::BTreeMap<u32, u32>, log: Vec<(u32, u8, Option<u32>)> }
impl Memory for Bus {
    type Error = ();
    fn read(&mut self, a: u32, w: u8) -> Result<u32, ()> {
        self.log.push((a, w, None));
        Ok(self.words.get(&a).copied().unwrap_or(0))
    }
    fn write(&mut self, a: u32, w: u8, x: u32) -> Result<(), ()> {
        self.log.push((a, w, Some(x)));
        self.words.insert(a, x);
        Ok(())
    }
}
"#;

fn run(t: &Translation, name: &str) -> String {
    let f = &t.graph.functions[&0x1000];
    let main = r#"
fn main() {
    let mut bus = Bus::default();
    for (a, x) in [(0x9004, 0x200), (0x9008, 1), (0x204, 0x300), (0x300, 0x400), (0x308, 5),
        (0x318, 6), (0x408, 7)] {
        bus.words.insert(a, x);
    }
    let result = ROOT(ARGS, &mut bus).unwrap();
    let text = format!("{result:?} {:x?} {:x?}", bus.words, bus.log);
    std::fs::write(std::env::temp_dir().join("NAME"), text).unwrap();
}"#;
    let name = format!("oxidise-owners-{name}-{}", std::process::id());
    let args: Vec<_> = f
        .used_inputs
        .iter()
        .map(|&n| if n == 4 { "0x9000" } else { "0x77" })
        .collect();
    let main = main
        .replace("ROOT", &f.symbol)
        .replace("ARGS", &args.join(", "))
        .replace("NAME", &name);
    common::compile_and_run(&name, &(t.source() + BUS + &main));
    let out = std::env::temp_dir().join(&name);
    let text = std::fs::read_to_string(&out).unwrap();
    std::fs::remove_file(out).unwrap();
    text
}

#[test]
fn types_follow_calls_loops_saved_registers_and_elements() {
    let empty = translate_with(
        OWNERS.lines().next().unwrap(),
        FIELDS.lines().next().unwrap(),
    );
    let t = translate_with(OWNERS, FIELDS);
    let source = |id: u32| t.graph.functions[&id].source.clone();
    let report = t.graph.owners.as_ref().unwrap();
    // The argument on the stack, then the list walk in the loop.
    let walk = source(0x1020);
    assert!(walk.contains(".read_price("), "{walk}\n{report:?}");
    assert!(walk.contains(".read_next("), "{walk}");
    // ESI survives the call, and an index moves by whole items.
    let root = source(0x1000);
    for method in [".first", ".set_total(", ".price("] {
        assert!(root.contains(method), "{method}\n{root}\n{report:?}");
    }
    assert!(!t.source().contains("struct View"), "{}", t.source());
    let expected = run(&empty, "plain");
    assert!(expected.contains("(318, 4, None)"), "{expected}");
    assert_eq!(expected, run(&t, "typed"));
}

#[test]
fn undeclared_accesses_go_by_offset_and_are_listed() {
    let narrow = FIELDS.replace("Cart\ttotal\t12\t4\tu32", "Cart\ttotal\t12\t2\tu16");
    let owners = format!("{OWNERS}Shelf\tView00001000Base99\t\t\t\ttest\n");
    let t = translate_with(&owners, &narrow);
    let report = t.graph.owners.as_ref().unwrap();
    let (rejects, usage) = (report.rejects_tsv(), report.usage_tsv());
    let row = |text: &str| rejects.lines().any(|l| l == text);
    assert!(
        row("Cart\t\t12\t4\t0\t1\twidth disagrees\t00001000"),
        "{rejects}"
    );
    let field = "Cart\tunknown_0x10\t16\t4\t1\t0\t\tdeclared from usage\t1";
    assert!(usage.lines().any(|l| l == field), "{usage}");
    assert!(
        row("Shelf\tView00001000Base99\t\t\t\t\tno such view in this export\t"),
        "{rejects}"
    );
    assert!(!t.source().contains("set_total("));
    let root = &t.graph.functions[&0x1000].source;
    assert!(root.contains(".unknown_0x10("), "{root}");
    assert_eq!(run(&translate_with(OWNERS, FIELDS), "a"), run(&t, "b"));
}

#[test]
fn each_access_names_its_rule_and_disagreeing_types_are_listed() {
    let t = translate_with(OWNERS, FIELDS);
    let report = t.graph.owners.as_ref().unwrap();
    assert!(report.conflicts.is_empty(), "{:?}", report.conflicts);
    let text = report.accesses_tsv();
    for rule in ["declared", "join", "element"] {
        let ends = |l: &str| l.ends_with(&format!("\t{rule}"));
        assert!(text.lines().any(ends), "{rule}\n{text}");
    }
    // The walk starts at a cart's item, then follows items to something else.
    let owners = format!("{OWNERS}Label\t\t16\tshop\tshared\ttest\n");
    let fields = FIELDS.replace("next\t0\t4\tu32\tItem", "next\t0\t4\tu32\tLabel");
    let t = translate_with(&owners, &fields);
    let report = t.graph.owners.as_ref().unwrap();
    let ([value, first, second], address) = &report.conflicts[0];
    assert!(*address);
    assert!(value.starts_with("00001020"), "{:?}", report.conflicts);
    assert!(
        first.starts_with("Item < ")
            && second.starts_with("Label < ")
            && second.contains(" in Item+0"),
        "{first}\n{second}"
    );
    let text = report.accesses_tsv();
    assert!(text.contains("\tconflict\n"), "{text}");
}

#[test]
fn declared_globals_type_what_is_read_through_them() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0xc1, 0xe0, 4, // shl eax,4
            0x8b, 0x0d, 0, 0x20, 0x40, 0, // mov ecx,[402000]
            0x8b, 0x4c, 0x01, 8, // mov ecx,[ecx+eax+8]
            0x03, 0x88, 0x18, 0x30, 0x40, 0, // add ecx,[eax+403018]
            0x89, 0xc8, // mov eax,ecx
            0xc3, // ret
        ],
        &[0xc3],
    );
    let accesses = |globals: &str| {
        let mut owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
        let header = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n";
        owners.add_globals(&format!("{header}{globals}")).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    assert!(!accesses("").contains("Item"), "{}", accesses(""));
    let text = accesses(
        "00402000\t4\tShop\tstock\tpointer\t\t\tItem\ttest\n\
         00403000\t64\tShop\tshown\tarray\t16\t4\tItem\ttest\n",
    );
    assert!(text.contains("\tItem\t8\t4\tr\telement\n"), "{text}");
    assert!(text.contains("\tItem\t8\t4\tr\tglobal\n"), "{text}");
}

#[test]
fn each_access_site_says_how_it_fits_or_why_it_has_no_type() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x48, 4, // mov ecx,[eax+4]
            0x8b, 0x51, 8, // mov edx,[ecx+8]
            0x8b, 0x48, 16, // mov ecx,[eax+16]
            0x03, 0x11, // add edx,[ecx]
            0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
            0x03, 0x51, 4, // add edx,[ecx+4]
            0x03, 0x54, 0xc8, 32, // add edx,[eax+ecx*8+32]
            0x89, 0xd0, // mov eax,edx
            0xc3, // ret
        ],
        &[0xc3],
    );
    let profile = Profile::from_toml("[analysis]\naccess_sites=true").unwrap();
    let sites = |owners| {
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (external, facts) = (Externals::default(), Facts::default());
        let t = translate_with_knowledge(&image, &profile, &external, signatures, owners, facts);
        let name = format!("oxidise-outcomes-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        t.unwrap().write_project(&dir, false).unwrap();
        let sites = std::fs::read_to_string(dir.join("region_sites.tsv")).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        sites
    };
    let plain = sites(None);
    assert!(plain.starts_with("entry\tinstruction\tregion\tview\toffset\twidth\taccess\ttarget\n"));
    let text = sites(Some(owners::Table::from_tsv(OWNERS, FIELDS).unwrap()));
    let outcome = |at: &str| {
        let row = text.lines().find(|l| l.split('\t').nth(1) == Some(at));
        let row = row.unwrap_or_else(|| panic!("{at}\n{text}"));
        row.splitn(9, '\t').last().unwrap().to_owned()
    };
    assert_eq!(outcome("00001000"), "\t\tstack\t\t");
    assert_eq!(outcome("00001004"), "Cart\t4\tfield\t\tdeclared");
    assert_eq!(outcome("00001007"), "Item\t8\tfield\t\tfield");
    assert_eq!(
        outcome("0000100a"),
        "Cart\t16\tdeclared from usage\t\tdeclared"
    );
    assert_eq!(
        outcome("0000100d"),
        "Cart0x10Target\t0\tdeclared from usage\t\tunnamed record"
    );
    assert_eq!(
        outcome("00001013"),
        "\t\targument without callers\tno caller, 00001000 argument 2\t"
    );
    assert_eq!(
        outcome("00001016"),
        "\t32\tunknown stride\tstride 8 in Cart+0\t"
    );
}

#[test]
fn an_input_that_comes_back_keeps_the_type_its_own_caller_gave_it() {
    let image = caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0x56, 0x56, // push esi twice
            0xe8, 20, 0, 0, 0, // call 1020
            0x8b, 0x50, 12, // mov edx,[eax+12]
            0xeb, 0x2f, // jmp 1040
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x85, 0xc0, // test eax,eax
            0x75, 0x04, // jnz 102c
            0x8b, 0x44, 0x24, 8, // mov eax,[esp+8]
            0xc2, 8, 0, // ret 8
        ],
    );
    let mut image = image;
    let tail = [
        0x89, 0x56, 12, // mov [esi+12],edx
        0xff, 0x76, 4, // push [esi+4]
        0xff, 0x76, 4, // push [esi+4]
        0xe8, 0xd2, 0xff, 0xff, 0xff, // call 1020
        0x8b, 0x40, 8,    // mov eax,[eax+8]
        0x5e, // pop esi
        0xc3,
    ];
    image[0x140..0x140 + tail.len()].copy_from_slice(&tail);
    let t = translate_with_knowledge(
        &image,
        &Profile::default(),
        &Externals::default(),
        Some(signatures::Table::from_tsv(ROWS).unwrap()),
        Some(owners::Table::from_tsv(OWNERS, FIELDS).unwrap()),
        Facts::default(),
    )
    .unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let report = t.graph.owners.as_ref().unwrap();
    let text = report.accesses_tsv();
    assert!(text.contains("\tCart\t12\t4\tr\t"), "{text}");
    assert!(text.contains("\tItem\t8\t4\tr\t"), "{text}");
    // The callee itself sees both, and never uses either as an address.
    assert!(!report.conflicts.is_empty());
    assert!(
        report.conflicts.iter().all(|c| !c.1),
        "{:?}",
        report.conflicts
    );
}

#[test]
fn a_frame_pointer_that_a_call_hands_back_is_no_object() {
    let image = caller(
        &[
            0x55, // push ebp
            0x89, 0xe5, // mov ebp,esp
            0x51, // push ecx
            0xff, 0x15, 0, 0x20, 0x40, 0, // call [402000]
            0x8b, 0x45, 0xfc, // mov eax,[ebp-4]
            0x89, 0xec, // mov esp,ebp
            0x5d, // pop ebp
            0xc3, // ret
        ],
        &[0xc3],
    );
    let profile = Profile::from_toml("[analysis]\naccess_sites=true\nbridge_calls=true").unwrap();
    let t = translate_with_knowledge(
        &image,
        &profile,
        &Externals::default(),
        Some(signatures::Table::from_tsv(ROWS).unwrap()),
        Some(owners::Table::from_tsv(OWNERS, FIELDS).unwrap()),
        Facts::default(),
    )
    .unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let dir = std::env::temp_dir().join(format!("oxidise-frames-{}", std::process::id()));
    t.write_project(&dir, false).unwrap();
    let text = std::fs::read_to_string(dir.join("region_sites.tsv")).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let row = text.lines().find(|l| l.contains("\t0000100a\t")).unwrap();
    assert!(row.ends_with("\t\t\tstack\t\t"), "{text}");
}

#[test]
fn a_tag_reference_gives_its_group_to_what_the_lookup_returns() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x48, 20, // mov ecx,[eax+20]
            0x81, 0xe1, 0xff, 0xff, 0, 0, // and ecx,ffff
            0xc1, 0xe1, 4, // shl ecx,4
            0x03, 0x0d, 0, 0x20, 0x40, 0, // add ecx,[402000]
            0x8b, 0x49, 8, // mov ecx,[ecx+8]
            0x8b, 0x41, 8,    // mov eax,[ecx+8]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let owners =
        format!("{OWNERS}TagEntry\t\t16\tshop\tshared\ttest\nTagPayload\t\t\tshop\tshared\ttest\n");
    let fields = format!(
        "{FIELDS}Cart\tlabel\t20\t4\tu32\t\ttest\n\
         TagEntry\tpayload\t8\t4\tu32\tTagPayload\ttest\n"
    );
    let accesses = |references: &str| {
        let mut owners = owners::Table::from_tsv(&owners, &fields).unwrap();
        let header = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n";
        let row = "00402000\t4\tShop\ttags\tpointer\t\t\tTagEntry\ttest\n";
        owners.add_globals(&format!("{header}{row}")).unwrap();
        let references = format!("type\tfield_offset\tgroup\tseen\n{references}");
        let groups = "group\ttype\nabc \tItem\nxyz!\tCart\n";
        owners.add_groups(&references, groups).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let text = accesses("Cart\t20\tabc \t40\n");
    assert!(text.contains("\tItem\t8\t4\tr\tref-group\n"), "{text}");
    // Too few observations, or more than one group, prove nothing.
    for rows in [
        "Cart\t20\tabc \t2\n",
        "Cart\t20\tabc \t40\nCart\t20\txyz!\t40\n",
    ] {
        let text = accesses(rows);
        assert!(text.contains("\tTagPayload\t8\t4\tr\tfield\n"), "{text}");
    }
}

#[test]
fn an_array_in_a_global_gives_its_element_to_what_an_index_reaches() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 8, // mov eax,[esp+8]
            0x25, 0xff, 0xff, 0, 0, // and eax,ffff
            0xc1, 0xe0, 4, // shl eax,4
            0x8b, 0x0d, 0, 0x20, 0x40, 0, // mov ecx,[402000]
            0x03, 0x41, 68, // add eax,[ecx+68]
            0x8b, 0x40, 8,    // mov eax,[eax+8]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let owners = format!("{OWNERS}DataArray\t\t76\tshop\tshared\ttest\n");
    let fields = format!("{FIELDS}DataArray\tdata\t68\t4\tu32\t\ttest\n");
    let mut owners = owners::Table::from_tsv(&owners, &fields).unwrap();
    let wrong = "address\tstride\ttype\n00402000\t20\tItem\n";
    assert!(owners.clone().add_arrays(wrong).is_err());
    let arrays = "address\tstride\ttype\n00402000\t16\tItem\n00402004\t24\tCrate\n";
    owners.add_arrays(arrays).unwrap();
    assert_eq!(owners.types["Crate"].size, Some(24));
    // An original name stands for the type it became.
    let renamed = "address\tstride\ttype\n00402008\t64\ts_cart\n";
    owners.add_arrays(renamed).unwrap();
    assert_eq!(owners.arrays()[&0x402008], "Cart");
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let text = t.unwrap().graph.owners.unwrap().accesses_tsv();
    assert!(text.contains("\tItem\t8\t4\tr\telement\n"), "{text}");
}

#[test]
fn a_helper_that_takes_any_array_does_not_mix_their_elements() {
    let mut image = caller(
        &[
            0x56, // push esi
            0x8b, 0x35, 0, 0x20, 0x40, 0, // mov esi,[402000]
            0xe8, 0x74, 0, 0, 0, // call 1080
            0x25, 0xff, 0xff, 0, 0, // and eax,ffff
            0xc1, 0xe0, 4, // shl eax,4
            0x03, 0x46, 68, // add eax,[esi+68]
            0x8b, 0x40, 8,    // mov eax,[eax+8]
            0x5e, // pop esi
            0xe8, 0x20, 0, 0, 0,    // call 1040
            0xc3, // ret
        ],
        &[0xc3],
    );
    let other = [
        0x56, // push esi
        0x8b, 0x35, 4, 0x20, 0x40, 0, // mov esi,[402004]
        0xe8, 0x34, 0, 0, 0, // call 1080
        0x25, 0xff, 0xff, 0, 0, // and eax,ffff
        0x6b, 0xc0, 24, // imul eax,eax,24
        0x03, 0x46, 68, // add eax,[esi+68]
        0x8b, 0x40, 8,    // mov eax,[eax+8]
        0x5e, // pop esi
        0xc3, // ret
    ];
    image[0x140..0x140 + other.len()].copy_from_slice(&other);
    // mov eax,[esi+4]; ret
    image[0x180..0x184].copy_from_slice(&[0x8b, 0x46, 4, 0xc3]);
    let owners = format!("{OWNERS}DataArray\t\t76\tshop\tshared\ttest\n");
    let fields = format!("{FIELDS}DataArray\tdata\t68\t4\tu32\t\ttest\n");
    let mut owners = owners::Table::from_tsv(&owners, &fields).unwrap();
    let arrays = "address\tstride\ttype\n00402000\t16\tItem\n00402004\t24\tCrate\n";
    owners.add_arrays(arrays).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    for row in [
        "00001000\tItem\t8\t4\tr\telement",
        "00001040\tCrate\t8\t4\tr\telement",
        "00001080\tDataArray\t4\t4\tr\t",
    ] {
        assert!(text.lines().any(|l| l.starts_with(row)), "{row}\n{text}");
    }
}

#[test]
fn a_register_saved_in_a_frame_of_a_stored_size_comes_back() {
    let mut image = caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0xe8, 0x36, 0, 0, 0, // call 1040
            0x8b, 0x46, 4,    // mov eax,[esi+4]
            0x5e, // pop esi
            0xc3, // ret
        ],
        &[0xc3],
    );
    let helper = [
        0x6a, 12, // push 12
        0x8b, 0x04, 0x24, // mov eax,[esp]
        0x8b, 0xcc, // mov ecx,esp
        0x2b, 0xc8, // sub ecx,eax
        0x89, 0x31, // mov [ecx],esi
        0x33, 0xf6, // xor esi,esi
        0x8b, 0x31, // mov esi,[ecx]
        0x58, // pop eax
        0xc3, // ret
    ];
    image[0x140..0x140 + helper.len()].copy_from_slice(&helper);
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    let row = "00001000\tCart\t4\t4\tr\t";
    assert!(text.lines().any(|l| l.starts_with(row)), "{text}");
}

#[test]
fn a_type_from_one_caller_does_not_reach_another() {
    let mut image = caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0x8b, 0xc6, // mov eax,esi
            0xe8, 0x74, 0, 0, 0, // call 1080
            0x8b, 0x46, 4,    // mov eax,[esi+4]
            0x5e, // pop esi
            0xe8, 0x2b, 0, 0, 0,    // call 1040
            0xc3, // ret
        ],
        &[0xc3],
    );
    let other = [
        0x56, // push esi
        0x8b, 0x35, 0, 0x20, 0x40, 0, // mov esi,[402000]
        0x8b, 0xc6, // mov eax,esi
        0xe8, 0x32, 0, 0, 0, // call 1080
        0x8b, 0x46, 4,    // mov eax,[esi+4]
        0x5e, // pop esi
        0xc3, // ret
    ];
    image[0x140..0x140 + other.len()].copy_from_slice(&other);
    // mov [402010],eax; ret
    image[0x180..0x186].copy_from_slice(&[0xa3, 0x10, 0x20, 0x40, 0, 0xc3]);
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    let has = |row: &str| text.lines().any(|l| l.starts_with(row));
    assert!(has("00001000\tCart\t4\t4\tr\t"), "{text}");
    assert!(has("00001040\t") && !has("00001040\tCart"), "{text}");
}

#[test]
fn a_register_saved_around_a_loop_that_calls_comes_back() {
    let mut image = caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0xe8, 0x36, 0, 0, 0, // call 1040
            0x8b, 0x46, 4,    // mov eax,[esi+4]
            0x5e, // pop esi
            0xc3, // ret
        ],
        &[0xc3],
    );
    let helper = [
        0x55, // push ebp
        0x8b, 0xec, // mov ebp,esp
        0x83, 0xe4, 0xf0, // and esp,-16
        0x56, // push esi
        0xbe, 3, 0, 0, 0, // mov esi,3
        0xe8, 0x2f, 0, 0, 0,    // call 1080
        0x4e, // dec esi
        0x75, 0xf8, // jnz the call
        0x5e, // pop esi
        0x8b, 0xe5, // mov esp,ebp
        0x5d, // pop ebp
        0xc3, // ret
    ];
    image[0x140..0x140 + helper.len()].copy_from_slice(&helper);
    image[0x180] = 0xc3;
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    let row = "00001000\tCart\t4\t4\tr\t";
    assert!(text.lines().any(|l| l.starts_with(row)), "{text}");
}

#[test]
fn a_saved_word_reused_after_a_loop_still_comes_back() {
    let mut image = caller(
        &[
            0x56, // push esi
            0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
            0xe8, 0x36, 0, 0, 0, // call 1040
            0x8b, 0x46, 4,    // mov eax,[esi+4]
            0x5e, // pop esi
            0xc3, // ret
        ],
        &[0xc3],
    );
    let helper = [
        0x56, // push esi
        0x8b, 0x74, 0x24, 8,    // mov esi,[esp+8]
        0x4e, // dec esi
        0x75, 0xfd, // jnz the dec
        0x5e, // pop esi
        0x51, // push ecx, over the saved word
        0x59, // pop ecx
        0xc3, // ret
    ];
    image[0x140..0x140 + helper.len()].copy_from_slice(&helper);
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    let row = "00001000\tCart\t4\t4\tr\t";
    assert!(text.lines().any(|l| l.starts_with(row)), "{text}");
}

#[test]
fn a_step_waits_for_the_offset_that_says_which_array_it_is_in() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
            0xc1, 0xe1, 4, // shl ecx,4
            0x01, 0xc1, // add ecx,eax
            0x8b, 0x51, 40, // mov edx,[ecx+40]
            0x8b, 0x41, 32, // mov eax,[ecx+32]
            0x03, 0x50, 8, // add edx,[eax+8]
            0x03, 0x51, 4, // add edx,[ecx+4]
            0x89, 0xd0, // mov eax,edx
            0xc3, // ret
        ],
        &[0xc3],
    );
    let fields = format!("{FIELDS}Cart\titems\t32\t32\t[Item; 2]\t\ttest\n");
    let accesses = |fields: &str| {
        let owners = owners::Table::from_tsv(OWNERS, fields).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let text = accesses(&fields);
    assert!(text.contains("\tCart\t40\t4\tr\telement\n"), "{text}");
    assert!(text.contains("\tCart\t32\t4\tr\telement\n"), "{text}");
    assert!(text.contains("\tItem\t8\t4\tr\t"), "{text}");
    // No array covers the first fields, whatever the step is.
    assert!(!text.contains("\tCart\t4\t"), "{text}");
    // Without the array, nothing moves by this step.
    assert!(!accesses(FIELDS).contains("\tCart\t"), "{text}");
}

#[test]
fn a_step_over_whole_records_stays_at_the_same_place_in_the_record() {
    let accesses = |shift: u8, owners: &str| {
        let image = caller(
            &[
                0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
                0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
                0xc1, 0xe1, shift, // shl ecx,shift
                0x83, 0xc0, 4, // add eax,4
                0x01, 0xc1, // add ecx,eax
                0x8b, 0x11, // mov edx,[ecx]
                0x8b, 0x52, 8, // mov edx,[edx+8]
                0x03, 0x51, 8, // add edx,[ecx+8]
                0x89, 0xd0, // mov eax,edx
                0xc3, // ret
            ],
            &[0xc3],
        );
        let owners = owners::Table::from_tsv(owners, FIELDS).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let text = accesses(6, OWNERS);
    assert!(text.contains("\tCart\t4\t4\tr\t"), "{text}");
    assert!(text.contains("\tCart\t12\t4\tr\t"), "{text}");
    assert!(text.contains("\tItem\t8\t4\tr\t"), "{text}");
    // Half a record on is not a record, and an unknown size decides nothing.
    let half = accesses(5, OWNERS);
    assert!(!half.contains("\tCart\t"), "{half}");
    let unsized_cart = accesses(6, &OWNERS.replace("\t64\t", "\t\t"));
    assert!(!unsized_cart.contains("\tCart\t"), "{unsized_cart}");
}

#[test]
fn an_address_nobody_can_follow_names_where_it_begins() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0xf7, 0xd8, // neg eax
            0x50, // push eax
            0xe8, 20, 0, 0, 0, // call 1020
            0x83, 0xc4, 4,    // add esp,4
            0xc3, // ret
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x00, // mov eax,[eax]
            0xc3, // ret
        ],
    );
    let profile = Profile::from_toml("[analysis]\naccess_sites=true").unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let owners = Some(owners::Table::from_tsv(OWNERS, FIELDS).unwrap());
    let (external, facts) = (Externals::default(), Facts::default());
    let t = translate_with_knowledge(&image, &profile, &external, signatures, owners, facts);
    let name = format!("oxidise-begins-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    t.unwrap().write_project(&dir, false).unwrap();
    let sites = std::fs::read_to_string(dir.join("region_sites.tsv")).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let row = "\tuntyped argument\tcomputed at 00001020 argument 1\t";
    assert!(sites.contains(row), "{sites}");
}

#[test]
fn a_counter_that_moves_by_whole_records_is_an_offset_to_one_of_them() {
    let accesses = |code: &[u8]| {
        let image = caller(code, &[0xc3]);
        let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let register = |step: u8| {
        accesses(&[
            0x8b, 0x4c, 0x24, 4, // mov ecx,[esp+4]
            0x8b, 0x54, 0x24, 8,    // mov edx,[esp+8]
            0x56, // push esi
            0x33, 0xf6, // xor esi,esi
            0x33, 0xc0, // xor eax,eax
            0x03, 0x44, 0x31, 4, // add eax,[ecx+esi+4]
            0x83, 0xc6, step, // add esi,step
            0x4a, // dec edx
            0x75, 0xf6, // jnz 100d
            0x5e, // pop esi
            0xc3, // ret
        ])
    };
    let text = register(64);
    assert!(text.contains("\tCart\t4\t4\tr\t"), "{text}");
    let text = register(32);
    assert!(!text.contains("\tCart\t"), "{text}");
    let spilled = accesses(&[
        0x8b, 0x4c, 0x24, 4, // mov ecx,[esp+4]
        0x6a, 0, // push 0
        0x33, 0xc0, // xor eax,eax
        0x8b, 0x14, 0x24, // mov edx,[esp]
        0x03, 0x44, 0x11, 4, // add eax,[ecx+edx+4]
        0x83, 0x04, 0x24, 64, // add [esp],64
        0xff, 0x4c, 0x24, 12, // dec [esp+12]
        0x75, 0xef, // jnz 1008
        0x59, // pop ecx
        0xc3, // ret
    ]);
    assert!(spilled.contains("\tCart\t4\t4\tr\t"), "{spilled}");
}

#[test]
fn an_array_without_a_count_types_every_element_a_step_reaches() {
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
            0xc1, 0xe1, 4, // shl ecx,4
            0x8b, 0x44, 0x08, 72,   // mov eax,[eax+ecx+72]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let accesses = |fields: &str| {
        let fields = fields.replace("\tsource\n", "\tsource\tcount\n");
        let fields = fields.replace("\ttest\n", "\ttest\t\n");
        let fields = fields + "Cart\titems\t64\t16\t[Item]\t\ttest\ttotal\n";
        let owners = owners::Table::from_tsv(OWNERS, &fields).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let text = accesses(FIELDS);
    // Past the end of the listed bytes, whatever the index is.
    assert!(text.contains("\tCart\t72\t4\tr\telement\n"), "{text}");
}

#[test]
fn a_field_without_a_type_points_to_a_record_that_its_use_describes() {
    // The word at 16 has no type. The callee reads two fields behind it.
    let image = |own: [u8; 3]| {
        let mut code = vec![
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x48, 16, // mov ecx,[eax+16]
        ];
        code.extend(own);
        code.extend([
            0x51, // push ecx
            0xe8, 16, 0, 0, 0,    // call 1020
            0xc3, // ret
        ]);
        let callee = [
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x50, 8, // mov edx,[eax+8]
            0x89, 0x50, 12, // mov [eax+12],edx
            0xc2, 4, 0, // ret 4
        ];
        caller(&code, &callee)
    };
    // Passing the word on does not make it a pointer.
    assert!(
        !owned(&image([0x90; 3]), FIELDS)
            .unnamed_tsv()
            .contains("Target")
    );
    // mov edx,[ecx+8]
    let image = image([0x8b, 0x51, 8]);
    let report = owned(&image, FIELDS);
    let text = report.accesses_tsv();
    for row in ["Cart0x10Target\t8\t4\tr\t", "Cart0x10Target\t12\t4\tw\t"] {
        assert!(text.contains(row), "{text}");
    }
    let rows = report.unnamed_tsv();
    let row = "Cart\t16\tCart0x10Target\trecord\t\t3\t2\t8:4 12:4\t\t00001000\n";
    assert!(rows.contains(row), "{rows}");
    // A type with a name takes its place.
    let named = FIELDS.to_owned() + "Cart\tlast\t16\t4\tu32\tItem\ttest\n";
    let report = owned(&image, &named);
    assert!(report.accesses_tsv().contains("\tItem\t8\t4\tr\t"));
    assert!(!report.unnamed_tsv().contains("Target"));
}

#[test]
fn steps_behind_a_field_tell_numbers_from_records() {
    let image = |shift: u8, at: u8| {
        caller(
            &[
                0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
                0x8b, 0x40, 16, // mov eax,[eax+16]
                0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
                0xc1, 0xe1, shift, // shl ecx,shift
                0x8b, 0x44, 0x08, at,   // mov eax,[eax+ecx+at]
                0xc3, // ret
            ],
            &[0xc3],
        )
    };
    let rows = owned(&image(2, 0), FIELDS).unnamed_tsv();
    assert!(rows.contains("\tCart0x10Target\t[u32]\t\t1\t"), "{rows}");
    let report = owned(&image(4, 8), FIELDS);
    let rows = report.unnamed_tsv();
    let row = "\tCart0x10Target\t[record of 16]\t\t1\t";
    assert!(rows.contains(row), "{rows}");
    let text = report.accesses_tsv();
    assert!(text.contains("\tCart0x10Target\t8\t4\tr\t"), "{text}");
}

fn owned(image: &[u8], fields: &str) -> owners::Report {
    let owners = owners::Table::from_tsv(OWNERS, fields).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    translate_with_knowledge(image, &profile, &external, signatures, Some(owners), known)
        .unwrap()
        .graph
        .owners
        .unwrap()
}

#[test]
fn a_global_without_a_type_points_to_a_record_that_its_use_describes() {
    let image = caller(
        &[
            0xa1, 0x80, 0x10, 0, 0, // mov eax,[1080]
            0x8b, 0x40, 20,   // mov eax,[eax+20]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let rows = owned(&image, FIELDS).unnamed_tsv();
    let row = "global\t00001080\tGlobal00001080Target\trecord\t\t1\t1\t20:4\t\t00001000\n";
    assert!(rows.contains(row), "{rows}");
}

#[test]
fn two_ways_to_an_embedded_record_do_not_disagree() {
    // One caller passes the record at 16 of a cart, the other the item at 32
    // of a crate. Both hold the same kind of label.
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8d, 0x48, 16, // lea ecx,[eax+16]
            0x8b, 0x40, 4, // mov eax,[eax+4]
            0x83, 0x7c, 0x24, 8, 0, // cmp dword [esp+8],0
            0x74, 3, // je 1014
            0x8d, 0x48, 4, // lea ecx,[eax+4]
            0x8b, 0x41, 8,    // mov eax,[ecx+8]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let owners = OWNERS.to_owned() + "Label\t\t12\tshop\tshared\ttest\n";
    let fields = FIELDS.replace("Item\tprice\t8\t4\tf32\t\ttest\n", "")
        + "Cart\tlabel\t16\t12\tLabel\t\ttest\nItem\tlabel\t4\t12\tLabel\t\ttest\nLabel\tink\t8\t4\tu32\t\ttest\n";
    let owners = owners::Table::from_tsv(&owners, &fields).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let report =
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap();
    let text = report.accesses_tsv();
    assert!(text.contains("\tLabel\t8\t4\tr\t"), "{text}");
    assert!(report.conflicts.is_empty(), "{}", report.conflicts_tsv());
}

#[test]
fn a_symbol_says_what_a_function_returns() {
    // Nothing in the callee shows where its result comes from.
    let image = caller(
        &[
            0xe8, 27, 0, 0, 0, // call 1020
            0x8b, 0x40, 12,   // mov eax,[eax+12]
            0xc3, // ret
        ],
        &[
            0xa1, 0x80, 0x10, 0, 0, // mov eax,[1080]
            0x83, 0xc0, 8,    // add eax,8
            0xc3, // ret
        ],
    );
    let read = |rows: &str| {
        let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
        let signatures = Some(signatures::Table::from_tsv(rows).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv()
    };
    let named = ROWS.to_owned() + "00001020\tshop\t?open\tstruct s_cart * __cdecl open(void)\n";
    let text = read(&named);
    assert!(
        text.contains("00001000\tCart\t12\t4\tr\tresult\n"),
        "{text}"
    );
}

#[test]
fn one_caller_does_not_speak_for_the_others() {
    // The first call passes a cart and the second an item.
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4,    // mov eax,[esp+4]
            0x50, // push eax
            0xe8, 22, 0, 0, 0, // call 1020
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0xff, 0x70, 4, // push [eax+4]
            0xe8, 10, 0, 0, 0,    // call 1020
            0xc3, // ret
        ],
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x40, 12, // mov eax,[eax+12]
            0xc2, 4, 0, // ret 4
        ],
    );
    let report = owned(&image, FIELDS);
    let text = report.accesses_tsv();
    assert!(text.contains("00001020\t\t12\t4\tr\t"), "{text}");
    let rows = report.conflicts_tsv();
    assert!(rows.contains("00001020 argument 1\tCart < "), "{rows}");
}

#[test]
fn a_loop_that_starts_at_a_fixed_address_walks_its_table() {
    let image = caller(
        &[
            0xba, 0, 0x30, 0x40, 0, // mov edx,403000
            0x31, 0xc0, // xor eax,eax
            0x03, 0x42, 8, // add eax,[edx+8]
            0x83, 0xc2, 16, // add edx,16
            0x81, 0xfa, 0x40, 0x30, 0x40, 0, // cmp edx,403040
            0x75, 0xf2, // jne 1007
            0xc3, // ret
        ],
        &[0xc3],
    );
    let mut owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let header = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n";
    let row = "00403000\t64\tShop\tshown\tarray\t16\t4\tItem\ttest\n";
    owners.add_globals(&format!("{header}{row}")).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let text =
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv();
    assert!(text.contains("\tItem\t8\t4\tr\tglobal\n"), "{text}");
}

#[test]
fn a_narrow_word_added_to_a_pointer_is_never_the_pointer() {
    // The word at 16 points to bytes, and a masked count picks one.
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x40, 16, // mov eax,[eax+16]
            0x8b, 0x4c, 0x24, 8, // mov ecx,[esp+8]
            0xc1, 0xe9, 3, // shr ecx,3
            0x01, 0xc8, // add eax,ecx
            0x0f, 0xb6, 0x00, // movzx eax,byte [eax]
            0xc3, // ret
        ],
        &[0xc3],
    );
    let rows = owned(&image, FIELDS).unnamed_tsv();
    assert!(rows.contains("\tCart0x10Target\t[u8]\t\t1\t"), "{rows}");
}

#[test]
fn a_parameter_that_only_the_code_places_has_a_rule_of_its_own() {
    // The symbol passes the cart on the stack, and the code takes it in EAX.
    let image = caller(
        &[
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0xe8, 23, 0, 0, 0,    // call 1020
            0xc3, // ret
        ],
        &[
            0x8b, 0x40, 12,   // mov eax,[eax+12]
            0xc3, // ret
        ],
    );
    let rows = "entry\tmodule\tmangled\tsignature\n\
                00001020\tshop\t?total\tint __stdcall total(struct s_cart *)\n";
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(rows).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let text =
        translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known)
            .unwrap()
            .graph
            .owners
            .unwrap()
            .accesses_tsv();
    assert!(
        text.contains("00001020\tCart\t12\t4\tr\tplaced\n"),
        "{text}"
    );
}

#[test]
fn a_register_of_a_block_loop_has_a_type_for_each_block() {
    let mut image = caller(&[], &[]);
    let code = [
        0x56, // push esi
        0x51, // push ecx
        0xbf, 0, 0x20, 0x40, 0, // mov edi,402000
        0x8b, 0x74, 0x24, 12, // mov esi,[esp+12]
        0x8b, 0x46, 12, // L: mov eax,[esi+12]
        0x89, 0x34, 0x24, // mov [esp],esi
        0x89, 0xd9, // mov ecx,ebx
        0xf3, 0xa4, // rep movsb
        0x8b, 0x34, 0x24, // mov esi,[esp]
        0x4a, // dec edx
        0x75, 0xf0, // jne L
        0x8b, 0x76, 4, // mov esi,[esi+4]
        0x8b, 0x46, 8, // M: mov eax,[esi+8]
        0x89, 0x34, 0x24, // mov [esp],esi
        0x89, 0xd9, // mov ecx,ebx
        0xf3, 0xa4, // rep movsb
        0x8b, 0x34, 0x24, // mov esi,[esp]
        0x48, // dec eax
        0x75, 0xf0, // jne M
        0x59, // pop ecx
        0x5e, // pop esi
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let config = "[analysis]\nshared_loop_exits=false\nblock_loops=true";
    let profile = Profile::from_toml(config).unwrap();
    let (external, known) = (Externals::default(), Facts::default());
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let report = t.graph.owners.unwrap();
    let text = report.accesses_tsv();
    for row in [
        "\tCart\t12\t4\tr\t",
        "\tCart\t4\t4\tr\t",
        "\tItem\t8\t4\tr\t",
    ] {
        assert!(text.contains(row), "{row}: {text}");
    }
    let conflicts = report.conflicts_tsv();
    // The saved word is a cart or an item when M starts, but nobody reads it.
    assert!(!conflicts.contains("\t1\n"), "{conflicts}");
}

#[test]
fn a_callee_that_declares_a_variable_types_it_for_the_other_callees() {
    let mut image = caller(&[], &[]);
    let code = [
        0x83, 0xec, 0x50, // sub esp,80
        0x8d, 0x44, 0x24, 4,    // lea eax,[esp+4]
        0x50, // push eax
        0xe8, 0x33, 0, 0, 0, // call 1040
        0x83, 0xc4, 4, // add esp,4
        0x8d, 0x44, 0x24, 4,    // lea eax,[esp+4]
        0x50, // push eax
        0xe8, 0x46, 0, 0, 0, // call 1060
        0x8d, 0x44, 0x24, 16,   // lea eax,[esp+16]
        0x50, // push eax
        0xe8, 0x5c, 0, 0, 0, // call 1080
        0x83, 0xc4, 0x58, // add esp,88
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    for (at, field) in [(0x140, 12), (0x160, 4), (0x180, 4)] {
        let callee = [
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x8b, 0x40, field, // mov eax,[eax+field]
            0xc3,  // ret
        ];
        image[at..at + callee.len()].copy_from_slice(&callee);
    }
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let signatures = signatures::Table::from_tsv(&ROWS.replace("00001000", "00001040"));
    let signatures = Some(signatures.unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    let has = |row: &str| text.lines().any(|l| l.starts_with(row));
    assert!(has("00001040\tCart\t12\t4\tr\t"), "{text}");
    assert!(has("00001060\tCart\t4\t4\tr\t"), "{text}");
    // This one gets the address of another variable.
    assert!(!has("00001080\tCart\t"), "{text}");
}

#[test]
fn an_index_times_the_size_in_the_array_header_leads_to_an_element() {
    let mut image = caller(&[], &[]);
    // A call to 1040 comes first. Only `by` is the size of an element there.
    let lookup = |by: u8, field: u8| {
        [
            0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
            0x25, 0xff, 0xff, 0, 0, // and eax,ffff
            0x8b, 0x0d, 0, 0x20, 0x40, 0, // mov ecx,[402000]
            0x0f, 0xaf, 0x41, by, // imul eax,[ecx+by]
            0x03, 0x41, 68, // add eax,[ecx+68]
            0x8b, 0x40, field, // mov eax,[eax+field]
            0xc3,  // ret
        ]
    };
    image[0x100..0x105].copy_from_slice(&[0xe8, 0x3b, 0, 0, 0]);
    image[0x105..0x11f].copy_from_slice(&lookup(36, 8));
    image[0x140..0x15a].copy_from_slice(&lookup(32, 4));
    let owners = format!("{OWNERS}DataArray\t\t76\tshop\tshared\ttest\n");
    let fields = format!(
        "{FIELDS}DataArray\tmaximum_count\t32\t4\ti32\t\ttest\n\
         DataArray\telement_size\t36\t4\ti32\t\ttest\nDataArray\tdata\t68\t4\tu32\t\ttest\n"
    );
    let mut owners = owners::Table::from_tsv(&owners, &fields).unwrap();
    let arrays = "address\tstride\ttype\n00402000\t16\tItem\n";
    owners.add_arrays(arrays).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let t = t.unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let text = t.graph.owners.unwrap().accesses_tsv();
    assert!(
        text.contains("00001000\tItem\t8\t4\tr\telement\n"),
        "{text}"
    );
    assert!(!text.contains("00001040\tItem\t"), "{text}");
}

#[test]
fn a_field_with_an_offset_leads_to_another_part_of_its_own_record() {
    let mut image = caller(&[], &[]);
    let code = |field: u8| {
        [
            0x8b, 0x4c, 0x24, 4, // mov ecx,[esp+4]
            0x0f, 0xb7, 0x41, 22, // movzx eax,word [ecx+22]
            0x8b, 0x44, 0x08, field, // mov eax,[eax+ecx+field]
            0xc3,  // ret
        ]
    };
    image[0x100..0x10d].copy_from_slice(&code(8));
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let header = "type\tfield_offset\ttarget\tstride\n";
    let run = |rows: &str| {
        let mut owners = owners.clone();
        owners.add_parts(&format!("{header}{rows}")).unwrap();
        let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        let t =
            translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
        t.unwrap().graph.owners.unwrap().accesses_tsv()
    };
    let text = run("Cart\t22\tItem\t16\n");
    assert!(text.contains("00001000\tItem\t8\t4\tr\toffset\n"), "{text}");
    let text = run("Cart\t24\tItem\t\n");
    assert!(!text.contains("\tItem\t"), "{text}");
    for wrong in ["Cart\t22\tItem\t20\n", "Cart\t22\tNone\t\n"] {
        let wrong = format!("{header}{wrong}");
        assert!(owners.clone().add_parts(&wrong).is_err());
    }
}

#[test]
fn a_pointer_that_a_loop_moves_on_still_points_into_its_record() {
    let mut image = caller(&[], &[]);
    let code = [
        0x57, // push edi
        0x8b, 0x7c, 0x24, 8, // mov edi,[esp+8]
        0x8d, 0x47, 16, // lea eax,[edi+16]
        0xb9, 2, 0, 0, 0, // mov ecx,2
        0x8b, 0x50, 8, // L: mov edx,[eax+8]
        0x83, 0xc0, 16,   // add eax,16
        0x49, // dec ecx
        0x75, 0xf7, // jne L
        0x5f, // pop edi
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let fields = format!("{FIELDS}Cart\titems\t16\t32\t[Item; 2]\t\ttest\n");
    let text = owned(&image, &fields).accesses_tsv();
    assert!(text.contains("00001000\tItem\t8\t4\tr\t"), "{text}");
}

#[test]
fn a_callee_that_takes_the_first_member_does_not_type_the_whole_record() {
    let owners = OWNERS.replace("Item\t\t", "Item\ts_item\t");
    let fields = format!("{FIELDS}Cart\titems\t16\t32\t[Item; 2]\t\ttest\n");
    let owners = owners::Table::from_tsv(&owners, &fields).unwrap();
    let rows = ROWS
        .replace("00001000", "00001040")
        .replace("s_cart", "s_item");
    for (field, whole) in [(4, false), (40, true)] {
        let mut image = caller(&[], &[]);
        let code = [
            0x56, // push esi
            0x8b, 0x74, 0x24, 8,    // mov esi,[esp+8]
            0x56, // push esi
            0xe8, 0x35, 0, 0, 0, // call 1040
            0x83, 0xc4, 4, // add esp,4
            0x8b, 0x46, field, // mov eax,[esi+field]
            0x8b, 0x56, 8,    // mov edx,[esi+8]
            0x5e, // pop esi
            0xc3, // ret
        ];
        image[0x100..0x100 + code.len()].copy_from_slice(&code);
        // mov eax,[esp+4]; mov eax,[eax+8]; ret
        let callee = [0x8b, 0x44, 0x24, 4, 0x8b, 0x40, 8, 0xc3];
        image[0x140..0x148].copy_from_slice(&callee);
        let signatures = Some(signatures::Table::from_tsv(&rows).unwrap());
        let (profile, external) = (Profile::default(), Externals::default());
        let (owners, known) = (Some(owners.clone()), Facts::default());
        let t = translate_with_knowledge(&image, &profile, &external, signatures, owners, known);
        let text = t.unwrap().graph.owners.unwrap().accesses_tsv();
        assert!(text.contains("00001040\tItem\t8\t4\tr\t"), "{text}");
        assert_eq!(text.contains("00001000\tItem\t"), !whole, "{text}");
    }
}

#[test]
fn what_callers_pass_decides_which_parameter_is_in_a_register() {
    let mut image = caller(&[], &[]);
    let code = [
        0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
        0xff, 0x70, 4, // push [eax+4]
        0xe8, 0x34, 0, 0, 0,    // call 1040
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let callee = [
        0x8b, 0x48, 12, // mov ecx,[eax+12]
        0x8b, 0x44, 0x24, 4, // mov eax,[esp+4]
        0x8b, 0x40, 8, // mov eax,[eax+8]
        0xc2, 4, 0, // ret 4
    ];
    image[0x140..0x140 + callee.len()].copy_from_slice(&callee);
    let owners = OWNERS.replace("Item\t\t", "Item\ts_item\t");
    let owners = Some(owners::Table::from_tsv(&owners, FIELDS).unwrap());
    // The item comes first, so the cart would be on the stack.
    let text = "int __stdcall weigh(struct s_item *, struct s_cart *)";
    let rows = format!("{ROWS}00001040\tshop\t?weigh\t{text}\n");
    let signatures = Some(signatures::Table::from_tsv(&rows).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, owners, known);
    let text = t.unwrap().graph.owners.unwrap().accesses_tsv();
    for row in [
        "00001040\tCart\t12\t4\tr\tchosen\n",
        "00001040\tItem\t8\t4\tr\t",
    ] {
        assert!(text.contains(row), "{row}{text}");
    }
}

#[test]
fn a_row_can_type_a_parameter_that_the_symbol_leaves_open() {
    let mut image = caller(&[], &[]);
    // mov eax,[esp+4]; mov eax,[eax+12]; ret
    let code = [0x8b, 0x44, 0x24, 4, 0x8b, 0x40, 12, 0xc3];
    image[0x100..0x108].copy_from_slice(&code);
    let owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let header = "entry\targument\ttype\n";
    let run = |row: &str| {
        let mut owners = owners.clone();
        owners.add_parameters(&format!("{header}{row}")).unwrap();
        let (profile, external) = (Profile::default(), Externals::default());
        let known = Facts::default();
        let rows = ROWS.replace("struct s_cart *", "void *");
        let signatures = Some(signatures::Table::from_tsv(&rows).unwrap());
        let t =
            translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
        let report = t.unwrap().graph.owners.unwrap();
        report.accesses_tsv() + &report.inputs_tsv()
    };
    let text = run("00001000\t1\tCart\n");
    assert!(text.contains("00001000\tCart\t12\t4\tr\t"), "{text}");
    assert!(text.contains("00001000\targ_1\tCart\tlisted\n"), "{text}");
    assert!(!run("00001000\t2\tCart\n").contains("\tCart\t"));
    for wrong in ["00001000\t0\tCart\n", "00001000\teax\tNone\n"] {
        let wrong = format!("{header}{wrong}");
        assert!(owners.clone().add_parameters(&wrong).is_err());
    }
}

#[test]
fn a_loop_over_a_table_moves_by_the_step_in_the_code() {
    let mut image = caller(&[], &[]);
    let code = [
        0xb9, 4, 0x30, 0x40, 0, // mov ecx,403004
        0x8b, 0x41, 8, // L: mov eax,[ecx+8]
        0x83, 0xc1, 16, // add ecx,16
        0x81, 0xf9, 0x44, 0x30, 0x40, 0, // cmp ecx,403044
        0x7c, 0xf2, // jl L
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let mut owners = owners::Table::from_tsv(OWNERS, FIELDS).unwrap();
    let header = "address\tbytes\towner\tfield\tkind\tstride\tcount\trust_type\tsource\n";
    let row = "00403004\t64\tShop\tshown\tarray\t16\t4\tItem\ttest\n";
    owners.add_globals(&format!("{header}{row}")).unwrap();
    let signatures = Some(signatures::Table::from_tsv(ROWS).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, Some(owners), known);
    let text = t.unwrap().graph.owners.unwrap().accesses_tsv();
    // The address itself is no multiple of 16.
    assert!(text.contains("\tItem\t8\t4\tr\tglobal\n"), "{text}");
}

#[test]
fn a_callee_that_takes_bytes_does_not_contradict_the_record() {
    let mut image = caller(&[], &[]);
    let code = [
        0x56, // push esi
        0x8b, 0x74, 0x24, 8, // mov esi,[esp+8]
        0x8b, 0x76, 4,    // mov esi,[esi+4]
        0x56, // push esi
        0xe8, 0x32, 0, 0, 0, // call 1040
        0x83, 0xc4, 4, // add esp,4
        0x8b, 0x46, 8,    // mov eax,[esi+8]
        0x5e, // pop esi
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    // mov eax,[esp+4]; movzx eax,byte [eax]; ret
    let callee = [0x8b, 0x44, 0x24, 4, 0x0f, 0xb6, 0x00, 0xc3];
    image[0x140..0x148].copy_from_slice(&callee);
    let rows = format!("{ROWS}00001040\tshop\t?sum\tint __cdecl sum(unsigned char *)\n");
    let owners = format!("{OWNERS}GuestBytes\t\t\tshop\tshared\ttest\n");
    let owners = Some(owners::Table::from_tsv(&owners, FIELDS).unwrap());
    let signatures = Some(signatures::Table::from_tsv(&rows).unwrap());
    let (profile, external) = (Profile::default(), Externals::default());
    let known = Facts::default();
    let t = translate_with_knowledge(&image, &profile, &external, signatures, owners, known);
    let report = t.unwrap().graph.owners.unwrap();
    let (text, conflicts) = (report.accesses_tsv(), report.conflicts_tsv());
    assert!(report.conflicts.is_empty(), "{conflicts}");
    assert!(text.contains("00001000\tItem\t8\t4\tr\t"), "{text}");
}

#[test]
fn a_variable_that_stands_in_for_a_record_does_not_contradict_it() {
    let mut image = caller(&[], &[]);
    let code = [
        0x83, 0xec, 16, // sub esp,16
        0x8b, 0x44, 0x24, 20, // mov eax,[esp+20]
        0x8b, 0x48, 4, // mov ecx,[eax+4]
        0x8d, 0x04, 0x24, // lea eax,[esp]
        0x85, 0xc9, // test ecx,ecx
        0x74, 2, // jz L
        0x89, 0xc8, // mov eax,ecx
        0x8b, 0x40, 8, // L: mov eax,[eax+8]
        0x83, 0xc4, 16,   // add esp,16
        0xc3, // ret
    ];
    image[0x100..0x100 + code.len()].copy_from_slice(&code);
    let report = owned(&image, FIELDS);
    let (text, conflicts) = (report.accesses_tsv(), report.conflicts_tsv());
    assert!(report.conflicts.is_empty(), "{conflicts}");
    assert!(text.contains("00001000\tItem\t8\t4\tr\t"), "{text}");
}
