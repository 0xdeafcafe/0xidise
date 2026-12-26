//! Black-box fixtures. No trainer, weights, feature extraction or verifier imports.
use super::*;
use oxidise::binary::{Profile, translate_with_profile};
use oxidise::ir::Type;
use std::fmt::Write;

const ON: &str = "[analysis]\nlearned_reconstruction=true";

#[test]
fn x87_contracts_preserve_integer_results_memory_and_faults() {
    // Independent ELF entries. Pass the first result to the second in Rust.
    let mut image = fixture(&[0x1000, 0x1020]);
    image[0x100..0x103].copy_from_slice(&[0xd9, 0x00, 0xc3]); // fld [eax]; ret
    image[0x120..0x123].copy_from_slice(&[0xd9, 0x19, 0xc3]); // fstp [ecx]; ret

    let baseline = translate(&image).unwrap();
    // The stack depths alone already prove both contracts.
    assert!(baseline.skipped.is_empty(), "{:?}", baseline.skipped);

    let t = translate_with_profile(&image, &Profile::from_toml(ON).unwrap()).unwrap();
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert!(t.graph.boundaries.is_empty());
    let load = &t.graph.functions[&0x1000];
    let store = &t.graph.functions[&0x1020];
    assert_eq!(load.additional_outputs, [Type::F80]);
    assert_eq!(t.extra_registers[&0x1000], ["st0"]);
    assert!(store.additional_outputs.is_empty());
    let test = r#"
struct Bus { writes: Vec<u32>, fail: bool }
impl Memory for Bus {
    type Error = u32;
    fn read(&mut self, _: u32, _: u8) -> Result<u32, u32> { unreachable!() }
    fn write(&mut self, a: u32, width: u8, value: u32) -> Result<(), u32> {
        assert_eq!((a,width), (11,4));
        if self.fail {return Err(a)}
        self.writes.push(value);
        Ok(())
    }
}
fn main() {
    assert_eq!(LOAD(7,|a,_| Err(a)), Err(7));
    for bits in [0u32, 0x80000000, 1, 0xbf800000, 0x7f800000, 0x7fc00123] {
        let (eax,st0) = LOAD(7,|a,w| {
            assert_eq!((a,w),(7,4));
            Ok::<_,u32>(bits)
        }).unwrap();
        assert_eq!(eax,7);
        assert_eq!(st0,Extended::from_f32(bits));
        let mut bus = Bus{writes:vec![],fail:true};
        assert_eq!(STORE(29,11,st0,&mut bus), Err(11));
        assert!(bus.writes.is_empty());
        bus.fail = false;
        assert_eq!(STORE(29,11,st0,&mut bus), Ok(29));
        assert_eq!(bus.writes,[bits]);
    }
}
"#;
    let test = test
        .replace("LOAD", &load.symbol)
        .replace("STORE", &store.symbol);
    common::compile_and_run("x87-contract-pair", &(t.source() + &test));
}

#[test]
fn no_proposal_can_erase_a_bad_exit_or_invent_an_operand() {
    for code in [
        // test eax,eax; jz ret; fld1; ret. The paths return different depths.
        &[0x85, 0xc0, 0x74, 2, 0xd9, 0xe8, 0xc3][..],
        // Both exits have live values, but only one pushes a second value.
        &[0xd9, 0xe8, 0x85, 0xc0, 0x74, 2, 0xd9, 0xee, 0xc3],
        &[0xd9, 0xcf, 0xc3],       // fxch st(7) exceeds the proposed input range
        &[0xd9, 0xe8, 0x51, 0xc3], // fld1; push ecx; ret leaves ESP unbalanced
        &[0xd9, 0xe8, 0x0f, 0xa2, 0xc3], // fld1; cpuid; ret
        &[0xd9, 0xe8].repeat(9),   // even an empty stack would overflow
    ] {
        let t = profiled(ON, code, &[]);
        assert!(t.skipped.contains_key(&0x1000), "{code:x?}");
        assert!(!t.graph.functions.contains_key(&0x1000));
    }
}

#[test]
fn unseen_interleaved_integer_and_x87_arithmetic() {
    // Cross signed displacement, arithmetic order and sign. Check every
    // accepted function, including results too large for exact f32 storage.
    let entries: Vec<_> = (0..8).map(|i| 0x1000 + 16 * i).collect();
    let mut image = fixture(&entries);
    for (i, &id) in entries.iter().enumerate() {
        let offset = (id - 0x1000) as usize + 0x100;
        let code = [
            0xdb,
            0x40,
            if i & 1 == 0 { 7 } else { 0xf5 }, // fild dword [eax+7 or -11]
            0xd9,
            0xe8, // fld1
            0x8d,
            0x40,
            17 + i as u8, // lea eax,[eax+stride]
            0xde,
            if i & 2 == 0 { 0xc1 } else { 0xe9 }, // faddp or fsubp
            0xd9,
            if i & 4 == 0 { 0xe0 } else { 0xe1 }, // fchs or fabs
            0xc3,
        ];
        image[offset..offset + code.len()].copy_from_slice(&code);
    }
    let baseline = translate(&image).unwrap();
    let t = translate_with_profile(&image, &Profile::from_toml(ON).unwrap()).unwrap();
    let mut test = String::from("fn main(){ for x in [i32::MIN,-91,0,17,16777217,i32::MAX] {\n");
    let mut recovered = 0;
    for (i, id) in entries.iter().enumerate() {
        assert_eq!(baseline.extra_registers[id], ["st0"]);
        let Some(f) = t.graph.functions.get(id) else {
            assert!(t.skipped.contains_key(id));
            continue;
        };
        assert!(!f.calls_host);
        assert_eq!(f.additional_outputs, [Type::F80]);
        assert_eq!(t.extra_registers[id], ["st0"]);
        recovered += 1;
        let address = if i & 1 == 0 {
            10u32
        } else {
            3u32.wrapping_sub(11)
        };
        let delta = if i & 2 == 0 { 1 } else { -1 };
        let sign = if i & 4 == 0 { "-y" } else { "y.abs()" };
        let symbol = &f.symbol;
        let next = 20 + i;
        writeln!(
            test,
            r#"
            let (eax,st0) = {symbol}(3,|a,w| {{
                assert_eq!((a,w),({address},4));
                Ok::<_,()>(x as u32)
            }}).unwrap();
            assert_eq!(eax,{next});
            let y = i64::from(x) + ({delta});
            assert_eq!(st0, Extended::from_i64(({sign}) as u64));
        "#
        )
        .unwrap();
    }
    eprintln!(
        "Interleaved x87 arithmetic recovered {recovered}/{}",
        entries.len()
    );
    assert!(recovered > 0, "abstained on the entire family");
    test.push_str("}}");
    common::compile_and_run("x87-interleaved", &(t.source() + &test));
}

#[test]
fn a_word_host_returns_an_extended_result_in_the_wide_form() {
    // At depth zero the call cannot inline or link. The host form must
    // carry the producer's ST(0) and never drop it.
    let t = profiled(
        &format!("{ON}\nbridge_calls=true\nmax_call_depth=0"),
        &[0xe8, 27, 0, 0, 0, 0xc3],
        &[0xd9, 0xe8, 0xc3],
    );
    assert!(t.graph.functions.contains_key(&0x1020));
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    assert_eq!(t.extra_registers[&0x1000], ["st0"]);
    assert!(t.source().contains("dispatch_words::<10>"));
}

#[test]
fn a_proposed_input_can_reveal_a_new_dependency() {
    // fstp [ecx]; call 1020; ret. First lift stops before the CALL.
    let t = profiled(ON, &[0xd9, 0x19, 0xe8, 25, 0, 0, 0, 0xc3], &[0x40, 0xc3]);
    assert_eq!(t.graph.functions[&0x1000].linked_targets, [0x1020]);
}

#[test]
fn a_linked_producer_returns_the_exact_value_to_its_caller() {
    // A branch prevents straight-line inlining. Both paths return ST0.
    let callee = [0x85, 0xc0, 0x74, 3, 0xd9, 0xe8, 0xc3, 0xd9, 0xee, 0xc3];
    let t = profiled(ON, &[0xe8, 27, 0, 0, 0, 0xd9, 0x19, 0xc3], &callee);
    let f = &t.graph.functions[&0x1000];
    assert_eq!(f.linked_targets, [0x1020]);
    let test = r#"
struct Bus(Vec<(u32,u32)>);
impl Memory for Bus {
    type Error=();
    fn read(&mut self,_:u32,_:u8)->Result<u32,()>{unreachable!()}
    fn write(&mut self,a:u32,w:u8,x:u32)->Result<(),()> {
        assert_eq!(w,4); self.0.push((a,x));Ok(())
    }
}
fn main(){
    for x in [0u32,1,7] {
        let mut bus=Bus(vec![]);
        assert_eq!(ROOT(x,100,200,&mut bus),Ok(x));
        assert_eq!(bus.0,[(196,0x1005),(100,if x==0{0}else{1f32.to_bits()})]);
    }
}"#;
    common::compile_and_run(
        "linked-producer",
        &(t.source() + &test.replace("ROOT", &f.symbol)),
    );
}
