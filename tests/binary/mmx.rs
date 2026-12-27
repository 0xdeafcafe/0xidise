//! MMX against a plain model of each operation over u64.
use super::*;
use oxidise::binary::{Profile, translate, translate_with_profile};

fn pack(bits: u32, f: impl Fn(u32) -> i64) -> u64 {
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    };
    (0..64 / bits).fold(0, |v, n| v | (f(n) as u64 & mask) << (n * bits))
}

fn get(v: u64, bits: u32, n: u32) -> i64 {
    let v = v >> (bits * n);
    (v << (64 - bits)) as i64 >> (64 - bits)
}

fn unsigned(v: u64, bits: u32, n: u32) -> i64 {
    get(v, bits, n) & ((1i64 << bits) - 1)
}

const VALUES: [u64; 7] = [
    0,
    u64::MAX,
    0x8000_7fff_0001_ffff,
    0x7fff_8000_ffff_0001,
    0x0123_4567_89ab_cdef,
    0x80ff_007f_8001_7ffe,
    0x0000_0000_0000_0014,
];

type Model = Box<dyn Fn(u64, u64) -> u64>;

fn lanes(bits: u32, f: fn(i64, i64) -> i64) -> Model {
    Box::new(move |a, b| pack(bits, |n| f(get(a, bits, n), get(b, bits, n))))
}

fn unsigned_lanes(f: fn(i64, i64) -> i64) -> Model {
    Box::new(move |a, b| pack(8, |n| f(unsigned(a, 8, n), unsigned(b, 8, n))))
}

fn interleave(bits: u32, high: bool) -> Model {
    let start = if high { 32 / bits } else { 0 };
    Box::new(move |a, b| {
        pack(bits, |n| {
            get(if n % 2 == 0 { a } else { b }, bits, start + n / 2)
        })
    })
}

fn narrow(from: u32, low: i64, high: i64) -> Model {
    let half = 64 / from;
    Box::new(move |a, b| {
        pack(from / 2, |n| {
            let (v, n) = if n < half { (a, n) } else { (b, n - half) };
            get(v, from, n).clamp(low, high)
        })
    })
}

fn shift(bits: u32, f: fn(i128, u32) -> i128, signed: bool) -> Model {
    Box::new(move |a, count| {
        pack(bits, |n| {
            let v = if signed || bits == 64 {
                get(a, bits, n).into()
            } else {
                unsigned(a, bits, n).into()
            };
            let v = if bits == 64 {
                v & i128::from(u64::MAX)
            } else {
                v
            };
            if count >= bits.into() {
                return if signed { (v >> 64) as i64 } else { 0 };
            }
            f(v, count as u32) as i64
        })
    })
}

/// Opcode after 0F, and what it does.
fn models() -> Vec<(u8, Model)> {
    let (left, right): (fn(_, _) -> _, fn(_, _) -> _) = (|v, n| v << n, |v, n| v >> n);
    vec![
        (0xef, Box::new(|a, b| a ^ b)),
        (0xeb, Box::new(|a, b| a | b)),
        (0xdb, Box::new(|a, b| a & b)),
        (0xdf, Box::new(|a, b| !a & b)),
        (0xfc, lanes(8, |a, b| a + b)),
        (0xfd, lanes(16, |a, b| a + b)),
        (0xfe, lanes(32, |a, b| a + b)),
        (0xf8, lanes(8, |a, b| a - b)),
        (0xf9, lanes(16, |a, b| a - b)),
        (0xfa, lanes(32, |a, b| a - b)),
        (0xd5, lanes(16, |a, b| a * b)),
        (0xe5, lanes(16, |a, b| (a * b) >> 16)),
        (0x74, lanes(8, |a, b| -i64::from(a == b))),
        (0x75, lanes(16, |a, b| -i64::from(a == b))),
        (0x76, lanes(32, |a, b| -i64::from(a == b))),
        (0x64, lanes(8, |a, b| -i64::from(a > b))),
        (0x65, lanes(16, |a, b| -i64::from(a > b))),
        (0x66, lanes(32, |a, b| -i64::from(a > b))),
        (0xea, lanes(16, |a, b| a.min(b))),
        (0xee, lanes(16, |a, b| a.max(b))),
        (0xda, unsigned_lanes(|a, b| a.min(b))),
        (0xde, unsigned_lanes(|a, b| a.max(b))),
        (
            0xf5,
            Box::new(|a, b| {
                pack(32, |n| {
                    [2 * n, 2 * n + 1]
                        .map(|n| get(a, 16, n) * get(b, 16, n))
                        .iter()
                        .sum()
                })
            }),
        ),
        (0x60, interleave(8, false)),
        (0x61, interleave(16, false)),
        (0x62, interleave(32, false)),
        (0x68, interleave(8, true)),
        (0x69, interleave(16, true)),
        (0x6a, interleave(32, true)),
        (0x63, narrow(16, -128, 127)),
        (0x67, narrow(16, 0, 255)),
        (0x6b, narrow(32, -32768, 32767)),
        (0xf1, shift(16, left, false)),
        (0xf2, shift(32, left, false)),
        (0xf3, shift(64, left, false)),
        (0xd1, shift(16, right, false)),
        (0xd2, shift(32, right, false)),
        (0xd3, shift(64, right, false)),
        (0xe1, shift(16, right, true)),
        (0xe2, shift(32, right, true)),
    ]
}

const RAM: &str = r#"
#[derive(Default)]
struct Ram { data: std::collections::BTreeMap<u32, u32> }
impl Memory for Ram {
    type Error = ();
    fn read(&mut self, a: u32, _: u8) -> Result<u32, ()> { Ok(self.data.get(&a).copied().unwrap_or(0)) }
    fn write(&mut self, a: u32, _: u8, x: u32) -> Result<(), ()> { self.data.insert(a, x); Ok(()) }
}
impl WideMemory for Ram {
    fn read_words<const N: usize>(&mut self, a: u32, _: u8) -> Result<[u32; N], ()> {
        Ok(std::array::from_fn(|n| self.data.get(&(a + 4 * n as u32)).copied().unwrap_or(0)))
    }
    fn write_words<const N: usize>(&mut self, a: u32, _: u8, x: [u32; N]) -> Result<(), ()> {
        for (n, x) in x.into_iter().enumerate() { self.data.insert(a + 4 * n as u32, x); }
        Ok(())
    }
}
"#;

#[test]
fn each_operation_matches_its_model() {
    let mut source = String::new();
    let mut main = String::from("fn main() {\n");
    for (opcode, model) in models() {
        // movq mm0,[ecx]; movq mm1,[ecx+8]; op mm0,mm1; movq [ecx+16],mm0; emms; ret
        let code = [
            0x0f, 0x6f, 0x01, 0x0f, 0x6f, 0x49, 8, 0x0f, opcode, 0xc1, 0x0f, 0x7f, 0x41, 16, 0x0f,
            0x77, 0xc3,
        ];
        let mut image = fixture(&[]);
        image[0x100..0x100 + code.len()].copy_from_slice(&code);
        let t = translate(&image).unwrap();
        let f = t.graph.functions.get(&0x1000);
        let f = f.unwrap_or_else(|| panic!("{opcode:#x}: {:?}", t.skipped));
        source += &format!("mod op{opcode:02x} {{\n{}\n}}\n", t.source());
        let args: Vec<_> = f
            .used_inputs
            .iter()
            .map(|&n| if n == 1 { "0x100" } else { "0x8000" })
            .collect();
        for a in VALUES {
            for b in VALUES {
                let want = model(a, b);
                main += &format!(
                    "    {{ use op{opcode:02x}::*; let mut m = Ram::default(); m.set({a:#x}, {b:#x}); {}({}, &mut m).unwrap(); assert_eq!(m.get(), {want:#x}, \"{opcode:#x} {a:#x} {b:#x}\"); }}\n",
                    f.symbol,
                    args.join(", ")
                );
            }
        }
        // Each module has its own traits, so implement them there too.
        source += &format!(
            "mod ram{opcode:02x} {{ use super::op{opcode:02x}::*; use super::Ram;{} }}\n",
            implementation()
        );
    }
    main += "}\n";
    source += r#"
#[derive(Default)]
struct Ram { data: std::collections::BTreeMap<u32, u32> }
impl Ram {
    fn set(&mut self, a: u64, b: u64) {
        for (at, x) in [(0x100, a), (0x104, a >> 32), (0x108, b), (0x10c, b >> 32)] {
            self.data.insert(at, x as u32);
        }
    }
    fn get(&self) -> u64 {
        u64::from(self.data[&0x110]) | u64::from(self.data[&0x114]) << 32
    }
}
"#;
    common::compile_and_run("mmx-operations", &(source + &main));
}

/// The trait implementations without the struct they are for.
fn implementation() -> &'static str {
    RAM.split_once("}\n").unwrap().1
}

fn lift(code: &[u8], profile: &Profile) -> oxidise::binary::Translation {
    let mut image = fixture(&[]);
    image[0x100..0x100 + code.len()].copy_from_slice(code);
    translate_with_profile(&image, profile).unwrap()
}

#[test]
fn a_fill_loop_carries_its_register() {
    // movd mm0,edx; punpckldq mm0,mm0; L: movq [ecx],mm0; add ecx,8; dec eax; jnz L; emms; ret
    let t = lift(
        &[
            0x0f, 0x6e, 0xc2, 0x0f, 0x62, 0xc0, 0x0f, 0x7f, 0x01, 0x83, 0xc1, 8, 0x48, 0x75, 0xf7,
            0x0f, 0x77, 0xc3,
        ],
        &Profile::default(),
    );
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let f = &t.graph.functions[&0x1000];
    let args: Vec<_> = f
        .used_inputs
        .iter()
        .map(|&n| ["3", "0x100", "0x55", "0", "0x8000", "0", "0", "0"][n])
        .collect();
    let main = format!(
        "fn main() {{ let mut m = Ram::default(); {}({}, &mut m).unwrap(); \
         assert_eq!((0x100..0x118).step_by(4).filter(|a| m.data[a] == 0x55).count(), 6); \
         assert!(!m.data.contains_key(&0x118)); }}",
        f.symbol,
        args.join(", ")
    );
    common::compile_and_run("mmx-fill", &(t.source() + RAM + &main));
}

#[test]
fn state_that_other_code_could_notice_is_refused() {
    let reason = |code: &[u8]| {
        let t = lift(code, &Profile::default());
        assert!(!t.graph.functions.contains_key(&0x1000));
        t.skipped[&0x1000].to_owned()
    };
    // pxor mm0,mm0; movq [ecx],mm0; ret
    let open = reason(&[0x0f, 0xef, 0xc0, 0x0f, 0x7f, 0x01, 0xc3]);
    assert!(open.contains("live MMX state"), "{open}");
    // fldz; pxor mm0,mm0; emms; ret
    let mixed = reason(&[0xd9, 0xee, 0x0f, 0xef, 0xc0, 0x0f, 0x77, 0xc3]);
    assert!(mixed.contains("x87"), "{mixed}");
    // movq [ecx],mm0; emms; ret
    let input = reason(&[0x0f, 0x7f, 0x01, 0x0f, 0x77, 0xc3]);
    assert!(input.contains("unknown MMX input"), "{input}");
}

#[test]
fn vectors_convert_and_a_call_in_between_keeps_the_registers() {
    // movlps xmm0,[ecx]; cvtps2pi mm0,xmm0; call F; movq [ecx],mm0
    // movq mm3,[ecx]; punpcklwd mm1,mm3; psrad mm1,16; movq [ecx+8],mm1
    // cvtpi2ps xmm1,mm1; movlps [ecx+16],xmm1; emms; ret; F: inc edx; ret
    let mut code = vec![
        0x0f, 0x12, 0x01, 0x0f, 0x2d, 0xc0, 0xe8, 0x1d, 0, 0, 0, 0x0f, 0x7f, 0x01, 0x0f, 0x6f,
        0x19, 0x0f, 0x61, 0xcb, 0x0f, 0x72, 0xe1, 0x10, 0x0f, 0x7f, 0x49, 0x08, 0x0f, 0x2a, 0xc9,
        0x0f, 0x13, 0x49, 0x10, 0x0f, 0x77, 0xc3, 0xcc, 0xcc, 0x42, 0xc3,
    ];
    let t = lift(&code, &Profile::default());
    assert!(t.skipped.is_empty(), "{:?}", t.skipped);
    let f = &t.graph.functions[&0x1000];
    let args: Vec<_> = f
        .used_inputs
        .iter()
        .map(|&n| ["3", "0x100", "0x55", "0", "0x8000", "0", "0", "0"][n])
        .collect();
    let main = format!(
        "fn main() {{ let mut m = Ram::default(); \
         m.data.insert(0x100, 2.5f32.to_bits()); m.data.insert(0x104, (-3.5f32).to_bits()); \
         {}({}, &mut m).unwrap(); \
         let all: Vec<_> = (0x100..0x118).step_by(4).map(|a| m.data[&a]).collect(); \
         assert_eq!(all, [2, -4i32 as u32, 2, 0, 2f32.to_bits(), 0]); }}",
        f.symbol,
        args.join(", ")
    );
    common::compile_and_run("mmx-convert", &(t.source() + RAM + &main));

    // A shift by fewer bits would show the undefined register.
    code[23] = 15;
    assert_eq!(
        lift(&code, &Profile::default()).skipped[&0x1000],
        "unknown MMX input"
    );
}
