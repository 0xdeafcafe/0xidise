//! Facts a function's own instructions establish: what it returns, what it
//! stores and where, how it branches, and the words in strings it mentions.
//! Addresses never leave this file. Only their equality and kind do.
use iced_x86::{
    Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind,
    Register::{self, *},
};
use object::{Object, ObjectSection, SectionFlags};
use std::collections::BTreeSet as Set;

pub const SPACE: usize = 16384;

fn hash(kind: &str, value: u64) -> u32 {
    let mut h = 0xcbf2_9ce4_8422_2325_u64;
    for b in kind.bytes().chain(value.to_le_bytes()) {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    ((h ^ (h >> 29)) % SPACE as u64) as u32
}

fn bucket(n: usize) -> u64 {
    match n {
        0..=4 => n as u64,
        5..=7 => 5,
        8..=12 => 6,
        13..=24 => 7,
        25..=60 => 8,
        61..=150 => 9,
        _ => 10,
    }
}

pub struct Image<'a> {
    data: Vec<(u32, &'a [u8])>,
}

impl<'a> Image<'a> {
    pub fn new(bytes: &'a [u8]) -> Result<Self, String> {
        let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
        let data = file
            .sections()
            .filter(|s| matches!(s.flags(), SectionFlags::Elf { sh_flags } if sh_flags & 6 == 2))
            .filter_map(|s| Some((s.address() as u32, s.data().ok()?)))
            .collect();
        Ok(Self { data })
    }

    fn string(&self, address: u32) -> Option<&'a str> {
        let (base, data) = self
            .data
            .iter()
            .find(|(base, data)| address >= *base && ((address - base) as usize) < data.len())?;
        let rest = &data[(address - base) as usize..];
        let end = rest.iter().take(200).position(|&b| b == 0)?;
        let text = std::str::from_utf8(&rest[..end]).ok()?;
        (end >= 3
            && text
                .chars()
                .all(|c| c == '\n' || c == '\t' || (' '..='~').contains(&c)))
        .then_some(text)
    }

    fn words(&self, address: u32, out: &mut Set<u32>) {
        let Some(text) = self.string(address) else {
            return;
        };
        out.insert(hash("mentions a string", 0));
        for word in text.split(|c: char| !c.is_ascii_alphabetic()) {
            if (3..=14).contains(&word.len()) {
                out.insert(hash(&format!("word {}", word.to_ascii_lowercase()), 0));
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Unset,
    Constant(u32),
    Loaded,
    Argument,
    Address,
    Tested,
    Called,
    Computed,
}

impl Source {
    fn id(self) -> u64 {
        match self {
            Self::Unset => 0,
            Self::Constant(0) => 1,
            Self::Constant(1) => 2,
            Self::Constant(u32::MAX) => 3,
            Self::Constant(_) => 4,
            Self::Loaded => 5,
            Self::Argument => 6,
            Self::Address => 7,
            Self::Tested => 8,
            Self::Called => 9,
            Self::Computed => 10,
        }
    }
}

// Follow each register's latest source in listing order. Good enough to tell
// a returned constant from a returned load. Nothing rewrites code from this.
struct Track {
    source: [Source; 8],
    depth: i64,
    frame: Option<i64>,
}

fn number(r: Register) -> Option<usize> {
    r.is_gpr().then(|| match r.full_register32() {
        EAX => 0,
        ECX => 1,
        EDX => 2,
        EBX => 3,
        ESP => 4,
        EBP => 5,
        ESI => 6,
        _ => 7,
    })
}

impl Track {
    /// The index of the stack argument an operand addresses.
    fn argument(&self, i: &Instruction) -> Option<u64> {
        if i.memory_index() != None {
            return Option::None;
        }
        let displacement = i64::from(i.memory_displacement32() as i32);
        let at = match i.memory_base() {
            ESP => displacement - self.depth,
            EBP => displacement - self.frame?,
            _ => return Option::None,
        };
        (at >= 4 && at < 64).then_some(((at - 4) / 4) as u64)
    }
}

pub fn read(address: u32, code: &[u8], image: &Image<'_>) -> Vec<u32> {
    scan(address, code, image, true)
}

fn summary(address: u32, code: &[u8], image: &Image<'_>) -> Vec<u32> {
    let ids = scan(address, code, image, false);
    ids.into_iter().map(|id| id % SEQUENCE_FACTS).collect()
}

fn scan(address: u32, code: &[u8], image: &Image<'_>, bags: bool) -> Vec<u32> {
    let mut out = Set::new();
    let mut t = Track {
        source: [Source::Unset; 8],
        depth: 0,
        frame: no_frame(),
    };
    let mut decoder = Decoder::with_ip(32, code, u64::from(address), DecoderOptions::NONE);
    let (mut count, mut calls, mut branches, mut loops, mut rets) = (0, 0, 0, 0, 0);
    let (mut loads, mut stores, mut globals_read, mut globals_written) = (0, 0, 0, 0);
    let (mut arguments, mut returned) = (Set::new(), Set::new());
    let mut stored = Set::new();
    let mut history = [0u64; 2];
    let mut shape = 0u64;
    while decoder.can_decode() {
        let i = decoder.decode();
        let m = i.mnemonic();
        count += 1;
        out.insert(hash(
            "three",
            history[0] << 24 | history[1] << 12 | m as u64,
        ));
        history = [history[1], m as u64];
        shape = shape.wrapping_mul(1_000_003).wrapping_add(m as u64 + 1);
        for n in 0..i.op_count() {
            if bags && matches!(i.op_kind(n), OpKind::Immediate32) {
                image.words(i.immediate32(), &mut out);
            }
        }
        let memory = (0..i.op_count()).find(|&n| i.op_kind(n) == OpKind::Memory);
        let mut from_argument = false;
        if let Some(n) = memory
            && m != Mnemonic::Lea
        {
            let writes = n == 0
                && !matches!(
                    m,
                    Mnemonic::Cmp
                        | Mnemonic::Test
                        | Mnemonic::Push
                        | Mnemonic::Call
                        | Mnemonic::Jmp
                );
            let base = i.memory_base();
            if let Some(k) = t.argument(&i) {
                arguments.insert(k);
                from_argument = true;
            } else if base == None && i.memory_index() == None {
                if bags {
                    image.words(i.memory_displacement32(), &mut out);
                }
                if writes {
                    globals_written += 1
                } else {
                    globals_read += 1
                }
            } else if base != ESP && base != EBP {
                if writes {
                    stores += 1;
                    let value = match i.op1_kind() {
                        OpKind::Register => {
                            number(i.op1_register()).map_or(Source::Computed, |r| t.source[r])
                        }
                        OpKind::Memory => Source::Loaded,
                        _ if i.op_count() > 1 => Source::Constant(i.immediate(1) as u32),
                        _ => Source::Computed,
                    };
                    stored.insert(value.id());
                    let pointer = number(base).map_or(0, |r| t.source[r].id());
                    out.insert(hash("stores through", pointer << 8 | value.id()));
                } else {
                    loads += 1;
                    let pointer = number(base).map_or(0, |r| t.source[r].id());
                    out.insert(hash("loads through", pointer));
                }
            }
        }
        match i.flow_control() {
            FlowControl::Call => {
                calls += 1;
                for r in [0, 1, 2] {
                    t.source[r] = Source::Called;
                }
            }
            FlowControl::IndirectCall => {
                calls += 1;
                out.insert(hash("calls through a pointer", 0));
                for r in [0, 1, 2] {
                    t.source[r] = Source::Called;
                }
            }
            FlowControl::ConditionalBranch => {
                branches += 1;
                if i.near_branch_target() < i.ip() && i.near_branch_target() >= u64::from(address) {
                    loops += 1;
                }
            }
            FlowControl::Return => {
                rets += 1;
                returned.insert(t.source[0].id());
                if i.op_count() > 0 {
                    out.insert(hash("pops arguments", 0));
                }
            }
            FlowControl::UnconditionalBranch => {
                let to = i.near_branch_target();
                let end = u64::from(address) + code.len() as u64;
                if to < u64::from(address) || to >= end {
                    out.insert(hash("ends in another function", 0));
                    returned.insert(Source::Called.id());
                } else if to < i.ip() {
                    loops += 1;
                }
            }
            _ => {}
        }
        // The frame register, then the stack depth, then the written register.
        if m == Mnemonic::Mov && i.op0_register() == EBP && i.op1_register() == ESP {
            t.frame = Some(t.depth);
        }
        let immediate = || i64::from(i.immediate(1) as i32);
        match m {
            Mnemonic::Sub if i.op0_register() == ESP && i.op1_kind() != OpKind::Register => {
                t.depth += immediate()
            }
            Mnemonic::Add if i.op0_register() == ESP && i.op1_kind() != OpKind::Register => {
                t.depth -= immediate()
            }
            Mnemonic::Push => t.depth += 4,
            Mnemonic::Pop => t.depth -= 4,
            _ => {}
        }
        if i.op_count() > 0
            && i.op0_kind() == OpKind::Register
            && !matches!(m, Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Push)
            && let Some(r) = number(i.op0_register())
        {
            t.source[r] = match m {
                Mnemonic::Xor if i.op0_register() == i.op1_register() => Source::Constant(0),
                Mnemonic::Lea => Source::Address,
                Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx => match i.op1_kind() {
                    OpKind::Memory if from_argument => Source::Argument,
                    OpKind::Memory => Source::Loaded,
                    OpKind::Register => {
                        number(i.op1_register()).map_or(Source::Computed, |x| t.source[x])
                    }
                    _ => Source::Constant(i.immediate(1) as u32),
                },
                Mnemonic::Pop => Source::Unset,
                // Setcc writes a flag. A later zero extension keeps it.
                _ if format!("{m:?}").starts_with("Set") => Source::Tested,
                Mnemonic::And if i.op1_kind() != OpKind::Register => match t.source[r] {
                    Source::Tested => Source::Tested,
                    _ => Source::Computed,
                },
                _ => Source::Computed,
            };
        }
    }
    let returns = returned.iter().fold(0, |b, r| b | 1 << r);
    let stores_of = stored.iter().fold(0, |b, r| b | 1 << r);
    let reads = arguments.len();
    let size = bucket(count);
    for (kind, value) in [
        ("size", size),
        ("calls", bucket(calls)),
        ("branches", bucket(branches)),
        ("loops", bucket(loops)),
        ("exits", bucket(rets)),
        ("loads", bucket(loads)),
        ("stores", bucket(stores)),
        ("globals read", bucket(globals_read)),
        ("globals written", bucket(globals_written)),
        ("arguments", bucket(reads)),
        ("returns", returns),
        ("stores of", stores_of),
        ("returns by size", returns << 8 | size),
        ("returns by arguments", returns << 8 | bucket(reads)),
        ("stores by arguments", bucket(stores) << 8 | bucket(reads)),
        ("stores of by calls", stores_of << 8 | bucket(calls)),
        ("calls by size", bucket(calls) << 8 | size),
        ("loops by stores", bucket(loops) << 8 | bucket(stores)),
        (
            "loads by stores by calls",
            bucket(loads) << 16 | bucket(stores) << 8 | bucket(calls),
        ),
    ] {
        out.insert(hash(kind, value));
    }
    if count <= 24 {
        out.insert(hash("whole shape", shape));
    }
    out.into_iter().collect()
}

// `None` names a register here, so spell the empty option out.
const fn no_frame() -> Option<i64> {
    Option::None
}

/// One function as an ordered sequence for the name model. String words come
/// first, then facts, then instruction shapes, each hashed into its own range.
pub const SEQUENCE_WORDS: u32 = 8192;
pub const SEQUENCE_FACTS: u32 = 4096;
pub const SEQUENCE_CODE: u32 = 4096;

fn small(value: u32) -> u64 {
    match value as i32 {
        v @ -1..=16 => (v + 1) as u64,
        _ if value.is_power_of_two() => 32 + u64::from(value.trailing_zeros()),
        _ if (value & 0xffff).leading_zeros() == value.leading_zeros() => 64,
        _ => 65,
    }
}

pub struct Parts {
    pub words: Vec<u32>,
    pub facts: Vec<u32>,
    pub code: Vec<u32>,
}

pub fn parts(address: u32, code: &[u8], image: &Image<'_>) -> Parts {
    let (mut words, mut seen) = (vec![], Set::new());
    let mut mention = |at: u32| {
        for word in image
            .string(at)
            .unwrap_or("")
            .split(|c: char| !c.is_ascii_alphabetic())
        {
            if (3..=14).contains(&word.len()) {
                let id = hash(&word.to_ascii_lowercase(), 0) % SEQUENCE_WORDS;
                if seen.insert(id) {
                    words.push(id);
                }
            }
        }
    };
    let mut sequence = vec![];
    for i in Decoder::with_ip(32, code, u64::from(address), DecoderOptions::NONE) {
        let mut shape = i.mnemonic() as u64;
        for n in 0..i.op_count() {
            let role = match i.op_kind(n) {
                OpKind::Register => 1 + i.op_register(n).size() as u64,
                OpKind::Memory => {
                    let at = i.memory_displacement32();
                    if i.memory_base() == None {
                        mention(at);
                    }
                    let place = match i.memory_base() {
                        None => 0,
                        ESP | EBP => 1,
                        _ => 2 + small(at / 4),
                    };
                    1000 + place * 16 + i.memory_size().size().min(15) as u64
                }
                OpKind::NearBranch32 if i.flow_control() == FlowControl::ConditionalBranch => {
                    40 + u64::from(i.near_branch_target() < i.ip())
                }
                OpKind::NearBranch32 => 42,
                _ => {
                    let v = i.immediate(n) as u32;
                    mention(v);
                    100 + small(v)
                }
            };
            shape = shape.wrapping_mul(4099).wrapping_add(role);
        }
        sequence.push(hash("shape", shape) % SEQUENCE_CODE);
    }
    Parts {
        words,
        facts: summary(address, code, image),
        code: sequence,
    }
}
