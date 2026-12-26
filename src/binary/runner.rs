//! Optional Linux process entry. Lower machine blocks independently of the
//! function graph: returns use the guest stack and calls need no inferred ABI.
//! An unsupported instruction stops only a path that actually reaches it.
use super::image::Image;
use iced_x86::{
    Code, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic as M, OpKind as K,
    Register as R,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(crate) struct Runner {
    pub files: BTreeMap<String, Vec<u8>>,
}

fn operand(i: &Instruction, n: u32) -> Option<String> {
    let r = i.op_register(n);
    let value = match i.op_kind(n) {
        K::Register if r.is_gpr() || r.is_xmm() => format!("{r:?}"),
        K::NearBranch32 => format!("Imm({:#x})", i.near_branch32()),
        K::Immediate8 | K::Immediate16 | K::Immediate32 | K::Immediate8to16 | K::Immediate8to32 => {
            format!("Imm({:#x})", i.immediate(n) as u32)
        }
        K::Memory => {
            let code = |r: R| {
                if r == R::None {
                    Some(8)
                } else if r.is_gpr32() {
                    Some(r.number())
                } else {
                    None
                }
            };
            let base = code(i.memory_base())?;
            let index = code(i.memory_index())?;
            let size = i.memory_size().size();
            if !matches!(size, 1 | 2 | 4 | 8 | 16) && i.mnemonic() != M::Lea {
                return None;
            }
            let gs = i.memory_segment() == R::GS && i.mnemonic() != M::Lea;
            let scale = i.memory_index_scale();
            let disp = i.memory_displacement32();
            format!("Mem({size}, {base}, {index}, {scale}, {disp:#x}, {gs})")
        }
        _ => return None,
    };
    Some(value)
}

fn emit(i: &Instruction) -> Option<String> {
    use M::*;
    let next = i.next_ip32();
    let op = i.mnemonic();
    let name = format!("{op:?}");
    let cc = i.condition_code() as u8;
    let a = || operand(i, 0);
    let b = || operand(i, 1);
    if i.is_invalid() || i.segment_prefix() == R::FS {
        return None;
    }
    if i.is_string_instruction() {
        let size = match op {
            Movsb | Stosb | Scasb | Cmpsb | Lodsb => 1,
            Movsw | Stosw | Scasw | Cmpsw | Lodsw => 2,
            Movsd | Stosd | Scasd | Cmpsd | Lodsd => 4,
            _ => return None,
        };
        if i.has_segment_prefix()
            || i.op_kinds()
                .any(|k| matches!(k, K::MemorySegSI | K::MemoryESDI | K::MemorySegDI))
        {
            return None;
        }
        let rep = if i.has_rep_prefix() {
            1
        } else if i.has_repne_prefix() {
            2
        } else {
            0
        };
        return Some(format!(
            "m.string({}, {size}, {rep})?;",
            &name[..name.len() - 1]
        ));
    }
    if i.is_jcc_short_or_near() && i.op0_kind() == K::NearBranch32 {
        return Some(format!(
            "return Ok(if m.test({cc}) {{ {:#x} }} else {{ {next:#x} }});",
            i.near_branch32()
        ));
    }
    Some(match op {
        Nop | Endbr32 | Pause | Prefetcht0 | Prefetcht1 | Prefetcht2 | Prefetchnta | Mfence
        | Lfence | Sfence => String::new(),
        Call if matches!(i.code(), Code::Call_rel32_32 | Code::Call_rm32) => {
            format!("return m.call({}, {next:#x});", a()?)
        }
        Jmp if matches!(
            i.code(),
            Code::Jmp_rel8_32 | Code::Jmp_rel32_32 | Code::Jmp_rm32
        ) =>
        {
            format!("return m.get({});", a()?)
        }
        Ret if matches!(i.code(), Code::Retnd | Code::Retnd_imm16) => format!(
            "return m.ret({});",
            if i.op_count() == 0 {
                0
            } else {
                i.immediate16()
            }
        ),
        Int if i.immediate8() == 0x80 => format!("m.syscall()?; return Ok({next:#x});"),
        Mov if i.op0_register() == R::GS => format!("m.select_gs({})?;", b()?),
        Pshufd | Pshuflw | Shufps | Pinsrw | Pextrw | Imul | Shld | Shrd if i.op_count() == 3 => {
            format!("m.three({name}, {}, {}, {})?;", a()?, b()?, operand(i, 2)?)
        }
        Mov | Movzx | Movsx | Lea | Xchg | Cmpxchg | Xadd | Add | Adc | Sub | Sbb | Cmp | Test
        | And | Or | Xor | Shl | Shr | Sar | Rol | Ror | Bsr | Bsf | Tzcnt | Bts | Btr | Bt
        | Imul
            if i.op_count() == 2 =>
        {
            format!("m.binary({name}, {}, {})?;", a()?, b()?)
        }
        Movd | Movq | Movaps | Movups | Movapd | Movupd | Movdqa | Movdqu | Movss | Movsd
        | Pcmpeqd | Pcmpeqw | Psrlw | Psrld | Psrlq | Psllw | Pslld | Psllq | Paddd | Psubd
        | Pandn | Andps | Andpd | Orpd | Orps | Punpcklqdq | Unpcklps | Unpcklpd | Pxor | Xorps
        | Xorpd | Pand | Por | Pcmpeqb | Pminub | Pmovmskb | Punpcklbw | Punpcklwd | Punpckldq
        | Pslldq | Psrldq => {
            format!("m.vector({name}, {}, {})?;", a()?, b()?)
        }
        Inc | Dec | Neg | Not | Mul | Imul | Div | Idiv | Bswap | Push | Pop
            if !matches!(
                i.code(),
                Code::Pushw_imm8
                    | Code::Push_imm16
                    | Code::Push_rm16
                    | Code::Push_r16
                    | Code::Pop_rm16
                    | Code::Pop_r16
            ) =>
        {
            format!("m.unary({name}, {})?;", a()?)
        }
        Cdq | Cwde | Cld | Std | Clc | Stc | Leave if i.code() != Code::Leavew => {
            format!("m.simple({name})?;")
        }
        _ if name.starts_with("Set") && cc != 0 => format!("m.setcc({}, {cc})?;", a()?),
        _ if name.starts_with("Cmov") && cc != 0 => format!("m.cmov({}, {}, {cc})?;", a()?, b()?),
        _ => return None,
    })
}

fn word(bytes: &[u8], at: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(
        bytes
            .get(at..at + 4)
            .ok_or("truncated program header")?
            .try_into()
            .unwrap(),
    ))
}

pub(super) fn generate(bytes: &[u8]) -> Result<Runner, String> {
    let image = Image::parse(bytes)?;
    if image.format != "ELF32" || bytes[16..18] != [2, 0] || bytes[42..44] != [32, 0] {
        return Err("Linux runner requires a static i386 ELF executable".into());
    }
    let mut files = BTreeMap::new();
    let mut init = String::new();
    let mut total = 0usize;
    let mut phdr = 0;
    let offset = word(bytes, 28)? as usize;
    let count = u16::from_le_bytes([bytes[44], bytes[45]]) as usize;
    let mut entry = false;
    let mut code = Vec::new();
    let mut starts = BTreeSet::from([image.entry]);
    let mut intervals = Vec::new();
    for n in 0..count {
        let p = offset + n * 32;
        match word(bytes, p)? {
            2 | 3 => return Err("dynamic ELF is unsupported by the Linux runner".into()),
            1 => (),
            _ => continue,
        }
        let off = word(bytes, p + 4)? as usize;
        let base = word(bytes, p + 8)?;
        let size = word(bytes, p + 16)? as usize;
        let len = word(bytes, p + 20)?;
        let flags = word(bytes, p + 24)?;
        let end = base.checked_add(len).ok_or("overflowing load segment")?;
        total += len as usize;
        if size > len as usize
            || total > 128 * 1024 * 1024
            || flags & 3 == 3
            || intervals.iter().any(|&(lo, hi)| base < hi && end > lo)
        {
            return Err("invalid, overlapping, writable code or oversized load segments".into());
        }
        intervals.push((base, end));
        let data = bytes.get(off..off + size).ok_or("truncated load segment")?;
        if off <= offset && offset + 32 * count <= off + size {
            phdr = base + (offset - off) as u32
        }
        if flags & 1 != 0 {
            entry |= (base..base + size as u32).contains(&image.entry);
            code.push((base, data));
        }
        let path = format!("src/load_{n}.bin");
        writeln!(
            init,
            "    m.map({base:#x}, {len}, {}, include_bytes!(\"load_{n}.bin\"))?;",
            flags & 2 != 0
        )
        .unwrap();
        files.insert(path, data.to_vec());
    }
    if !entry {
        return Err("ELF entry is outside executable load segments".into());
    }
    // An RX load can start with the ELF header or inline data. Restart decoding
    // at known code boundaries so their first byte cannot be consumed as an operand.
    let mut instructions = BTreeMap::new();
    let mut boundaries = BTreeSet::from([image.entry]);
    boundaries.extend(image.sections.iter().filter(|s| s.code).map(|s| s.base));
    for (base, data) in code {
        let end = base + data.len() as u32;
        let mut start = base;
        for stop in boundaries.range(base..end).copied().chain([end]) {
            let bytes = &data[(start - base) as usize..(stop - base) as usize];
            let base = start;
            start = stop;
            starts.insert(base);
            for i in Decoder::with_ip(32, bytes, base.into(), DecoderOptions::NONE) {
                if instructions.len() >= 500_000 {
                    return Err("Linux runner instruction budget exceeded".into());
                }
                if i.op0_kind() == K::NearBranch32 {
                    starts.insert(i.near_branch32());
                }
                if i.flow_control() != FlowControl::Next || i.ip32() >> 10 != i.next_ip32() >> 10 {
                    starts.insert(i.next_ip32());
                }
                if i.op0_kind() == K::Immediate32 {
                    starts.insert(i.immediate32());
                }
                if i.op1_kind() == K::Immediate32 {
                    starts.insert(i.immediate32());
                }
                instructions.insert(i.ip32(), i);
            }
        }
    }
    // Jump tables and function pointers may be unaligned.
    for s in &image.sections {
        if !s.code {
            for w in s.bytes.windows(4) {
                let x = u32::from_le_bytes(w.try_into().unwrap());
                if instructions.contains_key(&x) {
                    starts.insert(x);
                }
            }
        }
    }
    let mut pages = BTreeMap::<u32, String>::new();
    let mut traps = String::from("address\tinstruction\n");
    let mut live = false;
    let mut prev = u32::MAX;
    for (&ip, i) in &instructions {
        let page = pages.entry(ip >> 10).or_default();
        if starts.contains(&ip) || ip != prev {
            writeln!(page, "        {ip:#x} => {{").unwrap();
            live = true;
        }
        prev = i.next_ip32();
        if !live {
            continue;
        }
        let Some(line) = emit(i) else {
            writeln!(traps, "{ip:08x}\t{:?}", i.code()).unwrap();
            writeln!(
                page,
                "            return Err(Fault::Unsupported({ip:#x}, \"{:?}\"));\n        }}",
                i.code()
            )
            .unwrap();
            live = false;
            continue;
        };
        if !line.is_empty() {
            writeln!(page, "            {line}").unwrap();
        }
        if line.contains("return ") {
            page.push_str("        }\n");
            live = false;
        } else if starts.contains(&prev) || !instructions.contains_key(&prev) {
            writeln!(page, "            Ok({prev:#x})\n        }}").unwrap();
            live = false;
        }
    }
    let mut dispatch = String::from(
        "use super::*;\npub fn step(m: &mut Cpu, pc: u32) -> Result<u32, Fault> {\n    match pc >> 10 {\n",
    );
    let mut modules = String::new();
    for (id, page) in pages {
        writeln!(dispatch, "        {id} => p{id}::step(m, pc),").unwrap();
        writeln!(modules, "mod p{id};").unwrap();
        let body = format!(
            "use super::*;\npub(super) fn step(m: &mut Cpu, pc: u32) -> Result<u32, Fault> {{\n    match pc {{\n{page}        _ => Err(Fault::Target(pc)),\n    }}\n}}\n"
        );
        files.insert(format!("src/blocks/p{id}.rs"), body.into_bytes());
    }
    writeln!(
        dispatch,
        "        _ => Err(Fault::Target(pc)),\n    }}\n}}\n{modules}"
    )
    .unwrap();
    files.insert("src/blocks/mod.rs".into(), dispatch.into_bytes());
    files.insert("runner_traps.tsv".into(), traps.into_bytes());
    let mut main = include_str!("runner/main.rs").to_owned();
    writeln!(main,"fn load(m:&mut Cpu)->Result<u32,Fault>{{\n{init}    m.stack({phdr:#x}, {count}, {:#x})?;\n    Ok({:#x})\n}}",image.entry,image.entry).unwrap();
    files.insert("src/main.rs".into(), main.into_bytes());
    files.insert(
        "src/cpu.rs".into(),
        include_bytes!("runner/cpu.rs").to_vec(),
    );
    files.insert(
        "src/linux.rs".into(),
        include_bytes!("runner/linux.rs").to_vec(),
    );
    Ok(Runner { files })
}

// Every back edge must consume an event. Replay then terminates even if a
// reconstructed loop condition is wrong. Join arms may add events, but only
// an access common to every path can guarantee progress in the continuation.
pub(super) fn bounded_leaf(block: &crate::ir::Block, progress: bool) -> bool {
    use crate::ir::{Exit, Op};
    let progress = progress
        || block
            .ops
            .iter()
            .any(|op| matches!(op, Op::Load { .. } | Op::Store { .. }));
    match &block.exit {
        Exit::Continue(_) => progress,
        Exit::Loop { body, .. } => bounded_leaf(body, false),
        Exit::Branch { yes, no, .. } => bounded_leaf(yes, progress) && bounded_leaf(no, progress),
        Exit::Join { yes, no, next, .. } => {
            bounded_leaf(yes, progress)
                && bounded_leaf(no, progress)
                && bounded_leaf(next, progress)
        }
        Exit::Call { .. } | Exit::CallMany { .. } | Exit::TailCall { .. } => false,
        Exit::Yield(_)
        | Exit::Return(_)
        | Exit::ReturnMany { .. }
        | Exit::ReturnWithStack { .. } => true,
    }
}

// Keep the verification surface small. No inferred host behaviour, unbounded
// re-execution of loops, floating stack state, or unobserved vector accesses.
impl Runner {
    pub(super) fn add_checks(
        &mut self,
        translation: &super::Translation,
        eligible: &BTreeSet<u32>,
    ) {
        use super::lift::INPUTS;
        // The extended ABI appends 8 four-lane XMM registers, FS, then GS.
        const GS: usize = INPUTS.len() + 8 * 4 + 1;
        let mut checks = include_str!("runner/check.rs").to_owned();
        let mut entries = Vec::new();
        checks.push_str("\nfn compare(call: &mut Call, after: &[u32; 9]) -> Result<(), Fault> {\n    let r = call.regs;\n    match call.pc {\n");
        for (&pc, f) in &translation.graph.functions {
            if f.calls_host
                || f.calls_word_host
                || !f.linked_targets.is_empty()
                || f.uses_wide_memory
                || f.uses_machine
                || f.uses_extended()
                || f.divides
                || f.checks_frame
                || f.checks_target
                || f.output.bits() > 32
                || f.additional_outputs.iter().any(|t| t.bits() > 32)
                || f.used_inputs.iter().any(|&i| i >= INPUTS.len() && i != GS)
                || !eligible.contains(&pc)
                || translation.frame_blocks.contains_key(&pc)
            {
                continue;
            }
            let extra = translation
                .extra_registers
                .get(&pc)
                .map_or(&[][..], Vec::as_slice);
            let Some(regs) = std::iter::once("eax")
                .chain(extra.iter().copied())
                .map(|name| INPUTS.iter().position(|&s| s == name))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            if regs.len() != 1 + f.additional_outputs.len() {
                continue;
            }
            let mut args: Vec<_> = f
                .used_inputs
                .iter()
                .map(|&i| {
                    if i == GS {
                        "call.gs".to_string()
                    } else {
                        format!("r[{i}]")
                    }
                })
                .collect();
            if f.writes_memory {
                args.push("&mut *call".into());
            } else if f.reads_memory {
                args.push("|p, w| call.read(p, w)".into());
            }
            let fallible = if f.reads_memory || f.writes_memory {
                "?"
            } else {
                ""
            };
            entries.push(pc);
            writeln!(
                checks,
                "        {pc:#x} => {{\n            let result = oxidised::{}({}){fallible};",
                f.symbol,
                args.join(", ")
            )
            .unwrap();
            for (i, &reg) in regs.iter().enumerate() {
                let field = if regs.len() == 1 {
                    String::new()
                } else {
                    format!(".{i}")
                };
                writeln!(checks,"            if result{field} as u32 != after[{reg}] {{ return Err(Fault::Mismatch(call.pc, \"{}\")); }}",INPUTS[reg]).unwrap();
            }
            checks.push_str("            Ok(())\n        }\n");
        }
        checks.push_str("        _ => Err(Fault::Target(call.pc)),\n    }\n}\n");
        writeln!(checks, "const ELIGIBLE: &[u32] = &{entries:?};").unwrap();
        self.files
            .insert("src/check.rs".into(), checks.into_bytes());
    }
}
