//! Only linked, stripped input enters this reader. The benchmark controls
//! the linker and accepts its i386 PC-relative unwind format exclusively.
use super::{
    features,
    graph::{Node, Nodes},
};
use iced_x86::{
    Code, Decoder, DecoderOptions, FlowControl, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};
use object::{Object, ObjectSection, SectionKind};
use std::collections::BTreeMap;

pub struct Input {
    pub nodes: Nodes,
    pub stats: BTreeMap<u32, [f32; features::WIDTH]>,
}

fn word(bytes: &[u8], at: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(
        bytes
            .get(at..at + 4)
            .ok_or("short frame record")?
            .try_into()
            .unwrap(),
    ))
}

#[allow(dead_code)] // The group trainer needs only the graph.
pub fn read(bytes: &[u8]) -> Result<Input, String> {
    read_with(bytes, |_, _| {})
}

struct IndexedText<'a> {
    file: object::File<'a>,
    start: u32,
    text: &'a [u8],
    ranges: BTreeMap<u32, Option<&'a [u8]>>,
}

fn indexed_text(bytes: &[u8]) -> Result<IndexedText<'_>, String> {
    let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
    if file.architecture() != object::Architecture::I386
        || file.format() != object::BinaryFormat::Elf
        || file.symbol_table().is_some()
        || file.dynamic_symbol_table().is_some()
    {
        return Err("expected stripped i386 ELF".into());
    }
    let section = |name: &str| -> Result<_, String> {
        let s = file
            .section_by_name(name)
            .ok_or_else(|| format!("missing {name}"))?;
        Ok((s.address() as u32, s.data().map_err(|e| e.to_string())?))
    };
    let (base, h) = section(".eh_frame_hdr")?;
    let (frame, f) = section(".eh_frame")?;
    let (start, text) = section(".text")?;
    if !h.starts_with(&[1, 0x1b, 3, 0x3b])
        || word(h, 4)?.wrapping_add(base.wrapping_add(4)) != frame
    {
        return Err("unsupported frame index".into());
    }
    let mut ranges = BTreeMap::new();
    for i in 0..word(h, 8)? as usize {
        let addr = base.wrapping_add(word(h, 12 + 8 * i)?);
        let fde = base.wrapping_add(word(h, 16 + 8 * i)?);
        let off = fde.checked_sub(frame).ok_or("bad frame offset")? as usize;
        let length = word(f, off)? as usize;
        if length < 12
            || f.get(off + 4..off + 4 + length).is_none()
            || word(f, off + 8)?.wrapping_add(fde.wrapping_add(8)) != addr
        {
            return Err("unexpected frame encoding".into());
        }
        let size = word(f, off + 12)? as usize;
        let pos = addr.wrapping_sub(start) as usize;
        if size != 0
            && let Some(code) = text.get(pos..pos + size)
        {
            ranges
                .entry(addr)
                .and_modify(|prior: &mut Option<&[u8]>| *prior = None)
                .or_insert(Some(code));
        }
    }
    Ok(IndexedText {
        file,
        start,
        text,
        ranges,
    })
}

// A frame can describe a fragment. A unique start is only a candidate.
#[allow(dead_code)] // Not needed in the offline trainers.
pub(crate) fn unwind_entries(bytes: &[u8]) -> Result<Vec<u32>, String> {
    let ranges = indexed_text(bytes)?.ranges;
    let entries: Vec<_> = ranges
        .into_iter()
        .filter_map(|(addr, range)| range.map(|_| addr))
        .collect();
    if entries.is_empty() {
        return Err("no usable unwind ranges".into());
    }
    Ok(entries)
}

/// Expose decoded ranges to feature extractors without a symbol map.
pub fn read_with(bytes: &[u8], mut visit: impl FnMut(u32, &[u8])) -> Result<Input, String> {
    let IndexedText {
        file,
        start,
        text,
        ranges,
    } = indexed_text(bytes)?;
    let storage: Vec<_> = file
        .sections()
        .filter(|s| {
            matches!(
                s.kind(),
                SectionKind::Data | SectionKind::UninitializedData | SectionKind::ReadOnlyData
            ) && !s.name().unwrap_or("").starts_with(".got")
                && !s.name().unwrap_or("").starts_with(".eh_frame")
        })
        .map(|s| s.address()..s.address() + s.size())
        .collect();
    let mut info = InstructionInfoFactory::new();
    let mut input = Input {
        nodes: Nodes::new(),
        stats: BTreeMap::new(),
    };
    for (addr, code) in ranges {
        let Some(code) = code else { continue };
        let mut node = Node::default();
        let mut pending = None;
        let mut pic = None;
        let mut valid = true;
        for ins in Decoder::with_ip(32, code, addr.into(), DecoderOptions::NONE) {
            if ins.is_invalid() {
                valid = false;
                break;
            }
            let thunk = pending.take();
            if ins.code() == Code::Call_rel32_32 {
                let target = ins.near_branch32();
                let pos = target.wrapping_sub(start) as usize;
                // mov reg,[esp] ; ret. This compiler helper materialises
                // the PC rather than representing a source-level call.
                if let Some([0x8b, m, 0x24, 0xc3]) = text.get(pos..pos + 4)
                    && m & 0xc7 == 4
                {
                    pending = Some((Register::EAX + u32::from((m >> 3) & 7), ins.next_ip32()));
                } else {
                    node.calls.insert(target);
                }
            }
            let facts = info.info(&ins);
            if ins.flow_control() == FlowControl::Next
                && !ins.has_segment_prefix()
                && ins.memory_index() == Register::None
            {
                for op in 0..ins.op_count() {
                    if ins.op_kind(op) != OpKind::Memory {
                        continue;
                    }
                    let write = match facts.op_access(op) {
                        OpAccess::Write
                        | OpAccess::CondWrite
                        | OpAccess::ReadWrite
                        | OpAccess::ReadCondWrite => true,
                        OpAccess::Read | OpAccess::CondRead => false,
                        _ => continue,
                    };
                    let anchor = match pic {
                        _ if ins.memory_base() == Register::None => 0u32,
                        Some((r, value)) if r == ins.memory_base() => value,
                        _ => continue,
                    };
                    let address = anchor.wrapping_add(ins.memory_displacement32());
                    if storage.iter().any(|r| r.contains(&u64::from(address))) {
                        *node.data.entry(address).or_default() |= write;
                    }
                }
            }
            if ins.flow_control() != FlowControl::Next
                || pic.is_some_and(|(r, _)| {
                    facts.used_registers().iter().any(|v| {
                        v.register().full_register32() == r
                            && !matches!(v.access(), OpAccess::Read | OpAccess::CondRead)
                    })
                })
            {
                pic = None;
            }
            if let Some((r, pc)) = thunk
                && ins.mnemonic() == Mnemonic::Add
                && ins.op0_register() == r
                && ins.op1_kind() == OpKind::Immediate32
            {
                pic = Some((r, pc.wrapping_add(ins.immediate32())));
            }
        }
        if valid {
            visit(addr, code);
            input.nodes.insert(addr, node);
            if let Some(row) = features::extract(code) {
                input.stats.insert(addr, row);
            }
        }
    }
    if input.nodes.is_empty() {
        return Err("no usable unwind ranges".into());
    }
    Ok(input)
}
