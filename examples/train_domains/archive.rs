//! Read i386 relocatable ELF members. Names resolve symbols only. Both ID
//! spaces are local to this archive, and calls index the returned samples.
use iced_x86::{Code, Decoder, DecoderOptions};
use object::{
    Architecture, BinaryFormat, File, Object, ObjectKind, ObjectSection, ObjectSymbol, Relocation,
    RelocationFlags, RelocationTarget, SectionKind, SymbolFlags, SymbolKind, elf,
    read::archive::ArchiveFile,
};
use std::collections::BTreeMap;

pub struct Sample {
    pub code: Vec<u8>,
    pub calls: Vec<usize>,
    pub data: Vec<usize>,
}

// ET_REL symbol values are section offsets, not archive-wide addresses.
type Place = (usize, usize, u64);
type Globals<'a> = BTreeMap<&'a [u8], Option<Place>>;

#[derive(Clone, Copy)]
enum Target {
    Code(usize),
    Data(usize),
}

fn resolve(
    member: usize,
    file: &File<'_>,
    globals: &Globals<'_>,
    reloc: &Relocation,
    field: &[u8],
    call: bool,
) -> Option<Place> {
    let RelocationFlags::Elf { r_type } = reloc.flags() else {
        return None;
    };
    match (call, r_type) {
        (true, elf::R_386_PC32 | elf::R_386_PLT32)
        | (false, elf::R_386_32 | elf::R_386_GOT32 | elf::R_386_GOT32X | elf::R_386_GOTOFF) => {}
        _ => return None,
    }
    let RelocationTarget::Symbol(index) = reloc.target() else {
        return None;
    };
    let sym = file.symbol_by_index(index).ok()?;
    if sym.is_weak() {
        return None;
    }
    // REL stores A in the instruction. A call displacement is relative to
    // the end of the field whereas the linker subtracts its start.
    let mut addend = reloc.addend();
    if reloc.has_implicit_addend() {
        addend += i64::from(i32::from_le_bytes(field.try_into().ok()?));
    }
    if call {
        addend += 4;
    }
    if sym.kind() == SymbolKind::Section {
        // A section-relative reference still needs an exact, named symbol
        // at the computed offset. GOT slots do not identify section members.
        if matches!(r_type, elf::R_386_GOT32 | elf::R_386_GOT32X) {
            return None;
        }
        return Some((
            member,
            sym.section_index()?.0,
            sym.address().checked_add_signed(addend)?,
        ));
    }
    let name = sym.name_bytes().ok()?;
    if addend != 0 || name.is_empty() {
        return None;
    }
    if sym.is_local() {
        if !sym.is_definition() || sym.size() == 0 {
            return None;
        }
        return Some((member, sym.section_index()?.0, sym.address()));
    }
    *globals.get(name)?
}

pub fn load(bytes: &[u8]) -> Result<Vec<Sample>, String> {
    let archive = ArchiveFile::parse(bytes).map_err(|e| e.to_string())?;
    let files: Vec<_> = archive
        .members()
        .flatten()
        .filter_map(|m| File::parse(m.data(bytes).ok()?).ok())
        .filter(|f| {
            f.format() == BinaryFormat::Elf
                && f.kind() == ObjectKind::Relocatable
                && f.architecture() == Architecture::I386
                && !f.is_64()
                && f.is_little_endian()
        })
        .collect();
    let mut globals = Globals::new();
    let mut ranges = BTreeMap::<Place, (u64, Option<SymbolKind>)>::new();
    for (m, file) in files.iter().enumerate() {
        for sym in file.symbols() {
            let Ok(name) = sym.name_bytes() else { continue };
            if name.is_empty() || sym.is_undefined() {
                continue;
            }
            let place = sym
                .section_index()
                .filter(|_| {
                    sym.is_definition()
                        && sym.size() > 0
                        && matches!(sym.kind(), SymbolKind::Text | SymbolKind::Data)
                })
                .map(|s| (m, s.0, sym.address()));
            let strong = matches!(sym.flags(), SymbolFlags::Elf { st_info, .. } if st_info >> 4 == elf::STB_GLOBAL);
            if strong {
                // A second definition poisons the name even if it is in
                // another section or has an unsupported symbol type.
                globals
                    .entry(name)
                    .and_modify(|p| *p = None)
                    .or_insert(place);
            }
            if !(strong || sym.is_local()) {
                continue;
            }
            let Some(key) = place else { continue };
            let Ok(sec) = file.section_by_index(object::SectionIndex(key.1)) else {
                continue;
            };
            let end = key.2 + sym.size();
            if end > sec.size() {
                continue;
            }
            match (sym.kind(), sec.kind()) {
                (SymbolKind::Text, SectionKind::Text)
                | (
                    SymbolKind::Data,
                    SectionKind::Data | SectionKind::ReadOnlyData | SectionKind::UninitializedData,
                ) => {}
                _ => continue,
            }
            // Exact aliases describe one body. Disagreeing sizes cannot
            // safely define a function boundary.
            ranges
                .entry(key)
                .and_modify(|(limit, kind)| {
                    if *limit != end || *kind != Some(sym.kind()) {
                        *limit = (*limit).max(end);
                        *kind = None;
                    }
                })
                .or_insert((end, Some(sym.kind())));
        }
    }

    let mut samples = Vec::new();
    let mut data_ids = 0;
    let mut targets = BTreeMap::new();
    let mut ranges = ranges.into_iter().peekable();
    let mut previous: Option<Place> = None;
    while let Some((key @ (m, s, start), (end, kind))) = ranges.next() {
        let last = previous
            .filter(|&(a, b, _)| (a, b) == (m, s))
            .map_or(0, |(_, _, limit)| limit);
        previous = Some((m, s, last.max(end)));
        if last > start
            || ranges
                .peek()
                .is_some_and(|&((a, b, next), _)| (a, b) == (m, s) && next < end)
        {
            continue;
        }
        let target = match kind {
            Some(SymbolKind::Text) => {
                let Ok(sec) = files[m].section_by_index(object::SectionIndex(s)) else {
                    continue;
                };
                let Some(code) = sec
                    .data()
                    .ok()
                    .and_then(|b| b.get(start as usize..end as usize))
                else {
                    continue;
                };
                samples.push(Sample {
                    code: code.to_vec(),
                    calls: vec![],
                    data: vec![],
                });
                Target::Code(samples.len() - 1)
            }
            Some(SymbolKind::Data) => {
                data_ids += 1;
                Target::Data(data_ids - 1)
            }
            _ => continue,
        };
        targets.insert(key, target);
    }

    for (m, file) in files.iter().enumerate() {
        for sec in file.sections().filter(|s| s.kind() == SectionKind::Text) {
            let s = sec.index().0;
            let mut relocs = BTreeMap::new();
            for (at, reloc) in sec.relocations() {
                relocs
                    .entry(at)
                    .and_modify(|r| *r = None)
                    .or_insert(Some(reloc));
            }
            for (&(_, _, start), target) in targets.range((m, s, 0)..=(m, s, u64::MAX)) {
                let Target::Code(id) = *target else { continue };
                let sample = &mut samples[id];
                let end = start + sample.code.len() as u64;
                let lookup = |at: u64, r: &Relocation, call| {
                    let offset = (at - start) as usize;
                    let field = sample.code.get(offset..offset + 4)?;
                    targets
                        .get(&resolve(m, file, &globals, r, field, call)?)
                        .copied()
                };
                for (at, r) in relocs.range(start..end) {
                    if let Some(Target::Data(index)) =
                        r.as_ref().and_then(|r| lookup(*at, r, false))
                    {
                        sample.data.push(index);
                    }
                }
                for ins in Decoder::with_ip(32, &sample.code, start, DecoderOptions::NONE) {
                    if ins.is_invalid() {
                        break;
                    }
                    if ins.code() != Code::Call_rel32_32 {
                        continue;
                    }
                    let at = ins.next_ip() - 4;
                    let dest = match relocs.get(&at) {
                        Some(r) => r.as_ref().and_then(|r| lookup(at, r, true)),
                        // Assemblers can resolve local calls within the same
                        // section. Never use a relocated placeholder as code.
                        None => targets.get(&(m, s, ins.near_branch_target())).copied(),
                    };
                    if let Some(Target::Code(other)) = dest
                        && other != id
                    {
                        sample.calls.push(other);
                    }
                }
                sample.calls.sort_unstable();
                sample.calls.dedup();
                sample.data.sort_unstable();
                sample.data.dedup();
            }
        }
    }
    Ok(samples)
}

#[cfg(test)]
mod tests {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };

    // Assemble in memory so the test needs no binary fixture or host linker.
    #[test]
    #[ignore = "requires Clang with an i386 ELF target"]
    fn cross_object_relocations_respect_symbol_scope() {
        let mut bytes = b"!<arch>\n".to_vec();
        for (name, body) in [
            (
                "a.o/",
                ".text
.globl caller
.type caller,@function
caller:
 call helper
 call unknown
 movl state,%eax
 movl localvar,%ecx
 ret
.size caller, .-caller",
            ),
            (
                "b.o/",
                ".text
.globl helper
.type helper,@function
helper:
 movl state,%eax
 movl localvar,%ecx
 ret
.size helper, .-helper
.data
.globl state
.type state,@object
state: .long 0
.size state,4",
            ),
        ] {
            let mut clang = Command::new("clang")
                .args([
                    "-target",
                    "i386-unknown-linux-gnu",
                    "-c",
                    "-x",
                    "assembler",
                    "-o",
                    "-",
                    "-",
                ])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            writeln!(
                clang.stdin.take().unwrap(),
                "{body}
.data
.type localvar,@object
localvar: .long 0
.size localvar,4"
            )
            .unwrap();
            let output = clang.wait_with_output().unwrap();
            assert!(output.status.success());
            let n = output.stdout.len();
            writeln!(
                bytes,
                "{name:<16}{:<12}{:<6}{:<6}{:<8}{n:<10}`",
                0, 0, 0, 644
            )
            .unwrap();
            bytes.extend(output.stdout);
            if n % 2 == 1 {
                bytes.push(b'\n');
            }
        }
        let samples = super::load(&bytes).unwrap();
        assert_eq!(samples.len(), 2);
        assert_eq!(samples[0].calls, [1]);
        assert!(samples[1].calls.is_empty());
        assert!(samples.iter().all(|s| s.data.len() == 2));
        assert_eq!(
            samples[0]
                .data
                .iter()
                .filter(|i| samples[1].data.contains(i))
                .count(),
            1
        );
    }
}
