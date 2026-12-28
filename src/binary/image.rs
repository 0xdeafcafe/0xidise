//! Little-endian i386 images at link-time addresses. Only bytes present in the
//! file are available for decoding. No relocations or virtual zero-fill.
//! Layouts: https://xboxdevwiki.net/Xbe
//! https://learn.microsoft.com/en-us/windows/win32/debug/pe-format
//! https://man7.org/linux/man-pages/man5/elf.5.html

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound::{Excluded, Included};
use std::sync::{Mutex, OnceLock};

/// Keyed by the count of seeds, whether calls are known, the entry and the jump.
pub(super) type Proven = Mutex<BTreeMap<(usize, bool, u32, u32), Option<(Vec<u32>, usize)>>>;

struct ImportDirectory {
    base: u32,
    rva: u32,
    size: u32,
}

pub(super) struct Image<'a> {
    pub format: &'static str,
    pub entry: u32,
    pub sections: Vec<Section<'a>>,
    /// Every mapped range, including zero-filled storage with no file bytes.
    pub spans: Vec<Span>,
    pub seeds: BTreeSet<u32>,
    /// Entry points supplied by the file itself, before adding analysis roots.
    pub original_seeds: BTreeSet<u32>,
    import_directory: Option<ImportDirectory>,
    /// Targets of the direct calls that discovery decoded. Empty before that.
    called: OnceLock<BTreeSet<u32>>,
    /// The destinations of each indexed jump that was proven, with its slots.
    pub(super) proven: Proven,
}

pub(super) struct Section<'a> {
    pub base: u32,
    pub bytes: &'a [u8],
    pub code: bool,
    pub size: u32,
    pub writable: bool,
}

#[derive(Clone, Copy)]
pub(super) struct Span {
    pub base: u32,
    pub size: u32,
    pub code: bool,
    pub writable: bool,
}

type Parse<T> = Result<T, String>;

fn add(base: u32, offset: u32) -> Parse<u32> {
    base.checked_add(offset)
        .ok_or_else(|| "32-bit address overflow".into())
}

fn span(data: &[u8], offset: u32, size: u32) -> Parse<&[u8]> {
    data.get(offset as usize..add(offset, size)? as usize)
        .ok_or_else(|| format!("truncated range at {offset:#x}, size {size:#x}"))
}

fn table(data: &[u8], offset: u32, count: u32, stride: u32) -> Parse<&[u8]> {
    span(
        data,
        offset,
        count.checked_mul(stride).ok_or("table size overflow")?,
    )
}

fn word(data: &[u8], offset: u32) -> Parse<u32> {
    let v = span(data, offset, 2)?;
    Ok(u16::from_le_bytes([v[0], v[1]]) as u32)
}

fn dword(data: &[u8], offset: u32) -> Parse<u32> {
    let v = span(data, offset, 4)?;
    Ok(u32::from_le_bytes([v[0], v[1], v[2], v[3]]))
}

impl<'a> Image<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        let mut image = if bytes.starts_with(b"XBEH") {
            Self::xbe(bytes)
        } else if bytes.starts_with(b"MZ") {
            Self::pe(bytes)
        } else if bytes.starts_with(b"\x7fELF") {
            Self::elf(bytes)
        } else {
            Err("expected an XBE, PE32 or ELF32 image".into())
        }?;
        image.original_seeds.clone_from(&image.seeds);
        Ok(image)
    }

    pub(super) fn new(format: &'static str, mut sections: Vec<Section<'a>>) -> Parse<Self> {
        let mut spans: Vec<_> = sections
            .iter()
            .map(|s| Span {
                base: s.base,
                size: s.size.max(s.bytes.len() as u32),
                code: s.code,
                writable: s.writable,
            })
            .collect();
        spans.sort_unstable_by_key(|s| s.base);
        sections.retain(|s| !s.bytes.is_empty());
        sections.sort_unstable_by_key(|s| s.base);
        let mut end = 0;
        for s in &sections {
            if s.base < end {
                return Err(format!("overlapping {format} sections at {:#x}", s.base));
            }
            end = add(s.base, s.bytes.len() as u32)?;
        }
        if !sections.iter().any(|s| s.code) {
            return Err(format!("no file-backed code in {format}"));
        }
        Ok(Self {
            format,
            entry: 0,
            sections,
            spans,
            seeds: BTreeSet::new(),
            original_seeds: BTreeSet::new(),
            import_directory: None,
            called: OnceLock::new(),
            proven: Proven::default(),
        })
    }

    pub(super) fn span(&self, addr: u32) -> Option<&Span> {
        let i = self.spans.partition_point(|s| s.base <= addr);
        self.spans[..i].last().filter(|s| addr - s.base < s.size)
    }

    pub(super) fn section(&self, addr: u32) -> Option<&Section<'a>> {
        let i = self.sections.partition_point(|s| s.base <= addr);
        self.sections[..i]
            .last()
            .filter(|s| addr - s.base < s.bytes.len() as u32)
    }

    /// Possible pointer values anywhere in the image, including in code and
    /// in unaligned data. Guest calls may rely on any of their results.
    pub(super) fn mentioned(&self, addresses: impl Iterator<Item = u32>) -> BTreeSet<u32> {
        let wanted: std::collections::HashSet<_> = addresses.collect();
        self.sections
            .iter()
            .flat_map(|s| s.bytes.windows(4))
            .map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]]))
            .filter(|word| wanted.contains(word))
            .collect()
    }

    /// Addresses stored as aligned data words or discovered as callback pointers.
    pub(super) fn pointer_slots(
        &self,
        discovery: &super::discover::Discovery,
        addresses: impl Iterator<Item = u32>,
    ) -> BTreeSet<u32> {
        let wanted: std::collections::HashSet<_> = addresses.collect();
        let known = discovery.evidence.iter().filter_map(|(&id, evidence)| {
            (evidence.data_slot.is_some() || evidence.callback_site.is_some()).then_some(id)
        });
        self.data()
            .flat_map(|(_, words)| words)
            .chain(known)
            .filter(|word| wanted.contains(word))
            .collect()
    }

    /// Remember call targets as function starts. The first walk of an image
    /// decides.
    pub(super) fn record_calls(&self, targets: BTreeSet<u32>) {
        let _ = self.called.set(targets);
    }

    /// Whether the called targets are known yet; they add function starts.
    pub(super) fn calls_known(&self) -> bool {
        self.called.get().is_some()
    }

    /// Whether the image names this address or a direct call reaches it. A
    /// pointer in data is not enough, since it can be a slot of a jump table.
    pub(super) fn is_start(&self, addr: u32) -> bool {
        self.seeds.contains(&addr) || self.called.get().is_some_and(|c| c.contains(&addr))
    }

    /// Whether another function starts after `entry`, up to and including `addr`.
    pub(super) fn start_within(&self, entry: u32, addr: u32) -> bool {
        let found = |set: &BTreeSet<u32>| {
            addr > entry
                && set
                    .range((Excluded(entry), Included(addr)))
                    .next()
                    .is_some()
        };
        found(&self.seeds) || self.called.get().is_some_and(found)
    }

    pub(super) fn seed(&mut self, addr: u32) -> bool {
        if self.section(addr).is_some_and(|s| s.code) {
            self.seeds.insert(addr);
            true
        } else {
            false
        }
    }

    fn set_entry(&mut self, addr: u32) -> Parse<()> {
        if !self.seed(addr) {
            return Err(format!(
                "{} entry {addr:#x} outside file-backed code",
                self.format
            ));
        }
        self.entry = addr;
        Ok(())
    }

    fn xbe(bytes: &'a [u8]) -> Parse<Self> {
        let base = dword(bytes, 0x104)?;
        let header = span(bytes, 0, dword(bytes, 0x108)?)?;
        let relative = |va: u32| va.checked_sub(base).ok_or("XBE pointer below image base");
        let offset = relative(dword(header, 0x120)?)?;
        let rows = table(header, offset, dword(header, 0x11c)?, 56)?;
        let mut sections = Vec::new();
        let mut names_left = header.len();
        for row in rows.as_chunks::<56>().0 {
            let name_at = relative(dword(row, 20)?)? as usize;
            let tail = header
                .get(name_at..)
                .ok_or("invalid XBE section name address")?;
            let end = tail
                .iter()
                .position(|&b| b == 0)
                .ok_or("unterminated XBE section name")?;
            names_left = names_left
                .checked_sub(end + 1)
                .ok_or("overlapping XBE section names")?;
            let name = &tail[..end];
            let data = name.eq_ignore_ascii_case(b".data") || name.eq_ignore_ascii_case(b".rdata");
            let raw = span(bytes, dword(row, 12)?, dword(row, 16)?)?;
            let va = dword(row, 4)?;
            let size = dword(row, 8)?;
            add(va, size)?;
            if va < base || raw.len() > size as usize {
                return Err("invalid XBE virtual section range".into());
            }
            sections.push(Section {
                base: va,
                bytes: raw,
                code: !data && dword(row, 0)? & 4 != 0,
                size,
                writable: dword(row, 0)? & 1 != 0,
            });
        }
        let mut image = Self::new("XBE", sections)?;
        let encoded = dword(header, 0x128)?;
        // Retail, debug and beta encode the entry differently.
        for key in [0xa8fc_57ab, 0x9485_9d4b, 0xe682_f45b] {
            if image.set_entry(encoded ^ key).is_ok() {
                return Ok(image);
            }
        }
        Err("cannot decode XBE entry into file-backed code".into())
    }

    fn pe(bytes: &'a [u8]) -> Parse<Self> {
        let pe = dword(bytes, 0x3c)?;
        let coff = span(bytes, pe, 24)?;
        if !coff.starts_with(b"PE\0\0") {
            return Err("invalid PE signature".into());
        }
        match word(coff, 4)? {
            0x14c => {}
            0x8664 => {
                return Err(
                    "Win64 (x86-64) requires a 64-bit lifter. Only x86 PE32 is supported".into(),
                );
            }
            _ => return Err("expected an i386 PE image".into()),
        }
        let size = word(coff, 20)?;
        let opt = span(bytes, add(pe, 24)?, size)?;
        if size < 96 || word(opt, 0)? != 0x10b {
            return Err("expected PE32 optional header".into());
        }
        let base = dword(opt, 28)?;
        let dirs = table(opt, 96, dword(opt, 92)?, 8)?;
        let rows = table(bytes, add(pe, 24 + size)?, word(coff, 6)?, 40)?;
        let mut sections = Vec::new();
        for row in rows.as_chunks::<40>().0 {
            let va = add(base, dword(row, 12)?)?;
            let size = dword(row, 8)?;
            add(va, size)?;
            let raw = span(bytes, dword(row, 20)?, dword(row, 16)?)?;
            // SizeOfRawData includes file-alignment padding.
            let n = if size == 0 {
                raw.len()
            } else {
                raw.len().min(size as usize)
            };
            sections.push(Section {
                base: va,
                bytes: &raw[..n],
                code: dword(row, 36)? & 0x2000_0000 != 0,
                size,
                writable: dword(row, 36)? & 0x8000_0000 != 0,
            });
        }
        let mut image = Self::new("PE32", sections)?;
        let entry = dword(opt, 16)?;
        if entry != 0 || word(coff, 22)? & 0x2000 == 0 {
            image.set_entry(add(base, entry)?)?;
        }
        if !dirs.is_empty() {
            image.exports(base, dword(dirs, 0)?, dword(dirs, 4)?)?;
        }
        if dirs.len() >= 16 {
            image.import_directory = Some(ImportDirectory {
                base,
                rva: dword(dirs, 8)?,
                size: dword(dirs, 12)?,
            });
        }
        let count = dword(coff, 16)?;
        if count != 0 {
            let mut symbols = table(bytes, dword(coff, 12)?, count, 18)?;
            while !symbols.is_empty() {
                let index = word(symbols, 12)?;
                if word(symbols, 14)? & 0x30 == 0x20 && (1..=0x7fff).contains(&index) {
                    let section = span(rows, (index - 1) * 40, 40)?;
                    let va = add(base, dword(section, 12)?)?;
                    image.seed(add(va, dword(symbols, 8)?)?);
                }
                let stride = 18 * (1 + symbols[17] as usize);
                symbols = symbols
                    .get(stride..)
                    .ok_or("truncated COFF auxiliary symbols")?;
            }
        }
        Ok(image)
    }

    fn mapped(&self, addr: u32, size: u32) -> Parse<&'a [u8]> {
        let s = self.section(addr).ok_or("unmapped PE table")?;
        span(s.bytes, addr - s.base, size)
    }

    fn import_name(&self, addr: u32, skip: usize, budget: &mut usize) -> Parse<&'a str> {
        let s = self.section(addr).ok_or("unmapped PE import name")?;
        let bytes = s.bytes[(addr - s.base) as usize..]
            .get(skip..)
            .ok_or("truncated PE import hint")?;
        let name = std::ffi::CStr::from_bytes_until_nul(&bytes[..bytes.len().min(*budget)])
            .map_err(|_| "unterminated or oversized PE import name")?;
        *budget -= name.to_bytes_with_nul().len();
        if name.to_bytes().is_empty() || !name.to_bytes().is_ascii() {
            return Err("invalid PE import name".into());
        }
        name.to_str().map_err(|_| "invalid PE import name".into())
    }

    /// Absolute IAT slot to original library and symbol spelling. An ordinal
    /// uses decimal #N. Only callers resolving externals need these tables.
    pub fn imports(&self) -> Parse<BTreeMap<u32, (String, String)>> {
        let mut imports = BTreeMap::new();
        let Some(&ImportDirectory { base, rva, size }) = self.import_directory.as_ref() else {
            return Ok(imports);
        };
        if rva == 0 && size == 0 {
            return Ok(imports);
        }
        if rva == 0 || size < 20 {
            return Err("invalid PE import directory".into());
        }
        let descriptors = self.mapped(add(base, rva)?, size)?;
        // A single repeated name or thunk table can amplify a small input.
        // Charge both name scans and the per-slot copies of the DLL name.
        let mut budget = 16 * 1024 * 1024;
        for row in descriptors.as_chunks::<20>().0 {
            if row == &[0; 20] {
                return Ok(imports);
            }
            let original = dword(row, 0)?;
            let name = dword(row, 12)?;
            let first = dword(row, 16)?;
            if first == 0 || name == 0 {
                return Err("missing PE import address table or library name".into());
            }
            let library = self.import_name(add(base, name)?, 0, &mut budget)?;
            let mut slot = add(base, first)?;
            // Without OriginalFirstThunk the unbound IAT is the lookup table.
            let mut lookup = if original == 0 {
                slot
            } else {
                add(base, original)?
            };
            loop {
                let thunk = dword(self.mapped(lookup, 4)?, 0)?;
                self.mapped(slot, 4)?;
                if thunk == 0 {
                    break;
                }
                if imports.len() >= 200_000 {
                    return Err("PE import count limit exceeded".into());
                }
                budget = budget
                    .checked_sub(library.len())
                    .ok_or("PE import name budget exceeded")?;
                let symbol = if thunk & 0x8000_0000 != 0 {
                    if thunk & 0x7fff_0000 != 0 {
                        return Err("invalid PE import ordinal".into());
                    }
                    format!("#{}", thunk & 0xffff)
                } else {
                    // IMAGE_IMPORT_BY_NAME begins with a two-byte hint.
                    self.import_name(add(base, thunk)?, 2, &mut budget)?
                        .to_owned()
                };
                if imports.insert(slot, (library.to_owned(), symbol)).is_some() {
                    return Err(format!("duplicate PE import slot {slot:#x}"));
                }
                lookup = add(lookup, 4)?;
                slot = add(slot, 4)?;
            }
        }
        Err("unterminated PE import directory".into())
    }

    fn exports(&mut self, base: u32, rva: u32, size: u32) -> Parse<()> {
        if rva == 0 && size == 0 {
            return Ok(());
        }
        if rva == 0 || size < 40 {
            return Err("invalid PE export directory".into());
        }
        let directory = self.mapped(add(base, rva)?, size)?;
        let count = dword(directory, 20)?;
        if count == 0 {
            return Ok(());
        }
        let address = add(base, dword(directory, 28)?)?;
        let exports = self.mapped(
            address,
            count.checked_mul(4).ok_or("PE export size overflow")?,
        )?;
        let forwarders = rva..add(rva, size)?;
        for row in exports.as_chunks::<4>().0 {
            let target = dword(row, 0)?;
            if target != 0 && !forwarders.contains(&target) {
                self.seed(add(base, target)?);
            }
        }
        Ok(())
    }

    fn elf(bytes: &'a [u8]) -> Parse<Self> {
        let header = span(bytes, 0, 52)?;
        let kind = word(header, 16)?;
        if header[4..7] != [1, 1, 1]
            || !matches!(kind, 2 | 3)
            || word(header, 18)? != 3
            || dword(header, 20)? != 1
            || word(header, 40)? != 52
        {
            return Err("expected little-endian i386 ELF32 executable or shared object".into());
        }

        let mut sections = Vec::new();
        let mut symbols = Vec::new();
        let mut symbol_budget = bytes.len();
        let count = word(header, 48)?;
        let offset = dword(header, 32)?;
        if count == 0 && offset == 0 {
            // Stripped images may retain only the program header table.
            if word(header, 42)? != 32 || dword(header, 28)? == 0 {
                return Err("missing or unsupported ELF program headers".into());
            }
            let rows = table(bytes, dword(header, 28)?, word(header, 44)?, 32)?;
            for row in rows.as_chunks::<32>().0 {
                if dword(row, 0)? != 1 {
                    continue;
                } // PT_LOAD
                let base = dword(row, 8)?;
                let size = dword(row, 20)?;
                add(base, size)?;
                let raw = span(bytes, dword(row, 4)?, dword(row, 16)?)?;
                if raw.len() > size as usize {
                    return Err("ELF segment exceeds its virtual size".into());
                }
                sections.push(Section {
                    base,
                    bytes: raw,
                    code: dword(row, 24)? & 1 != 0,
                    size,
                    writable: dword(row, 24)? & 2 != 0,
                });
            }
        } else {
            if count == 0 || offset == 0 || word(header, 46)? != 40 {
                return Err("unsupported ELF section table".into());
            }
            for row in table(bytes, offset, count, 40)?.as_chunks::<40>().0 {
                let ty = dword(row, 4)?;
                if ty == 0 {
                    continue;
                } // SHT_NULL
                let raw = if ty == 8 {
                    &[][..] // SHT_NOBITS
                } else {
                    span(bytes, dword(row, 16)?, dword(row, 20)?)?
                };
                let flags = dword(row, 8)?;
                if flags & 2 != 0 {
                    // SHF_ALLOC
                    sections.push(Section {
                        base: dword(row, 12)?,
                        bytes: raw,
                        code: flags & 4 != 0,
                        size: dword(row, 20)?,
                        writable: flags & 1 != 0,
                    });
                }
                if matches!(ty, 2 | 11) {
                    // SHT_SYMTAB, SHT_DYNSYM
                    if dword(row, 36)? != 16 || raw.len() % 16 != 0 {
                        return Err("invalid ELF32 symbol table".into());
                    }
                    // Repeated references to the same bytes must not multiply work.
                    symbol_budget = symbol_budget
                        .checked_sub(raw.len())
                        .ok_or("overlapping ELF symbol tables")?;
                    symbols.push(raw);
                }
            }
        }
        let mut image = Self::new("ELF32", sections)?;
        let entry = dword(header, 24)?;
        if entry != 0 || kind != 3 {
            image.set_entry(entry)?;
        }
        for table in symbols {
            for sym in table.as_chunks::<16>().0 {
                if sym[12] & 15 == 2 && (1..count).contains(&word(sym, 14)?) {
                    image.seed(dword(sym, 4)?);
                }
            }
        }
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn put(bytes: &mut [u8], offset: usize, value: u32) {
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    #[test]
    fn xbe_entry_must_land_in_code() {
        let mut f = [0; 0x308];
        f[..4].copy_from_slice(b"XBEH");
        put(&mut f, 0x104, 0x10000);
        put(&mut f, 0x108, 0x300);
        put(&mut f, 0x11c, 2);
        put(&mut f, 0x120, 0x10180);
        f[0x200..0x20d].copy_from_slice(b".text\0.rdata\0");
        for i in [0, 1] {
            let at = 0x180 + 56 * i as usize;
            put(&mut f, at, 4);
            put(&mut f, at + 4, 0x11000 + i * 4);
            put(&mut f, at + 8, 4);
            put(&mut f, at + 12, 0x300 + i * 4);
            put(&mut f, at + 16, 4);
            put(&mut f, at + 20, 0x10200 + i * 6);
        }
        for key in [0xa8fc_57ab, 0x9485_9d4b] {
            put(&mut f, 0x128, 0x11001 ^ key);
            let image = Image::parse(&f).unwrap();
            assert_eq!(image.entry, 0x11001);
            assert!(image.imports().unwrap().is_empty());
            assert!(!image.sections[1].code);
            put(&mut f, 0x128, 0x11004 ^ key);
            assert!(Image::parse(&f).is_err());
        }
        put(&mut f, 0x128, 0x11001 ^ 0xa8fc_57ab);
        put(&mut f, 0x11c, u32::MAX);
        assert!(Image::parse(&f).is_err());
    }

    #[test]
    fn win64_is_identified_before_reading_any_address_as_32_bit() {
        let mut f = [0; 0x200];
        f[..2].copy_from_slice(b"MZ");
        put(&mut f, 0x3c, 0x80);
        put(&mut f, 0x80, 0x4550);
        put(&mut f, 0x84, 0x0001_8664);
        put(&mut f, 0x94, 240);
        put(&mut f, 0x98, 0x20b);
        assert!(Image::parse(&f).err().unwrap().contains("Win64"));
    }

    #[test]
    fn pe_skips_forwarded_exports_and_padding() {
        let mut f = [0; 0x280];
        f[..2].copy_from_slice(b"MZ");
        put(&mut f, 0x3c, 0x80);
        put(&mut f, 0x80, 0x4550);
        put(&mut f, 0x84, 0x0001_014c);
        put(&mut f, 0x94, 104);
        put(&mut f, 0x98, 0x10b);
        put(&mut f, 0xa8, 0x1000);
        put(&mut f, 0xb4, 0x400000);
        put(&mut f, 0xf4, 1);
        put(&mut f, 0xf8, 0x1010);
        put(&mut f, 0xfc, 0x40);
        put(&mut f, 0x108, 0x60);
        put(&mut f, 0x10c, 0x1000);
        put(&mut f, 0x110, 0x80);
        put(&mut f, 0x114, 0x200);
        put(&mut f, 0x124, 0x2000_0000);
        put(&mut f, 0x224, 2);
        put(&mut f, 0x22c, 0x1038);
        put(&mut f, 0x238, 0x1004);
        put(&mut f, 0x23c, 0x1040);
        let image = Image::parse(&f).unwrap();
        assert_eq!(image.seeds, BTreeSet::from([0x401000, 0x401004]));
        assert!(image.imports().unwrap().is_empty());
        assert_eq!(image.sections[0].bytes.len(), 0x60);
        for n in 0..f.len() {
            assert!(Image::parse(&f[..n]).is_err());
        }
        put(&mut f, 0x8c, 0x260);
        put(&mut f, 0x90, 1);
        put(&mut f, 0x268, 8);
        put(&mut f, 0x26c, 0x0020_0001);
        assert!(Image::parse(&f).unwrap().seeds.contains(&0x401008));
        put(&mut f, 0x224, u32::MAX);
        assert!(Image::parse(&f).is_err());
    }

    #[test]
    fn pe_imports_preserve_case_and_use_absolute_iat_slots() {
        let mut f = pe_with_imports();
        let imports = Image::parse(&f).unwrap().imports().unwrap();
        assert_eq!(
            imports,
            BTreeMap::from([
                (0x401050, ("Test.DLL".into(), "RunIt".into())),
                (0x401054, ("Test.DLL".into(), "#42".into())),
            ])
        );
        put(&mut f, 0x100, 0);
        put(&mut f, 0x104, 0);
        assert!(Image::parse(&f).unwrap().imports().unwrap().is_empty());
    }

    #[test]
    fn pe_imports_use_first_thunk_when_original_is_absent() {
        let mut f = pe_with_imports();
        let expected = Image::parse(&f).unwrap().imports().unwrap();
        put(&mut f, 0x210, 0);
        f.copy_within(0x240..0x24c, 0x250);
        assert_eq!(Image::parse(&f).unwrap().imports().unwrap(), expected);
    }

    #[test]
    fn malformed_imports_fail_only_when_requested() {
        for (offset, value) in [
            (0x100, u32::MAX),    // overflowing directory RVA
            (0x104, 20),          // no null descriptor
            (0x210, 0x107c),      // no terminating lookup entry
            (0x21c, 0x107c),      // no terminating library byte
            (0x220, 0x107c),      // second IAT slot outside section
            (0x240, 0x107f),      // truncated hint
            (0x244, 0x8001_002a), // reserved ordinal bits
        ] {
            let mut f = pe_with_imports();
            put(&mut f, offset, value);
            assert!(
                Image::parse(&f).unwrap().imports().is_err(),
                "offset {offset:#x}"
            );
        }
    }

    fn pe_with_imports() -> [u8; 0x280] {
        let mut f = [0; 0x280];
        f[..2].copy_from_slice(b"MZ");
        put(&mut f, 0x3c, 0x80);
        put(&mut f, 0x80, 0x4550);
        put(&mut f, 0x84, 0x0001_014c);
        put(&mut f, 0x94, 112);
        put(&mut f, 0x98, 0x10b);
        put(&mut f, 0xa8, 0x1000);
        put(&mut f, 0xb4, 0x400000);
        put(&mut f, 0xf4, 2);
        put(&mut f, 0x100, 0x1010);
        put(&mut f, 0x104, 40);
        put(&mut f, 0x110, 0x80);
        put(&mut f, 0x114, 0x1000);
        put(&mut f, 0x118, 0x80);
        put(&mut f, 0x11c, 0x200);
        put(&mut f, 0x12c, 0x2000_0000);
        put(&mut f, 0x210, 0x1040);
        put(&mut f, 0x21c, 0x1060);
        put(&mut f, 0x220, 0x1050);
        put(&mut f, 0x240, 0x1070);
        put(&mut f, 0x244, 0x8000_002a);
        put(&mut f, 0x250, 0x7777_1000);
        put(&mut f, 0x254, 0x7777_2000);
        f[0x260..0x268].copy_from_slice(b"Test.DLL");
        f[0x270..0x277].copy_from_slice(b"\x05\x00RunIt");
        f[0x27c..].fill(0xff);
        f
    }

    #[test]
    fn elf_without_sections_maps_only_the_file_part_of_load_segments() {
        let mut f = [0; 88];
        f[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        put(&mut f, 16, 0x0003_0002);
        put(&mut f, 20, 1);
        put(&mut f, 24, 0x1000);
        put(&mut f, 28, 52);
        put(&mut f, 40, 0x0020_0034);
        put(&mut f, 44, 1);
        put(&mut f, 52, 1);
        put(&mut f, 56, 84);
        put(&mut f, 60, 0x1000);
        put(&mut f, 68, 4);
        put(&mut f, 72, 32);
        put(&mut f, 76, 5);
        let image = Image::parse(&f).unwrap();
        assert_eq!(image.sections[0].bytes.len(), 4);
        assert!(image.imports().unwrap().is_empty());
        put(&mut f, 24, 0x1004);
        assert!(Image::parse(&f).is_err());
    }

    #[test]
    fn elf_shared_object_seeds_defined_functions() {
        let mut f = [0; 0x140];
        f[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
        put(&mut f, 16, 0x0003_0003);
        put(&mut f, 20, 1);
        put(&mut f, 32, 0x40);
        put(&mut f, 40, 52);
        put(&mut f, 46, 0x0003_0028);
        let text = 0x40 + 40;
        put(&mut f, text + 4, 1);
        put(&mut f, text + 8, 6);
        put(&mut f, text + 12, 0x1000);
        put(&mut f, text + 16, 0x100);
        put(&mut f, text + 20, 0x10);
        let symbols = text + 40;
        put(&mut f, symbols + 4, 11);
        put(&mut f, symbols + 16, 0x110);
        put(&mut f, symbols + 20, 0x30);
        put(&mut f, symbols + 36, 16);
        put(&mut f, 0x124, 0x1003);
        put(&mut f, 0x12c, 0x0001_0012);
        put(&mut f, 0x134, 0x1005);
        put(&mut f, 0x13c, 0x12);
        let image = Image::parse(&f).unwrap();
        assert_eq!(image.seeds, BTreeSet::from([0x1003]));
        put(&mut f, text + 12, u32::MAX - 1);
        assert!(Image::parse(&f).is_err());
    }
}
