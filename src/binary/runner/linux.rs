//! Minimal single-process i386 Linux host. No guest pathname is opened.
//! The guest has an empty environment and only standard streams.
use super::cpu::{Cpu, Fault, Segment};
use std::io::{Read, Write};

type Result<T> = std::result::Result<T, Fault>;
const STACK: u32 = 0xbff00000;
const STACK_SIZE: u32 = 8 << 20;
const LIMIT: usize = 256 << 20;
const MAX_IO: usize = 16 << 20;
const EBADF: u32 = (-9i32) as u32;
const ENOENT: u32 = (-2i32) as u32;
const ENOMEM: u32 = (-12i32) as u32;
const ENOTTY: u32 = (-25i32) as u32;

impl Cpu {
    pub fn map(&mut self, base: u32, n: u32, writable: bool, data: &[u8]) -> Result<()> {
        let end = base.checked_add(n).ok_or(Fault::Address(base))?;
        if data.len() > n as usize {
            return Err(Fault::Address(base));
        }
        if self.segments.len() >= 4096 || self.allocated + n as usize > LIMIT {
            return Err(Fault::Limit);
        }
        if self
            .segments
            .iter()
            .any(|s| s.base < end && base < s.base + s.data.len() as u32)
        {
            return Err(Fault::Address(base));
        }
        let mut bytes = vec![0; n as usize];
        bytes[..data.len()].copy_from_slice(data);
        self.allocated += bytes.len();
        self.segments.push(Segment {
            base,
            data: bytes,
            writable,
        });
        Ok(())
    }
    pub fn charge(&mut self, n: u64) -> Result<()> {
        self.fuel = self.fuel.checked_sub(n).ok_or(Fault::Limit)?;
        Ok(())
    }
    pub fn stack(&mut self, phdr: u32, count: u32, entry: u32) -> Result<()> {
        self.fuel = 64_000_000;
        self.trace = std::env::var_os("OX_CALLS").is_some();
        self.heap = 0x5000_0000;
        self.map(STACK - STACK_SIZE, STACK_SIZE, true, &[])?;
        self.r[4] = STACK;
        let mut args = Vec::new();
        for arg in std::env::args_os() {
            let bytes = arg.as_encoded_bytes();
            self.r[4] = self.r[4]
                .checked_sub(bytes.len() as u32 + 1)
                .ok_or(Fault::Limit)?;
            args.push(self.r[4]);
            self.bytes_mut(self.r[4], bytes.len())?
                .copy_from_slice(bytes);
        }
        let mut words = vec![args.len() as u32];
        words.extend(args);
        // Terminate argv and envp, then the ELF auxiliary vector.
        words.extend([
            0, 0, 3, phdr, 4, 32, 5, count, 6, 4096, 9, entry, 11, 1000, 12, 1000, 13, 1000, 14,
            1000, 23, 0, 0, 0,
        ]);
        self.r[4] = (self.r[4] - 4 * words.len() as u32) & !15;
        for (i, v) in words.iter().enumerate() {
            self.write(self.r[4] + 4 * i as u32, 4, *v)?
        }
        Ok(())
    }
    fn input(&mut self, p: u32, len: usize) -> Result<u32> {
        let n = std::io::stdin()
            .read(self.bytes_mut(p, len)?)
            .map_err(|_| Fault::Io)?;
        self.charge(n as u64)?;
        Ok(n as u32)
    }
    fn output(&mut self, fd: u32, p: u32, len: u32) -> Result<u32> {
        if !matches!(fd, 1 | 2) {
            return Ok(EBADF);
        }
        if len == 0 {
            return Ok(0);
        }
        if len as usize > MAX_IO {
            return Err(Fault::Limit);
        }
        self.charge(len.into())?;
        let data = self.bytes(p, len as usize)?;
        if fd == 1 {
            std::io::stdout().write_all(data)
        } else {
            std::io::stderr().write_all(data)
        }
        .map_err(|_| Fault::Io)?;
        Ok(len)
    }
    fn root_path(&self, p: u32) -> Result<bool> {
        let mut component = false;
        for i in 0..4096 {
            match self.read(p.wrapping_add(i), 1)? as u8 {
                0 => return Ok(i != 0),
                b'/' => component = false,
                b'.' if !component => component = true,
                _ => return Ok(false),
            }
        }
        Ok(false)
    }
    pub fn syscall(&mut self) -> Result<()> {
        let [nr, c, d, b, _, _, s, _, _] = self.r;
        if self.trace {
            eprintln!("syscall {nr} {b:x} {c:x} {d:x} {s:x}")
        }
        self.r[0] = match nr {
            1 | 252 => {
                std::io::stdout().flush().map_err(|_| Fault::Io)?;
                return Err(Fault::Exit(b as u8));
            }
            3 if b == 0 => {
                if d == 0 {
                    return {
                        self.r[0] = 0;
                        Ok(())
                    };
                }
                let n = (d as usize).min(MAX_IO);
                self.input(c, n)?
            }
            3 => EBADF,
            4 => self.output(b, c, d)?,
            145 if b == 0 => {
                if d > 1024 {
                    return Err(Fault::Limit);
                }
                let mut n = 0;
                for i in 0..d {
                    let addr = c.wrapping_add(i * 8);
                    let p = self.read(addr, 4)?;
                    let len = self.read(addr.wrapping_add(4), 4)? as usize;
                    if len == 0 {
                        continue;
                    }
                    if len > MAX_IO {
                        return Err(Fault::Limit);
                    }
                    n = self.input(p, len)?;
                    break;
                }
                n
            }
            145 => EBADF,
            146 => {
                if d > 1024 {
                    return Err(Fault::Limit);
                }
                if !matches!(b, 1 | 2) {
                    return {
                        self.r[0] = EBADF;
                        Ok(())
                    };
                }
                let mut total = 0;
                for i in 0..d {
                    let addr = c.wrapping_add(i * 8);
                    let p = self.read(addr, 4)?;
                    let len = self.read(addr.wrapping_add(4), 4)?;
                    total += self.output(b, p, len)?;
                }
                total
            }
            // The virtual filesystem has a single root, also the working directory.
            383 if self.root_path(c)? => {
                let stat = self.bytes_mut(self.r[7], 256)?;
                stat.fill(0);
                stat[0..4].copy_from_slice(&0x7ffu32.to_le_bytes());
                stat[4..8].copy_from_slice(&4096u32.to_le_bytes());
                stat[16..20].copy_from_slice(&2u32.to_le_bytes());
                stat[28..30].copy_from_slice(&0o40755u16.to_le_bytes());
                stat[32..40].copy_from_slice(&1u64.to_le_bytes());
                0
            }
            5 | 33 | 106 | 107 | 195 | 196 | 295 | 300 | 383 => ENOENT,
            54 => ENOTTY,
            20 | 224 | 258 => 1,
            45 => 0, // A refused brk lets allocators request anonymous mmap instead.
            192 if s & 0x20 != 0 && s & 0x10 == 0 && d & 4 == 0 => {
                let len = c.checked_add(4095).ok_or(Fault::Limit)? & !4095;
                let start = self.heap;
                if len == 0 || self.allocated + len as usize > LIMIT {
                    ENOMEM
                } else {
                    self.map(start, len, d & 2 != 0, &[])?;
                    self.heap = start + len;
                    start
                }
            }
            91 => {
                // A libc allocator can discard either end of a larger mapping.
                let n = c.checked_add(4095).ok_or(Fault::Limit)? & !4095;
                let end = b.checked_add(n).ok_or(Fault::Address(b))?;
                if b & 4095 != 0 || n == 0 {
                    (-22i32) as u32
                } else {
                    if b < 0x50000000 || end > self.heap {
                        return Err(Fault::Address(b));
                    }
                    for i in (0..self.segments.len()).rev() {
                        let seg = &mut self.segments[i];
                        let lo = b.max(seg.base);
                        let hi = end.min(seg.base + seg.data.len() as u32);
                        if hi <= lo {
                            continue;
                        }
                        let right = seg.data.split_off((hi - seg.base) as usize);
                        seg.data.truncate((lo - seg.base) as usize);
                        seg.data.shrink_to_fit();
                        let writable = seg.writable;
                        self.allocated -= (hi - lo) as usize;
                        if !right.is_empty() {
                            self.segments.push(Segment {
                                base: hi,
                                data: right,
                                writable,
                            });
                        }
                    }
                    self.segments.retain(|s| !s.data.is_empty());
                    if self.segments.len() > 4096 {
                        return Err(Fault::Limit);
                    }
                    0
                }
            }
            // Single virtual CPU. Linux returns the kernel mask size.
            242 if c >= 4 && c % 4 == 0 => {
                self.write(d, 4, 1)?;
                4
            }
            242 => (-22i32) as u32,
            243 => {
                if self.read(b, 4)? != u32::MAX {
                    return Err(Fault::System(nr));
                }
                self.tls = self.read(b.wrapping_add(4), 4)?;
                self.write(b, 4, 6)?;
                0
            }
            _ => return Err(Fault::System(nr)),
        };
        Ok(())
    }
}
