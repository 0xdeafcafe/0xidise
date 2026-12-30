//! A variadic forwarding thunk is one call, even if frame recovery split
//! its outgoing words into unrelated integer locals. Check the original
//! instructions, including the va_start, target, bounds and return alias.
use super::{Image, Table};
use crate::signatures::{Type, parse};
use std::collections::BTreeMap;

#[derive(Debug, PartialEq)]
pub(super) struct Forward {
    pub width: u32,
    pub capacity: Option<u32>,
    pub target: u32,
}

fn character(ty: &Type) -> Option<u32> {
    let Type::Pointer { to, .. } = ty else {
        return None;
    };
    match **to {
        Type::Integer { bits: 8, .. } => Some(1),
        Type::Integer {
            bits: 16,
            wide: true,
            ..
        } => Some(2),
        _ => None,
    }
}

pub(super) fn find(image: &Image, signatures: &Table) -> BTreeMap<u32, Forward> {
    signatures
        .contracts
        .iter()
        .filter_map(|(&id, c)| {
            if !c.variadic {
                return None;
            }
            let sig = parse(&c.text).ok()?;
            let width = character(sig.result.as_ref()?)?;
            if character(sig.parameters.last()?)? != width {
                return None;
            }
            let section = image.section(id)?;
            let bytes = section.bytes.get((id - section.base) as usize..)?;
            let rule = recognize(bytes, id, width)?;
            match (&sig.parameters[..], rule.capacity) {
                ([_], Some(_)) if sig.class.is_some() && !sig.is_static => {}
                ([buffer, Type::Integer { bits: 32, .. }, _], None)
                    if character(buffer)? == width => {}
                _ => return None,
            }
            Some((id, rule))
        })
        .collect()
}

// The target is a parameter of the recovered wrapper. Never infer the
// semantics of a call from its spelling, nor invent a missing va_list.
fn recognize(code: &[u8], id: u32, width: u32) -> Option<Forward> {
    // ecx = format, eax = &first_variadic_word, push eax, push ecx
    let tail = code.strip_prefix(&[0x8b, 0x4c, 0x24, 4, 0x8d, 0x44, 0x24, 8, 0x50, 0x51])?;
    let (last, tail) = match tail {
        [0x6a, n, rest @ ..] if *n < 128 => (Some(u32::from(*n)), rest),
        [0x68, a, b, c, d, rest @ ..] => (Some(u32::from_le_bytes([*a, *b, *c, *d])), rest),
        // lea edx,[edi-1]; push edx
        [0x8d, 0x57, 0xff, 0x52, rest @ ..] => (None, rest),
        _ => return None,
    };
    // push esi; call rel32; add esp,16
    let [0x56, 0xe8, a, b, c, d, 0x83, 0xc4, 16, rest @ ..] = tail else {
        return None;
    };
    let next = id.wrapping_add((code.len() - rest.len() - 3) as u32);
    let target = next.wrapping_add(u32::from_le_bytes([*a, *b, *c, *d]));
    let rest = match (width, last) {
        (1, None) => rest.strip_prefix(&[0xc6, 0x44, 0x3e, 0xff, 0])?,
        (1 | 2, Some(n)) => {
            let rest = if width == 1 {
                rest.strip_prefix(&[0xc6])?
            } else {
                rest.strip_prefix(&[0x66, 0xc7])?
            };
            let (offset, rest) = match rest {
                [0x46, x, rest @ ..] if *x < 128 => (u32::from(*x), rest),
                [0x86, a, b, c, d, rest @ ..] => (u32::from_le_bytes([*a, *b, *c, *d]), rest),
                _ => return None,
            };
            if n.checked_mul(width)? != offset {
                return None;
            }
            if width == 1 {
                rest.strip_prefix(&[0])?
            } else {
                rest.strip_prefix(&[0, 0])?
            }
        }
        _ => return None,
    };
    rest.strip_prefix(&[0x8b, 0xc6, 0xc3])?; // return the destination
    let capacity = match last {
        Some(n) => Some(n.checked_add(1)?),
        None => None,
    };
    Some(Forward {
        width,
        capacity,
        target,
    })
}

impl Forward {
    pub fn element(&self) -> &'static str {
        if self.width == 1 { "u8" } else { "u16" }
    }
    pub fn inputs(&self) -> Vec<String> {
        let mut words = vec!["esi".into(), "arg_1".into()];
        if self.capacity.is_none() {
            words.push("edi".into())
        }
        words
    }

    /// Keep the variadic tail typed by the formatter. The last character
    /// is reserved even if the formatter reports truncation or failure.
    pub fn source(&self, id: u32) -> String {
        let t = self.element();
        let size = self.capacity.map_or(String::new(), |n| format!("; {n}"));
        let cap = if self.capacity.is_none() {
            "capacity: usize, "
        } else {
            ""
        };
        let end = if self.capacity.is_none() {
            "capacity"
        } else {
            "self.buffer.len()"
        };
        format!(
            "// original {id:08x}, formatter {:08x}
pub struct Buffer{id:08x}<'a> {{ pub buffer: &'a mut [{t}{size}] }}
impl Buffer{id:08x}<'_> {{
    pub fn write<A>(&mut self, {cap}format: &[{t}], arguments: A,
        format_into: impl FnOnce(&mut [{t}], &[{t}], A) -> i32) -> &mut [{t}] {{
        let last = {end} - 1;
        format_into(&mut self.buffer[..last], format, arguments);
        self.buffer[last] = 0;
        self.buffer
    }}
}}
",
            self.target
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_a_matching_bound_and_terminator_forward() {
        let mut code = [
            0x8b, 0x4c, 0x24, 4, 0x8d, 0x44, 0x24, 8, 0x50, 0x51, 0x6a, 31, 0x56, 0xe8, 4, 0, 0, 0,
            0x83, 0xc4, 16, 0xc6, 0x46, 31, 0, 0x8b, 0xc6, 0xc3,
        ];
        let f = recognize(&code, 100, 1).unwrap();
        assert_eq!((f.capacity, f.target), (Some(32), 122));
        syn::parse_file(&f.source(100)).unwrap();
        code[23] = 30;
        assert!(recognize(&code, 100, 1).is_none());
        assert!(recognize(&code[..8], 100, 1).is_none());
    }
}
