//! A signature is supplied by the caller. An import name alone says nothing
//! about the callee's stack cleanup, parameter types or return value.
mod stubs;
// before-save
use super::{Image, Profile, STACK, calls, discover::Discovery, profile, regions};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
pub(super) use stubs::workspace;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Externals {
    external: Vec<Signature>,
    #[serde(skip)]
    pub(super) entries: BTreeSet<u32>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Signature {
    pub(super) name: String,
    library: Option<String>,
    symbol: Option<String>,
    slot: Option<u32>,
    pub(super) entry: Option<u32>,
    abi: Convention,
    args: Vec<Word>,
    result: Word,
    effects: Option<Effects>,
    pointer_args: Option<PointerArgs>,
    #[serde(skip)]
    pub(super) clean: bool,
    /// Why a checked in-image declaration cannot be called.
    #[serde(skip)]
    pub(super) rejected: Option<String>,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Effects {
    None,
    Memory,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
enum PointerArgs {
    Opaque,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Convention {
    Cdecl,
    Stdcall,
    /// The first two words in ECX and EDX, the rest on the stack, which the
    /// callee cleans.
    Fastcall,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Word {
    U32,
    I32,
    Ptr,
    F32,
    F64,
}

impl Word {
    fn ty(self) -> &'static str {
        match self {
            Self::U32 => "u32",
            Self::I32 => "i32",
            Self::Ptr => "GuestPtr",
            Self::F32 | Self::F64 => unreachable!("floating-point externals are rejected"),
        }
    }
    fn decode(self, arg: usize) -> String {
        match self {
            Self::U32 => format!("*a{arg}"),
            Self::I32 => format!("*a{arg} as i32"),
            Self::Ptr => format!("GuestPtr(*a{arg})"),
            Self::F32 | Self::F64 => unreachable!("floating-point externals are rejected"),
        }
    }
}

impl Signature {
    pub(super) fn uses_memory(&self) -> bool {
        self.effects == Some(Effects::Memory)
    }

    pub(super) fn opaque_arguments(&self) -> impl Iterator<Item = usize> + '_ {
        self.args
            .iter()
            .enumerate()
            .filter(|(_, arg)| self.pointer_args.is_some() && **arg == Word::Ptr)
            .map(|(i, _)| i)
    }

    pub(super) fn argc(&self) -> usize {
        self.args.len()
    }
    pub(super) fn cleanup(&self) -> u32 {
        match self.abi {
            Convention::Cdecl => 0,
            Convention::Stdcall => 4 * self.argc() as u32,
            Convention::Fastcall => 4 * (self.argc() - self.registers()) as u32,
        }
    }
    /// Leading arguments that arrive in ECX and EDX.
    pub(super) fn registers(&self) -> usize {
        match self.abi {
            Convention::Fastcall => self.argc().min(2),
            _ => 0,
        }
    }
    fn label(&self) -> String {
        match (&self.library, &self.symbol) {
            (Some(lib), Some(symbol)) => format!("{lib}!{symbol}"),
            _ => format!("{}@{:#010x}", self.name, self.entry.or(self.slot).unwrap()),
        }
    }
}

pub(super) type Slots = BTreeMap<u32, Signature>;

pub(super) fn entry_at(slots: &Slots, addr: u32) -> Option<&Signature> {
    slots.get(&addr).filter(|sig| sig.entry.is_some())
}

impl Externals {
    pub fn from_toml(input: &str) -> Result<Self, String> {
        let config: Self = toml::from_str(input).map_err(|e| e.to_string())?;
        let mut names = BTreeSet::new();
        for sig in &config.external {
            if sig.name.is_empty()
                || sig.name.len() > 80
                || !sig
                    .name
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
                || !names.insert(&sig.name)
            {
                return Err(format!("invalid or duplicate hook name {:?}", sig.name));
            }
            if sig.argc() > 32 {
                return Err(format!("too many arguments for {}", sig.name));
            }
            for label in sig.library.iter().chain(&sig.symbol) {
                if label.is_empty() || !label.bytes().all(|b| b.is_ascii_graphic() && b != b'!') {
                    return Err(format!("invalid library or symbol for {}", sig.name));
                }
            }
            match (&sig.library, &sig.symbol, sig.slot, sig.entry) {
                (Some(_), Some(_), None, None)
                | (None, None, Some(1..=0xffff_fffc), None)
                | (_, _, None, Some(1..)) => {}
                _ => {
                    return Err(format!(
                        "{} needs library and symbol, an absolute slot, or an entry",
                        sig.name
                    ));
                }
            }
            if matches!(sig.result, Word::F32 | Word::F64) {
                return Err(format!(
                    "{} declares an unsupported float result {:?}",
                    sig.label(),
                    sig.result
                ));
            }
            if sig
                .args
                .iter()
                .any(|arg| matches!(arg, Word::F32 | Word::F64))
            {
                return Err(format!(
                    "{} declares an unsupported float argument",
                    sig.label()
                ));
            }
            if let Some(entry) = sig.entry {
                let effects = sig
                    .effects
                    .ok_or_else(|| format!("{} entry {entry:#010x} requires effects", sig.name))?;
                if effects == Effects::None
                    && sig.args.contains(&Word::Ptr)
                    && sig.pointer_args.is_none()
                {
                    return Err(format!(
                        "{} entry {entry:#010x}: pointer arguments with effects = \"none\" require pointer_args = \"opaque\"",
                        sig.name
                    ));
                }
            }
        }
        Ok(config)
    }

    /// Add known function starts, one hexadecimal address per line. Only the
    /// first tab-separated column is read. A leading `entry` header, blank
    /// lines and `#` comments are skipped. Anything else is an error.
    pub fn add_entries(&mut self, input: &str) -> Result<(), String> {
        for (n, line) in input.lines().enumerate() {
            let word = line.split('\t').next().unwrap_or_default().trim();
            if word.is_empty() || word.starts_with('#') || (n == 0 && word == "entry") {
                continue;
            }
            let digits = word.strip_prefix("0x").unwrap_or(word);
            let addr = u32::from_str_radix(digits, 16)
                .map_err(|_| format!("line {}: invalid entry address {word:?}", n + 1))?;
            self.entries.insert(addr);
        }
        Ok(())
    }

    /// Seed the supplied starts. One outside file-backed code is an error,
    /// since the list belongs to a different image.
    pub(super) fn seed(&self, image: &mut Image<'_>) -> Result<(), String> {
        for &addr in &self.entries {
            if !image.seed(addr) {
                return Err(format!("listed entry {addr:#x} outside file-backed code"));
            }
        }
        for sig in &self.external {
            if let Some(entry) = sig.entry
                && !image.seed(entry)
            {
                return Err(format!(
                    "{} hook entry {entry:#010x} outside file-backed code",
                    sig.name
                ));
            }
        }
        Ok(())
    }

    pub(super) fn resolve(
        &self,
        image: &Image<'_>,
        profile: &Profile,
        discovery: &Discovery,
    ) -> Result<Slots, String> {
        let imports = if self
            .external
            .iter()
            .any(|s| s.entry.is_none() && s.library.is_some())
        {
            image.imports()?
        } else {
            BTreeMap::new()
        };
        let empty = Slots::new();
        let mut slots = Slots::new();
        for sig in &self.external {
            if sig.cleanup() != 0 && profile.target.abi == profile::Abi::Cdecl {
                return Err(format!("{} conflicts with cdecl profile", sig.name));
            }
            if let Some(entry) = sig.entry {
                if !image.section(entry).is_some_and(|s| s.code) {
                    return Err(format!("hook entry {entry:#x} outside file-backed code"));
                }
                let expected = sig.cleanup() as u16;
                let found = calls::return_cleanup(discovery, entry, profile, image, &empty);
                if found != Some(expected) {
                    let found = found.map_or("unknown".to_owned(), |bytes| bytes.to_string());
                    return Err(format!(
                        "{} entry {entry:#010x}: declared cleanup {expected} bytes, body cleanup {found}",
                        sig.name
                    ));
                }
                if slots.insert(entry, sig.clone()).is_some() {
                    return Err(format!("duplicate hook entry {entry:#x}"));
                }
                continue;
            }
            let slot = if let Some(slot) = sig.slot {
                slot
            } else {
                let mut matching = imports.iter().filter(|(_, (library, symbol))| {
                    library.eq_ignore_ascii_case(sig.library.as_ref().unwrap())
                        && Some(symbol) == sig.symbol.as_ref()
                });
                let (&slot, _) = matching
                    .next()
                    .ok_or_else(|| format!("unresolved import {}", sig.label()))?;
                if matching.next().is_some() {
                    return Err(format!("ambiguous import {}", sig.label()));
                }
                slot
            };
            if image.sections.iter().any(|s| {
                s.code
                    && slot <= s.base.saturating_add(s.bytes.len() as u32 - 1)
                    && slot + 3 >= s.base
            }) {
                return Err(format!("hook slot {slot:#x} overlaps code"));
            }
            if slots.insert(slot, sig.clone()).is_some() {
                return Err(format!("duplicate hook slot {slot:#x}"));
            }
        }
        Ok(slots)
    }
}

/// Check the declared bodies in a separate lift with no host substitutions.
pub(super) fn check(
    slots: &mut Slots,
    discovery: &Discovery,
    image: &Image<'_>,
    profile: &Profile,
) -> Result<Option<String>, String> {
    let entries: BTreeSet<_> = slots.values().filter_map(|sig| sig.entry).collect();
    if entries.is_empty() {
        return Ok(None);
    }
    let mut profile = *profile;
    profile.target.result = profile::ResultRegisters::Eax;
    profile.analysis.bridge_calls = false;
    profile.analysis.learned_reconstruction = false;
    profile.analysis.recover_frames = false;
    profile.analysis.frame_blocks = false;
    profile.analysis.drop_results = false;
    profile.analysis.stack_results = false;
    profile.analysis.runtime_stack_checks = false;
    let batch = calls::lower_for(discovery, &profile, &Slots::new(), image, &entries)?;
    let order = regions::callee_first(&batch.functions);
    let bodies = order.iter().map(|id| (*id, &batch.functions[id]));
    let inputs = crate::ir::observed_inputs(bodies, STACK);
    let mut rows = String::from("entry\tname\tverdict\tdetail\n");
    for entry in entries {
        let sig = slots.get_mut(&entry).unwrap();
        let (Some(observed), Some(result)) = (inputs.get(&entry), batch.abi_results.get(&entry))
        else {
            let reason = batch
                .skipped
                .get(&entry)
                .copied()
                .unwrap_or("no validated body");
            sig.rejected = Some(format!("unverified: {reason}"));
            writeln!(rows, "{entry:08x}\t{}\tunverified\t{reason}", sig.name).unwrap();
            continue;
        };
        if !sig.uses_memory() && observed.writes_memory {
            return Err(format!(
                "{} entry {entry:#010x}: effects = \"none\" but the body writes memory outside its private stack",
                sig.name
            ));
        }
        if observed.unknown_call {
            let reason = "body calls a function whose effects could not be checked";
            sig.rejected = Some(format!("unverified: {reason}"));
            writeln!(rows, "{entry:08x}\t{}\tunverified\t{reason}", sig.name).unwrap();
            continue;
        }
        if !result.clobbers.is_empty() {
            return Err(format!(
                "{} entry {entry:#010x}: body clobbers callee-saved registers {}",
                sig.name,
                result.clobbers.join(", ")
            ));
        }
        let input = &observed.inputs;
        let body = &batch.functions[&entry];
        let expected_stack = (sig.argc() - sig.registers()) as u32;
        let expected_regs = 1..1 + sig.registers();
        let mut used = input.used_registers.clone();
        used.extend(
            body.inputs
                .iter()
                .enumerate()
                .filter_map(|(n, (_, ty))| (*ty == crate::ir::Type::F80).then_some(n)),
        );
        let registers = |names: Vec<&str>| {
            if names.is_empty() {
                "none".into()
            } else {
                names.join(", ")
            }
        };
        let declared = registers(
            expected_regs
                .clone()
                .map(|n| super::lift::INPUTS[n])
                .collect(),
        );
        let seen = registers(used.iter().map(|&n| body.inputs[n].0.as_str()).collect());
        let expected = format!("{expected_stack} stack words, inputs {declared}, result eax");
        let found = format!(
            "{} stack words, inputs {seen}, result {}",
            input.stack_words, result.locations
        );
        let word_result = result.locations == "eax";
        if input.stack_words > expected_stack
            || word_result && used.iter().any(|n| !expected_regs.contains(n))
        {
            return Err(format!(
                "{} entry {entry:#010x}: declared {expected}; body uses {found}",
                sig.name
            ));
        }
        let mut detail = format!("declared {expected}; body uses {found}");
        if result.writes_edx {
            detail.push_str("; writes caller-saved edx");
        }
        let verdict = if word_result {
            "verified"
        } else {
            sig.rejected = Some(detail.clone());
            "refused"
        };
        writeln!(rows, "{entry:08x}\t{}\t{verdict}\t{detail}", sig.name).unwrap();
    }
    Ok(Some(rows))
}

// end before-save
pub(super) fn runtime(slots: &Slots, divides: bool, machine: bool, workspace: bool) -> String {
    let active: Vec<_> = slots
        .iter()
        .filter(|(_, sig)| sig.rejected.is_none())
        .collect();
    let mut out = String::from(include_str!("hooks.rs"));
    if workspace {
        out.push_str("\nmod stubs;\nuse stubs::guest_stub;\n");
    } else {
        out.push_str("\nfn guest_stub<M: Memory>(_: &mut M, _: GuestCall) -> Result<Option<GuestRegisters>, M::Error> { Ok(None) }\n");
    }
    if divides {
        out.push_str(
            r#"
impl<E> From<DivideError> for HookError<E> {
    fn from(error: DivideError) -> Self {
        match error {
            DivideError::ZeroDivisor => Self::ZeroDivisor,
            DivideError::QuotientOverflow => Self::QuotientOverflow,
        }
    }
}
"#,
        );
    }
    if machine {
        out.push_str(include_str!("hooks_machine.rs"));
    }
    out.push_str("\npub struct Hooks<M: Memory, L: std::io::Write = std::io::Stderr> {\n    pub memory: M,\n    pub log: L,\n    guest: std::collections::BTreeMap<u32, GuestBinding<M>>,\n    configured_guest: std::collections::BTreeMap<u32, GuestBinding<M>>,\n");
    for &(_, sig) in &active {
        let types = sig
            .args
            .iter()
            .map(|w| format!("{}, ", w.ty()))
            .collect::<String>();
        writeln!(
            out,
            "    pub on_{}: Hook<M, ({}), {}>,",
            sig.name,
            types.trim_end(),
            sig.result.ty()
        )
        .unwrap();
    }
    out.push_str("}\nimpl<M: Memory, L: std::io::Write> Hooks<M, L> {\n    pub fn with_log(memory: M, log: L) -> Self {\n        Self {\n            memory, log,\n            guest: std::collections::BTreeMap::new(),\n            configured_guest: std::collections::BTreeMap::new(),\n");
    for &(_, sig) in &active {
        writeln!(out, "            on_{}: Hook::new(),", sig.name).unwrap();
    }
    out.push_str("        }\n    }\n");
    reload_method(&mut out, &active);
    out.push_str("}\nimpl<M: Memory, L: std::io::Write> Host for Hooks<M, L> {\n    fn dispatch(&mut self, kind: Transfer, target: u32, args: &[u32]) -> Result<u32, Self::Error> {\n        match (kind, target, args) {\n");
    for (slot, sig) in active {
        let stub = if workspace {
            format!("stubs::import_{slot:08x}")
        } else {
            "|_, _| Ok(None)".to_owned()
        };
        let pattern = (0..sig.argc())
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let values = sig
            .args
            .iter()
            .enumerate()
            .map(|(i, w)| format!("{}, ", w.decode(i)))
            .collect::<String>();
        let convert = match sig.result {
            Word::U32 => "",
            Word::I32 => ".map(|v| v as u32)",
            Word::Ptr => ".map(|v| v.0)",
            Word::F32 | Word::F64 => unreachable!("floating-point externals are rejected"),
        };
        writeln!(out,"            (Transfer::Call, {slot:#010x}, [{pattern}]) => self.on_{}.call(&mut self.memory, ({}), {:?}, args, &mut self.log, {stub}){convert},",sig.name,values.trim_end(),sig.label()).unwrap();
    }
    out.push_str("            _ => Err(HookError::InvalidCall(target)),\n        }\n    }\n}\n");
    out
}

fn reload_method(out: &mut String, slots: &[(&u32, &Signature)]) {
    out.push_str(
        r#"
    /// Replace configured fallbacks only. Empty input clears them. An error
    /// keeps the previous configuration. Explicit handlers and fallbacks win.
    /// One `import NAME RESULT` or `guest TARGET CLEANUP_BYTES EAX` per line.
    /// Use decimal numbers or 0x hex for unsigned words. # starts a comment.
    pub fn reload_fallbacks(&mut self, text: &str) -> Result<(), String> {
"#,
    );
    for &(_, sig) in slots {
        writeln!(out, "        let mut on_{} = None;", sig.name).unwrap();
    }
    out.push_str("        let guest = parse_fallbacks(text, |name, _value| match name {\n");
    for &(_, sig) in slots {
        let parse = match sig.result {
            Word::I32 => "_value.parse::<i32>().map_err(|_| \"invalid i32 result\")",
            Word::U32 => "fallback_word(_value).ok_or(\"invalid u32 result\")",
            Word::Ptr => "fallback_word(_value).map(GuestPtr).ok_or(\"invalid pointer result\")",
            Word::F32 | Word::F64 => unreachable!("floating-point externals are rejected"),
        };
        writeln!(
            out,
            "            \"{0}\" => {{ on_{0} = Some({parse}?); Ok(()) }},",
            sig.name
        )
        .unwrap();
    }
    out.push_str("            _ => Err(\"unknown import\"),\n        })?;\n        self.configured_guest = guest;\n");
    for &(_, sig) in slots {
        writeln!(out, "        self.on_{0}.configured = on_{0};", sig.name).unwrap();
    }
    out.push_str("        Ok(())\n    }\n");
}

// before-save
impl Externals {
    /// External calls named by an address, in declaration order.
    pub(super) fn fixed(&self) -> impl Iterator<Item = (u32, &Signature)> {
        self.external
            .iter()
            .filter_map(|s| Some((s.entry.or(s.slot)?, s)))
    }
}
// end before-save
