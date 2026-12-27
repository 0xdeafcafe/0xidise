//! The entry ABI of every function as two tables, from the data that the
//! emitted signatures and calls were written with.
use super::{Translation, calls::XMM_LANES, profile::Direction, regions::Arguments};
use crate::ir::{HostTarget, Passed, Type, Value, state_arity};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// What a caller must know beyond the emitted signature.
#[derive(Default)]
pub(super) struct Entries {
    /// Argument bytes that every return removes.
    pub cleanups: BTreeMap<u32, Option<u16>>,
    /// Functions that code outside their direct callers can reach.
    pub outside: BTreeSet<u32>,
    pub arguments: BTreeMap<u32, Arguments>,
    /// The call that ends at each address, unless two of them do.
    pub sites: BTreeMap<u32, Option<u32>>,
}

const UNKNOWN: &str = "unknown";
/// Index of ESP among the registers of a host call.
const STACK: usize = 4;
/// Bits of the flags word of a wide call.
const LANES: u32 = 1 << 16;
const TAIL: u32 = 1 << 17;

fn location(input: &str) -> &str {
    if input == "stack" { "esp" } else { input }
}

fn mask<'a>(names: impl Iterator<Item = &'a str>) -> u32 {
    let bit = |name| XMM_LANES.iter().position(|lane| *lane == name);
    names.filter_map(bit).fold(0, |all, n| all | 1 << n)
}

fn join(items: impl Iterator<Item = String>, separator: &str) -> String {
    items.collect::<Vec<_>>().join(separator)
}

impl Translation {
    /// One row per function: what goes in, what comes back and how it leaves.
    pub fn abi_report(&self) -> String {
        let mut out = String::from(
            "entry\tform\treason\tsymbol\tcontext\tconvention\targuments\tstack_arguments\tresults\tlanes_in\tlanes_out\tx87_in\tx87_out\tcleanup\tflags\tby_address\tfallible\terror_bounds\tcontext_position\n",
        );
        let flags = match self.profile.target.direction {
            Direction::Forward => "forward",
            _ => UNKNOWN,
        };
        let mut reasons = BTreeMap::<u32, BTreeSet<String>>::new();
        for edge in &self.graph.boundaries {
            let reason = match edge.target {
                HostTarget::Indirect => "indirect".to_owned(),
                HostTarget::Missing(t) | HostTarget::Recursive(t) | HostTarget::Explicit(t) => {
                    let known = self.host_reasons.get(&(edge.caller, t));
                    format!("{t:08x}:{}", known.copied().unwrap_or("not converted"))
                }
            };
            reasons.entry(edge.caller).or_default().insert(reason);
        }
        let ids: BTreeSet<_> = (self.graph.functions.keys())
            .chain(self.skipped.keys())
            .collect();
        for &id in ids {
            let Some(f) = self.graph.functions.get(&id) else {
                let blanks = "\t".repeat(16);
                writeln!(out, "{id:08x}\tskipped\t{}{blanks}", self.skipped[&id]).unwrap();
                continue;
            };
            let declared = &f.declaration;
            let reason = reasons.remove(&id).unwrap_or_default();
            let context = match declared.context {
                None => "none".to_owned(),
                Some(kind) if declared.machine => format!("{kind}+machine"),
                Some(kind) => kind.to_owned(),
            };
            let inputs = || declared.arguments.iter().map(|(name, _)| name.as_str());
            let arguments = declared.arguments.iter().map(|(name, ty)| {
                let place = location(name);
                format!("{name}:{place}:{ty}")
            });
            let extra = self.extra_registers.get(&id).map_or(&[][..], Vec::as_slice);
            let results = 1 + f.additional_outputs.len();
            // Anything else would name the wrong field.
            let named = extra.len() + 1 == results;
            let names = ["eax"].into_iter().chain(extra.iter().copied());
            let types = [f.output]
                .into_iter()
                .chain(f.additional_outputs.iter().copied());
            let results = if named {
                join(
                    names.zip(types).map(|(n, ty)| format!("{n}:{}", ty.rust())),
                    ",",
                )
            } else {
                join(types.map(|ty| format!("{UNKNOWN}:{}", ty.rust())), ",")
            };
            let cleanup = self.interface.cleanups.get(&id).copied().flatten();
            let convention = match cleanup {
                None => UNKNOWN,
                Some(0) => "cdecl",
                Some(_) => "stdcall",
            };
            let x87_in = inputs().filter(|name| name.starts_with("st") && *name != "stack");
            writeln!(
                out,
                "{id:08x}\t{}\t{}\t{}\t{context}\t{convention}\t{}\t{}\t{results}\t{:08x}\t{}\t{}\t{}\t{}\t{flags}\t{}\t{}\t{}\t{}",
                self.form(id),
                join(reason.into_iter(), ";"),
                f.symbol,
                join(arguments, ","),
                self.stack_arguments(id),
                mask(inputs()),
                if named { format!("{:08x}", mask(extra.iter().copied())) } else { UNKNOWN.into() },
                x87_in.count(),
                f.additional_outputs.iter().filter(|ty| **ty == Type::F80).count(),
                cleanup.map_or(UNKNOWN.into(), |n| n.to_string()),
                if self.interface.outside.contains(&id) { "yes" } else { "no" },
                if declared.fallible { "yes" } else { "no" },
                declared.errors.join(","),
                declared.context.map_or(String::new(), |_| declared.arguments.len().to_string()),
            )
            .unwrap();
        }
        out
    }

    fn form(&self, id: u32) -> &'static str {
        let f = &self.graph.functions[&id];
        if self.frame_blocks.contains_key(&id) {
            "frame_block"
        } else if f.calls_word_host {
            "bridged"
        } else if f.calls_host {
            "external"
        } else {
            "emitted"
        }
    }

    fn stack_arguments(&self, id: u32) -> String {
        let Some(found) = self.interface.arguments.get(&id) else {
            return UNKNOWN.into();
        };
        let reads = found
            .reads
            .iter()
            .map(|(at, width)| format!("{at}:{width}"));
        join(reads.chain(found.open.then(|| "open".into())), ",")
    }

    /// One row per host call and shape, as the emitted code makes it.
    pub fn abi_calls_report(&self) -> String {
        let mut rows = BTreeMap::<(u32, String), usize>::new();
        for (edge, passed) in self.graph.boundaries.iter().zip(&self.graph.transfers) {
            *rows
                .entry((edge.caller, self.call(edge.target, passed)))
                .or_default() += 1;
        }
        let mut out = String::from(
            "entry\tsite\ttarget\tkind\targuments\tresults\twords\tcleanup\tlane_mask\tregister_mask\tflags\treturn_slot_is_esp\tcount\n",
        );
        for ((caller, row), count) in rows {
            writeln!(out, "{caller:08x}\t{row}\t{count}").unwrap();
        }
        out
    }

    fn call(&self, target: HostTarget, passed: &Passed) -> String {
        let arguments = &passed.arguments;
        let n = arguments.len();
        let word = |at: usize| match arguments.get(at) {
            Some(Value::Literal(_, n)) => Some(*n as u32),
            _ => None,
        };
        let cell = |at: Option<usize>| match at {
            Some(at) if at < n => word(at).map_or(UNKNOWN.into(), |n| format!("{n:08x}")),
            _ => String::new(),
        };
        let wide = state_arity(n);
        let words = match n {
            _ if wide => "wide",
            10..=12 => "plain",
            _ => "import",
        };
        let flags = if wide { word(12) } else { Some(0) };
        let kind = match flags {
            None => UNKNOWN,
            Some(f) if f & TAIL != 0 => "tail",
            Some(_) => "call",
        };
        let lanes = match flags {
            None => UNKNOWN.to_owned(),
            Some(f) if f & LANES == 0 => String::new(),
            Some(f) => cell(Some(14 + 3 * (f as usize & 0xff))),
        };
        let site = match (words, word(11), word(8)) {
            ("import", ..) => None,
            (_, Some(site), _) if site != 0 => Some(site),
            (_, _, Some(next)) => self.interface.sites.get(&next).copied().flatten(),
            _ => None,
        };
        let target = match target {
            HostTarget::Indirect => "indirect".to_owned(),
            HostTarget::Missing(t) | HostTarget::Recursive(t) | HostTarget::Explicit(t) => {
                format!("{t:08x}")
            }
        };
        let cleanup = match (words, word(9)) {
            ("import", _) => String::new(),
            (_, Some(n)) => n.to_string(),
            _ => UNKNOWN.into(),
        };
        let slot = match (arguments.get(13), arguments.get(STACK)) {
            _ if !wide || kind == "tail" => "",
            (Some(a), Some(b)) if a == b => "yes",
            (Some(Value::Literal(..)), Some(Value::Literal(..))) => "no",
            _ => UNKNOWN,
        };
        format!(
            "{}\t{target}\t{kind}\t{n}\t{}\t{words}\t{cleanup}\t{lanes}\t{}\t{}\t{slot}",
            site.map_or(UNKNOWN.into(), |pc| format!("{pc:08x}")),
            passed.results,
            cell((words != "import").then_some(10)),
            cell(wide.then_some(12)),
        )
    }
}
