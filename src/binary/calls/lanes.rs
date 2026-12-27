//! What a guest function does with the XMM registers, over everything it can
//! reach. This reads the original instructions, not a lifted form. A caller that
//! knows this need not hand over lanes the function never reads.
use super::{Follow, follow, switch};
use crate::binary::{Profile, discover::Discovery, image::Image, lift::xmm_input};
use iced_x86::{Code, FlowControl, InstructionInfoFactory, Mnemonic};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// One bit per 32-bit lane of XMM0 to XMM7, low word first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in crate::binary) struct Traffic {
    /// Lanes read on some path before that path writes them.
    pub reads: u32,
    /// Lanes that some path may write.
    pub writes: u32,
}

/// One function by itself, with the lanes already written before each call.
struct Body {
    own: Traffic,
    calls: BTreeMap<u32, u32>,
}

/// Summaries of all entries and direct call targets whose reachable code is known. A
/// function that can reach an indirect call, an import, a trap or an instruction with
/// hidden vector state has none.
pub(super) fn traffic(
    d: &Discovery,
    profile: &Profile,
    image: &Image<'_>,
) -> BTreeMap<u32, Traffic> {
    let mut bodies = BTreeMap::new();
    let mut work: Vec<_> = (d.code.values())
        .filter(|i| i.code() == Code::Call_rel32_32)
        .map(|i| i.near_branch32())
        .chain(d.entries.iter().copied())
        .collect();
    let mut seen = BTreeSet::new();
    while let Some(entry) = work.pop() {
        if seen.insert(entry)
            && let Some(body) = scan(d, entry, profile, image)
        {
            work.extend(body.calls.keys());
            bodies.insert(entry, body);
        }
    }
    // One unknown callee makes all its callers unknown.
    loop {
        let before = bodies.len();
        let known: BTreeSet<_> = bodies.keys().copied().collect();
        bodies.retain(|_, b| b.calls.keys().all(|c| known.contains(c)));
        if bodies.len() == before {
            break;
        }
    }
    let mut result: BTreeMap<_, _> = bodies.iter().map(|(&e, b)| (e, b.own)).collect();
    // Masks only grow, so recursion settles.
    let mut again = true;
    while again {
        again = false;
        for (entry, body) in &bodies {
            let mut sum = result[entry];
            for (callee, &written) in &body.calls {
                let callee = result[callee];
                sum.reads |= callee.reads & !written;
                sum.writes |= callee.writes;
            }
            again |= result.insert(*entry, sum) != Some(sum);
        }
    }
    result
}

/// One row per function with a summary, in address order.
pub(super) fn report(traffic: &BTreeMap<u32, Traffic>) -> String {
    let mut rows = String::from("entry\treads\twrites\n");
    for (entry, Traffic { reads, writes }) in traffic {
        writeln!(rows, "{entry:08x}\t{reads:08x}\t{writes:08x}").unwrap();
    }
    rows
}

fn scan(d: &Discovery, entry: u32, profile: &Profile, image: &Image<'_>) -> Option<Body> {
    let mut info = InstructionInfoFactory::new();
    let mut body = Body {
        own: Traffic::default(),
        calls: BTreeMap::new(),
    };
    let mut budget = profile.analysis.max_expanded_instructions;
    // Lanes written on every path to each instruction.
    let mut before = BTreeMap::<u32, u32>::new();
    let mut work = vec![(entry, 0u32)];
    while let Some((pc, written)) = work.pop() {
        let first = !before.contains_key(&pc);
        let known = before.entry(pc).or_insert(written);
        if !first && *known & !written == 0 {
            continue;
        }
        *known &= written;
        let mut written = *known;
        budget = budget.checked_sub(1)?;
        let i = super::fetch(d, image, pc)?;
        let next = follow(d, entry, &i, profile, image, &mut budget)?;
        match i.flow_control() {
            // Whoever handles a trap can go on with other values.
            FlowControl::IndirectCall | FlowControl::Interrupt => return None,
            FlowControl::Call if i.code() != Code::Call_rel32_32 => return None,
            FlowControl::Call => {
                let held = body.calls.entry(i.near_branch32()).or_insert(written);
                *held &= written;
            }
            _ if hidden(i.mnemonic()) => return None,
            _ => {
                body.own.reads |= xmm_input::reads(&i, &mut info) & !written;
                let writes = xmm_input::writes(&i, &mut info);
                body.own.writes |= writes;
                written |= writes;
            }
        }
        if let Some(table) = switch::table(image, &i, &mut budget) {
            for i in table.before_guard.iter().chain(&table.setup) {
                body.own.reads |= xmm_input::reads(i, &mut info) & !written;
                body.own.writes |= xmm_input::writes(i, &mut info);
            }
        }
        match next {
            Follow::To(next) => work.extend(next.into_iter().map(|pc| (pc, written))),
            Follow::Return(_) | Follow::Never => {}
            Follow::Elsewhere => return None,
        }
    }
    Some(body)
}

/// Instructions whose vector operands the decoder may not list.
fn hidden(m: Mnemonic) -> bool {
    matches!(
        m,
        Mnemonic::Fxsave | Mnemonic::Fxrstor | Mnemonic::Sysenter | Mnemonic::Sysexit
    )
}
