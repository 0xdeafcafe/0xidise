//! Run the Rust of a finished export. The replay in [super::calls::replay]
//! compares lifted forms, so it says nothing about what emission, loop nesting
//! or renaming did afterwards. This reads the written files back, interprets
//! each function as `rustc` would compile it, and compares it with the lifted
//! function on the same inputs.
//!
//! Every read, write, call, processor effect, failed check and result has to
//! match in order. Calls are answered alike on both sides, so each body stands
//! on its own. Code outside the language that exports use is never guessed at:
//! such a function counts as not runnable.
mod code;
mod run;
use super::calls::replay::{Event, Machine, Word, differs, mix, word};
use super::image::Image;
use crate::ir::{Function, LinkedGraph, Type};
use code::Program;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

/// Entry stack pointer, as in the other replays.
const ESP: u32 = 0x7000_0000;
/// Try at least this many inputs, and stop once this many more reach nothing new.
const FEWEST: u64 = 12;
const STALE: u64 = 32;
const MOST: u64 = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Same trace on every input, and some input ran to its end.
    Equal,
    Different(String),
    /// Same trace as far as it went, but no input ran to its end.
    Unfinished,
    NotRunnable(String),
}

#[derive(Default)]
pub struct Report {
    pub verdicts: BTreeMap<u32, Verdict>,
    /// Blocks of each function's text, and how many some input entered.
    pub blocks: BTreeMap<u32, (usize, usize)>,
    pub runs: usize,
    pub events: usize,
}

impl Report {
    /// Checked, equal, different, unfinished and not runnable.
    pub fn counts(&self, only: Option<&BTreeSet<u32>>) -> [usize; 5] {
        let mut n = [0; 5];
        for (id, v) in &self.verdicts {
            if only.is_some_and(|only| !only.contains(id)) {
                continue;
            }
            n[0] += 1;
            n[match v {
                Verdict::Equal => 1,
                Verdict::Different(_) => 2,
                Verdict::Unfinished => 3,
                Verdict::NotRunnable(_) => 4,
            }] += 1;
        }
        n
    }

    pub fn tsv(&self) -> String {
        let mut out = String::from("entry\tverdict\tblocks\tentered\tdetail\n");
        for (id, v) in &self.verdicts {
            let (all, entered) = self.blocks.get(id).copied().unwrap_or_default();
            let (name, detail) = match v {
                Verdict::Equal => ("equal", ""),
                Verdict::Different(s) => ("different", s.as_str()),
                Verdict::Unfinished => ("unfinished", ""),
                Verdict::NotRunnable(s) => ("not-runnable", s.as_str()),
            };
            writeln!(out, "{id:08x}\t{name}\t{all}\t{entered}\t{detail}").unwrap();
        }
        out
    }
}

/// Compare every function that `dir` holds with its lifted form.
pub(super) fn replay(
    bytes: &[u8],
    dir: &Path,
    graph: &LinkedGraph,
    lifted: &BTreeMap<u32, Function>,
) -> Result<Report, String> {
    let program = Program::load(dir, graph)?;
    let image = Image::parse(bytes)?;
    let byte = |at: u32| {
        let s = image.section(at)?;
        s.bytes.get((at - s.base) as usize).copied()
    };
    let ids: Vec<_> = graph.functions.keys().copied().collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let mut report = Report::default();
    std::thread::scope(|scope| {
        let work = || {
            let mut part = Report::default();
            while let Some(&id) = ids.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                let v = match lifted.get(&id) {
                    Some(f) => compare(id, f, graph, &program, &byte, &mut part),
                    None => Verdict::NotRunnable("no lifted form".into()),
                };
                part.verdicts.insert(id, v);
            }
            part
        };
        // Nested expressions recurse, and some functions are very deep.
        let running: Vec<_> = (0..workers)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn_scoped(scope, work)
                    .expect("replay worker")
            })
            .collect();
        for part in running {
            let part = part.join().expect("replay worker");
            report.verdicts.extend(part.verdicts);
            report.blocks.extend(part.blocks);
            report.runs += part.runs;
            report.events += part.events;
        }
    });
    Ok(report)
}

fn compare(
    id: u32,
    original: &Function,
    graph: &LinkedGraph,
    program: &Program,
    image: &dyn Fn(u32) -> Option<u8>,
    report: &mut Report,
) -> Verdict {
    let code = match program.entry(id) {
        Ok(code) => code,
        Err(why) => return Verdict::NotRunnable(why),
    };
    let kept = &graph.functions[&id].used_inputs;
    let world = Default::default();
    let palette = super::oracle::constants(&original.body);
    let mut entered = BTreeSet::new();
    let (mut finished, mut stale) = (false, 0);
    for n in 0..MOST {
        let seed = mix(n ^ u64::from(id) << 8);
        // Pointers and small numbers, with ordinary floats every other time.
        let odd = n % 2 == 1;
        let start = || {
            let mut m = Machine::new(seed, image);
            m.world = Some(&world);
            m.isolated = true;
            if odd {
                m.palette.clone_from(&palette);
            }
            m
        };
        let mut a = start();
        let mut inputs: Vec<_> = (original.inputs.iter().enumerate())
            .map(|(k, &(_, ty))| {
                let x = seed ^ (k as u64).wrapping_mul(0x1234_5678_9abc_def1);
                match ty {
                    _ if odd || matches!(ty, Type::F80 | Type::U64) => a.made_up(ty, x),
                    _ => Word::new(ty, word(x).into()),
                }
            })
            .collect();
        if let Some(stack) = inputs.get_mut(4) {
            stack.bits = ESP.into();
        }
        a.run_words(original, inputs.clone());
        let mut b = start();
        for word in &inputs {
            // Keep positions of extended values the same on both sides.
            if word.ty == Type::F80 {
                b.wide(a.extended(*word));
            }
        }
        let arguments: Vec<_> = kept.iter().map(|&k| inputs[k]).collect();
        let ran = run::Run::new(program, graph, &mut b).start(code, &arguments);
        let before = entered.len();
        entered.extend(ran.entered);
        report.runs += 1;
        report.events += a.trace.len().min(b.trace.len());
        if let Err(run::Stop::Unknown(why)) = ran.end {
            return Verdict::NotRunnable(why);
        }
        // A linked call passes only what the callee reads.
        let mut expected = a.trace;
        for &(at, target) in &ran.linked {
            if let Some(Event::Call(t, words)) = expected.get_mut(at)
                && *t == u64::from(target)
            {
                let used = &graph.functions[&target].used_inputs;
                *words = used.iter().filter_map(|&k| words.get(k).copied()).collect();
            }
        }
        let show = |t: &[Event], at| {
            let mut s = format!("{:x?}", t.get(at));
            s.truncate(300);
            s
        };
        if let Err(run::Stop::Panic(why)) = ran.end
            && expected.len() > b.trace.len()
        {
            return Verdict::Different(format!("input {n}: the text panics: {why}"));
        }
        if let Some(at) = differs(&expected, &b.trace) {
            return Verdict::Different(format!(
                "input {n}, event {at}: lifted {} / text {}",
                show(&expected, at),
                show(&b.trace, at)
            ));
        }
        let ended = |t: &[Event]| {
            matches!(
                t.last(),
                Some(Event::Return(_) | Event::Frame | Event::Target(_) | Event::Divide)
            )
        };
        finished |= ended(&expected) && ended(&b.trace);
        stale = if entered.len() > before { 0 } else { stale + 1 };
        if entered.len() == code.blocks || n + 1 >= FEWEST && stale >= STALE {
            if n + 1 >= FEWEST {
                break;
            }
        }
    }
    report.blocks.insert(id, (code.blocks, entered.len()));
    if finished {
        Verdict::Equal
    } else {
        Verdict::Unfinished
    }
}
