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
mod dead;
mod run;
use super::calls::replay::{Event, Links, Machine, Word, World, differs, mix, word};
use super::calls::trail::{self, Change, Leaf, Trail};
use super::image::Image;
use super::original::model::Processor;
use super::original::{Finished, Run, Stop, cleanup};
use crate::ir::{Extended, Function, LinkedGraph, Type};
use code::Program;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;
use std::rc::Rc;

/// Entry stack pointer, as in the other replays.
const ESP: u32 = 0x7000_0000;
/// Made-up inputs for each function. Changed copies of them go further.
const FEWEST: u64 = 12;
/// Go on with them until this many more reach nothing new, up to a limit.
const STALE: u64 = 32;
const PLAIN: u64 = 256;
/// Most runs of the lifted function, and most operations in all of them. Both
/// grow with the number of blocks.
const MOST: usize = 3000;
const EFFORT: usize = 8_000_000;
const PER_BLOCK: usize = 40_000;
/// Operations with real callees, on both sides together.
const LINKED: usize = 4_000_000;
/// Searches for the other side of one test.
const TRIES: usize = 6;
/// Attempts to get back to a test that a new input no longer reaches, and the
/// longest way there to follow.
const REPAIRS: usize = 4;
const WAY: usize = 400;
/// Room for functions that clear or copy a large fixed area.
const LONG: usize = 25;
/// Inputs of each function to run from the machine code.
const ORIGINALS: usize = 60;
/// Instructions of one such run.
const FUEL: u64 = 5_000_000;
/// Room for the lifted function there, whose callees count too.
const ROOM: usize = 10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Same trace on every input, and some input ran to its end.
    Equal,
    Different(String),
    /// Same trace as far as it went, but no input ran to its end.
    Unfinished,
    /// Same trace as far as it went, and the machine code never returns.
    Endless,
    NotRunnable(String),
}

#[derive(Default)]
pub struct Report {
    pub verdicts: BTreeMap<u32, Verdict>,
    /// Blocks of each function's text, and how many some input entered.
    pub blocks: BTreeMap<u32, (usize, usize)>,
    /// Blocks that no input can enter, because of the tests around them.
    pub dead: BTreeMap<u32, usize>,
    /// Runs of each function with real callees, and how many came to an end.
    pub linked: BTreeMap<u32, (usize, usize)>,
    pub machine: BTreeMap<u32, Original>,
    pub runs: usize,
    pub events: usize,
}

impl Report {
    /// Checked, equal, different, unfinished, not runnable and endless.
    pub fn counts(&self, only: Option<&BTreeSet<u32>>) -> [usize; 6] {
        let mut n = [0; 6];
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
                Verdict::Endless => 5,
            }] += 1;
        }
        n
    }

    /// One row per function that ran from its machine code.
    pub fn machine_tsv(&self) -> String {
        let mut out = String::from("entry\tverdict\tequal\tlanes\tundecided\tlost\tdetail\n");
        for (id, m) in &self.machine {
            let verdict = match (&m.different, m.equal) {
                (Some(_), _) if m.only_lanes => "lanes",
                (Some(_), _) => "different",
                (None, 0) => "undecided",
                _ => "equal",
            };
            let reasons: Vec<_> = m
                .undecided
                .iter()
                .map(|(why, n)| format!("{n} {why}"))
                .collect();
            let detail = m.different.clone().unwrap_or_else(|| reasons.join(", "));
            let undecided: usize = m.undecided.values().sum();
            writeln!(
                out,
                "{id:08x}\t{verdict}\t{}\t{}\t{undecided}\t{}\t{detail}",
                m.equal,
                m.lanes,
                m.lost
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .join(" ")
            )
            .unwrap();
        }
        out
    }

    pub fn tsv(&self) -> String {
        let mut out =
            String::from("entry\tverdict\tblocks\tentered\tdead\tlinked\tended\tdetail\n");
        for (id, v) in &self.verdicts {
            let (all, entered) = self.blocks.get(id).copied().unwrap_or_default();
            let dead = self.dead.get(id).copied().unwrap_or_default();
            let (linked, ended) = self.linked.get(id).copied().unwrap_or_default();
            let (name, detail) = match v {
                Verdict::Equal => ("equal", ""),
                Verdict::Different(s) => ("different", s.as_str()),
                Verdict::Unfinished => ("unfinished", ""),
                Verdict::Endless => ("endless", ""),
                Verdict::NotRunnable(s) => ("not-runnable", s.as_str()),
            };
            writeln!(
                out,
                "{id:08x}\t{name}\t{all}\t{entered}\t{dead}\t{linked}\t{ended}\t{detail}"
            )
            .unwrap();
        }
        out
    }
}

/// What to replay, and what to compare besides the text.
#[derive(Clone, Debug, Default)]
pub struct Choice {
    /// Only these functions.
    pub only: Option<BTreeSet<u32>>,
    /// Run each input again with the real bodies of exported callees.
    pub callees: bool,
    /// Compare the lifted function with the machine code too.
    pub machine_code: bool,
}

/// How runs of the machine code compared with the lifted function.
#[derive(Clone, Debug, Default)]
pub struct Original {
    pub equal: usize,
    /// The first difference.
    pub different: Option<String>,
    /// Registers the machine code changed that the lifted function does not
    /// return. Harmless only if no caller reads them.
    pub lost: BTreeSet<String>,
    /// Runs where only vector lanes came back different.
    pub lanes: usize,
    /// Whether `different` is about lanes alone.
    pub only_lanes: bool,
    /// Runs that say nothing, by reason.
    pub undecided: BTreeMap<String, usize>,
}

/// The first difference of one run.
enum Apart {
    /// Only vector lanes that the function returns.
    Lanes(String),
    Other(String),
}

/// Compare every function that `dir` holds with its lifted form.
pub(super) fn replay(
    bytes: &[u8],
    dir: &Path,
    graph: &LinkedGraph,
    lifted: &World,
    choice: &Choice,
) -> Result<Report, String> {
    let program = Program::load(dir, graph)?;
    let image = Image::parse(bytes)?;
    let byte = |at: u32| {
        let s = image.section(at)?;
        s.bytes.get((at - s.base) as usize).copied()
    };
    let fixed = fixed(&image);
    let ids = graph.functions.keys().copied();
    let ids: Vec<_> = ids
        .filter(|id| choice.only.as_ref().is_none_or(|only| only.contains(id)))
        .collect();
    let links = choice.callees.then(|| Links {
        functions: &lifted.functions,
        targets: (graph.functions.iter())
            .map(|(&id, f)| (id, f.linked_targets.iter().copied().collect()))
            .collect(),
    });
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let mut report = Report::default();
    std::thread::scope(|scope| {
        let work = || {
            let mut part = Report::default();
            while let Some(&id) = ids.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                let v = match lifted.functions.get(&id) {
                    Some(original) => match program.entry(id) {
                        Ok(code) => {
                            let mut bench = Bench {
                                id,
                                original,
                                code,
                                graph,
                                program: &program,
                                image: &byte,
                                fixed: &fixed,
                                links: links.as_ref(),
                                machine: choice.machine_code.then_some(lifted),
                                world: World::default(),
                                room: 1,
                                volatile: false,
                                palette: super::oracle::constants(&original.body),
                            };
                            compare(&mut bench, &mut part)
                        }
                        Err(why) => Verdict::NotRunnable(why),
                    },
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
            report.linked.extend(part.linked);
            report.dead.extend(part.dead);
            report.machine.extend(part.machine);
            report.runs += part.runs;
            report.events += part.events;
        }
    });
    Ok(report)
}

/// One set of inputs: made-up ones, with some of them changed on purpose.
#[derive(Clone, Default)]
struct Case {
    n: u64,
    change: Change,
    /// The side of a test this case is meant to reach.
    goal: Option<Side>,
    /// The sides on the way there, up to the goal.
    path: Rc<[Side]>,
    /// Attempts so far to get back on that way.
    repairs: usize,
}

/// A test, by its block and place there, and how it came out.
type Side = ((usize, usize), bool);

/// Memory that holds code or constants. An input cannot change it.
fn fixed(image: &Image) -> Vec<Range<u32>> {
    let kept = image.sections.iter().filter(|s| s.code || !s.writable);
    kept.map(|s| s.base..s.base.saturating_add(s.bytes.len() as u32))
        .collect()
}

/// Register and lane of a name such as `xmm3_1`.
fn lane(name: &str) -> Option<(usize, usize)> {
    let (n, lane) = name.strip_prefix("xmm")?.split_once('_')?;
    Some((n.parse().ok()?, lane.parse().ok()?))
}

/// One function and what it takes to run both of its forms.
struct Bench<'a> {
    id: u32,
    original: &'a Function,
    code: &'a code::Code,
    graph: &'a LinkedGraph,
    program: &'a Program,
    image: &'a dyn Fn(u32) -> Option<u8>,
    fixed: &'a [Range<u32>],
    links: Option<&'a Links<'a>>,
    /// Every lifted function, to run against the machine code.
    machine: Option<&'a World>,
    world: World,
    /// Times the usual limit on operations.
    room: usize,
    /// Memory may change between any two reads.
    volatile: bool,
    /// Constants of the function, which made-up words lean towards.
    palette: Vec<u32>,
}

impl<'a> Bench<'a> {
    fn start(&'a self, case: &Case, linked: bool) -> Machine<'a> {
        let mut m = Machine::new(mix(case.n ^ u64::from(self.id) << 8), self.image);
        m.world = Some(&self.world);
        m.isolated = true;
        m.fuel *= self.room;
        m.here = self.id;
        m.links = self.links.filter(|_| linked);
        // Pointers and small numbers, with ordinary floats every other time.
        if case.n % 2 == 1 {
            m.palette.clone_from(&self.palette);
        }
        for (leaf, bits) in &case.change {
            if let Leaf::Memory(at, bytes) = *leaf {
                let bytes = bits.to_le_bytes().into_iter().take(bytes as usize);
                let at = (0u32..).map(|k| at.wrapping_add(k));
                m.given.extend(at.zip(bytes));
            }
        }
        m.forced.clone_from(&case.change);
        m
    }

    fn inputs(&self, case: &Case, m: &mut Machine) -> Vec<Word> {
        let inputs = self.original.inputs.iter().enumerate();
        let words = inputs.map(|(k, &(_, ty))| {
            let x = m.seed ^ (k as u64).wrapping_mul(0x1234_5678_9abc_def1);
            let word = match (case.change.get(&Leaf::Input(k)), ty) {
                _ if k == 4 => return Word::new(ty, ESP.into()),
                (Some(&bits), Type::F80) => m.wide(Extended::from_f64(bits)),
                (Some(&bits), _) => Word::new(ty, bits),
                (None, Type::F80 | Type::U64) => m.made_up(ty, x),
                (None, _) if case.n % 2 == 1 => m.made_up(ty, x),
                (None, _) => Word::new(ty, word(x).into()),
            };
            match &mut m.trail {
                Some(trail) => trail.leaf(word, Leaf::Input(k)),
                None => word,
            }
        });
        words.collect()
    }

    fn lifted(&'a self, case: &Case, linked: bool) -> (Machine<'a>, Vec<Word>) {
        let mut m = self.start(case, linked);
        m.trail = (!linked).then(|| {
            let mut trail = Trail::new(self.fixed);
            trail.volatile = self.volatile;
            trail
        });
        let inputs = self.inputs(case, &mut m);
        m.run_words(self.original, inputs.clone());
        (m, inputs)
    }

    /// The lifted function with real callees, as the machine code runs.
    fn real<'b>(&'b self, world: &'b World, case: &Case) -> Machine<'b> {
        let mut m = self.start(case, false);
        m.isolated = false;
        m.processor = Some(Processor::default());
        m.fuel *= ROOM;
        // Nothing changes memory behind the back of the machine code.
        m.forced.clear();
        m.world = Some(world);
        m
    }

    /// Whether a result depends on what a callee did not say it changes.
    fn is_stale(&self, world: &World, case: &Case, result: usize) -> bool {
        let found = [0x5eed_0001, 0x1dea_0f02].map(|stale| {
            let mut m = self.real(world, case);
            m.stale = Some(stale);
            let inputs = self.inputs(case, &mut m);
            Some(m.run_words(self.original, inputs)?.get(result)?.bits)
        });
        found[0] != found[1]
    }

    /// Run the machine code and the lifted function, both with their real
    /// callees. Gives the first difference, or why the run says nothing.
    fn original(
        &self,
        world: &World,
        case: &Case,
        code: &mut Code,
        guessed: &mut Option<String>,
        lost: &mut BTreeSet<String>,
    ) -> Result<Option<Apart>, String> {
        let mut m = self.real(world, case);
        let inputs = self.inputs(case, &mut m);
        let mut registers = [0; 8];
        let mut xmm = [0u128; 8];
        let mut bases = [0; 2];
        let (mut wide, mut flags) = (Vec::new(), None);
        for (k, ((name, ty), word)) in self.original.inputs.iter().zip(&inputs).enumerate() {
            if *ty == Type::F80 {
                // The name counts from the top of the stack.
                wide.push((name.clone(), m.extended(*word)));
                continue;
            }
            let bits = word.bits as u32;
            if name == "return_slot" {
                return Err("runs in the frame of its caller".into());
            } else if k < 8 {
                registers[k] = bits;
            } else if name == "eflags" {
                flags = Some(bits);
            } else if let Some((n, lane)) = lane(name) {
                xmm[n] |= u128::from(bits) << (32 * lane);
            } else if name == "fs_base" {
                bases[0] = bits;
            } else if name == "gs_base" {
                bases[1] = bits;
            } else {
                return Err(format!("takes {name}"));
            }
        }
        let before = self.start(case, false);
        let values = m.run_words(self.original, inputs);
        guessed.clone_from(&m.guessed);
        let Some(values) = values else {
            return Err(match m.trace.last() {
                Some(Event::Frame | Event::Target(_) | Event::Divide) => {
                    "ends in a failed check".into()
                }
                Some(Event::Unmodelled(why)) => why.clone(),
                _ => "never ends".into(),
            });
        };
        let memory = |at: u32| before.byte(at);
        // Code without a lifted form gives what the other side was given.
        let mut answered = 0;
        let mut hook = |target: u32, registers: &mut [u32; 8], _: [u32; 4]| {
            if world.functions.contains_key(&target) {
                return Ok(None);
            }
            let stub = m.stubs.get(answered).ok_or(Stop::Call)?;
            answered += 1;
            if stub.target != target {
                return Err(Stop::Target(target, stub.target));
            }
            registers[..3].copy_from_slice(&stub.answer);
            let said = m.cleanups.get(answered - 1).copied().flatten();
            said.or_else(|| cleanup(target, self.image))
                .map(Some)
                .ok_or(Stop::Call)
        };
        let mut run = Run::new(registers, xmm, bases, &memory, self.image, FUEL);
        run.hook = Some(&mut hook);
        wide.sort_by(|a, b| b.0.cmp(&a.0));
        run.wide(wide.into_iter().map(|w| w.1).collect());
        run.flags(flags.unwrap_or(0));
        let mut visited = BTreeSet::new();
        let end = run.run(self.id, &mut code.decoded, &mut visited);
        code.visited.extend(&visited);
        if let Err(Stop::Target(code, lifted)) = end {
            // The lifted code left at a block that the machine code ran on into.
            if visited.contains(&lifted) {
                return Err("ends in code without a lifted form".into());
            }
            return Ok(Some(Apart::Other(format!(
                "call: code {code:x} / lifted {lifted:x}"
            ))));
        }
        let end = end.map_err(|stop| match stop {
            Stop::Instruction(name) => format!("no {name} here"),
            Stop::Memory => "an access that would fault: misaligned or past the end".into(),
            Stop::Outside => "jumps to an address without code".into(),
            Stop::Call => "calls code whose clean-up is unknown".into(),
            Stop::Limit => "machine code never ends".into(),
            stop => format!("machine code: {stop:?}"),
        })?;
        if answered != m.stubs.len() {
            return Err("ends in code without a lifted form".into());
        }
        let own = world.extra.get(&self.id);
        if end.slack != 0 && !own.is_some_and(|names| names.contains(&"esp")) {
            return Ok(Some(Apart::Other(format!(
                "esp: the code returns {:x} further up",
                end.slack
            ))));
        }
        let returned = |name: &str| own.is_some_and(|names| names.contains(&name));
        let changed = |r: &usize| end.registers[*r] != registers[*r];
        for r in [1, 2, 3, 5, 6, 7].into_iter().filter(changed) {
            let name = super::lift::INPUTS[r];
            if !returned(name) {
                lost.insert(name.into());
            }
        }
        for (n, (new, old)) in end.xmm.iter().zip(xmm).enumerate() {
            for lane in 0..4 {
                let name = format!("xmm{n}_{lane}");
                if ((new ^ old) >> (32 * lane)) as u32 != 0 && !returned(&name) {
                    lost.insert(name);
                }
            }
        }
        let extra = own.into_iter().flatten();
        let names = std::iter::once(&"eax").chain(extra);
        // A wrong lane must not hide a wrong register or wrong memory.
        let mut lanes = None;
        for (n, (name, value)) in names.zip(&values).enumerate() {
            let slot = super::lift::INPUTS
                .iter()
                .position(|n| n == name || (*n, *name) == ("stack", "esp"));
            let found = match (slot, lane(name)) {
                (Some(slot), _) => end.registers[slot],
                (_, Some((n, lane))) => (end.xmm[n] >> (32 * lane)) as u32,
                _ if *name == "st0" || *name == "st1" => {
                    let n = usize::from(*name == "st1");
                    let Some(x) = end.stack.iter().rev().nth(n) else {
                        return Ok(Some(Apart::Other(format!(
                            "{name}: missing in the code{}",
                            parting(&end, &m)
                        ))));
                    };
                    let y = m.extended(*value);
                    if x.to_bytes() != y.to_bytes() {
                        return Ok(Some(Apart::Other(format!(
                            "{name}: code {x:x?} / lifted {y:x?}{}",
                            parting(&end, &m)
                        ))));
                    }
                    continue;
                }
                _ => continue,
            };
            if lanes.is_some() && lane(name).is_some() {
                continue;
            }
            if found != value.bits as u32 {
                let volatile = matches!(*name, "ecx" | "edx") || lane(name).is_some();
                let why = if volatile && self.is_stale(world, case, n) {
                    ", from a register that a callee reached by address changes but does not return"
                } else {
                    ""
                };
                let text = format!(
                    "{name}: code {found:x} / lifted {:x}{why}{}",
                    value.bits,
                    parting(&end, &m)
                );
                if lane(name).is_none() {
                    return Ok(Some(Apart::Other(text)));
                }
                lanes = Some(Apart::Lanes(text));
            }
        }
        // What lies below the return address is dead.
        let dead = ESP - 0x10_0000..ESP + 4;
        let touched: BTreeSet<_> = end.written.keys().chain(m.memory.keys()).copied().collect();
        for at in touched.into_iter().filter(|at| !dead.contains(at)) {
            let found = end
                .written
                .get(&at)
                .copied()
                .unwrap_or_else(|| before.byte(at));
            if found != m.byte(at) {
                return Ok(Some(Apart::Other(format!(
                    "byte at {at:x}: code {found:x} / lifted {:x}{}",
                    m.byte(at),
                    parting(&end, &m)
                ))));
            }
        }
        Ok(lanes)
    }

    /// Run the text like `lifted` ran. Says whether both came to an end, and
    /// how many operations the text took.
    fn text(
        &'a self,
        case: &Case,
        lifted: &Machine,
        inputs: &[Word],
        entered: &mut BTreeSet<usize>,
        until: usize,
    ) -> Result<(bool, usize), Verdict> {
        let mut m = self.start(case, lifted.links.is_some());
        for word in inputs.iter().filter(|w| w.ty == Type::F80) {
            // Keep positions of extended values the same on both sides.
            m.wide(lifted.extended(*word));
        }
        let kept = &self.graph.functions[&self.id].used_inputs;
        let arguments: Vec<_> = kept.iter().map(|&k| inputs[k]).collect();
        let ran = run::Run::new(self.program, self.graph, &mut m, self.room)
            .until(until)
            .start(self.code, &arguments);
        entered.extend(ran.entered.iter().copied());
        let ended = judge(self.graph, &lifted.trace, &m.trace, &ran, case.n)?;
        Ok((ended, m.steps))
    }
}

/// Where two runs that differ first touched different memory. Accesses to the
/// stack are left out, because calls look different there.
fn parting(code: &Finished, lifted: &Machine) -> String {
    let other = |at: &u32| !(ESP - 0x10_0000..ESP + 0x1_0000).contains(at);
    let mut original: Vec<_> = code.touched.iter().filter(|t| other(&t.1)).collect();
    original.dedup_by_key(|t| t.1);
    let mut ours: Vec<_> = (lifted.trace.iter())
        .filter_map(|e| match e {
            Event::Read(at, _) | Event::Write(at, ..) => Some(*at),
            _ => None,
        })
        .filter(other)
        .collect();
    ours.dedup();
    let same = original.iter().zip(&ours).take_while(|(a, b)| a.1 == **b);
    let n = same.count();
    let before = n.checked_sub(1).map_or(0, |n| original[n].0);
    match (original.get(n), ours.get(n)) {
        (None, None) => format!(", same memory, last at {before:x}"),
        (a, b) => format!(
            ", after {before:x} memory {n} is {:x?} / {:x?}",
            a.map(|a| (a.0, a.1)),
            b
        ),
    }
}

/// Decoded instructions of one function and its callees.
#[derive(Default)]
struct Code {
    decoded: BTreeMap<u32, iced_x86::Instruction>,
    visited: BTreeSet<u32>,
}

fn compare(bench: &mut Bench, report: &mut Report) -> Verdict {
    let blocks = bench.code.blocks;
    let mut entered = BTreeSet::new();
    let mut seen = Seen::default();
    let constant = |at: u32| {
        let fixed = bench.fixed.iter().any(|r| r.contains(&at));
        fixed.then(|| (bench.image)(at)).flatten()
    };
    let dead = dead::blocks(bench.code, &constant);
    report.dead.insert(bench.id, dead.len());
    seen.live = blocks - dead.len();
    let mut result = search(bench, report, &mut entered, &mut seen);
    let endless = super::original::is_endless(bench.id, bench.image);
    for room in [1, LONG].into_iter().filter(|_| !endless) {
        if result.is_ok() && !seen.finished {
            (bench.room, bench.volatile) = (room, true);
            result = search(bench, report, &mut entered, &mut seen);
        }
    }
    report.blocks.insert(bench.id, (blocks, entered.len()));
    if let Err(verdict) = result {
        return verdict;
    }
    if let Some(block) = entered.intersection(&dead).next() {
        let why = format!("block {block} ran, but its conditions rule it out");
        return Verdict::NotRunnable(why);
    }
    if let Some(world) = bench.machine.filter(|_| seen.finished) {
        let mut code = Code::default();
        let mut total = Original::default();
        for case in seen.cases.iter().take(ORIGINALS) {
            let mut guessed = None;
            let result = bench.original(world, case, &mut code, &mut guessed, &mut total.lost);
            match (result, guessed) {
                // The guess may be what differs.
                (Ok(Some(_)), Some(name)) => {
                    let why = format!("calls a function that needs {name}");
                    *total.undecided.entry(why).or_default() += 1;
                }
                (Ok(None), _) => total.equal += 1,
                (Ok(Some(Apart::Other(why))), None) => {
                    total.different = Some(format!("input {}: {why}", case.n));
                    total.only_lanes = false;
                    break;
                }
                (Ok(Some(Apart::Lanes(why))), None) => {
                    total.lanes += 1;
                    total.only_lanes = true;
                    let first = || format!("input {}: {why}", case.n);
                    total.different.get_or_insert_with(first);
                }
                (Err(why), _) => *total.undecided.entry(why).or_default() += 1,
            }
        }
        report.machine.insert(bench.id, total);
    } else if bench.machine.is_some() {
        let mut total = Original::default();
        let why = if seen.unreal {
            "ends only after it wrote over constants"
        } else {
            "never ends"
        };
        total.undecided.insert(why.into(), 1);
        report.machine.insert(bench.id, total);
    }
    if bench.links.is_some() {
        let (mut runs, mut ended, mut spent) = (0, 0, 0);
        for case in &seen.cases {
            if spent > LINKED {
                break;
            }
            let (lifted, inputs) = bench.lifted(case, true);
            report.runs += 1;
            runs += 1;
            spent += lifted.steps;
            match bench.text(case, &lifted, &inputs, &mut BTreeSet::new(), 0) {
                Ok((done, steps)) => {
                    ended += usize::from(done);
                    spent += steps;
                }
                Err(Verdict::Different(why)) => {
                    return Verdict::Different(format!("with real callees, {why}"));
                }
                Err(Verdict::NotRunnable(why)) => {
                    return Verdict::NotRunnable(format!("with real callees, {why}"));
                }
                Err(verdict) => return verdict,
            }
        }
        report.linked.insert(bench.id, (runs, ended));
    }
    if seen.finished || seen.unreal {
        Verdict::Equal
    } else if endless {
        Verdict::Endless
    } else {
        Verdict::Unfinished
    }
}

#[derive(Default)]
struct Seen {
    finished: bool,
    /// One came to its end, but only after it wrote over constants.
    unreal: bool,
    /// Blocks worth looking for.
    live: usize,
    /// Cases that did something new.
    cases: Vec<Case>,
}

/// Run made-up inputs, then change them until each test went both ways.
fn search(
    bench: &Bench,
    report: &mut Report,
    entered: &mut BTreeSet<usize>,
    seen: &mut Seen,
) -> Result<(), Verdict> {
    let mut sides = HashSet::new();
    let mut attempts = HashMap::<_, usize>::new();
    let mut queue: Vec<Case> = Vec::new();
    // Rounds of made-up inputs go on while each of them leads somewhere new.
    let (mut most_fresh, mut known, mut stale) = (0, 0, 0);
    let (mut fresh, mut spent, mut runs) = (0, 0, 0);
    let most = MOST.max(4 * bench.code.blocks);
    let effort = EFFORT.max(PER_BLOCK * bench.code.blocks) * bench.room.min(4);
    loop {
        // Plain inputs come first: no search for a deep block may cost
        // the function its ordinary runs.
        let done = entered.len() >= seen.live && seen.finished;
        let plain = fresh < FEWEST || fresh < PLAIN && stale < STALE && !done;
        if !plain && (runs >= most || spent >= effort) {
            break;
        }
        let next = if plain { None } else { queue.pop() };
        let case = match next {
            Some(case) if case.goal.is_some_and(|goal| sides.contains(&goal)) => continue,
            Some(case) => case,
            None if plain || fresh < most_fresh => {
                fresh += 1;
                Case {
                    n: fresh - 1,
                    ..Case::default()
                }
            }
            None if sides.len() > known && entered.len() < seen.live => {
                known = sides.len();
                most_fresh = fresh + FEWEST;
                attempts.clear();
                continue;
            }
            None => break,
        };
        let (mut lifted, inputs) = bench.lifted(&case, false);
        let mut trail = lifted.trail.take().unwrap_or_default();
        // Nothing in the image writes its constants. After such a write a run
        // reaches blocks that no real one can, so it counts only up to there.
        let is_fixed = |at: &u32| bench.fixed.iter().any(|r| r.contains(at));
        let is_unreal = |e: &Event| matches!(e, Event::Write(at, ..) if is_fixed(at));
        let unreal = lifted.trace.iter().position(is_unreal);
        let until = unreal.unwrap_or(usize::MAX);
        trail.tests.retain(|t| t.when <= until);
        // The search has a budget of its own.
        spent += if plain { 0 } else { lifted.steps };
        runs += 1;
        report.runs += 1;
        let before = entered.len();
        // Until one has come to its end, each may be the first.
        let mut new = case.goal.is_none() || !seen.finished && ended(&lifted.trace);
        for t in &trail.tests {
            new |= sides.insert((t.key, t.held));
        }
        if new {
            let (ended, steps) = bench.text(&case, &lifted, &inputs, entered, until)?;
            if unreal.is_some() {
                seen.unreal |= ended;
            } else {
                seen.finished |= ended;
                seen.cases.push(case.clone());
            }
            spent += if plain { 0 } else { steps };
            report.events += lifted.trace.len();
        }
        stale = if entered.len() > before { 0 } else { stale + 1 };
        if entered.len() >= seen.live && seen.finished {
            queue.clear();
            continue;
        }
        // The newest case goes first, so a chain of checks is passed in order.
        // Within one run the last test is the furthest in.
        for (at, t) in trail.tests.iter().enumerate() {
            let goal = (t.key, !t.held);
            if sides.contains(&goal) {
                continue;
            }
            let tries = attempts.entry(goal).or_default();
            if *tries == TRIES {
                continue;
            }
            *tries += 1;
            let (changes, work) = trail::turn(&mut lifted, &trail, at, *tries - 1);
            // Looking for inputs costs about as much as running them.
            spent += work;
            let way: Rc<[Side]> = if at < WAY {
                let before = trail.tests[..at].iter().map(|t| (t.key, t.held));
                before.chain([goal]).collect()
            } else {
                Rc::default()
            };
            for change in changes.into_iter().rev() {
                let mut all = case.change.clone();
                all.extend(change);
                queue.push(Case {
                    n: case.n,
                    change: all,
                    goal: Some(goal),
                    path: way.clone(),
                    repairs: 0,
                });
            }
        }
        // The change can turn an earlier test too, say because an address now
        // leads elsewhere. Turn the first of those back.
        let Some(goal) = case.goal.filter(|goal| !sides.contains(goal)) else {
            continue;
        };
        let ran = trail.tests.iter().map(|t| (t.key, t.held));
        let left = case.path.iter().zip(ran).position(|(&was, is)| was != is);
        if let Some(at) = left
            && case.repairs < REPAIRS
            && case.path[at].0 == trail.tests[at].key
        {
            let (changes, work) = trail::turn(&mut lifted, &trail, at, 0);
            spent += work;
            for change in changes.into_iter().rev() {
                let mut all = case.change.clone();
                all.extend(change);
                queue.push(Case {
                    n: case.n,
                    change: all,
                    goal: Some(goal),
                    path: case.path.clone(),
                    repairs: case.repairs + 1,
                });
            }
        }
    }
    Ok(())
}

/// Whether a run came to its end.
fn ended(t: &[Event]) -> bool {
    matches!(
        t.last(),
        Some(Event::Return(_) | Event::Frame | Event::Target(_) | Event::Divide)
    )
}

/// Whether both runs came to an end, if they agree.
fn judge(
    graph: &LinkedGraph,
    lifted: &[Event],
    text: &[Event],
    ran: &run::Ran,
    n: u64,
) -> Result<bool, Verdict> {
    if let Err(run::Stop::Unknown(why)) = &ran.end {
        return Err(Verdict::NotRunnable(why.clone()));
    }
    // A linked call passes only what the callee reads.
    let mut expected = lifted.to_vec();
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
    if let Err(run::Stop::Panic(why)) = &ran.end
        && expected.len() > text.len()
    {
        return Err(Verdict::Different(format!(
            "input {n}: the text panics: {why}"
        )));
    }
    if let Some(at) = differs(&expected, text) {
        return Err(Verdict::Different(format!(
            "input {n}, event {at}: lifted {} / text {}",
            show(&expected, at),
            show(text, at)
        )));
    }
    Ok(ended(&expected) && ended(text))
}
