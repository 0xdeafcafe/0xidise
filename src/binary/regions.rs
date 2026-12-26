//! Say which part of guest memory each access reaches. Counts only: nothing
//! here changes the generated Rust.
use super::calls::switch;
use super::image::Image;
use super::lift::{self, RESULTS};
use crate::ir::{Binary, Block, Cast, Exit, Function, Intrinsic, Op, Type, Value};
use iced_x86::{FlowControl, Instruction, OpKind, Register};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// What is known about a word when it is used as an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Distance from the entry stack pointer, if it is constant.
    Frame(Option<i32>),
    Literal(u32),
    /// A constant image address plus something computed.
    Image,
    /// An untouched input.
    Entry(usize),
    /// A loaded, passed or returned word, plus at most a constant.
    Pointer,
    /// Such a word plus something computed.
    Element,
    Other,
}
use Known::*;

impl Known {
    fn rank(self) -> u8 {
        match self {
            Literal(_) => 0,
            Entry(_) => 1,
            Pointer => 2,
            Element => 3,
            Image => 4,
            Frame(_) => 5,
            Other => 6,
        }
    }

    /// Both can arrive here. Null beside a pointer is still a pointer.
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            _ if self == other => self,
            (Frame(_), Frame(_)) => Frame(None),
            (Literal(_), Literal(_)) | (Entry(_), Entry(_)) => Pointer,
            _ => {
                let high = if self.rank() > other.rank() {
                    self
                } else {
                    other
                };
                match high {
                    Entry(_) => Pointer,
                    Frame(_) => Frame(None),
                    high => high,
                }
            }
        }
    }
}

pub(super) const REGIONS: [&str; 13] = [
    "frame_return_address",
    "frame_saved_register",
    "frame_other",
    "frame_computed",
    "global_written",
    "global_read_only",
    "global_computed",
    "absolute_outside_image",
    "thread_block",
    "object_field",
    "object_element",
    "unknown",
    "wide_lanes",
];

type Slots = BTreeMap<i32, Known>;
type Row = [u32; REGIONS.len()];

#[derive(Default)]
struct Summary {
    /// What each result holds, in terms of the callee's inputs.
    results: Vec<Known>,
}

struct Walk<'a> {
    image: &'a Image<'a>,
    functions: &'a BTreeMap<u32, Function>,
    done: &'a BTreeMap<u32, Summary>,
    row: Row,
    counting: bool,
    /// States reaching the back edge of each enclosing loop.
    back: Vec<Option<(Vec<Known>, Slots)>>,
    returns: Option<Vec<Known>>,
    /// The last solution for each loop body.
    solved: BTreeMap<*const Block, (Vec<Known>, Slots)>,
}

fn meet(a: &mut Slots, b: &Slots) {
    a.retain(|at, v| {
        b.get(at).is_some_and(|w| {
            *v = v.merge(*w);
            true
        })
    });
}

fn value(v: Value, known: &[Known]) -> Known {
    match v {
        Value::Slot(i) => known[i],
        Value::Literal(_, n) => Literal(n as u32),
    }
}

impl Walk<'_> {
    fn data(&self, at: u32) -> bool {
        self.image.span(at).is_some_and(|s| !s.code)
    }

    fn add(&self, a: Known, b: Known, subtract: bool) -> Known {
        let far = |n: u32| self.data(n);
        match (a, b) {
            (Literal(a), Literal(b)) if subtract => Literal(a.wrapping_sub(b)),
            (Literal(a), Literal(b)) => Literal(a.wrapping_add(b)),
            (Frame(at), Literal(n)) if subtract => Frame(at.map(|at| at.wrapping_sub(n as i32))),
            (Frame(at), Literal(n)) => Frame(at.map(|at| at.wrapping_add(n as i32))),
            (Literal(_), Frame(_)) if !subtract => self.add(b, a, false),
            (Frame(_), Frame(_)) if subtract => Other,
            (Frame(_), _) => Frame(None),
            (_, Frame(_)) if !subtract => Frame(None),
            (Image, _) => Image,
            (_, Image) if !subtract => Image,
            (Literal(n), _) if far(n) => Image,
            (_, Literal(n)) if !subtract && far(n) => Image,
            (Entry(_) | Pointer, Literal(_)) => Pointer,
            (Element, Literal(_)) => Element,
            (Literal(_), Entry(_) | Pointer | Element) if !subtract => self.add(b, a, false),
            (Entry(_) | Pointer | Element, _) => Element,
            (_, Entry(_) | Pointer | Element) if !subtract => Element,
            _ => Other,
        }
    }

    fn access(&mut self, at: Known, stored: Option<Known>, wide: bool) {
        if !self.counting {
            return;
        }
        let region = match at {
            Frame(Some(_)) => match stored {
                Some(Literal(n)) if self.image.span(n).is_some_and(|s| s.code) => 0,
                Some(Entry(_)) => 1,
                _ => 2,
            },
            Frame(None) => 3,
            Literal(n) => match self.image.span(n) {
                Some(s) if s.writable && !s.code => 4,
                Some(_) => 5,
                None => 7,
            },
            Image => 6,
            Entry(40 | 41) => 8,
            Entry(_) | Pointer => 9,
            Element => 10,
            Other => 11,
        };
        self.row[region] += 1;
        self.row[12] += u32::from(wide);
    }

    fn op(&mut self, op: Op, known: &mut Vec<Known>, slots: &mut Slots) {
        let get = |v| value(v, known);
        let store = |slots: &mut Slots, at: Known, bytes: i32, v: Known| {
            if let Frame(Some(at)) = at {
                for n in at - 3..at + bytes {
                    slots.remove(&n);
                }
                if bytes == 4 {
                    slots.insert(at, v);
                }
            }
        };
        let result = match op {
            Op::Store { address, value } => {
                let (at, v) = (get(address), get(value));
                let bytes = match value {
                    Value::Slot(_) => 4,
                    Value::Literal(ty, _) => ty.bits() as i32 / 8,
                };
                self.access(at, Some(v), false);
                store(slots, at, bytes, v);
                return;
            }
            Op::Wide {
                address,
                lane,
                store: written,
                ..
            } => {
                let at = self.add(get(address), Literal(4 * u32::from(lane)), false);
                let v = written.map(get);
                self.access(at, v, true);
                if let Some(v) = v {
                    store(slots, at, 4, v);
                    return;
                }
                Pointer
            }
            Op::Load { address, ty } => {
                let at = get(address);
                self.access(at, None, false);
                match at {
                    _ if ty != Type::U32 => Other,
                    Frame(Some(at)) => slots.get(&at).copied().unwrap_or(Pointer),
                    _ => Pointer,
                }
            }
            // One locked access. The new word depends on the old one.
            Op::Intrinsic(Intrinsic::Atomic(..), values) => {
                let at = get(values[0]);
                self.access(at, None, false);
                store(slots, at, 4, Other);
                Other
            }
            Op::CheckFrame { .. } | Op::CheckTarget { .. } | Op::StoreFence => return,
            Op::Binary(Binary::Add, a, b) => self.add(get(a), get(b), false),
            Op::Binary(Binary::Sub, a, b) => self.add(get(a), get(b), true),
            Op::Binary(Binary::And, a, b) => match (get(a), get(b)) {
                (Frame(_), Literal(_)) | (Literal(_), Frame(_)) => Frame(None),
                (Literal(a), Literal(b)) => Literal(a & b),
                _ => Other,
            },
            Op::Select { yes, no, .. } => get(yes).merge(get(no)),
            Op::Cast(Cast::ZeroExtend | Cast::Truncate, v, Type::U32) => match get(v) {
                Literal(n) => Literal(n),
                _ => Other,
            },
            _ => Other,
        };
        known.push(result);
    }

    /// Follow one path to its end. Returns the words a join arm yields.
    fn block(
        &mut self,
        mut b: &Block,
        known: &mut Vec<Known>,
        slots: &mut Slots,
    ) -> Option<Vec<Known>> {
        loop {
            for &op in &b.ops {
                self.op(op, known, slots);
            }
            let list = |values: &[Value]| values.iter().map(|&v| value(v, known)).collect();
            match &b.exit {
                Exit::Join { yes, no, next, .. } => {
                    let mut results = [&**yes, &**no].map(|arm| {
                        let (mut known, mut slots) = (known.clone(), slots.clone());
                        let values = self.block(arm, &mut known, &mut slots);
                        (values.expect("join arms yield"), slots)
                    });
                    let [(yes, left), (no, right)] = &mut results;
                    meet(left, right);
                    *slots = std::mem::take(left);
                    known.extend(yes.iter().zip(no).map(|(a, b)| a.merge(*b)));
                    b = next;
                }
                Exit::Branch { yes, no, .. } => {
                    self.block(yes, &mut known.clone(), &mut slots.clone());
                    b = no;
                }
                Exit::Yield(values) => return Some(list(values)),
                Exit::Continue(values) => {
                    let values: Vec<Known> = list(values);
                    let back = self.back.last_mut().expect("inside a loop");
                    match back {
                        Some((v, s)) => {
                            for (a, b) in v.iter_mut().zip(values) {
                                *a = a.merge(b);
                            }
                            meet(s, slots);
                        }
                        None => *back = Some((values, slots.clone())),
                    }
                    return None;
                }
                Exit::Loop { initial, body } => {
                    let start: Vec<Known> = list(initial);
                    known.extend(start);
                    let key: *const Block = &**body;
                    // An enclosing loop comes here again with facts that are
                    // only ever weaker. Resume from the last answer, or each
                    // level of nesting multiplies the work.
                    let mut stable = false;
                    if let Some((old, kept)) = self.solved.get(&key) {
                        for (a, b) in known.iter_mut().zip(old) {
                            *a = a.merge(*b);
                        }
                        meet(slots, kept);
                        stable = known == old && slots == kept;
                    }
                    let counting = std::mem::take(&mut self.counting);
                    let base = known.len() - initial.len();
                    while !(stable && counting) {
                        self.back.push(None);
                        self.block(body, &mut known.clone(), &mut slots.clone());
                        let before = (known.clone(), slots.clone());
                        if let Some((values, back)) = self.back.pop().unwrap() {
                            for (a, b) in known[base..].iter_mut().zip(values) {
                                *a = a.merge(b);
                            }
                            meet(slots, &back);
                        }
                        stable = (&*known, &*slots) == (&before.0, &before.1);
                        // This pass already reported everything that leaves.
                        if stable && !counting {
                            break;
                        }
                    }
                    self.solved.insert(key, (known.clone(), slots.clone()));
                    self.counting = counting;
                    if counting {
                        self.back.push(None);
                        self.block(body, known, slots);
                        self.back.pop();
                    }
                    return None;
                }
                Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                    self.leave(vec![value(*v, known)]);
                    return None;
                }
                Exit::ReturnMany { values, .. } => {
                    self.leave(list(values));
                    return None;
                }
                Exit::TailCall { .. } => {
                    self.leave(vec![Pointer]);
                    return None;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                } => {
                    let results = self.call(*target, arguments, 1, known, slots);
                    known.extend(results);
                    b = next;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    let results = self.call(*target, arguments, results.len(), known, slots);
                    known.extend(results);
                    b = next;
                }
            }
        }
    }

    fn leave(&mut self, values: Vec<Known>) {
        match &mut self.returns {
            Some(old) => {
                for (a, b) in old.iter_mut().zip(values) {
                    *a = a.merge(b);
                }
            }
            None => self.returns = Some(values),
        }
    }

    fn call(
        &self,
        target: Value,
        arguments: &[Value],
        count: usize,
        known: &[Known],
        slots: &mut Slots,
    ) -> Vec<Known> {
        let argument = |i: usize| arguments.get(i).map_or(Pointer, |&v| value(v, known));
        if let Frame(Some(sp)) = argument(4) {
            // The callee owns everything below its entry stack pointer.
            slots.retain(|&at, _| at >= sp);
        }
        if let Value::Literal(_, id) = target
            && let Some(f) = self.functions.get(&(id as u32))
            && f.inputs.len() == arguments.len()
            && let Some(summary) = self.done.get(&(id as u32))
        {
            return (0..count)
                .map(|n| match summary.results.get(n) {
                    Some(&Entry(i)) => argument(i),
                    Some(&Literal(n)) => Literal(n),
                    _ => Pointer,
                })
                .collect();
        }
        // A host call returns all seven registers. Calling conventions keep
        // the last four, and later stack checks verify the frame.
        (0..count)
            .map(|n| {
                if count == RESULTS.len() && n >= 3 {
                    argument(RESULTS[n])
                } else {
                    Pointer
                }
            })
            .collect()
    }
}

/// Direct callees that are in the batch. Host calls to them keep another arity.
fn callees(b: &Block, functions: &BTreeMap<u32, Function>, out: &mut Vec<u32>) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { next, .. } => work.push(next),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call {
                target,
                arguments,
                next,
            }
            | Exit::CallMany {
                target,
                arguments,
                next,
                ..
            } => {
                if let Value::Literal(_, id) = target
                    && let Some(f) = functions.get(&(*id as u32))
                    && f.inputs.len() == arguments.len()
                {
                    out.push(*id as u32);
                }
                work.push(next);
            }
            _ => {}
        }
    }
}

/// Every function after the ones it calls. A back edge is left unresolved.
pub(super) fn callee_first(functions: &BTreeMap<u32, Function>) -> Vec<u32> {
    let (mut seen, mut order) = (BTreeSet::new(), Vec::new());
    for &root in functions.keys() {
        let mut work = vec![(root, false)];
        while let Some((id, ready)) = work.pop() {
            if ready {
                order.push(id);
            } else if seen.insert(id) {
                work.push((id, true));
                let mut next = Vec::new();
                callees(&functions[&id].body, functions, &mut next);
                work.extend(next.into_iter().map(|id| (id, false)));
            }
        }
    }
    order
}

/// How instructions refer to one run of overlapping image bytes.
#[derive(Default)]
struct Global {
    size: u32,
    direct: usize,
    computed: usize,
    taken: usize,
    outside: usize,
}

#[derive(Default)]
pub struct Regions {
    functions: BTreeMap<u32, Row>,
    globals: BTreeMap<u32, Global>,
}

pub(super) fn measure(
    image: &Image<'_>,
    functions: &BTreeMap<u32, Function>,
    skipped: &BTreeMap<u32, &'static str>,
    code: &BTreeMap<u32, Instruction>,
) -> Regions {
    let mut done = BTreeMap::new();
    let mut result = Regions::default();
    for id in callee_first(functions) {
        let f = &functions[&id];
        let mut walk = Walk {
            image,
            functions,
            done: &done,
            row: Row::default(),
            counting: true,
            back: Vec::new(),
            returns: None,
            solved: BTreeMap::new(),
        };
        let mut known: Vec<_> = (0..f.inputs.len()).map(Entry).collect();
        known[4] = Frame(Some(0));
        walk.block(&f.body, &mut known, &mut Slots::new());
        result.functions.insert(id, walk.row);
        let results = walk.returns.unwrap_or_default();
        done.insert(id, Summary { results });
    }
    result.globals = globals(image, functions, skipped, code);
    result
}

pub(super) fn reach(
    image: &Image<'_>,
    code: &BTreeMap<u32, Instruction>,
    roots: Vec<u32>,
) -> BTreeSet<u32> {
    let mut seen = BTreeSet::new();
    let mut work = roots;
    while let Some(pc) = work.pop() {
        let Some(i) = code.get(&pc) else { continue };
        if !seen.insert(pc) {
            continue;
        }
        let mut budget = 65536;
        if let Some(table) = switch::table(image, i, &mut budget) {
            work.extend(table.cases);
        }
        if lift::direct_branch(i) {
            work.push(i.near_branch32());
        }
        if !matches!(
            i.flow_control(),
            FlowControl::Return
                | FlowControl::UnconditionalBranch
                | FlowControl::IndirectBranch
                | FlowControl::Exception
        ) {
            work.push(i.next_ip32());
        }
    }
    seen
}

fn globals(
    image: &Image<'_>,
    functions: &BTreeMap<u32, Function>,
    skipped: &BTreeMap<u32, &'static str>,
    code: &BTreeMap<u32, Instruction>,
) -> BTreeMap<u32, Global> {
    let exported = reach(image, code, functions.keys().copied().collect());
    let refused = reach(image, code, skipped.keys().copied().collect());
    let writable = |at: u32| image.span(at).is_some_and(|s| s.writable && !s.code);
    let (mut direct, mut computed, mut taken) = (Vec::new(), Vec::new(), Vec::new());
    for (&pc, i) in code {
        for n in 0..i.op_count() {
            match i.op_kind(n) {
                OpKind::Memory if writable(i.memory_displacement32()) => {
                    let at = i.memory_displacement32();
                    let fixed = i.memory_base() == Register::None
                        && i.memory_index() == Register::None
                        && !i.has_segment_prefix();
                    if fixed && i.mnemonic() != iced_x86::Mnemonic::Lea {
                        let size = i.memory_size().size().max(1) as u32;
                        let inside = exported.contains(&pc) && !refused.contains(&pc);
                        direct.push((at, size, inside));
                    } else {
                        computed.push(at);
                    }
                }
                OpKind::Immediate32 if writable(i.immediate32()) => taken.push(i.immediate32()),
                _ => {}
            }
        }
    }
    // A pointer stored in initialised data also exposes the address.
    for s in &image.sections {
        if !s.code {
            let words = s.bytes.as_chunks::<4>().0;
            let words = words.iter().map(|w| u32::from_le_bytes(*w));
            taken.extend(words.filter(|&at| writable(at)));
        }
    }
    direct.sort_unstable();
    let mut out = BTreeMap::<u32, Global>::new();
    for (at, size, inside) in direct {
        let base = match out.last_key_value() {
            Some((&base, g)) if at < base + g.size => base,
            _ => at,
        };
        let g = out.entry(base).or_default();
        g.size = g.size.max(at - base + size);
        g.direct += 1;
        g.outside += usize::from(!inside);
    }
    for (list, field) in [(computed, false), (taken, true)] {
        for at in list {
            if let Some((&base, g)) = out.range_mut(..=at).next_back()
                && at < base + g.size
            {
                *if field { &mut g.taken } else { &mut g.computed } += 1;
            } else {
                // Referenced only this way. Its extent is unknown.
                let g = out.entry(at).or_default();
                g.size = 1;
                *if field { &mut g.taken } else { &mut g.computed } += 1;
            }
        }
    }
    out
}

impl Regions {
    pub fn function_report(&self, graph: &crate::ir::LinkedGraph) -> String {
        let mut out = format!("entry\t{}\thost\n", REGIONS.join("\t"));
        for (id, row) in &self.functions {
            write!(out, "{id:08x}").unwrap();
            for n in row {
                write!(out, "\t{n}").unwrap();
            }
            let f = &graph.functions[id];
            let host = if f.calls_word_host {
                "WordHost"
            } else if f.calls_host {
                "Host"
            } else if f.reads_memory || f.writes_memory {
                "Memory"
            } else {
                "none"
            };
            writeln!(out, "\t{host}").unwrap();
        }
        out
    }

    pub fn global_report(&self) -> String {
        let mut out = String::from("address\tbytes\tdirect\tcomputed\ttaken\trefused\tstatus\n");
        for (at, g) in &self.globals {
            let status = if g.taken != 0 {
                "address taken"
            } else if g.computed != 0 {
                "computed access"
            } else if g.outside != 0 {
                "refused function"
            } else {
                "ownable"
            };
            writeln!(
                out,
                "{at:08x}\t{}\t{}\t{}\t{}\t{}\t{status}",
                g.size, g.direct, g.computed, g.taken, g.outside
            )
            .unwrap();
        }
        out
    }
}
