//! Say which part of guest memory each access reaches. Counts only: nothing
//! here changes the generated Rust.
use super::calls::switch;
use super::discover::Discovery;
use super::image::Image;
use super::lift::{self, RESULTS};
use crate::ir::{Binary, Block, Cast, Exit, Function, Intrinsic, Op, Type, Value, infer};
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

/// One counted access, before simplification.
struct Site {
    region: u8,
    store: bool,
    width: u32,
    /// From the entry stack pointer, or a global's address.
    offset: Option<i64>,
    instruction: Option<u32>,
}

#[derive(Default)]
struct Summary {
    /// What each result holds, in terms of the callee's inputs.
    results: Vec<Known>,
    arguments: Arguments,
}

struct Walk<'a> {
    image: &'a Image<'a>,
    functions: &'a BTreeMap<u32, Function>,
    done: &'a BTreeMap<u32, Summary>,
    row: Row,
    counting: bool,
    sites: Option<Vec<Site>>,
    arguments: Arguments,
    /// Types of the slots in scope. Siblings overwrite each other's tail.
    types: Vec<Type>,
    /// Types a join arm just yielded.
    yielded: Vec<Type>,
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

/// May point at the arguments of this function.
fn above(at: Known) -> bool {
    matches!(at, Frame(None)) || matches!(at, Frame(Some(at)) if at >= 4)
}

fn value(v: Value, known: &[Known]) -> Known {
    match v {
        Value::Slot(i) => known[i],
        Value::Literal(_, n) => Literal(n as u32),
    }
}

impl Walk<'_> {
    fn kinds(&self, values: &[Value]) -> Vec<Type> {
        let kind = |&v: &Value| match v {
            Value::Slot(i) => self.types[i],
            Value::Literal(ty, _) => ty,
        };
        values.iter().map(kind).collect()
    }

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

    fn access(&mut self, at: Known, stored: Option<Known>, width: u32, wide: bool) {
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
        match at {
            Frame(Some(at)) if stored.is_none() && at + width as i32 > 4 => {
                self.arguments.reads.insert((at, width));
            }
            Frame(None) if stored.is_none() => self.arguments.open = true,
            _ => {}
        }
        // Whoever finds this pointer can read through it.
        self.arguments.open |= matches!(stored, Some(at) if above(at));
        if let Some(sites) = &mut self.sites {
            sites.push(Site {
                region: region as u8,
                store: stored.is_some(),
                width,
                offset: match at {
                    Frame(at) => at.map(i64::from),
                    Literal(n) => Some(n.into()),
                    _ => None,
                },
                instruction: None,
            });
        }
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
                    Value::Slot(i) => self.types[i].bits() as i32 / 8,
                    Value::Literal(ty, _) => ty.bits() as i32 / 8,
                };
                self.access(at, Some(v), bytes as u32, false);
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
                self.access(at, v, 4, true);
                if let Some(v) = v {
                    store(slots, at, 4, v);
                    return;
                }
                Pointer
            }
            Op::Load { address, ty } => {
                let at = get(address);
                self.access(at, None, ty.bits() / 8, false);
                match at {
                    _ if ty != Type::U32 => Other,
                    Frame(Some(at)) => slots.get(&at).copied().unwrap_or(Pointer),
                    _ => Pointer,
                }
            }
            // One locked access. The new word depends on the old one.
            Op::Intrinsic(Intrinsic::Atomic(_, ty), values) => {
                let at = get(values[0]);
                self.access(at, Some(Other), ty.bits() / 8, false);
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
        self.types.truncate(known.len());
        let ty = infer(op, &self.types).ok().flatten();
        self.types.push(ty.unwrap_or(Type::U32));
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
                    self.types.truncate(known.len());
                    self.types.extend(&self.yielded);
                    known.extend(yes.iter().zip(no).map(|(a, b)| a.merge(*b)));
                    b = next;
                }
                Exit::Branch { yes, no, .. } => {
                    self.block(yes, &mut known.clone(), &mut slots.clone());
                    b = no;
                }
                Exit::Yield(values) => {
                    self.yielded = self.kinds(values);
                    return Some(list(values));
                }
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
                    let kinds = self.kinds(initial);
                    self.types.truncate(known.len());
                    self.types.extend(kinds);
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
                    self.types.truncate(known.len());
                    self.types.push(Type::U32);
                    known.extend(results);
                    b = next;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    self.types.truncate(known.len());
                    self.types.extend(results);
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
        &mut self,
        target: Value,
        arguments: &[Value],
        count: usize,
        known: &[Known],
        slots: &mut Slots,
    ) -> Vec<Known> {
        let argument = |i: usize| arguments.get(i).map_or(Pointer, |&v| value(v, known));
        if self.counting {
            // An argument slot of a host call can hold any register.
            let others = (0..arguments.len()).filter(|&i| i != 4 && i != 13);
            self.arguments.open |= others.map(argument).any(above);
        }
        if let Frame(Some(sp)) = argument(4) {
            // The callee owns everything below its entry stack pointer.
            slots.retain(|&at, _| at >= sp);
        }
        if let Value::Literal(_, id) = target
            && let Some(f) = self.functions.get(&(id as u32))
            && f.inputs.len() == arguments.len()
            && let Some(summary) = self.done.get(&(id as u32))
        {
            if self.counting {
                match argument(4) {
                    Frame(Some(sp)) => {
                        let reads = summary.arguments.reads.iter();
                        let mine = reads.map(|&(at, width)| (at.wrapping_add(sp), width));
                        let mine = mine.filter(|&(at, width)| at.wrapping_add(width as i32) > 4);
                        self.arguments.reads.extend(mine);
                        self.arguments.open |= summary.arguments.open && sp >= 0;
                    }
                    _ => self.arguments.open = true,
                }
            }
            return (0..count)
                .map(|n| match summary.results.get(n) {
                    Some(&Entry(i)) => argument(i),
                    Some(&Literal(n)) => Literal(n),
                    _ => Pointer,
                })
                .collect();
        }
        // Only a jump leaves our own arguments in place for the target.
        if self.counting {
            self.arguments.open |= !matches!(argument(4), Frame(Some(sp)) if sp < 0);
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
pub(super) fn callees(b: &Block, functions: &BTreeMap<u32, Function>, out: &mut Vec<u32>) {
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

/// Whether a body calls or jumps to code outside the batch.
pub(super) fn leaves(b: &Block, functions: &BTreeMap<u32, Function>) -> bool {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { next, .. } => work.push(next),
            Exit::CallMany {
                target,
                arguments,
                next,
                ..
            } => {
                let linked = matches!(target, Value::Literal(_, id)
                    if functions.get(&(*id as u32)).is_some_and(|f| f.inputs.len() == arguments.len()));
                if !linked {
                    return true;
                }
                work.push(next);
            }
            _ => {}
        }
    }
    false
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
    sites: BTreeMap<u32, Vec<Site>>,
    /// What each function reads above its own return address.
    pub(super) arguments: BTreeMap<u32, Arguments>,
}

/// Stack arguments that a function or a linked tail of it can read.
#[derive(Clone, Default)]
pub(super) struct Arguments {
    /// Distance from the entry stack pointer and width.
    pub reads: BTreeSet<(i32, u32)>,
    /// Some read or some other code can reach them at an unknown distance.
    pub open: bool,
}

pub(super) fn measure(
    image: &Image<'_>,
    functions: &BTreeMap<u32, Function>,
    skipped: &BTreeMap<u32, &'static str>,
    code: &BTreeMap<u32, Instruction>,
    instructions: Option<BTreeMap<u32, Vec<(bool, u32)>>>,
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
            sites: instructions.is_some().then(Vec::new),
            arguments: Arguments::default(),
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            yielded: Vec::new(),
        };
        let mut known: Vec<_> = (0..f.inputs.len()).map(Entry).collect();
        known[4] = Frame(Some(0));
        walk.block(&f.body, &mut known, &mut Slots::new());
        if let (Some(mut sites), Some(all)) = (walk.sites, &instructions) {
            // The marked body has the same shape unless a retry chose another.
            if let Some(pcs) = all.get(&id)
                && pcs.len() == sites.len()
                && pcs.iter().zip(&sites).all(|(pc, s)| pc.0 == s.store)
            {
                for (s, &(_, pc)) in sites.iter_mut().zip(pcs) {
                    s.instruction = Some(pc);
                }
            }
            result.sites.insert(id, sites);
        }
        result.functions.insert(id, walk.row);
        let results = walk.returns.unwrap_or_default();
        result.arguments.insert(id, walk.arguments.clone());
        let arguments = walk.arguments;
        done.insert(id, Summary { results, arguments });
    }
    result.globals = globals(image, functions, skipped, code);
    result
}

/// Whether each access stores, and the instruction marked before it.
pub(super) fn instructions(b: &Block) -> Vec<(bool, u32)> {
    fn visit(mut b: &Block, pc: &mut u32, out: &mut Vec<(bool, u32)>) {
        loop {
            for op in &b.ops {
                match op {
                    Op::CheckTarget {
                        actual: Value::Literal(Type::U64, _),
                        expected,
                    } => *pc = *expected,
                    Op::Load { .. } | Op::Wide { store: None, .. } => out.push((false, *pc)),
                    Op::Store { .. }
                    | Op::Wide { .. }
                    | Op::Intrinsic(Intrinsic::Atomic(..), _) => out.push((true, *pc)),
                    _ => {}
                }
            }
            b = match &b.exit {
                Exit::Join { yes, no, next, .. } => {
                    visit(yes, &mut pc.clone(), out);
                    visit(no, &mut pc.clone(), out);
                    next
                }
                Exit::Branch { yes, no, .. } => {
                    visit(yes, &mut pc.clone(), out);
                    no
                }
                Exit::Loop { body: next, .. }
                | Exit::Call { next, .. }
                | Exit::CallMany { next, .. } => next,
                _ => return,
            }
        }
    }
    let mut out = Vec::new();
    visit(b, &mut 0, &mut out);
    out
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

/// Refused addresses that no call reaches but whose code is part of exported
/// functions, with up to four of those.
pub(super) fn covered(
    image: &Image<'_>,
    d: &Discovery,
    functions: &BTreeMap<u32, Function>,
    skipped: &BTreeMap<u32, &'static str>,
) -> BTreeMap<u32, Vec<u32>> {
    let mut out = BTreeMap::<u32, Vec<u32>>::new();
    let open = |id: &u32| (d.evidence.get(id)).is_none_or(|e| e.call_site.is_none());
    let wanted: BTreeSet<u32> = skipped.keys().copied().filter(open).collect();
    if wanted.is_empty() {
        return out;
    }
    for &id in functions.keys() {
        for at in reach(image, &d.code, vec![id]).intersection(&wanted) {
            let list = out.entry(*at).or_default();
            if list.len() < 4 {
                list.push(id);
            }
        }
    }
    out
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

    /// One row per access counted in [Self::function_report].
    pub(super) fn site_report(
        &self,
        graph: &crate::ir::LinkedGraph,
        targets: &BTreeSet<u32>,
    ) -> String {
        let mut out =
            String::from("entry\tinstruction\tregion\tview\toffset\twidth\taccess\ttarget");
        if graph.owners.is_some() {
            out += "\ttype\ttype_offset\toutcome\tsource\trule";
        }
        out.push('\n');
        for (id, sites) in &self.sites {
            let owned = graph.owners.as_ref().map(|report| {
                let visits = report.visits.get(id).map_or(&[][..], Vec::as_slice);
                let found = pair(sites, &shapes(visits)).into_iter();
                found.map(|v| Some(&visits[v?])).collect::<Vec<_>>()
            });
            let views = graph.accesses.get(id).map_or(&[][..], Vec::as_slice);
            let views = align(sites, views);
            for (n, (s, view)) in sites.iter().zip(views).enumerate() {
                let region = match s.region {
                    0..=3 => "frame",
                    4..=6 => "global",
                    9 | 10 => "object",
                    _ => "unknown",
                };
                write!(out, "{id:08x}\t").unwrap();
                if let Some(pc) = s.instruction {
                    write!(out, "{pc:08x}").unwrap();
                }
                write!(out, "\t{region}\t").unwrap();
                match (view, s.offset) {
                    (Some((name, offset)), _) => write!(out, "{name}\t{offset}").unwrap(),
                    (None, Some(offset)) => write!(out, "\t{offset}").unwrap(),
                    (None, None) => out.push('\t'),
                }
                let access = if s.store { 'w' } else { 'r' };
                let target = u8::from(targets.contains(id));
                write!(out, "\t{}\t{access}\t{target}", s.width).unwrap();
                match owned.as_ref().map(|o| o[n]) {
                    None => {}
                    // Simplification removed it, or it could be one of several.
                    Some(None) => out += "\t\t\tunmatched\t\t",
                    Some(Some(v)) => match &v.ty {
                        Some(ty) => {
                            write!(out, "\t{ty}\t{}\t{}\t\t{}", v.offset, v.outcome, v.rule)
                                .unwrap();
                        }
                        None => {
                            let source = v.source.as_deref().unwrap_or_default();
                            // Where a step reaches in a record whose arrays do not have it.
                            let at = v.stepped.map(|at| at.to_string()).unwrap_or_default();
                            write!(out, "\t\t{at}\t{}\t{source}\t", v.outcome).unwrap();
                        }
                    },
                }
                out.push('\n');
            }
        }
        out
    }

    /// Uses of a widened field that still assume its original size.
    pub(super) fn widen_report(
        &self,
        graph: &crate::ir::LinkedGraph,
        extension: impl Fn(u32) -> bool,
    ) -> String {
        use crate::ir::Route;
        let mut at = BTreeMap::new();
        for (id, visits) in graph.owners.iter().flat_map(|r| &r.visits) {
            let sites = self.sites.get(id).map_or(&[][..], Vec::as_slice);
            for (s, v) in pair(sites, &shapes(visits)).into_iter().enumerate() {
                if let (Some(v), Some(pc)) = (v, sites[s].instruction) {
                    at.insert((*id, v), pc);
                }
            }
        }
        let pc = |place: Option<(u32, usize)>| {
            let pc = place.and_then(|place| at.get(&place));
            pc.map_or(String::new(), |pc| format!("{pc:08x}"))
        };
        let mut out = String::from(
            "entry\tinstruction\tfield\tassumes\troute\tread_in\tread_at\treached_from\tparameter\n",
        );
        for u in extended(graph).iter().flat_map(|e| &e.uses) {
            let route = match u.route {
                Route::Direct => "direct",
                Route::Stack => "stack",
                Route::Call => "call",
                Route::Memory => "memory",
            };
            let here = pc(u.access.map(|n| (u.function, n)));
            let read = u.source.map_or(String::new(), |s| format!("{:08x}", s.0));
            let from = pc(u.source);
            writeln!(
                out,
                "{:08x}\t{here}\t{}\t{}\t{route}\t{read}\t{from}\t{}\t{}",
                u.function,
                u.field,
                u.assumes,
                if extension(u.function) {
                    "our_rust_only"
                } else {
                    "core"
                },
                u.parameter,
            )
            .unwrap();
        }
        out
    }

    /// Functions that become generic along with a record they use.
    pub(super) fn generic_report(graph: &crate::ir::LinkedGraph) -> String {
        let mut out = String::from("entry\trecord\tparameter\tuses\n");
        for ((id, record), touches) in extended(graph).iter().flat_map(|e| &e.takers) {
            let uses = if *touches { "extended_field" } else { "record" };
            writeln!(out, "{id:08x}\t{record}\t{uses}").unwrap();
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

fn extended(graph: &crate::ir::LinkedGraph) -> Option<&crate::ir::Widened> {
    graph.owners.as_ref().map(|r| &r.extended)
}

fn shapes(visits: &[crate::owners::Visit]) -> Vec<(u32, bool)> {
    visits.iter().map(|v| (v.width, v.store)).collect()
}

fn align<'a>(sites: &[Site], views: &'a [crate::ir::AccessView]) -> Vec<Option<&'a (String, u32)>> {
    let kept: Vec<_> = views.iter().map(|v| (v.width, v.store)).collect();
    let pairs = pair(sites, &kept).into_iter();
    pairs.map(|v| views[v?].field.as_ref()).collect()
}

/// Match accesses before and after simplification, which can only drop some.
/// Where a kept access could be one of several sites, name neither.
fn pair(sites: &[Site], views: &[(u32, bool)]) -> Vec<Option<usize>> {
    let fits = |s: usize, v: usize| (sites[s].width, sites[s].store) == views[v];
    let mut out = vec![None; sites.len()];
    let mut first = Vec::with_capacity(views.len());
    for s in 0..sites.len() {
        if first.len() < views.len() && fits(s, first.len()) {
            first.push(s);
        }
    }
    if first.len() < views.len() {
        return out;
    }
    let mut v = views.len();
    for s in (0..sites.len()).rev() {
        if v > 0 && fits(s, v - 1) {
            v -= 1;
            // The earliest and latest places agree, so there is only one.
            if first[v] == s {
                out[s] = Some(v);
            }
        }
    }
    out
}
