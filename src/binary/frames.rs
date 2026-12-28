//! Turn private stack slots into values. Saved registers, return addresses,
//! locals and stack arguments leave guest memory where nothing else can reach
//! them, and arguments become `arg_1`, `arg_2` and so on.
//!
//! A slot is private if every access to it has a constant distance from the
//! entry stack pointer and its address goes nowhere. Everything else stays in
//! memory. Three assumptions cannot be proved from one function: a pointer from
//! elsewhere never points into a private slot, a host callee keeps EBX, EBP,
//! ESI and EDI and leaves its caller's saved registers alone, and a pointer to
//! a local never reaches a saved-register slot.
//!
//! A saved-register slot is the only place that gets the entry value of EBX,
//! EBP, ESI or EDI, gets it once and nothing else, and is what restores that
//! register at every return. A field or an argument that holds the entry value
//! restores nothing, so it stays in memory.
//!
//! The address of a local that goes to a finished function exposes only the
//! bytes that [extent] shows it can touch. Without that it exposes everything
//! from there to the end of the locals: what lies above can be more of the same
//! object, also if this function uses it as slots of their own.
//!
//! A frame that rounds the stack pointer down has two parts, some unknown
//! bytes apart. The lower one counts from [ROUNDED]. That holds while no
//! access from the entry stack pointer can meet it. Where one can, a rounded
//! address stays unknown.
pub(super) mod bounds;
mod extent;
pub(super) mod initialization;

use super::STACK;
use super::lift::{INPUTS, RESULTS};
use crate::ir::{self, Binary, Block, Cast, Exit, Function, Intrinsic, Op, Type, Value};
pub(super) use extent::{Reach, local_reaches, reaches};
use std::collections::hash_map::{Entry, OccupiedEntry};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Bytes behind an input, by function and name of the input, as a table gives
/// them. Whoever gets such a pointer uses nothing beyond.
pub(super) type Extents = BTreeMap<(u32, String), u32>;

/// Distance that stands for the rounded stack pointer. It is a multiple of
/// every alignment, below any real frame and above the hidden words of
/// [super::methods].
pub(super) const ROUNDED: i32 = -0x0400_0000;
/// The most bytes that a callee can use behind a pointer, to list them.
const LONGEST: i32 = 0x1000;
/// The largest alignment that is followed.
const ALIGNMENT: u32 = 0x1000;

/// Whether a distance counts from the rounded stack pointer.
pub(super) fn rounded(at: i32) -> bool {
    (ROUNDED - 0x0200_0000..ROUNDED + 0x0200_0000).contains(&at)
}

/// A step from an object to the marks that stand for its methods, which begin
/// at [super::methods::BASE], or to those for a call of the function that one
/// of its fields holds.
pub(super) fn mark(by: i32) -> bool {
    use super::methods::BASE;
    use super::methods::held::{ANSWER, ARGUMENT, MAKE};
    let far = |start: u32| (by as u32).wrapping_sub(start) < 0x0100_0000;
    [BASE, ARGUMENT, MAKE, ANSWER].into_iter().any(far)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Distance from the entry stack pointer.
    Exact(i32),
    /// Somewhere at or above that distance.
    From(i32),
    /// Somewhere in the frame.
    Any,

    Other,
}
use Known::*;

impl Known {
    /// One of the two. A value that is no frame address reaches no private
    /// slot, so beside one the address alone says how far down it goes.
    fn merge(self, other: Self) -> Self {
        let (a, b) = match (self, other) {
            _ if self == other => return self,
            (Any, _) | (_, Any) => return Any,
            (Exact(a) | From(a), Exact(b) | From(b)) => (a, b),
            (Exact(a) | From(a), Other) | (Other, Exact(a) | From(a)) => (a, a),
            (Other, Other) => return Other,
        };
        // Locals and arguments are exposed apart.
        if (a < 0) == (b < 0) { From(a.min(b)) } else { Any }
    }

    /// Whether everything that `new` can be lies where this says.
    fn covers(self, new: Self) -> bool {
        match (self, new) {
            (Any, _) => true,
            (From(low), Exact(at) | From(at)) => at >= low && (at < 0) == (low < 0),
            _ => self == new,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Cell {
    ty: Type,
    value: Value,
    known: Known,
}

impl Cell {
    fn bytes(self) -> i32 {
        self.ty.bits() as i32 / 8
    }
}

/// Values of private slots by offset. They never overlap. A missing slot has
/// no known value, and reading one puts it back in memory.
type Cells = BTreeMap<i32, Cell>;
type Slot = (Value, Known);

/// What callers need to know about a finished function.
#[derive(PartialEq, Eq)]
struct Summary {
    /// What it does behind each input.
    reach: Vec<Reach>,
    /// The input each result always equals.
    same: Vec<Option<usize>>,
    used: Vec<bool>,
    /// The register of each result, while they are plain registers.
    registers: Vec<usize>,
    /// Stack words that became inputs, counted from 1.
    arguments: Vec<i32>,
    writes_arguments: bool,
    /// Bytes at and above the entry stack pointer still read from memory.
    memory: Option<(i32, i32)>,
}

/// A loop, whether it is a slot, and the parameter or offset.
type Carrier = (usize, bool, i32);

/// What earlier attempts learned about one function. It only ever grows.
struct Facts {
    /// Locals from here up to the return address are in memory.
    low: i32,
    /// So are arguments from here on.
    high: i32,
    /// And these single bytes.
    bytes: BTreeSet<i32>,

    /// Slots that get the entry value of a register, and that register.
    saved: BTreeMap<i32, usize>,
    /// Those that something else uses, or that restore nothing.
    unsaved: BTreeSet<i32>,
    /// Keep the other saved slots private wherever locals are exposed. Off
    /// until it is known which registers come back from memory.
    keep: bool,

    arguments: BTreeSet<i32>,
    writes_arguments: bool,
    memory: Option<(i32, i32)>,
    /// Slots each loop changes, or leaves without a value.
    carried: BTreeSet<(usize, i32)>,
    lost: BTreeSet<(usize, i32)>,
    /// Loop parameters, then slots, whose frame offset changes.
    moving: BTreeSet<Carrier>,
    /// Those that only go up, and where they start.
    rising: BTreeMap<Carrier, i32>,

    /// Where the stack pointer was when it was rounded down, and to what.
    alignment: Option<(i32, u32)>,
    /// That cannot be told apart from the rest of the frame.
    mixed: bool,
    /// The lowest use of the frame from the entry stack pointer.
    floor: i32,
    /// The highest end of a use from the rounded one.
    ceiling: i32,
    changed: bool,
    /// Leave the whole frame in memory. Only calls and results change.
    whole: bool,
}

impl Facts {
    fn new(arguments: bool) -> Self {
        Self {
            low: 0,
            high: if arguments { i32::MAX } else { 4 },
            bytes: BTreeSet::new(),

            saved: BTreeMap::new(),
            unsaved: BTreeSet::new(),
            keep: false,

            arguments: BTreeSet::new(),
            writes_arguments: false,
            memory: None,
            carried: BTreeSet::new(),
            lost: BTreeSet::new(),
            moving: BTreeSet::new(),
            rising: BTreeMap::new(),

            alignment: None,
            mixed: false,
            floor: 0,
            ceiling: 0,
            changed: false,
            whole: false,
        }
    }

    fn learn<T: Ord>(changed: &mut bool, set: &mut BTreeSet<T>, item: T) {
        *changed |= set.insert(item);
    }

    fn touch(&mut self, from: i32, to: i32) {
        let old = self.memory.unwrap_or((from, to));
        self.memory = Some((old.0.min(from).max(0), old.1.max(to)));
    }

    /// Something uses these bytes of the frame.
    fn note(&mut self, at: i32, bytes: i32) {
        if rounded(at) {
            self.ceiling = self.ceiling.max(at.saturating_add(bytes) - ROUNDED);
        } else if at > ROUNDED {
            self.floor = self.floor.min(at);
        }
    }

    /// The rounded stack pointer lies at or below where it was, by an unknown
    /// distance. So its uses stay apart only below all the others.
    fn meets(&self) -> bool {
        let meets = |(from, _): (i32, u32)| from.saturating_add(self.ceiling) > self.floor;
        self.mixed || self.alignment.is_some_and(meets)
    }

    /// Start again without a second part.
    fn mix(self, arguments: bool) -> Self {
        let mut new = Self::new(arguments && !self.whole);
        new.mixed = true;
        new.whole = self.whole;
        if self.keep {
            (new.saved, new.unsaved, new.keep) = (self.saved, self.unsaved, true);
        }
        new
    }

    /// A frame address and a number.
    fn add(&mut self, known: Known, by: Option<i32>) -> Known {
        // The object goes to one of its methods, or its field makes a call.
        if by.is_some_and(mark) {
            self.escape(known);
            return Other;
        }
        let new = match (known, by) {
            (Exact(at), Some(n)) => at.checked_add(n).map_or(Any, Exact),
            (From(at), Some(n)) => at.checked_add(n.min(0)).map_or(Any, From),
            (Exact(at) | From(at), None) => From(at),
            (k, _) => k,
        };
        match (known, new) {
            (Exact(a) | From(a), Exact(b) | From(b)) if rounded(a) != rounded(b) => Any,
            _ => new,
        }
    }

    /// A frame address and a mask that may clear its low bits.
    fn round(&mut self, known: Known, mask: Option<i32>) -> Known {
        let (Exact(at), Some(mask)) = (known, mask) else {
            return Any;
        };
        let to = (mask as u32).wrapping_neg();
        if !to.is_power_of_two() || !(2..=ALIGNMENT).contains(&to) {
            return Any;
        }
        match self.alignment {
            // Rounded before, so the distance alone decides.
            Some((_, old)) if rounded(at) && to <= old => Exact(at & mask),
            _ if rounded(at) || at > 0 || self.mixed => Any,
            Some(old) if old != (at, to) => {
                (self.mixed, self.changed) = (true, true);
                Any
            }
            _ => {
                self.alignment = Some((at, to));
                Exact(ROUNDED)
            }
        }
    }

    /// What is known of something a loop carries, beyond its first value.
    fn carry(&self, at: Carrier, first: Known) -> Known {
        if self.moving.contains(&at) {
            return Any;
        }
        // The first value can be lower than when this was learned.
        (self.rising.get(&at)).map_or(first, |&low| From(low).merge(first))
    }

    /// The next round gets `new` where this one had `held`.
    fn step(&mut self, at: Carrier, held: Known, new: Known) {
        if held.covers(new) {
            return;
        }
        let low = match self.rising.get(&at) {
            // This attempt may not have used it yet.
            Some(&low) if new == Other || From(low).covers(new) => return,
            Some(_) => None,
            None => match held.merge(new) {
                From(low) => Some(low),
                _ => None,
            },
        };
        self.changed = true;
        match low {
            Some(low) => _ = self.rising.insert(at, low),
            None => _ = self.moving.insert(at),
        }
    }

    /// Code we cannot follow may use anything from here up to the end of the
    /// locals, or of the arguments.
    fn expose(&mut self, from: i32) {
        let (low, high) = (self.low, self.high);
        self.note(from, 0);
        if from < 0 {
            self.low = self.low.min(from);
        } else {
            self.high = self.high.min(from.max(4));
            self.touch(from, i32::MAX);
        }
        self.changed |= (low, high) != (self.low, self.high);
    }

    /// An address left the function, or a computed offset was added to it.
    fn escape(&mut self, known: Known) {
        if let Exact(at) = known {
            self.unsave(at);
        }
        match known {
            Exact(at) | From(at) => self.expose(at),
            Any => {
                self.expose(i32::MIN);
                self.expose(0);
            }
            Other => {}
        }
    }

    /// An address goes to a function that does no more than `reach` with it.
    fn lend(&mut self, known: Known, reach: Reach) {
        let Some((start, end)) = reach.range else {
            return self.escape(known);
        };
        if start >= end || known == Other {
            return;
        }
        let from = match known {
            Exact(at) => at.checked_add(start),
            // From an unknown distance, the bytes below are unknown too.
            From(_) if start >= 0 => return self.escape(known),
            _ => None,
        };
        let to = from.and_then(|from| from.checked_add(end.checked_sub(start)?));
        let (Some(from), Some(to), Exact(at)) = (from, to, known) else {
            return self.escape(Any);
        };
        // All of it is locals, or arguments, in one part of the frame.
        let whole = (from < 0 && to <= 0) || from >= 4;
        let apart = [from, to - 1].map(rounded) != [rounded(at); 2];
        if !whole || apart || to - from > LONGEST {
            return self.escape(Any);
        }
        let slots = self.saved.range(from.saturating_sub(3)..to);
        let slots: Vec<_> = slots.map(|s| *s.0).collect();
        slots.into_iter().for_each(|at| self.unsave(at));
        self.spill(from, to - from);
    }

    /// Another function uses this frame, saved registers and all.
    fn share(&mut self) {
        self.changed |= !self.whole;
        self.whole = true;
        self.arguments.clear();
        self.high = 4;
        self.touch(0, i32::MAX);
    }

    fn spill(&mut self, at: i32, bytes: i32) {
        self.note(at, bytes);
        for at in at..at.saturating_add(bytes) {
            Self::learn(&mut self.changed, &mut self.bytes, at);
        }
        if at.saturating_add(bytes) > 0 {
            self.touch(at, at.saturating_add(bytes));
        }
    }

    /// A store to a local. `again` if the slot already holds that value.
    fn save(&mut self, at: i32, value: Value, again: bool) {
        let Value::Slot(register @ (3 | 5 | 6 | 7)) = value else {
            return self.unsave(at);
        };
        let first = *self.saved.entry(at).or_insert_with(|| {
            self.changed |= self.keep;
            register
        });
        if first != register || again {
            self.unsave(at);
        }
        // One of them is an argument or a field. Which one is unknown.
        let same = self.saved.iter().filter(|s| *s.1 == register);
        let same: Vec<_> = same.map(|s| *s.0).collect();
        if same.len() > 1 {
            same.into_iter().for_each(|at| self.unsave(at));
        }
    }

    fn unsave(&mut self, at: i32) {
        if self.saved.contains_key(&at) {
            self.changed |= self.unsaved.insert(at) && self.keep;
        }
    }

    /// Saved slots that nothing rules out.
    fn saves(&self) -> Vec<(i32, usize)> {
        let open = |s: &(i32, usize)| !self.unsaved.contains(&s.0);
        self.saved
            .iter()
            .map(|(&at, &r)| (at, r))
            .filter(open)
            .collect()
    }

    fn private(&self, at: i32, bytes: i32) -> bool {
        let end = at.saturating_add(bytes);
        let inside = if self.whole {
            false
        } else if at < 0 {
            end <= 0 && (end <= self.low || self.keeps(at, bytes))
        } else {
            at >= 4 && end <= self.high
        };
        inside && self.bytes.range(at..end).next().is_none()
    }

    /// Whether this is all of a saved slot.
    fn keeps(&self, at: i32, bytes: i32) -> bool {
        let saved = self.saved.contains_key(&at) && !self.unsaved.contains(&at);
        self.keep && bytes == 4 && saved
    }
}

struct Repeat {
    id: usize,
    parameters: Vec<Known>,
    entry: Cells,
    /// Slots passed from one iteration to the next, in order.
    carried: Vec<i32>,
}

/// How an arm ended.
struct Arm {
    types: Vec<Type>,
    known: Vec<Known>,
    /// What it yields, in the new body.
    values: Vec<Value>,
    cells: Cells,
}

struct Walk<'a> {
    functions: &'a BTreeMap<u32, Function>,
    done: &'a BTreeMap<u32, Summary>,
    facts: Facts,
    /// Argument words that this attempt was the first to read.
    learned: BTreeSet<i32>,
    /// Types of the slots in scope in the new body.
    types: Vec<Type>,
    loops: Vec<Repeat>,
    /// Loops seen so far. Every attempt visits them in the same order.
    seen: usize,
    /// Original position of each access that is still there.
    accesses: usize,
    kept: Vec<Option<usize>>,
    returns: Option<Vec<Option<Value>>>,
    arm: Option<Arm>,
}

const REGISTERS: usize = 8;
/// Stands for the result's own slot, which has no number yet.
const NEW: Value = Value::Slot(usize::MAX);

impl Walk<'_> {
    fn ty(&self, v: Value) -> Type {
        match v {
            Value::Slot(i) => self.types[i],
            Value::Literal(ty, _) => ty,
        }
    }

    fn emit(&mut self, ops: &mut Vec<Op>, op: Op) -> Value {
        let ty = ir::infer(op, &self.types).ok().flatten();
        ops.push(op);
        self.types.push(ty.unwrap_or(Type::U32));
        Value::Slot(self.types.len() - 1)
    }

    /// State a known frame address in terms of the entry stack pointer, so
    /// that no loop or branch has to carry it.
    fn place(&mut self, (v, known): Slot, ops: &mut Vec<Op>) -> Value {
        match known {
            Exact(0) => Value::Slot(4),
            Exact(n) => {
                let (base, by) = match self.facts.alignment {
                    Some((from, to)) if rounded(n) => {
                        let base = self.place((v, Exact(from)), ops);
                        let mask = to.wrapping_neg().into();
                        let base = self.emit(ops, Op::Binary(Binary::And, base, mask));
                        (base, n - ROUNDED)
                    }
                    _ => (Value::Slot(4), n),
                };
                if by == 0 {
                    return base;
                }
                let by = (by as u32).into();
                self.emit(ops, Op::Binary(Binary::Add, base, by))
            }
            _ => v,
        }
    }

    fn cast(&mut self, ops: &mut Vec<Op>, v: Value, ty: Type) -> Value {
        match (self.ty(v), v) {
            (from, _) if from == ty => v,
            (from, Value::Literal(_, n)) if from.bits() < ty.bits() => Value::Literal(ty, n),
            (_, Value::Literal(_, n)) => Value::Literal(ty, n & (u64::MAX >> (64 - ty.bits()))),
            (from, _) if from.bits() < ty.bits() => {
                self.emit(ops, Op::Cast(Cast::ZeroExtend, v, ty))
            }
            _ => self.emit(ops, Op::Cast(Cast::Truncate, v, ty)),
        }
    }

    fn shift(&mut self, ops: &mut Vec<Op>, op: Binary, v: Value, bytes: i32) -> Value {
        if bytes == 0 {
            return v;
        }
        let by = Value::Literal(self.ty(v), 8 * bytes as u64);
        self.emit(ops, Op::Binary(op, v, by))
    }

    /// Read a private slot. None if it has no value on some path here.
    fn compose(&mut self, ops: &mut Vec<Op>, cells: &Cells, at: i32, ty: Type) -> Option<Slot> {
        let end = at + ty.bits() as i32 / 8;
        if let Some(c) = cells.get(&at)
            && c.ty == ty
        {
            return Some((c.value, c.known));
        }
        let mut parts = Vec::new();
        let mut next = at;
        while next < end {
            let (&start, &cell) = cells.range(..=next).next_back()?;
            let stop = end.min(start + cell.bytes());
            let part = match stop - next {
                1 => Type::U8,
                2 => Type::U16,
                4 => Type::U32,
                8 => Type::U64,
                _ => return None,
            };
            parts.push((next, start, cell, part));
            next = stop;
        }
        let mut whole = None;
        for (next, start, cell, part) in parts {
            let v = self.shift(ops, Binary::Shr, cell.value, next - start);
            let v = self.cast(ops, v, part);
            let v = self.cast(ops, v, ty);
            let v = self.shift(ops, Binary::Shl, v, next - at);
            whole = Some(match whole {
                Some(low) => self.emit(ops, Op::Binary(Binary::Or, low, v)),
                None => v,
            });
        }
        whole.map(|v| (v, Other))
    }

    /// Read a slot that is private so far, or say that it has to be in memory.
    fn fetch(&mut self, ops: &mut Vec<Op>, cells: &Cells, at: i32, ty: Type) -> Option<Slot> {
        let bytes = ty.bits() as i32 / 8;
        self.facts.note(at, bytes);
        if ty == Type::F80 {
            self.facts.spill(at, 10);
        }
        if !self.facts.private(at, bytes) {
            return None;
        }

        if let Some(found) = self.compose(ops, cells, at, ty) {
            return Some(found);
        }
        // An argument has no value yet the first time it is seen.
        let words = at / 4..(at + bytes + 3) / 4;
        let mut fresh = at >= 4;
        for word in words.clone() {
            fresh &= !self.facts.arguments.contains(&word) || self.learned.contains(&word);
        }
        if fresh && !self.facts.whole {
            self.learned.extend(words.clone());
            self.facts.arguments.extend(words);
            self.facts.changed = true;
        } else {
            self.facts.spill(at, bytes);
        }
        // This attempt is void. Carry on to learn as much as possible.
        Some((Value::Literal(ty, 0), Other))
    }

    /// Write a slot. False if it is in memory.
    fn assign(&mut self, ops: &mut Vec<Op>, cells: &mut Cells, at: i32, v: Slot) -> bool {
        let ty = self.ty(v.0);
        let bytes = ty.bits() as i32 / 8;

        self.facts.note(at, bytes);
        if ty == Type::F80 {
            self.facts.spill(at, 10);
        }
        if at < 0 {
            let again = cells.get(&at).is_some_and(|c| c.value == v.0);
            self.facts.save(at, v.0, again);
        }
        if !self.facts.private(at, bytes) {
            return false;
        }
        self.facts.writes_arguments |= at >= 4;
        let end = at + bytes;
        let old: Vec<_> = cells
            .range(at - 9..end)
            .filter(|&(&start, c)| start + c.bytes() > at)
            .map(|(&start, &c)| (start, c))
            .collect();
        for &(start, c) in &old {
            let stop = start + c.bytes();
            if start >= at && stop <= end {
                cells.remove(&start);
            } else if start <= at && stop >= end {
                // Part of a wider slot.
                let hole = (u64::MAX >> (64 - 8 * bytes)) << (8 * (at - start));
                let keep = Value::Literal(c.ty, !hole & (u64::MAX >> (64 - c.ty.bits())));
                let rest = self.emit(ops, Op::Binary(Binary::And, c.value, keep));
                let new = self.cast(ops, v.0, c.ty);
                let new = self.shift(ops, Binary::Shl, new, at - start);
                let value = self.emit(ops, Op::Binary(Binary::Or, rest, new));
                let known = Other;
                cells.insert(start, Cell { value, known, ..c });
                return true;
            } else {
                self.facts
                    .spill(at.min(start), end.max(stop) - at.min(start));
                return true;
            }
        }
        let (value, known) = (v.0, v.1);
        cells.insert(at, Cell { ty, value, known });
        true
    }

    fn known(&mut self, op: Op, env: &[Slot]) -> Known {
        let get = |v: Value| match v {
            Value::Slot(i) => env[i].1,
            Value::Literal(..) => Other,
        };
        let number = |v: Value| match v {
            Value::Slot(i) => match env[i].0 {
                Value::Literal(_, n) => Some(n as u32 as i32),
                Value::Slot(_) => None,
            },
            Value::Literal(_, n) => Some(n as u32 as i32),
        };
        match op {
            Op::Binary(Binary::Add, a, b) => match (get(a), get(b)) {
                (Other, Other) => Other,
                (k, Other) => self.facts.add(k, number(b)),
                (Other, k) => self.facts.add(k, number(a)),
                _ => Any,
            },
            Op::Binary(Binary::Sub, a, b) => match (get(a), get(b)) {
                (_, Other) if get(a) == Other => Other,
                (k, Other) => match number(b).and_then(i32::checked_neg) {
                    Some(n) => self.facts.add(k, Some(n)),
                    None => Any,
                },
                (Other, k) => {
                    self.facts.escape(k);
                    Other
                }
                // The distance between two frame addresses.
                _ => Other,
            },
            Op::Binary(
                Binary::Eq | Binary::Ne | Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle,
                ..,
            )
            | Op::CheckFrame { .. }
            | Op::CheckTarget { .. }
            | Op::StoreFence => Other,
            Op::Binary(Binary::And, a, b) if get(a) != Other || get(b) != Other => {
                match (get(a), get(b)) {
                    (k, Other) => self.facts.round(k, number(b)),
                    (Other, k) => self.facts.round(k, number(a)),
                    _ => Any,
                }
            }
            Op::Select { yes, no, .. } => get(yes).merge(get(no)),
            mut op => {
                op.map_values(&mut |v| {
                    self.facts.escape(get(v));
                    v
                });
                Other
            }
        }
    }

    fn op(&mut self, op: Op, env: &mut Vec<Slot>, cells: &mut Cells, ops: &mut Vec<Op>) {
        let get = |v: Value| match v {
            Value::Slot(i) => env[i],
            v => (v, Other),
        };
        let mut new = op;
        new.map_values(&mut |v| get(v).0);
        let access = matches!(op, Op::Load { .. } | Op::Store { .. } | Op::Wide { .. })
            || matches!(op, Op::Intrinsic(Intrinsic::Atomic(..), _));
        let at = self.accesses;
        self.accesses += usize::from(access);
        let known = match op {
            Op::Load { address, ty } => {
                let place = get(address).1;
                if let Exact(n) = place {
                    if let Some((v, known)) = self.fetch(ops, cells, n, ty) {
                        env.push((v, known));
                        return;
                    }
                    self.facts.spill(n, ty.bits() as i32 / 8);
                } else {
                    self.facts.escape(place);
                }
                Other
            }
            Op::Store { address, value } => {
                let (place, v) = (get(address).1, get(value));
                if let Exact(n) = place {
                    if self.assign(ops, cells, n, v) {
                        return;
                    }
                    self.facts.spill(n, self.ty(v.0).bits() as i32 / 8);
                } else {
                    self.facts.escape(place);
                }
                self.facts.escape(v.1);
                Other
            }
            Op::Wide {
                address,
                width,
                store,
                ..
            } => {
                let place = get(address).1;
                if let Exact(n) = place {
                    self.facts.spill(n, 4 * width.words() as i32);
                } else {
                    self.facts.escape(place);
                }
                if let Some(v) = store {
                    self.facts.escape(get(v).1);
                }
                Other
            }
            Op::CheckTarget { expected, .. }
                if matches!(new, Op::CheckTarget { actual: Value::Literal(Type::U32, n), .. }
                    if n == u64::from(expected)) =>
            {
                return;
            }
            Op::CheckFrame { actual, expected }
                if let Exact(n) = get(actual).1
                    && get(expected).1 == Exact(n) =>
            {
                return;
            }
            _ => self.known(op, env),
        };
        if access {
            self.kept.push(Some(at));
        }
        if new.produces_value() {
            let v = self.emit(ops, new);
            env.push((v, known));
        } else {
            ops.push(new);
        }
    }

    /// Map a call. Returns the new arguments and what is known of each result.
    fn call(
        &mut self,
        target: Slot,
        arguments: &[Slot],
        count: usize,
        cells: &mut Cells,
        ops: &mut Vec<Op>,
    ) -> (Vec<Value>, Vec<Option<Slot>>) {
        self.facts.escape(target.1);
        let mut out: Vec<_> = arguments.iter().map(|a| a.0).collect();
        if let Some(&sp) = arguments.get(4) {
            out[4] = self.place(sp, ops);
        }
        // A callee owns all below its stack pointer, so a lower bound of that
        // says nothing.
        let sp = match arguments.get(4).map_or(Any, |a| a.1) {
            From(_) => Any,
            sp => sp,
        };
        let callee = match target.0 {
            Value::Literal(_, id) => Some(id as u32),
            Value::Slot(_) => None,
        };
        let f = callee
            .and_then(|id| self.functions.get(&id))
            .filter(|f| f.inputs.len() == arguments.len());
        let summary = callee
            .filter(|_| f.is_some())
            .and_then(|id| self.done.get(&id));
        let mut same = vec![None; count];
        if let Some(s) = summary {
            for (n, same) in same.iter_mut().enumerate() {
                *same = s.same.get(n).copied().flatten().map(|i| arguments[i]);
            }
            for (i, a) in arguments.iter().enumerate() {
                if !s.used[i] {
                    out[i] = Value::Literal(self.ty(a.0), 0);
                } else if i == 5 && a.1 != Other {
                    // The callee works in this frame.
                    self.facts.share();
                } else if i != 4 {
                    self.facts.lend(a.1, s.reach[i]);
                }
            }
            for (n, same) in same.iter_mut().enumerate() {
                let Some(&r) = s.registers.get(n) else { break };
                // It cannot return what it never reads, or only looks behind.
                if r != 5 && (!s.used[r] || s.reach[r].range.is_some()) {
                    continue;
                }
                if same.is_none() && arguments[r].1 != Other {
                    // It may still be a frame address, but at what offset?
                    if r == 5 {
                        self.facts.share();
                    }
                    *same = Some((NEW, Any));
                }
            }
            for (n, &word) in s.arguments.iter().enumerate() {
                let found = match sp {
                    Exact(sp) => self.fetch(ops, cells, sp + 4 * word, Type::U32),
                    _ => {
                        self.facts.escape(sp);
                        None
                    }
                };
                let (v, known) = found.unwrap_or_else(|| {
                    if let Exact(sp) = sp {
                        self.facts.spill(sp + 4 * word, 4);
                    }
                    let by = (4 * word as u32).into();
                    let address = self.emit(ops, Op::Binary(Binary::Add, arguments[4].0, by));
                    let ty = Type::U32;
                    self.kept.push(None);
                    (self.emit(ops, Op::Load { address, ty }), Other)
                });
                self.facts.lend(known, s.reach[arguments.len() + n]);
                out.push(v);
            }
            if let Some((from, to)) = s.memory {
                match sp {
                    Exact(sp) if to == i32::MAX => self.facts.expose(sp + from),
                    Exact(sp) => self.facts.spill(sp + from, to - from),
                    sp => self.facts.escape(sp),
                }
            }
            while out.len() > arguments.len() && ir::reserved_arity(out.len()) {
                out.push(0u32.into());
            }
        } else {
            match sp {
                Exact(sp) => self.facts.expose(sp),
                sp => self.facts.escape(sp),
            }
            // A host callee reads the words that it pops. They follow the
            // return address, and their size follows the registers.
            if let (Exact(sp), None, Some(&(Value::Literal(_, bytes), _))) =
                (sp, f, arguments.get(INPUTS.len() + 1))
            {
                let bytes = i32::try_from(bytes).unwrap_or(i32::MAX);
                let words = sp + 4..(sp + 4).saturating_add(bytes);
                let slots: Vec<_> = self.facts.saved.range(words).map(|s| *s.0).collect();
                slots.into_iter().for_each(|at| self.facts.unsave(at));
            }
            // EBP and the stack pointer are frame addresses at every call.
            let shared = if f.is_some() { arguments.len() } else { 3 };
            for (i, a) in arguments.iter().enumerate().take(shared) {
                if i != 4 && i != 5 {
                    self.facts.escape(a.1);
                }
            }
            if f.is_none() && count >= RESULTS.len() {
                for n in 3..RESULTS.len() {
                    same[n] = Some(arguments[RESULTS[n]]);
                }
            }
        }
        // The callee owns its return slot and everything below it.
        if let Exact(sp) = sp {
            let words = summary.filter(|s| s.writes_arguments);
            let words = words.and_then(|s| s.arguments.iter().max());
            let end = sp + 4 + 4 * words.copied().unwrap_or(0);
            cells.retain(|&at, _| at >= end);
        }
        (out, same)
    }

    fn result(&mut self, ty: Type, same: Option<Slot>) -> Slot {
        let new = Value::Slot(self.types.len());
        self.types.push(ty);
        match same {
            Some((NEW, known)) => (new, known),
            Some(same) => same,
            None => (new, Other),
        }
    }

    fn block(&mut self, body: &Block, mut env: Vec<Slot>, mut cells: Cells) -> Block {
        // Exits with a continuation, waiting for it.
        let mut waiting: Vec<(Vec<Op>, Exit)> = Vec::new();
        let mut at = body;
        let empty = || Box::new(Block::returning(0u32.into()));
        let mut result = loop {
            let mut ops = Vec::new();
            for &op in &at.ops {
                self.op(op, &mut env, &mut cells, &mut ops);
            }
            let get = |v: &Value| match *v {
                Value::Slot(i) => env[i],
                v => (v, Other),
            };
            let exit = match &at.exit {
                Exit::Join {
                    condition,
                    yes,
                    no,
                    next,
                } => {
                    let condition = get(condition).0;
                    let base = self.types.len();
                    let [(mut yes, a), (mut no, b)] = [yes, no].map(|arm| {
                        let arm = self.block(arm, env.clone(), cells.clone());
                        self.types.truncate(base);
                        (arm, self.arm.take().expect("both arms yield"))
                    });
                    for (i, &ty) in a.types.iter().enumerate() {
                        // Both arms yield one value from before the join: it is
                        // that value, as a register that neither arm changes.
                        let outside = match a.values[i] {
                            Value::Slot(n) => n < base,
                            Value::Literal(..) => true,
                        };
                        let value = match a.values[i] == b.values[i] && outside {
                            true => a.values[i],
                            false => Value::Slot(base + i),
                        };
                        env.push((value, a.known[i].merge(b.known[i])));
                        self.types.push(ty);
                    }
                    cells.clear();
                    for (at, x) in a.cells {
                        let Some(&y) = b.cells.get(&at).filter(|y| y.ty == x.ty) else {
                            continue;
                        };
                        let mut cell = x;
                        let inside = matches!(x.value, Value::Slot(i) if i >= base);
                        if x.value != y.value || inside {
                            terminal(&mut yes).push(x.value);
                            terminal(&mut no).push(y.value);
                            cell.value = Value::Slot(self.types.len());
                            self.types.push(x.ty);
                        }
                        cell.known = x.known.merge(y.known);
                        cells.insert(at, cell);
                    }
                    let (yes, no) = (Box::new(yes), Box::new(no));
                    let exit = Exit::Join {
                        condition,
                        yes,
                        no,
                        next: empty(),
                    };
                    waiting.push((ops, exit));
                    at = next;
                    continue;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                } => {
                    let (target, list) =
                        (get(target), arguments.iter().map(get).collect::<Vec<_>>());
                    let (arguments, same) = self.call(target, &list, 1, &mut cells, &mut ops);
                    env.push(self.result(Type::U32, same[0]));
                    let (target, next_block) = (target.0, empty());
                    let exit = Exit::Call {
                        target,
                        arguments,
                        next: next_block,
                    };
                    waiting.push((ops, exit));
                    at = next;
                    continue;
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    let (target, list) =
                        (get(target), arguments.iter().map(get).collect::<Vec<_>>());
                    let (arguments, same) =
                        self.call(target, &list, results.len(), &mut cells, &mut ops);
                    for (&ty, same) in results.iter().zip(same) {
                        env.push(self.result(ty, same));
                    }
                    let exit = Exit::CallMany {
                        target: target.0,
                        arguments,
                        results: results.clone(),
                        next: empty(),
                    };
                    waiting.push((ops, exit));
                    at = next;
                    continue;
                }
                Exit::Branch { condition, yes, no } => {
                    let condition = get(condition).0;
                    let base = self.types.len();
                    let yes = Box::new(self.block(yes, env.clone(), cells.clone()));
                    self.types.truncate(base);
                    let exit = Exit::Branch {
                        condition,
                        yes,
                        no: empty(),
                    };
                    waiting.push((ops, exit));
                    at = no;
                    continue;
                }
                Exit::Loop { initial, body } => {
                    let id = self.seen;
                    self.seen += 1;
                    let mut initial: Vec<_> = initial.iter().map(get).collect();
                    let mut parameters = Vec::new();
                    for (i, (v, known)) in initial.iter().enumerate() {
                        let known = self.facts.carry((id, false, i as i32), *known);
                        parameters.push(known);
                        env.push((Value::Slot(self.types.len()), known));
                        self.types.push(self.ty(*v));
                    }
                    cells.retain(|&at, _| !self.facts.lost.contains(&(id, at)));
                    let mut carried = Vec::new();
                    for (&at, cell) in &mut cells {
                        if !self.facts.carried.contains(&(id, at)) {
                            continue;
                        }
                        carried.push(at);
                        initial.push((cell.value, cell.known));
                        cell.value = Value::Slot(self.types.len());
                        cell.known = self.facts.carry((id, true, at), cell.known);
                        self.types.push(cell.ty);
                    }
                    self.loops.push(Repeat {
                        id,
                        parameters,
                        entry: cells.clone(),
                        carried,
                    });
                    let body = Box::new(self.block(body, std::mem::take(&mut env), cells));
                    self.loops.pop();
                    let initial = initial.into_iter().map(|(v, _)| v).collect();
                    break Block {
                        ops,
                        exit: Exit::Loop { initial, body },
                    };
                }
                Exit::Continue(values) => {
                    let mut values: Vec<_> = values.iter().map(get).collect();
                    self.repeat(&mut values, &cells, &mut ops);
                    let values = values.into_iter().map(|(v, _)| v).collect();
                    break Block {
                        ops,
                        exit: Exit::Continue(values),
                    };
                }
                Exit::Yield(values) => {
                    let values: Vec<_> = values.iter().map(get).collect();
                    self.arm = Some(Arm {
                        types: values.iter().map(|v| self.ty(v.0)).collect(),
                        known: values.iter().map(|v| v.1).collect(),
                        values: values.iter().map(|v| v.0).collect(),
                        cells: std::mem::take(&mut cells),
                    });
                    Exit::Yield(values.into_iter().map(|(v, _)| v).collect())
                }
                Exit::Return(v) => {
                    self.leave(&[get(v)]);
                    Exit::Return(get(v).0)
                }
                Exit::ReturnWithStack { value, pointer } => {
                    self.leave(&[get(value)]);
                    Exit::ReturnWithStack {
                        value: get(value).0,
                        pointer: self.place(get(pointer), &mut ops),
                    }
                }
                Exit::ReturnMany { values, pointer } => {
                    let values: Vec<_> = values.iter().map(get).collect();
                    self.leave(&values);
                    Exit::ReturnMany {
                        values: values.into_iter().map(|(v, _)| v).collect(),
                        pointer: pointer.as_ref().map(|v| self.place(get(v), &mut ops)),
                    }
                }
                Exit::TailCall {
                    target,
                    arguments,
                    pointer,
                } => {
                    let (target, list) =
                        (get(target), arguments.iter().map(get).collect::<Vec<_>>());
                    let pointer = pointer.as_ref().map(|v| get(v).0);
                    let (arguments, _) = self.call(target, &list, 0, &mut cells, &mut ops);
                    self.leave(&[]);
                    Exit::TailCall {
                        target: target.0,
                        arguments,
                        pointer,
                    }
                }
            };
            break Block { ops, exit };
        };
        while let Some((ops, mut exit)) = waiting.pop() {
            match &mut exit {
                Exit::Join { next, .. }
                | Exit::Call { next, .. }
                | Exit::CallMany { next, .. }
                | Exit::Branch { no: next, .. } => **next = result,
                _ => unreachable!("only exits with a continuation wait"),
            }
            result = Block { ops, exit };
        }
        result
    }

    fn repeat(&mut self, values: &mut Vec<Slot>, cells: &Cells, ops: &mut Vec<Op>) {
        let Some(at) = self.loops.pop() else { return };
        for (i, (_, known)) in values.iter().enumerate() {
            let held = at.parameters[i];
            self.facts.step((at.id, false, i as i32), held, *known);
        }
        for (&offset, entry) in &at.entry {
            let carried = at.carried.contains(&offset);
            let same = cells
                .get(&offset)
                .is_some_and(|c| (c.ty, c.value) == (entry.ty, entry.value));
            if same && !carried {
                continue;
            }
            let Some((value, known)) = self.compose(ops, cells, offset, entry.ty) else {
                let lost = (at.id, offset);
                Facts::learn(&mut self.facts.changed, &mut self.facts.lost, lost);
                continue;
            };
            if !carried {
                let new = (at.id, offset);
                Facts::learn(&mut self.facts.changed, &mut self.facts.carried, new);
            }
            self.facts.step((at.id, true, offset), entry.known, known);
            values.push((value, known));
        }
        self.loops.push(at);
    }

    fn leave(&mut self, values: &[Slot]) {
        for &(_, known) in values {
            self.facts.escape(known);
        }
        let new: Vec<_> = values.iter().map(|v| Some(v.0)).collect();
        match &mut self.returns {
            None => self.returns = Some(new),
            Some(old) => {
                old.truncate(new.len());
                for (a, b) in old.iter_mut().zip(new) {
                    if *a != b {
                        *a = None;
                    }
                }
            }
        }
    }
}

/// The values an arm yields, after any joins inside it.
fn terminal(mut b: &mut Block) -> &mut Vec<Value> {
    loop {
        match &mut b.exit {
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                b = next;
            }
            Exit::Yield(values) => return values,
            _ => unreachable!("an arm ends in a yield"),
        }
    }
}

fn each_return(b: &mut Block, change: &mut impl FnMut(&mut Vec<Value>)) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &mut b.exit {
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push(next),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, &mut **no]),
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                let mut one = vec![*v];
                change(&mut one);
                *v = one[0];
            }
            Exit::ReturnMany { values, .. } => change(values),
            Exit::TailCall { .. } | Exit::Yield(_) | Exit::Continue(_) => {}
        }
    }
}

/// Attempts before a function keeps its frame. Each one learns something.
const ATTEMPTS: usize = 200;

type Recovered = (Function, Summary, Vec<Option<usize>>);

#[derive(PartialEq, Eq, Hash)]
struct CheckedBody {
    function: Function,
    layout: Option<ir::StackLayout>,
}

type InputCheck = Result<Vec<usize>, ir::Error>;

#[derive(Default)]
struct InputChecks {
    previous: HashMap<CheckedBody, InputCheck>,
    current: HashMap<CheckedBody, InputCheck>,
}

impl InputChecks {
    fn check(
        &mut self,
        function: Function,
        layout: Option<ir::StackLayout>,
    ) -> OccupiedEntry<'_, CheckedBody, InputCheck> {
        match self.current.entry(CheckedBody { function, layout }) {
            Entry::Occupied(entry) => entry,
            Entry::Vacant(entry) => {
                let key = entry.key();
                let used = self
                    .previous
                    .remove(key)
                    .unwrap_or_else(|| ir::checked_inputs(&key.function, key.layout));
                entry.insert_entry(used)
            }
        }
    }

    fn next_pass(&mut self) {
        // Discard candidates the last pass no longer produced.
        self.previous = std::mem::take(&mut self.current);
    }
}

/// `registers` has the register of each result, `extents` what a table says of
/// its inputs. Saved slots are kept in a second round, for the registers that
/// the first one finds only in memory.
#[allow(clippy::too_many_arguments)]
fn recover(
    id: u32,
    f: &Function,
    functions: &BTreeMap<u32, Function>,
    done: &BTreeMap<u32, Summary>,
    registers: &[usize],
    arguments: bool,
    whole: bool,
    layout: Option<ir::StackLayout>,
    extents: &Extents,
    checks: &mut InputChecks,
) -> Option<Recovered> {
    let mut facts = Facts::new(arguments && !whole);
    facts.whole = whole;
    // What to fall back on when no saved slot can be kept.
    let mut plain = None;
    for _ in 0..ATTEMPTS {
        facts.changed = false;

        facts.writes_arguments = false;
        let mut inputs = f.inputs.clone();
        let mut env: Vec<_> = (0..inputs.len()).map(|i| (Value::Slot(i), Other)).collect();
        env[4].1 = Exact(0);
        let mut cells = Cells::new();
        for &word in &facts.arguments {
            if facts.private(4 * word, 4) {
                let cell = Cell {
                    ty: Type::U32,
                    value: Value::Slot(inputs.len()),
                    known: Other,
                };
                cells.insert(4 * word, cell);
            }
            // An unused input is dropped later. Keep the numbering simple.
            inputs.push((format!("arg_{word}"), Type::U32));
        }
        while inputs.len() > f.inputs.len() && ir::reserved_arity(inputs.len()) {
            inputs.push((format!("unused_{}", inputs.len()), Type::U32));
        }
        let mut walk = Walk {
            functions,
            done,
            facts,
            learned: BTreeSet::new(),
            types: inputs.iter().map(|(_, ty)| *ty).collect(),
            loops: Vec::new(),
            seen: 0,
            accesses: 0,
            kept: Vec::new(),
            returns: None,
            arm: None,
        };
        let body = walk.block(&f.body, env, cells);
        facts = walk.facts;

        if !(facts.mixed && facts.alignment.is_none()) && facts.meets() {
            facts = facts.mix(arguments);
            continue;
        }
        if facts.changed {
            continue;
        }
        let same: Vec<_> = walk
            .returns
            .unwrap_or_default()
            .into_iter()
            .map(|v| match v {
                Some(Value::Slot(i)) if i < REGISTERS && i != 4 => Some(i),
                _ => None,
            })
            .collect();
        let restored = |register: usize| {
            let at = registers.iter().position(|&r| r == register);
            at.map(|at| same.get(at) == Some(&Some(register)))
        };
        let saves = facts.saves();
        let mut next = None;
        if facts.keep {
            let lost = |s: &&(i32, usize)| restored(s.1) != Some(true);
            let lost: Vec<_> = saves.iter().filter(lost).map(|s| s.0).collect();
            if !lost.is_empty() {
                facts.unsaved.extend(lost);
                continue;
            }
            if saves.is_empty() {
                return plain;
            }
        } else if !facts.whole {
            let wanted = |s: &&(i32, usize)| !facts.private(s.0, 4) && restored(s.1) == Some(false);
            let wanted: BTreeSet<_> = saves.iter().filter(wanted).map(|s| s.0).collect();
            if !wanted.is_empty() {
                let mut new = Facts::new(arguments);
                new.unsaved = facts.saved.keys().copied().collect();
                new.unsaved.retain(|at| !wanted.contains(at));
                (new.saved, new.keep) = (facts.saved.clone(), true);
                new.mixed = facts.mixed;
                next = Some(new);
            }
        }
        let f = Function { inputs, body };
        // Callers use their own value, so returning it is not a use.
        let mut bare = f.clone();
        each_return(&mut bare.body, &mut |values| {
            for (v, same) in values.iter_mut().zip(&same) {
                if same.is_some() {
                    *v = 0u32.into();
                }
            }
        });
        let checked = checks.check(bare, layout);
        let used = match checked.get() {
            Ok(used) => used,
            Err(e) => {
                if cfg!(test) {
                    println!("unchecked: whole {whole} {e}");
                }
                return plain;
            }
        };
        let summary = Summary {
            reach: reaches(
                id,
                &checked.key().function,
                &|id| done.get(&id).map(|s| &s.reach[..]),
                extents,
            ),
            same,
            used: used.iter().map(|&n| n != 0).collect(),
            registers: Vec::new(),
            arguments: facts.arguments.into_iter().collect(),
            writes_arguments: facts.writes_arguments,
            memory: facts.memory,
        };
        let found = Some((f, summary, walk.kept));
        let Some(next) = next else { return found };
        plain = found;
        facts = next;
    }
    if cfg!(test) {
        println!("unsettled: whole {whole}");
    }
    plain
}

/// Rewrite every function it can, callees first. `fixed` functions run inside
/// another frame and keep it. Of those, `unbalanced` ones return ESP. For each
/// access left, `accesses` gets its original position. `replacing` sees both
/// versions of each rewritten function. Returns how many never settled and
/// kept their frame.
pub(super) fn run(
    functions: &mut BTreeMap<u32, Function>,
    fixed: &BTreeSet<u32>,
    unbalanced: &BTreeSet<u32>,
    names: &BTreeMap<u32, Vec<&'static str>>,
    extents: &Extents,
    accesses: &mut BTreeMap<u32, Vec<Option<usize>>>,
    mut replacing: impl FnMut(u32, &Function, &Function),
) -> usize {
    // Called by a body that cannot be rewritten, so the interface stays.
    let mut closed = BTreeSet::new();
    // A later pass may recover the same candidate body with a different
    // set of closed interfaces. Its standalone input check is still valid.
    let mut checks = InputChecks::default();
    loop {
        let before = closed.len();
        let mut attempt = accesses.clone();
        let (result, stuck) = pass(
            functions,
            fixed,
            unbalanced,
            names,
            extents,
            &mut attempt,
            &mut closed,
            &mut checks,
        );
        if closed.len() == before {
            *accesses = attempt;
            for (id, next) in result {
                let previous = functions.get_mut(&id).unwrap();
                replacing(id, previous, &next);
                *previous = next;
            }
            return stuck;
        }
        checks.next_pass();
    }
}

#[allow(clippy::too_many_arguments)]
fn pass(
    functions: &BTreeMap<u32, Function>,
    fixed: &BTreeSet<u32>,
    unbalanced: &BTreeSet<u32>,
    names: &BTreeMap<u32, Vec<&'static str>>,
    extents: &Extents,
    accesses: &mut BTreeMap<u32, Vec<Option<usize>>>,
    closed: &mut BTreeSet<u32>,
    checks: &mut InputChecks,
) -> (BTreeMap<u32, Function>, usize) {
    let mut done = BTreeMap::new();
    let mut result = BTreeMap::new();
    let mut stuck = 0;
    let calls = super::regions::call_graph(functions);
    let nodes = functions.keys().copied().collect();
    let registers = |id| {
        let register = |name: &&str| INPUTS.iter().position(|n| n == name);
        let extra = names.get(&id).into_iter().flatten().map_while(register);
        std::iter::once(0).chain(extra).collect::<Vec<_>>()
    };
    let mut attempt = |id, done: &BTreeMap<u32, Summary>, open, whole| {
        let layout = (!unbalanced.contains(&id)).then_some(STACK);
        let registers = registers(id);
        let (f, mut summary, kept) = recover(
            id,
            &functions[&id],
            functions,
            done,
            &registers,
            open,
            whole,
            layout,
            extents,
            checks,
        )?;
        summary.registers = registers;
        Some((f, summary, kept))
    };
    for group in ir::components(&calls, &nodes) {
        let recursive = group.len() > 1 || calls[&group[0]].contains(&group[0]);
        if recursive && group.iter().all(|id| !fixed.contains(id)) {
            // Recover each body against the previous contracts of the cycle.
            // Publish the transformed frames only when every call agrees.
            for &id in &group {
                let count = functions[&id].inputs.len();
                done.insert(
                    id,
                    Summary {
                        reach: vec![
                            Reach {
                                range: None,
                                moves: true,
                                // Unknown: with no range nothing reads it.
                                width: 0,
                            };
                            count
                        ],
                        same: Vec::new(),
                        used: vec![false; count],
                        registers: registers(id),
                        arguments: Vec::new(),
                        writes_arguments: false,
                        memory: None,
                    },
                );
            }
            let mut settled = false;
            for _ in 0..group.len() + 32 {
                let next: Option<Vec<_>> = group
                    .iter()
                    .map(|&id| attempt(id, &done, !closed.contains(&id), false))
                    .collect();
                let Some(next) = next else { break };
                settled = group
                    .iter()
                    .zip(&next)
                    .all(|(id, (_, summary, _))| done[id] == *summary);
                for (&id, (f, summary, kept)) in group.iter().zip(next) {
                    done.insert(id, summary);
                    if settled {
                        result.insert(id, f);
                        accesses.insert(id, kept);
                    }
                }
                if settled {
                    break;
                }
            }
            if settled {
                continue;
            }
            for id in &group {
                done.remove(id);
            }
        }
        for id in group {
            let open = !recursive && !closed.contains(&id);
            let whole = fixed.contains(&id);
            let found = attempt(id, &done, open, whole).or_else(|| {
                stuck += usize::from(!whole);
                attempt(id, &done, open, true)
            });
            if let Some((f, summary, kept)) = found {
                accesses.insert(id, kept);
                result.insert(id, f);
                if !whole {
                    done.insert(id, summary);
                }
            } else {
                closed.extend(&calls[&id]);
            }
        }
    }
    (result, stuck)
}

/// How many values a function returns. None if it never does.
pub(super) fn results(b: &Block) -> Option<usize> {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push(next),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Return(_) | Exit::ReturnWithStack { .. } => return Some(1),
            Exit::ReturnMany { values, .. } => return Some(values.len()),
            Exit::TailCall { .. } | Exit::Yield(_) | Exit::Continue(_) => {}
        }
    }
    None
}

/// The input that each result equals at every return, if there is one.
pub(super) fn unchanged_results(b: &Block) -> Vec<Option<usize>> {
    let mut out: Option<Vec<Option<usize>>> = None;
    // The same slot number means the entry value only below the input count.
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        match &b.exit {
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push(next),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::ReturnMany { values, .. } => {
                let input = |v: &Value| match *v {
                    Value::Slot(n) if n < INPUTS.len() => Some(n),
                    _ => None,
                };
                let found = values.iter().map(input);
                out = Some(match out {
                    None => found.collect(),
                    Some(old) => (old.into_iter().zip(found))
                        .map(|(a, b)| a.filter(|_| a == b))
                        .collect(),
                });
            }
            Exit::Return(_) | Exit::ReturnWithStack { .. } => return Vec::new(),
            Exit::TailCall { .. } | Exit::Yield(_) | Exit::Continue(_) => {}
        }
    }
    out.unwrap_or_default()
}

/// Remove results that no caller reads. `keep` has one flag per result.
/// Reports when a return or a call uses a shortened result list.
pub(super) fn drop_results(f: &mut Function, id: u32, keep: &BTreeMap<u32, Vec<bool>>) -> bool {
    let flags = keep.get(&id);
    if let Some(flags) = flags {
        shorten_returns(&mut f.body, flags);
    }
    let env = (0..f.inputs.len()).map(Value::Slot).collect();
    let next = f.inputs.len();
    renumber(&mut f.body, env, next, keep) || flags.is_some()
}

pub(super) fn shorten_returns(b: &mut Block, keep: &[bool]) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        if let Exit::ReturnMany { values, pointer } = &mut b.exit {
            let mut flags = keep.iter();
            values.retain(|_| *flags.next().unwrap_or(&true));
            if let [value] = values[..] {
                b.exit = match *pointer {
                    Some(pointer) => Exit::ReturnWithStack { value, pointer },
                    None => Exit::Return(value),
                };
            }
            continue;
        }
        match &mut b.exit {
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push(next),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, &mut **no]),
            _ => {}
        }
    }
}

/// Remap slots and report whether any call used a shortened result list.
pub(super) fn renumber(
    mut b: &mut Block,
    mut env: Vec<Value>,
    mut next: usize,
    keep: &BTreeMap<u32, Vec<bool>>,
) -> bool {
    let mut shortened = false;
    let push = |env: &mut Vec<Value>, next: &mut usize| {
        env.push(Value::Slot(*next));
        *next += 1;
    };
    loop {
        for op in &mut b.ops {
            op.map_values(&mut |v| match v {
                Value::Slot(i) => env[i],
                v => v,
            });
            if op.produces_value() {
                push(&mut env, &mut next);
            }
        }
        let map = |v: &mut Value| {
            if let Value::Slot(i) = *v {
                *v = env[i];
            }
        };
        let added = b.exit.child_slots();
        if matches!(b.exit, Exit::CallMany { .. }) {
            let Exit::CallMany {
                mut target,
                mut arguments,
                mut results,
                next: mut after,
            } = std::mem::replace(&mut b.exit, Exit::Return(0u32.into()))
            else {
                unreachable!()
            };
            map(&mut target);
            arguments.iter_mut().for_each(map);
            let flags = match target {
                Value::Literal(_, id) if !ir::reserved_arity(arguments.len()) => {
                    keep.get(&(id as u32))
                }
                _ => None,
            };
            if let Some(flags) = flags {
                shortened = true;
                for &kept in flags {
                    if kept {
                        push(&mut env, &mut next);
                    } else {
                        // Nothing reads it.
                        env.push(0u32.into());
                    }
                }
                let mut flags = flags.iter();
                results.retain(|_| *flags.next().unwrap());
            } else {
                (0..added).for_each(|_| push(&mut env, &mut next));
            }
            b.exit = if flags.is_some() && results.len() == 1 {
                Exit::Call {
                    target,
                    arguments,
                    next: std::mem::replace(&mut after, Box::new(Block::returning(0u32.into()))),
                }
            } else {
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next: after,
                }
            };
            let (Exit::Call { next: after, .. } | Exit::CallMany { next: after, .. }) = &mut b.exit
            else {
                unreachable!()
            };
            b = after;
            continue;
        }
        match &mut b.exit {
            Exit::Return(v) => map(v),
            Exit::ReturnWithStack { value, pointer } => {
                map(value);
                map(pointer);
            }
            Exit::ReturnMany { values, pointer } => {
                values.iter_mut().for_each(map);
                pointer.iter_mut().for_each(map);
            }
            Exit::Continue(values) | Exit::Yield(values) => values.iter_mut().for_each(map),
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                map(target);
                arguments.iter_mut().for_each(map);
                pointer.iter_mut().for_each(map);
            }
            Exit::Branch { condition, yes, no } => {
                map(condition);
                shortened |= renumber(yes, env.clone(), next, keep);
                b = no;
                continue;
            }
            Exit::Join {
                condition,
                yes,
                no,
                next: after,
            } => {
                map(condition);
                shortened |= renumber(yes, env.clone(), next, keep);
                shortened |= renumber(no, env.clone(), next, keep);
                (0..added).for_each(|_| push(&mut env, &mut next));
                b = after;
                continue;
            }
            Exit::Loop { initial, body } => {
                initial.iter_mut().for_each(map);
                (0..added).for_each(|_| push(&mut env, &mut next));
                b = body;
                continue;
            }
            Exit::Call {
                target,
                arguments,
                next: after,
            } => {
                map(target);
                arguments.iter_mut().for_each(map);
                push(&mut env, &mut next);
                b = after;
                continue;
            }
            Exit::CallMany { .. } => unreachable!("handled above"),
        }
        return shortened;
    }
}

#[cfg(test)]
mod tests {
    use super::super::calls::{self, Batch, replay};
    use super::*;
    use replay::{Event, Machine, World, differs, mix, word};

    const STACK: u32 = 0x7000_0000;

    #[test]
    fn result_demand_follows_a_callee_whose_inputs_grow() {
        let word = 0u32.into();
        let stack = Value::Slot(4);
        let function = |body| Function {
            inputs: ["left", "right", "count", "base", "stack"]
                .map(|name| (name.into(), Type::U32))
                .into(),
            body,
        };
        let call = |target: u32, first, next| Block {
            ops: vec![],
            exit: Exit::CallMany {
                target: target.into(),
                arguments: vec![first, word, word, word, stack],
                results: vec![Type::U32; 3],
                next: Box::new(next),
            },
        };
        let returns = |extra| Block {
            ops: vec![],
            exit: Exit::ReturnMany {
                values: vec![word, extra, word],
                pointer: Some(stack),
            },
        };
        let root = Block {
            ops: vec![],
            exit: Exit::ReturnWithStack {
                value: Value::Slot(6),
                pointer: stack,
            },
        };
        // The root keeps the relay's second result. The relay then needs
        // the second result from 3, making 3 read its argument from 4.
        let relay = call(4, word, call(3, Value::Slot(6), returns(Value::Slot(9))));
        let mut batch = Batch {
            functions: BTreeMap::from([
                (1, function(call(2, word, root))),
                (2, function(relay)),
                (3, function(returns(Value::Slot(0)))),
                (4, function(returns(7u32.into()))),
            ]),
            extra_registers: (2..=4).map(|id| (id, vec!["ecx", "edx"])).collect(),
            ..Batch::default()
        };
        calls::drop_results(
            &mut batch,
            &super::super::Profile::default(),
            &BTreeSet::new(),
            false,
            &BTreeMap::new(),
            &mut ir::ResultBodies::default(),
        )
        .unwrap();
        assert_eq!(
            batch.extra_registers,
            (2..=4).map(|id| (id, vec!["ecx"])).collect()
        );
        assert_eq!(results(&batch.functions[&4].body), Some(2));
    }

    #[test]
    fn a_blanked_function_keeps_its_first_result_error() {
        let callee = Function {
            inputs: vec![],
            body: Block::returning(Value::Slot(0)),
        };
        let caller = Function {
            inputs: ["left", "right", "count", "base", "stack"]
                .map(|name| (name.into(), Type::U32))
                .into(),
            body: Block {
                ops: vec![],
                exit: Exit::CallMany {
                    target: 2u32.into(),
                    arguments: vec![],
                    results: vec![Type::U32; 2],
                    next: Box::new(Block {
                        ops: vec![],
                        exit: Exit::ReturnWithStack {
                            value: Value::Slot(5),
                            pointer: Value::Slot(4),
                        },
                    }),
                },
            },
        };
        let mut batch = Batch {
            functions: BTreeMap::from([(1, caller), (2, callee)]),
            stack_results: BTreeSet::from([2]),
            extra_registers: BTreeMap::from([(2, vec!["ecx"])]),
            tolerant: true,
            ..Batch::default()
        };
        calls::drop_results(
            &mut batch,
            &super::super::Profile::default(),
            &BTreeSet::new(),
            false,
            &BTreeMap::new(),
            &mut ir::ResultBodies::default(),
        )
        .unwrap();
        assert_eq!(
            batch.failed[&1],
            "result analysis at 0x1: entry: tuple call requires a linked target"
        );
        assert_eq!(
            batch.failed[&2],
            "result analysis at 0x2: entry: slot is not defined on this path"
        );
    }

    /// Stack traffic is what the pass removes. Compare everything else.
    fn visible(trace: Vec<Event>) -> Vec<Event> {
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let keep =
            |e: &Event| !matches!(*e, Event::Read(at, _) | Event::Write(at, ..) if stack(at));
        trace.into_iter().filter(keep).collect()
    }

    /// The first stack read that found something else than it would have
    /// before the pass, to explain a difference.
    fn stale(before: &[Event], after: &[Event]) -> String {
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let seen =
            |e: &Event| !matches!(*e, Event::Read(at, _) | Event::Write(at, ..) if stack(at));
        // Stack contents each time something visible happens.
        let mut old = BTreeMap::<u32, Vec<(usize, u8)>>::new();
        let mut now = 0;
        for e in before {
            now += usize::from(seen(e));
            if let Event::Write(at, n, v) = *e
                && stack(at)
            {
                for b in 0..n {
                    let list = old.entry(at + b).or_default();
                    list.push((now, (v >> (8 * b)) as u8));
                }
            }
        }
        let mut new = BTreeMap::new();
        now = 0;
        for e in after {
            now += usize::from(seen(e));
            match *e {
                Event::Write(at, n, v) if stack(at) => {
                    new.extend((0..n).map(|b| (at + b, (v >> (8 * b)) as u8)));
                }
                Event::Read(at, n) if stack(at) => {
                    for at in at..at + n {
                        let list = old.get(&at).map_or(&[][..], Vec::as_slice);
                        let end = list.partition_point(|x| x.0 <= now);
                        let start = list[..end].partition_point(|x| x.0 < now);
                        let last = list[..start].last().map(|x| x.1);
                        let here = new.get(&at).copied();
                        let fits =
                            here == last || list[start..end].iter().any(|x| Some(x.1) == here);
                        if !fits {
                            return format!("stale {at:x} at {now}: {last:x?} / {here:x?}");
                        }
                    }
                }
                _ => {}
            }
        }
        String::new()
    }

    /// Whether the stale address lies in one long sequential read. With a
    /// made-up length, a copy runs out of its local and over the saved
    /// registers and return address. No caller of the original does that.
    fn overruns(after: &[Event], stale: &str) -> bool {
        let Some(at) = stale.split(' ').nth(1) else {
            return false;
        };
        let at = u32::from_str_radix(at, 16).unwrap();
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let (mut low, mut high, mut words) = (0, 0, 0);
        for e in after {
            let Event::Read(here, n) = *e else { continue };
            if !stack(here) {
                continue;
            }
            (low, high, words) = if here == high {
                (low, here + n, words + 1)
            } else if here + n == low {
                (here, high, words + 1)
            } else {
                (here, here + n, 1)
            };
            if words >= 16 && (low..high).contains(&at) {
                return true;
            }
        }
        false
    }

    /// Run one function before and after, callees included. The sums count
    /// returns, events, host calls that saw other private words, and overruns.
    type Values = Option<Vec<replay::Word>>;

    /// Run both forms on the same input, with the stack at `stack`.
    fn run<'a>(
        id: u32,
        worlds: [&'a World; 2],
        image: &'a (dyn Fn(u32) -> Option<u8> + Sync),
        seed: u64,
        stack: u32,
        given: &BTreeMap<u32, u8>,
    ) -> (Machine<'a>, Machine<'a>, Values, Values) {
        let [mut a, mut b] = worlds.map(|w| {
            let mut m = Machine::new(seed, image);
            m.world = Some(w);
            m.clears_frames = true;
            m.given.clone_from(given);
            m
        });
        let [old, new] = worlds.map(|w| &w.functions[&id]);
        let mut inputs: Vec<_> = (0..old.inputs.len() as u64)
            .map(|n| word(seed ^ n.wrapping_mul(0x1234_5678_9abc_def1)))
            .collect();
        inputs[4] = stack;
        let left = a.run(old, &inputs);
        for (name, _) in &new.inputs[old.inputs.len()..] {
            inputs.push(b.argument(name, stack));
        }
        let right = b.run(new, &inputs);
        (a, b, left, right)
    }

    fn events(m: &Machine<'_>) -> Vec<Event> {
        let mut t = visible(m.trace.clone());
        if let Some(Event::Return(v)) = t.last_mut() {
            v.clear();
        }
        t
    }

    /// A made-up number can happen to point into the made-up stack. Move the
    /// stack, with its contents, and only real frame addresses move along. A
    /// fault of the pass is still there afterwards.
    fn coincidence(
        id: u32,
        worlds: [&World; 2],
        image: &(dyn Fn(u32) -> Option<u8> + Sync),
        seed: u64,
        first: &BTreeMap<u32, u8>,
        reached: usize,
    ) -> bool {
        [0x12_3450, 0x65_4320].into_iter().all(|by| {
            let moved = first
                .range(STACK - 0x100_0000..STACK + 0x1_0000)
                .map(|(&at, &b)| (at - by, b))
                .collect();
            let (a, b, ..) = run(id, worlds, image, seed, STACK - by, &moved);
            let [x, y] = [events(&a), events(&b)];
            x.len() > reached && differs(&x, &y).is_none()
        })
    }

    /// The stale byte belongs to the return address of a finished call, so
    /// the original reads a local that it never set.
    fn return_address(before: &[Event], stale: &str, image: &dyn Fn(u32) -> Option<u8>) -> bool {
        let mut words = stale.split(' ').skip(1);
        let at = words.next().and_then(|w| u32::from_str_radix(w, 16).ok());
        let now = words
            .nth(1)
            .and_then(|w| w.trim_end_matches(':').parse::<usize>().ok());
        let (Some(at), Some(now)) = (at, now) else {
            return false;
        };
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let (mut seen, mut last) = (0, None);
        for e in before {
            match *e {
                Event::Write(to, n, v) if stack(to) => {
                    if seen <= now && (to..to + n).contains(&at) {
                        last = Some((n, v));
                    }
                }
                Event::Read(from, _) if stack(from) => {}
                _ => seen += 1,
            }
        }
        // The bytes in front of it are a direct call.
        last.is_some_and(|(n, v)| n == 4 && image((v as u32).wrapping_sub(5)) == Some(0xe8))
    }

    /// A call was made after the stale byte was last written, with its return
    /// address above that byte. The byte was then below the stack pointer, so
    /// the original reads a local that it never set.
    fn dead(before: &[Event], stale: &str, image: &dyn Fn(u32) -> Option<u8>) -> bool {
        let mut words = stale.split(' ').skip(1);
        let at = words.next().and_then(|w| u32::from_str_radix(w, 16).ok());
        let now = words
            .nth(1)
            .and_then(|w| w.trim_end_matches(':').parse::<usize>().ok());
        let (Some(at), Some(now)) = (at, now) else {
            return false;
        };
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let (mut seen, mut called) = (0, false);
        for e in before {
            match *e {
                Event::Write(to, n, v) if stack(to) => {
                    if (to..to + n).contains(&at) {
                        called = false;
                    } else if n == 4 && to > at {
                        called |= image((v as u32).wrapping_sub(5)) == Some(0xe8);
                    }
                }
                Event::Read(from, n) if stack(from) => {
                    if seen == now && called && (from..from + n).contains(&at) {
                        return true;
                    }
                }
                _ => seen += 1,
            }
        }
        false
    }

    /// The function wrote over its own return address before the difference.
    /// The original could not have returned from there.
    fn lost_return(before: &[Event], reached: usize) -> bool {
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let mut seen = 0;
        for e in before {
            match *e {
                Event::Write(at, n, _) if stack(at) => {
                    if at < STACK + 4 && at + n > STACK {
                        return true;
                    }
                }
                Event::Read(at, _) if stack(at) => {}
                _ => seen += 1,
            }
            if seen > reached {
                break;
            }
        }
        false
    }

    /// A loop over consecutive words ran across a return address before it
    /// reached the stale byte. No working program does that, so its length
    /// was made up.
    fn smashes(before: &[Event], stale: &str, image: &dyn Fn(u32) -> Option<u8>) -> bool {
        let at = stale.split(' ').nth(1);
        let Some(at) = at.and_then(|w| u32::from_str_radix(w, 16).ok()) else {
            return false;
        };
        let stack = |at: u32| (STACK - 0x100_0000..STACK + 0x1_0000).contains(&at);
        let mut words = BTreeMap::new();
        let (mut next, mut smashed) = (0, false);
        for e in before {
            let Event::Write(to, 4, v) = *e else { continue };
            if !stack(to) {
                continue;
            }
            smashed &= to == next;
            let old = words.insert(to, v as u32);
            smashed |=
                to == next && old.is_some_and(|v: u32| image(v.wrapping_sub(5)) == Some(0xe8));
            next = to + 4;
            if smashed && (to..to + 4).contains(&at) {
                return true;
            }
        }
        false
    }

    fn compare(
        id: u32,
        worlds: [&World; 2],
        cleanup: &BTreeMap<u32, u16>,
        image: &(dyn Fn(u32) -> Option<u8> + Sync),
        seeds: u64,
    ) -> Result<[usize; 6], String> {
        let mut sums = [0; 6];
        for seed in 0..seeds {
            let seed = mix(seed ^ u64::from(id) << 8);
            let (a, b, left, right) = run(id, worlds, image, seed, STACK, &BTreeMap::new());
            if std::env::var_os("OXIDISE_ONLY").is_some() {
                println!("trace {id:08x} before {:x?}", a.trace);
                println!("trace {id:08x} after {:x?}", b.trace);
            }
            let mut difference = None;
            for (n, (x, y)) in a.stubs.iter().zip(&b.stubs).enumerate() {
                let known = cleanup
                    .get(&x.target)
                    .map_or(0, |n| usize::from(n / 4).min(16));
                if (x.target, x.registers) != (y.target, y.registers)
                    || x.stack[..known] != y.stack[..known]
                {
                    difference = Some(format!("host call {n}: {x:x?} / {y:x?}"));
                    break;
                }
                sums[2] += usize::from(x.stack[..4] != y.stack[..4]);
            }
            if let (Some(x), Some(y)) = (left, right) {
                sums[0] += 1;
                let [old, new] = worlds.map(|w| {
                    let extra = w.extra.get(&id).cloned().unwrap_or_default();
                    [vec!["eax"], extra].concat()
                });
                for (name, v) in new.iter().zip(&y) {
                    let at = old.iter().position(|n| n == name);
                    if at.is_none_or(|at| x[at].bits != v.bits) && !name.starts_with("st") {
                        difference.get_or_insert(format!("result {name}: {x:x?} / {y:x?}"));
                    }
                }
            }
            let [x, y] = [events(&a), events(&b)];
            sums[1] += x.len();
            if let Some(at) = differs(&x, &y) {
                difference = Some(format!("event {at}: {:x?} / {:x?}", x.get(at), y.get(at)));
            }
            let Some(difference) = difference else {
                continue;
            };
            let stale = stale(&a.trace, &b.trace);
            let reached = differs(&x, &y).unwrap_or(0);
            if overruns(&b.trace, &stale)
                || smashes(&a.trace, &stale, image)
                || lost_return(&a.trace, reached)
            {
                sums[3] += 1;
            } else if return_address(&a.trace, &stale, image) || dead(&a.trace, &stale, image) {
                sums[4] += 1;
            } else if coincidence(id, worlds, image, seed, &a.first, reached) {
                sums[5] += 1;
            } else {
                return Err(format!("{stale} {difference}"));
            }
        }
        Ok(sums)
    }

    fn worlds(batch: &mut Batch, profile: &super::super::Profile) -> [World; 2] {
        let world = |b: &Batch| World {
            functions: b.functions.clone(),
            extra: b.extra_registers.clone(),
        };
        let before = world(batch);
        let none = BTreeSet::new();
        let mut result_bodies = ir::ResultBodies::default();
        if std::env::var_os("OXIDISE_RESULTS").is_some() {
            calls::drop_results(
                batch,
                profile,
                &none,
                false,
                &BTreeMap::new(),
                &mut result_bodies,
            )
            .unwrap();
        } else {
            calls::recover_frames(batch, profile, &none, false, &mut result_bodies).unwrap();
        }
        [before, world(batch)]
    }

    /// Push EBP, pass the address of a local and `argument` to a host function
    /// that pops `bytes`, then return the local and `ebp`, by default the
    /// popped one. `also` goes to the slot of the push.
    fn saves(argument: Value, bytes: u32, also: Option<Value>, ebp: Option<Value>) -> Function {
        let slot = |n: u32| Op::Binary(Binary::Sub, Value::Slot(4), n.into());
        let put = |at, value| Op::Store {
            address: Value::Slot(at),
            value,
        };
        let get = |at| Op::Load {
            address: Value::Slot(at),
            ty: Type::U32,
        };
        // Slots 8 to 12: the push, the local, two arguments, the return address.
        let mut ops: Vec<_> = [4, 8, 12, 16, 20].map(slot).into();
        ops.extend([
            put(8, Value::Slot(5)),
            put(10, argument),
            put(11, Value::Slot(9)),
        ]);
        ops.extend(also.map(|v| put(8, v)));
        ops.push(put(12, 0x1000u32.into()));
        let mut arguments: Vec<_> = (0..8).map(Value::Slot).collect();
        arguments[4] = Value::Slot(12);
        arguments[5] = 7u32.into();
        arguments.extend([0x1000, bytes].map(Value::from));
        // Its results are slots 13 to 19.
        let next = Block {
            ops: vec![get(9), get(8)],
            exit: Exit::ReturnMany {
                values: vec![Value::Slot(20), ebp.unwrap_or(Value::Slot(21))],
                pointer: Some(Value::Slot(4)),
            },
        };
        let exit = Exit::CallMany {
            target: 0x2000u32.into(),
            arguments,
            results: vec![Type::U32; RESULTS.len()],
            next: Box::new(next),
        };
        Function {
            inputs: INPUTS.map(|name| (name.into(), Type::U32)).into(),
            body: Block { ops, exit },
        }
    }

    /// What it returns as EBP after the pass, and how many stores and loads
    /// are left.
    fn kept(f: Function) -> (Value, usize, usize) {
        let mut functions = BTreeMap::from([(1, f)]);
        let none = BTreeSet::new();
        let names = BTreeMap::from([(1, vec!["ebp"])]);
        let extents = Extents::new();
        let mut kept = BTreeMap::new();
        let stuck = super::run(
            &mut functions,
            &none,
            &none,
            &names,
            &extents,
            &mut kept,
            |_, _, _| {},
        );
        assert_eq!(stuck, 0);
        let Exit::CallMany { next, .. } = &functions[&1].body.exit else {
            panic!("the call stays");
        };
        let Exit::ReturnMany { values, .. } = &next.exit else {
            panic!("both results stay");
        };
        let ops = || functions[&1].body.ops.iter().chain(&next.ops);
        (
            values[1],
            ops().filter(|op| matches!(op, Op::Store { .. })).count(),
            ops().filter(|op| matches!(op, Op::Load { .. })).count(),
        )
    }

    const EBP: Value = Value::Slot(5);

    #[test]
    fn a_saved_register_stays_a_value_beside_an_exposed_local() {
        // Both arguments and the return address are stored, the local is read.
        assert_eq!(kept(saves(3u32.into(), 8, None, None)), (EBP, 3, 1));
        assert_eq!(kept(saves(3u32.into(), 0, None, None)), (EBP, 3, 1));
    }

    #[test]
    fn a_saved_slot_with_another_store_stays_in_memory() {
        let (ebp, stores, loads) = kept(saves(3u32.into(), 8, Some(9u32.into()), None));
        assert_ne!(ebp, EBP);
        assert_eq!((stores, loads), (5, 2));
    }

    #[test]
    fn a_stored_register_that_restores_nothing_stays_in_memory() {
        // The argument holds the entry value too.
        let (ebp, stores, loads) = kept(saves(EBP, 0, None, None));
        assert_ne!(ebp, EBP);
        assert_eq!((stores, loads), (4, 2));
        // The register never changed, so the slot is no save.
        assert_eq!(kept(saves(3u32.into(), 0, None, Some(EBP))), (EBP, 4, 2));
        // The host callee pops the slot with its arguments.
        assert_eq!(kept(saves(3u32.into(), 16, None, None)).1, 4);
    }

    fn from_stack(by: Binary, n: u32) -> Op {
        Op::Binary(by, Value::Slot(4), n.into())
    }

    fn put(at: usize, value: u32) -> Op {
        Op::Store {
            address: Value::Slot(at),
            value: value.into(),
        }
    }

    fn get(at: usize) -> Op {
        Op::Load {
            address: Value::Slot(at),
            ty: Type::U32,
        }
    }

    fn plain(ops: Vec<Op>, exit: Exit) -> Function {
        Function {
            inputs: INPUTS.map(|name| (name.into(), Type::U32)).into(),
            body: Block { ops, exit },
        }
    }

    /// Return one slot, with the stack pointer as it was.
    fn give(value: usize) -> Exit {
        Exit::ReturnWithStack {
            value: Value::Slot(value),
            pointer: Value::Slot(4),
        }
    }

    /// What the last function returns on its last path after the pass.
    fn returned(all: Vec<Function>, extents: &Extents) -> Value {
        let last = all.len() as u32;
        let mut functions: BTreeMap<_, _> = (1..).zip(all).collect();
        let none = BTreeSet::new();
        let names = BTreeMap::new();
        let mut kept = BTreeMap::new();
        let stuck = super::run(
            &mut functions,
            &none,
            &none,
            &names,
            extents,
            &mut kept,
            |_, _, _| {},
        );
        assert_eq!(stuck, 0);
        let mut b = &functions[&last].body;
        loop {
            b = match &b.exit {
                Exit::Call { next, .. } | Exit::Loop { body: next, .. } => next,
                Exit::Branch { no, .. } => no,
                Exit::ReturnWithStack { value, .. } => return *value,
                exit => panic!("no such exit: {exit:?}"),
            };
        }
    }

    const NINE: Value = Value::Literal(Type::U32, 9);

    /// Give a function the address of a local in ECX, then return the word 8
    /// above it, which is set to nine before.
    fn beside(callee: Vec<Op>, extents: &Extents) -> Value {
        let mut arguments: Vec<_> = (0..8).map(Value::Slot).collect();
        (arguments[1], arguments[4]) = (Value::Slot(8), Value::Slot(10));
        // Slots 8 to 10: the local, the word, the return address.
        let mut ops: Vec<_> = [16, 8, 20].map(|n| from_stack(Binary::Sub, n)).into();
        ops.extend([put(8, 5), put(9, 9), put(10, 0x1000)]);
        let next = Block {
            ops: vec![get(9)],
            exit: give(12),
        };
        let exit = Exit::Call {
            target: 1u32.into(),
            arguments,
            next: Box::new(next),
        };
        // The callee returns EAX.
        returned(vec![plain(callee, give(0)), plain(ops, exit)], extents)
    }

    fn behind(by: Value) -> Op {
        Op::Binary(Binary::Add, Value::Slot(1), by)
    }

    #[test]
    fn a_callee_exposes_only_the_bytes_it_can_touch() {
        let none = Extents::new();
        assert_eq!(beside(vec![get(1), put(1, 3)], &none), NINE);
        assert_eq!(beside(vec![behind(4u32.into()), put(8, 3)], &none), NINE);
        // The last word is the one beside the local.
        assert_ne!(beside(vec![behind(8u32.into()), put(8, 3)], &none), NINE);
        // At a distance that nothing bounds.
        assert_ne!(beside(vec![behind(Value::Slot(2)), put(8, 3)], &none), NINE);
        // Someone can use the copy later.
        let keep = Op::Store {
            address: 0x50_0000u32.into(),
            value: Value::Slot(1),
        };
        assert_ne!(beside(vec![keep], &none), NINE);
    }

    #[test]
    fn a_declared_size_bounds_a_pointer_that_is_kept_but_not_one_that_steps() {
        let sized = |n| Extents::from([((1, "ecx".to_owned()), n)]);
        let keep = Op::Store {
            address: 0x50_0000u32.into(),
            value: Value::Slot(1),
        };
        assert_eq!(beside(vec![keep], &sized(8)), NINE);
        assert_ne!(beside(vec![keep], &sized(12)), NINE);
        // The table and the code disagree.
        assert_ne!(beside(vec![keep, behind(8u32.into()), put(8, 3)], &sized(8)), NINE);
        // It can be the first of a row.
        let step = vec![keep, behind(Value::Slot(2)), put(8, 3)];
        assert_ne!(beside(step, &sized(8)), NINE);
    }

    /// Set a word to nine, step a pointer from above it through a loop that
    /// writes, and return the word.
    fn stepped(by: u32) -> Value {
        let last = Block {
            ops: vec![get(9)],
            exit: give(13),
        };
        let again = Block {
            ops: Vec::new(),
            exit: Exit::Continue(vec![Value::Slot(11)]),
        };
        // Slot 10 is the pointer.
        let body = Block {
            ops: vec![
                put(10, 0),
                Op::Binary(Binary::Add, Value::Slot(10), by.into()),
                Op::Binary(Binary::Ult, Value::Slot(11), Value::Slot(4)),
            ],
            exit: Exit::Branch {
                condition: Value::Slot(12),
                yes: Box::new(again),
                no: Box::new(last),
            },
        };
        let mut ops: Vec<_> = [16, 20].map(|n| from_stack(Binary::Sub, n)).into();
        ops.push(put(9, 9));
        let exit = Exit::Loop {
            initial: vec![Value::Slot(8)],
            body: Box::new(body),
        };
        returned(vec![plain(ops, exit)], &Extents::new())
    }

    #[test]
    fn a_pointer_that_only_goes_up_leaves_the_slots_below_alone() {
        assert_eq!(stepped(4), NINE);
        assert_ne!(stepped(4u32.wrapping_neg()), NINE);
    }

    /// Round the stack pointer down 4 below the entry, set a word 8 below that
    /// to nine and return it. `also` is another word, from the entry.
    fn aligned(also: Option<u32>, mask: u32) -> Value {
        let mut ops = vec![
            from_stack(Binary::Sub, 4),
            Op::Binary(Binary::And, Value::Slot(8), mask.into()),
            Op::Binary(Binary::Sub, Value::Slot(9), 8u32.into()),
            from_stack(Binary::Sub, also.unwrap_or(4)),
            put(10, 9),
            put(11, 1),
        ];
        ops.push(get(10));
        returned(vec![plain(ops, give(12))], &Extents::new())
    }

    #[test]
    fn a_rounded_frame_has_slots_of_its_own() {
        assert_eq!(aligned(None, 0xffff_fff0), NINE);
        // This word can be the same one.
        assert_ne!(aligned(Some(12), 0xffff_fff0), NINE);
        // That does not round.
        assert_ne!(aligned(None, 0xffff_ff0f), NINE);
    }

    #[test]
    fn an_object_in_the_frame_still_goes_to_its_method() {
        use super::super::methods::{BASE, held};
        // Or to the call of what its third word holds.
        let calls = [held::ARGUMENT, held::MAKE, held::ANSWER].map(|mark| mark + 8);
        for mark in calls.into_iter().chain([BASE + 16]) {
            let ops = vec![
                from_stack(Binary::Sub, 16),
                Op::Binary(Binary::Add, Value::Slot(8), mark.into()),
                put(9, 1),
            ];
            let mut functions = BTreeMap::from([(1, plain(ops, give(0)))]);
            let none = BTreeSet::new();
            let (names, extents) = (BTreeMap::new(), Extents::new());
            let mut kept = BTreeMap::new();
            super::run(
                &mut functions,
                &none,
                &none,
                &names,
                &extents,
                &mut kept,
                |_, _, _| {},
            );
            let ops = functions[&1].body.ops.iter();
            assert_eq!(ops.filter(|op| matches!(op, Op::Store { .. })).count(), 1);
        }
    }

    /// OXIDISE_IMAGE=game.xbe OXIDISE_PROFILE=p.toml cargo test --release
    /// private_frames -- --ignored --nocapture
    /// With OXIDISE_RESULTS=1 only unread results are dropped.
    #[test]
    #[ignore = "needs an image"]
    fn private_frames_keep_the_behaviour_of_every_function() {
        let var = |name| std::env::var_os(name);
        let bytes = std::fs::read(var("OXIDISE_IMAGE").expect("OXIDISE_IMAGE")).unwrap();
        let mut profile = super::super::Profile::default();
        profile.analysis.bridge_calls = true;
        if let Some(path) = var("OXIDISE_PROFILE") {
            let text = std::fs::read_to_string(path).unwrap();
            profile = super::super::Profile::from_toml(&text).unwrap();
            profile.analysis.bridge_calls = true;
        }
        let mut image = super::super::image::Image::parse(&bytes).unwrap();
        let mut externals = super::super::Externals::default();
        if let Some(path) = var("OXIDISE_ENTRIES") {
            let listed = std::fs::read_to_string(path).unwrap();
            externals.add_entries(&listed).unwrap();
            externals.seed(&mut image).unwrap();
        }
        let found = image.discover(&profile.analysis).unwrap();
        let slots = externals.resolve(&image, &profile, &found).unwrap();
        let mut batch = calls::lower(&found, &profile, &slots, &image).unwrap();
        let time = std::time::Instant::now();
        let [before, after] = worlds(&mut batch, &profile);
        println!("recovered in {:?}", time.elapsed());
        let byte = |at: u32| {
            let s = image.section(at)?;
            s.bytes.get((at - s.base) as usize).copied()
        };
        let f80 = |id: &&u32| {
            before.functions[id]
                .inputs
                .iter()
                .all(|(_, t)| *t != Type::F80)
        };
        let mut ids: Vec<_> = before.functions.keys().filter(f80).copied().collect();
        if let Ok(only) = std::env::var("OXIDISE_ONLY") {
            let only: Vec<_> = only
                .split(',')
                .map(|s| u32::from_str_radix(s, 16))
                .collect();
            ids.retain(|id| only.contains(&Ok(*id)));
            for id in &ids {
                println!("before {id:08x} {:#?}", before.functions[id]);
                println!("after {id:08x} {:#?}", after.functions[id]);
            }
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let work = || {
            let (mut same, mut sums, mut bad) = (0, [0; 6], Vec::new());
            while let Some(&id) = ids.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                match compare(id, [&before, &after], &batch.bridges, &byte, 12) {
                    Ok(n) => {
                        same += 1;
                        (0..6).for_each(|i| sums[i] += n[i]);
                    }
                    Err(e) => bad.push((id, e)),
                }
            }
            (same, sums, bad)
        };
        let parts: Vec<_> = std::thread::scope(|s| {
            let spawn = |_| {
                let deep = std::thread::Builder::new().stack_size(256 << 20);
                deep.spawn_scoped(s, work).unwrap()
            };
            let threads: Vec<_> = (0..4).map(spawn).collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        let mut bad: Vec<_> = parts.iter().flat_map(|p| &p.2).collect();
        bad.sort();
        // Start with the ones that no other difference explains.
        let failed: BTreeSet<_> = bad.iter().map(|b| b.0).collect();
        // Differences that a person has traced to the made-up input.
        let examined = std::env::var("OXIDISE_EXAMINED").unwrap_or_default();
        let mut open = 0;
        for (id, line) in &bad {
            let mut below = Vec::new();
            let body = &before.functions[id].body;
            super::super::regions::callees(body, &before.functions, &mut below);
            if !below.iter().any(|c| c != id && failed.contains(c)) {
                println!("{id:08x} {}", &line[..line.len().min(900)]);
                open += usize::from(!examined.contains(&format!("{id:08x}")));
            }
        }
        let sum = |i: usize| parts.iter().map(|p| p.1[i]).sum::<usize>();
        println!(
            "{} functions match, {} returns, {} events, {} host calls see other private words, {} runs left out for running over a frame, {} for reading an old return address, {} for numbers that point into the stack, {} differ",
            parts.iter().map(|p| p.0).sum::<usize>(),
            sum(0),
            sum(1),
            sum(2),
            sum(3),
            sum(4),
            sum(5),
            bad.len()
        );
        let stack = |w: &World| {
            let uses = |f: &&Function| ir::checked_inputs(f, super::STACK).is_ok_and(|u| u[4] != 0);
            w.functions.values().filter(uses).count()
        };
        println!(
            "stack inputs: {} before, {} after",
            stack(&before),
            stack(&after)
        );
        assert_eq!(open, 0);
    }
}
