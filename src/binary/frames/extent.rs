//! How far behind each input a finished function reaches.
//!
//! A caller that passes the address of a local needs to know which bytes the
//! callee can touch. That is certain if the callee, and all it hands the
//! address to, only reads and writes at distances that the code gives and
//! keeps no copy. Then nothing outside those bytes can change through it, now
//! or later.
use super::{
    Extents,
    bounds::Bounds,
    initialization::{Effects, Initialization},
    mark,
};
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};

/// Position of ESP among the inputs. It has rules of its own.
const POINTER: usize = 4;

/// What a caller has to assume about one input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::binary) struct Reach {
    /// The bytes behind it that can be read or written, and nothing else
    /// happens to it. None if anything can.
    pub range: Option<(i32, i32)>,
    /// It moves by a distance that the code does not give, or comes back.
    pub moves: bool,
    /// Largest width of a single access, including those by callees.
    pub width: u32,
}

/// An input, a fixed displacement, and the largest additional byte index.
type Origin = Option<(usize, i32, u32)>;

#[derive(Clone, Copy, Default)]
struct Use {
    range: Option<(i32, i32)>,
    /// A copy goes where it cannot be followed.
    kept: bool,
    moves: bool,
    width: u32,
}

/// What was found for the inputs of a finished function.
type Found<'a> = &'a dyn Fn(u32) -> Option<&'a [Reach]>;
type Initialized<'a> = &'a dyn Fn(u32) -> Option<&'a Initialization>;

struct Follow<'a> {
    done: Found<'a>,
    bounds: Option<Bounds>,
    initialization: Option<(Effects, Initialized<'a>)>,
    uses: Vec<Use>,
    from: Vec<Origin>,
    types: Vec<Type>,
    /// The parameters of each loop around this place.
    loops: Vec<Vec<Origin>>,
    arm: Option<Vec<(Origin, Type)>>,
}

/// One for each input of `f`, whose returns leave out what a caller already
/// has. An extent in `declared` holds for a pointer that is kept or handed on
/// out of sight, but not if a function here steps or indexes it: that could
/// be the first of a row.
pub(in crate::binary) fn reaches<'a>(
    id: u32,
    f: &Function,
    done: Found<'a>,
    declared: &Extents,
) -> Vec<Reach> {
    measure(id, f, done, declared, None).0
}

/// A frame local may move only if no callee retains or observes its address.
pub(in crate::binary) fn local_reaches<'a>(
    f: &Function,
    done: Found<'a>,
    initialized: Initialized<'a>,
) -> (Vec<Reach>, Initialization) {
    measure(0, f, done, &Extents::new(), Some(initialized))
}

fn measure<'a>(
    id: u32,
    f: &Function,
    done: Found<'a>,
    declared: &Extents,
    initialized: Option<Initialized<'a>>,
) -> (Vec<Reach>, Initialization) {
    let count = f.inputs.len();
    let mut follow = Follow {
        done,
        bounds: initialized.map(|_| Bounds::new(count)),
        initialization: initialized.map(|known| (Effects::default(), known)),
        uses: vec![Use::default(); count],
        from: (0..count)
            .map(|i| (i != POINTER).then_some((i, 0, 0)))
            .collect(),
        types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
        loops: Vec::new(),
        arm: None,
    };
    follow.block(&f.body);
    let mut out = Vec::new();
    for (i, (name, _)) in f.inputs.iter().enumerate() {
        let u = follow.uses[i];
        let moves = i == POINTER || u.moves;
        let seen = u.range.unwrap_or((0, 0));
        let bytes = declared.get(&(id, name.clone()));
        let bytes = bytes.and_then(|&n| i32::try_from(n).ok());
        let range = match (moves, u.kept) {
            (true, _) => None,
            (_, false) => Some(seen),
            // What it does itself has to agree with the table.
            _ => bytes
                .filter(|&n| seen.0 >= 0 && seen.1 <= n)
                .map(|n| (0, n)),
        };
        out.push(Reach {
            range,
            moves,
            width: u.width,
        });
    }
    let init = follow
        .initialization
        .map(|(effects, _)| effects.summarize(&f.body));
    (out, init.unwrap_or_default())
}

impl Follow<'_> {
    fn access(&mut self, from: Origin, width: i32, write: bool) {
        if let Some((effects, _)) = &mut self.initialization
            && let Some((base, at, by)) = from
        {
            effects.access(base, at, width, by as i32, None, write);
        }
    }

    fn get(&self, v: Value) -> Origin {
        match v {
            Value::Slot(i) => self.from[i],
            Value::Literal(..) => None,
        }
    }

    fn ty(&self, v: Value) -> Type {
        match v {
            Value::Slot(i) => self.types[i],
            Value::Literal(ty, _) => ty,
        }
    }

    fn push(&mut self, from: Origin, ty: Type, def: Option<Op>) {
        self.from.push(from);
        self.types.push(ty);
        if let Some(bounds) = &mut self.bounds {
            bounds.defs.push(def);
        }
    }

    fn keep(&mut self, from: Origin) {
        if let Some((input, ..)) = from {
            self.uses[input].kept = true;
        }
    }

    fn lose(&mut self, from: Origin) {
        if let Some((input, ..)) = from {
            self.uses[input].moves = true;
        }
    }

    /// The same distance both ways, or it is lost.
    fn meet(&mut self, a: Origin, b: Origin) -> Origin {
        if a == b {
            return a;
        }
        self.lose(a);
        self.lose(b);
        None
    }

    fn touch(&mut self, from: Origin, start: i32, end: i32, width: u32) {
        let Some((input, at, by)) = from else { return };
        if start >= end {
            return;
        }
        let end = at.checked_add(end).and_then(|n| n.checked_add(by as i32));
        let (Some(start), Some(end)) = (at.checked_add(start), end) else {
            return self.lose(from);
        };
        let range = &mut self.uses[input].range;
        let old = range.unwrap_or((start, end));
        *range = Some((old.0.min(start), old.1.max(end)));
        self.uses[input].width = self.uses[input].width.max(width);
    }

    fn indexed(&mut self, a: Value, b: Value, x: Origin, y: Origin) -> Origin {
        let bounds = self.bounds.as_ref()?;
        let from = match (x, y) {
            (Some(from), _) if y.is_none() || bounds.upper(a, &self.types).is_none() => {
                (from, bounds.upper(b, &self.types)?, y)
            }
            (_, Some(from)) if x.is_none() || bounds.upper(b, &self.types).is_none() => {
                (from, bounds.upper(a, &self.types)?, x)
            }
            _ => return None,
        };
        let ((input, at, by), more, used_as_index) = from;
        let by = by.checked_add(more)?;
        if by >= super::LONGEST as u32 {
            return None;
        }
        self.lose(used_as_index);
        Some((input, at, by))
    }

    /// Where the result of an operation points.
    fn op(&mut self, op: Op) -> Origin {
        let bytes = |ty: Type| ty.bits() as i32 / 8;
        match op {
            Op::Binary(which @ (Binary::Add | Binary::Sub), a, b) => {
                let (x, y) = (self.get(a), self.get(b));
                let (from, by) = match (x, y, a, b) {
                    (Some(x), _, _, Value::Literal(_, n)) => (x, n as u32 as i32),
                    (_, Some(y), Value::Literal(_, n), _) if which == Binary::Add => {
                        (y, n as u32 as i32)
                    }
                    _ => {
                        if which == Binary::Add
                            && let Some(from) = self.indexed(a, b, x, y)
                        {
                            return Some(from);
                        }
                        self.lose(x);
                        self.lose(y);
                        return None;
                    }
                };
                if which == Binary::Add && mark(by) {
                    // The object goes to one of its methods, or its field
                    // makes a call.
                    self.keep(Some(from));
                    return None;
                }
                let at = match which {
                    Binary::Add => from.1.checked_add(by),
                    _ => from.1.checked_sub(by),
                };
                if at.is_none() {
                    self.lose(Some(from));
                }
                at.map(|at| (from.0, at, from.2))
            }
            Op::Load { address, ty } => {
                self.touch(self.get(address), 0, bytes(ty), bytes(ty) as u32);
                self.access(self.get(address), bytes(ty), false);
                None
            }
            Op::Store { address, value } => {
                let width = bytes(self.ty(value));
                self.touch(self.get(address), 0, width, width as u32);
                self.access(self.get(address), width, true);
                self.keep(self.get(value));
                None
            }
            Op::Wide {
                address,
                width,
                lane,
                store,
            } => {
                self.touch(self.get(address), 0, 4 * width.words() as i32, 4);
                let from = self
                    .get(address)
                    .and_then(|(i, at, by)| Some((i, at.checked_add(4 * i32::from(lane))?, by)));
                self.access(from, 4, store.is_some());
                if let Some(v) = store {
                    self.keep(self.get(v));
                }
                None
            }
            // Whether two addresses are equal or in order leads nowhere.
            Op::Binary(
                Binary::Eq | Binary::Ne | Binary::Ult | Binary::Ule | Binary::Slt | Binary::Sle,
                ..,
            ) if self.bounds.is_none() => None,
            mut op => {
                op.map_values(&mut |v| {
                    self.lose(self.get(v));
                    v
                });
                None
            }
        }
    }

    fn call(&mut self, target: Value, arguments: &[Value]) {
        self.keep(self.get(target));
        let done = self.done;
        let callee = match target {
            Value::Literal(_, id) => done(id as u32),
            Value::Slot(_) => None,
        };
        let host = ir::reserved_arity(arguments.len());
        let callee =
            callee.filter(|all| all.len() == arguments.len() && (!host || self.bounds.is_none()));
        let init = self
            .initialization
            .as_ref()
            .and_then(|(_, known)| match target {
                Value::Literal(_, id) if !host && callee.is_some() => known(id as u32),
                _ => None,
            });
        let mut borrowed = std::collections::BTreeSet::new();
        for (i, &v) in arguments.iter().enumerate() {
            let from = self.get(v);
            match callee.map(|all| all[i]) {
                Some(Reach {
                    range: Some((start, end)),
                    width,
                    ..
                }) => {
                    if self.bounds.is_some()
                        && start < end
                        && let Some((input, ..)) = from
                        && !borrowed.insert(input)
                    {
                        self.lose(from);
                    }
                    self.touch(from, start, end, width);
                    if let Some((input, at, by)) = from
                        && let Some(init) = init
                    {
                        for (set, write) in [(&init.reads, false), (&init.writes, true)] {
                            for &(_, byte) in set.range((i, i32::MIN)..=(i, i32::MAX)) {
                                let Some(byte) = at.checked_add(byte) else {
                                    self.lose(from);
                                    continue;
                                };
                                self.access(Some((input, byte, by)), 1, write);
                            }
                        }
                    }
                }
                Some(Reach { moves: true, .. }) => self.lose(from),
                // Preserving a register is enough for the original frame
                // analysis. A host call may still read or retain its address.
                None if self.bounds.is_none() && host && matches!(i, 3 | 5 | 6 | 7) => {}
                _ => self.keep(from),
            }
        }
    }

    fn block(&mut self, body: &Block) {
        let outer = self.from.len();
        let loops = self.loops.len();
        let mut b = body;
        loop {
            for &op in &b.ops {
                let from = self.op(op);
                if op.produces_value() {
                    let ty = ir::infer(op, &self.types).ok().flatten();
                    self.push(from, ty.unwrap_or(Type::U32), Some(op));
                }
                if let Some((effects, _)) = &mut self.initialization {
                    effects.advance();
                }
            }
            // Calls record their effects on the exit before entering the continuation.
            if !matches!(b.exit, Exit::Call { .. } | Exit::CallMany { .. })
                && let Some((effects, _)) = &mut self.initialization
            {
                effects.advance();
            }
            b = match &b.exit {
                Exit::Join {
                    condition,
                    yes,
                    no,
                    next,
                } => {
                    self.guarded(yes, *condition, true);
                    let yes = self.arm.take().unwrap_or_default();
                    self.guarded(no, *condition, false);
                    let no = self.arm.take().unwrap_or_default();
                    // Both arms yield as many. Without a pair it is lost.
                    for n in 0..b.exit.child_slots() {
                        let none = (None, Type::U32);
                        let x = yes.get(n).copied().unwrap_or(none);
                        let y = no.get(n).copied().unwrap_or(none);
                        let from = self.meet(x.0, y.0);
                        self.push(from, x.1, None);
                    }
                    next
                }
                Exit::Branch { condition, yes, no } => {
                    self.guarded(yes, *condition, true);
                    if self.bounds.is_some() {
                        self.guarded(no, *condition, false);
                        break;
                    }
                    no
                }
                Exit::Loop { initial, body } => {
                    let from: Vec<_> = initial.iter().map(|&v| self.get(v)).collect();
                    for (&v, &from) in initial.iter().zip(&from) {
                        self.push(from, self.ty(v), None);
                    }
                    if let Some(bounds) = &mut self.bounds {
                        bounds.counters(initial, body, &self.types);
                    }
                    self.loops.push(from);
                    body
                }
                Exit::Continue(values) => {
                    let entry = self.loops.last().cloned().unwrap_or_default();
                    for (n, &v) in values.iter().enumerate() {
                        let from = self.get(v);
                        self.meet(entry.get(n).copied().flatten(), from);
                    }
                    break;
                }
                Exit::Yield(values) => {
                    let new = values.iter().map(|&v| (self.get(v), self.ty(v)));
                    let new: Vec<_> = new.collect();
                    if let Some(old) = self.arm.take() {
                        for (a, b) in old.iter().zip(&new) {
                            self.meet(a.0, b.0);
                        }
                    }
                    self.arm = Some(new);
                    break;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                } => {
                    self.call(*target, arguments);
                    if let Some((effects, _)) = &mut self.initialization {
                        effects.advance();
                    }
                    self.push(None, Type::U32, None);
                    next
                }
                Exit::CallMany {
                    target,
                    arguments,
                    results,
                    next,
                } => {
                    self.call(*target, arguments);
                    if let Some((effects, _)) = &mut self.initialization {
                        effects.advance();
                    }
                    for &ty in results {
                        self.push(None, ty, None);
                    }
                    next
                }
                // The callee may return it for this function.
                Exit::TailCall {
                    target, arguments, ..
                } => {
                    self.lose(self.get(*target));
                    for &v in arguments {
                        self.lose(self.get(v));
                    }
                    break;
                }
                Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => {
                    self.lose(self.get(*v));
                    break;
                }
                Exit::ReturnMany { values, .. } => {
                    for &v in values {
                        self.lose(self.get(v));
                    }
                    break;
                }
            };
        }
        self.from.truncate(outer);
        self.types.truncate(outer);
        if let Some(bounds) = &mut self.bounds {
            bounds.truncate(outer);
        }
        self.loops.truncate(loops);
    }

    fn guarded(&mut self, b: &Block, condition: Value, yes: bool) {
        let old = self.bounds.as_mut().and_then(|bounds| {
            let (i, max) = bounds.limit(condition, yes, &self.types)?;
            Some((i, bounds.tighten(i, max)))
        });
        self.block(b);
        if let Some((i, was)) = old {
            self.bounds.as_mut().unwrap().restore(i, was);
        }
    }
}
