//! Locals that a function passes by address.
//!
//! The frame pass leaves such a local in memory, behind the stack pointer.
//! If each callee is known to touch only certain bytes of it, those bytes are
//! an object of this function alone. It gets a made-up address of its own
//! here, as the program's globals have, and [super::own] makes a variable of
//! it. The replay keeps the same addresses in a block of memory that starts
//! as zeros at each call, and so does the variable.
//!
//! Two calls of one function are never active at once, because a function
//! that leads back to itself goes through the host and is refused. So one
//! address for each local is enough.
use super::frames::{Extents, Reach, mark, reaches};
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Ident, LitInt, Pat, Stmt};

/// Where the made-up addresses start. No object is there, and the marks of
/// methods are above.
pub(super) const LOCALS: u32 = 0xe9a5_0000;
/// What they stay below.
const END: u32 = 0xf000_0000;
/// The most bytes of one local.
const LONGEST: u32 = 0x1000;
/// Position of ESP among the inputs.
const POINTER: usize = 4;

/// A run of bytes in the frame that has an address of its own now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Local {
    pub name: String,
    pub address: u32,
    pub bytes: u32,
    /// Where its address goes.
    pub uses: Vec<Use>,
}

/// An argument that leads into a local.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Use {
    /// How far into it.
    pub offset: u32,
    pub callee: u32,
    pub input: String,
    /// How many bytes from there the callee can touch.
    pub bytes: u32,
}

/// The type in `T::cleared()`, which makes a local that starts as zeros.
pub(super) fn cleared(e: &Expr) -> Option<String> {
    let Expr::Call(c) = e else { return None };
    let Expr::Path(p) = &*c.func else { return None };
    let mut names = p.path.segments.iter().map(|s| s.ident.to_string());
    let (ty, call) = (names.next()?, names.next()?);
    (call == "cleared" && names.next().is_none() && c.args.is_empty()).then_some(ty)
}

/// Consume the guest addresses on local declarations. Replay records them
/// under the final names of the variables.
pub(super) fn addresses(
    block: &mut syn::Block,
    mut record: impl FnMut(&Ident, &str, u32) -> Vec<Stmt>,
) {
    struct Addresses<F>(F);
    impl<F: FnMut(&Ident, &str, u32) -> Vec<Stmt>> VisitMut for Addresses<F> {
        fn visit_block_mut(&mut self, b: &mut syn::Block) {
            let mut out = Vec::new();
            for mut stmt in std::mem::take(&mut b.stmts) {
                visit_mut::visit_stmt_mut(self, &mut stmt);
                let after = match &mut stmt {
                    Stmt::Local(l) => record_address(l, &mut self.0),
                    _ => None,
                };
                out.push(stmt);
                out.extend(after.into_iter().flatten());
            }
            b.stmts = out;
        }
    }
    Addresses(&mut record).visit_block_mut(block);
}

fn record_address(
    decl: &mut syn::Local,
    record: &mut impl FnMut(&Ident, &str, u32) -> Vec<Stmt>,
) -> Option<Vec<Stmt>> {
    let (mark, at) = address(decl)?;
    decl.attrs.remove(mark);
    let Pat::Ident(p) = &decl.pat else { return None };
    let ty = cleared(&decl.init.as_ref()?.expr)?;
    Some(record(&p.ident, &ty, at))
}

pub(super) fn address(decl: &syn::Local) -> Option<(usize, u32)> {
    let mark = decl
        .attrs
        .iter()
        .position(|a| a.path().is_ident("__oxidise_address"))?;
    let at = decl.attrs[mark]
        .parse_args::<LitInt>()
        .ok()?
        .base10_parse()
        .ok()?;
    Some((mark, at))
}

/// What a caller has to know about a finished function.
pub(super) struct Callee {
    names: Vec<String>,
    types: Vec<Type>,
    reach: Vec<Reach>,
    used: Vec<bool>,
}

impl Callee {
    pub fn new(
        id: u32,
        f: &Function,
        done: &BTreeMap<u32, Self>,
        extents: &Extents,
    ) -> Option<Self> {
        // An argument that its callee leaves alone is no use of it.
        let mut f = f.clone();
        unused(&mut f.body, done);
        let uses = ir::checked_inputs(&f, None).ok()?;
        let reach = |id: u32| done.get(&id).map(|c: &Self| &c.reach[..]);
        Some(Self {
            names: f.inputs.iter().map(|(name, _)| name.clone()).collect(),
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            reach: reaches(id, &f, &reach, extents),
            used: uses.into_iter().map(|n| n != 0).collect(),
        })
    }
}

/// The function that a call goes straight to.
fn direct<'a>(
    callees: &'a BTreeMap<u32, Callee>,
    target: Value,
    arguments: usize,
) -> Option<(u32, &'a Callee)> {
    let Value::Literal(_, id) = target else {
        return None;
    };
    let callee = callees.get(&(id as u32))?;
    let plain = callee.names.len() == arguments && !ir::reserved_arity(arguments);
    plain.then_some((id as u32, callee))
}

/// Pass a zero for each argument that the callee never uses.
fn unused(b: &mut Block, done: &BTreeMap<u32, Callee>) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        if let Exit::Call {
            target, arguments, ..
        }
        | Exit::CallMany {
            target, arguments, ..
        }
        | Exit::TailCall {
            target, arguments, ..
        } = &mut b.exit
            && let Some((_, callee)) = direct(done, *target, arguments.len())
        {
            for (i, v) in arguments.iter_mut().enumerate() {
                if !callee.used[i] {
                    *v = Value::Literal(callee.types[i], 0);
                }
            }
        }
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => {
                work.extend([&mut **yes, &mut **no, &mut **next]);
            }
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, &mut **no]),
            Exit::Loop { body: next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
}

/// What a value has to do with the frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Known {
    /// Nothing.
    Other,
    /// A distance from the entry stack pointer (0) or from the one that was
    /// rounded down (1).
    At(usize, i32),
    /// Computed from an address in some other way.
    Lost,
}
use Known::{At, Lost, Other};

/// Bytes from one end to the other, and the address they have now.
struct Region {
    part: usize,
    start: i32,
    end: i32,
    address: u32,
}

struct Passed {
    part: usize,
    at: i32,
    bytes: i32,
    callee: u32,
    input: usize,
    /// Which call it is.
    call: usize,
}

/// Follows every address of the frame through a function. An address that
/// goes anywhere else ends it with None. Whatever only computes an address
/// gets zeros, and with `regions` each use gets the new address.
struct Walk<'a> {
    callees: &'a BTreeMap<u32, Callee>,
    regions: Vec<Region>,
    known: Vec<Known>,
    types: Vec<Type>,
    /// Where the stack pointer was rounded down, and the mask.
    rounding: Option<(i32, u32)>,
    /// Loops so far, and those around this place with what they start with.
    loops: usize,
    around: Vec<(usize, Vec<Known>)>,
    /// Loop parameters that do not keep their address.
    broken: BTreeSet<(usize, usize)>,
    again: bool,
    calls: usize,
    /// Every use: part, first byte and end.
    spans: Vec<(usize, i32, i32)>,
    passed: Vec<Passed>,
    literals: BTreeSet<u32>,
}

type Yields = Vec<(Known, Type)>;

impl<'a> Walk<'a> {
    fn new(
        f: &Function,
        callees: &'a BTreeMap<u32, Callee>,
        broken: BTreeSet<(usize, usize)>,
    ) -> Self {
        let mut known = vec![Other; f.inputs.len()];
        known[POINTER] = At(0, 0);
        Self {
            callees,
            regions: Vec::new(),
            known,
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            rounding: None,
            loops: 0,
            around: Vec::new(),
            broken,
            again: false,
            calls: 0,
            spans: Vec::new(),
            passed: Vec::new(),
            literals: BTreeSet::new(),
        }
    }

    fn get(&self, v: Value) -> Known {
        match v {
            Value::Slot(i) => self.known[i],
            Value::Literal(..) => Other,
        }
    }

    fn ty(&self, v: Value) -> Type {
        match v {
            Value::Slot(i) => self.types[i],
            Value::Literal(ty, _) => ty,
        }
    }

    fn push(&mut self, known: Known, ty: Type) {
        self.known.push(known);
        self.types.push(ty);
    }

    /// A value that must have nothing to do with the frame.
    fn plain(&self, v: Value) -> Option<()> {
        (self.get(v) == Other).then_some(())
    }

    /// A use that only leads to other addresses, or nowhere.
    fn dead(&mut self, v: Value) -> Value {
        match v {
            Value::Literal(_, n) => _ = self.literals.insert(n as u32),
            v if self.get(v) != Other => return Value::Literal(self.ty(v), 0),
            Value::Slot(_) => {}
        }
        v
    }

    /// The new address of a place that is used.
    fn moved(&self, part: usize, at: i32) -> Option<Value> {
        let inside = |r: &&Region| r.part == part && (r.start..r.end).contains(&at);
        let r = self.regions.iter().find(inside)?;
        Some((r.address + (at - r.start) as u32).into())
    }

    /// The address of a read or a write.
    fn place(&mut self, v: &mut Value, ty: Type) -> Option<()> {
        match self.get(*v) {
            Other => *v = self.dead(*v),
            Lost => return None,
            At(part, at) => {
                let end = at.checked_add(ty.bits().div_ceil(8) as i32)?;
                self.spans.push((part, at, end));
                if !self.regions.is_empty() {
                    *v = self.moved(part, at)?;
                }
            }
        }
        Some(())
    }

    /// What arithmetic on addresses gives.
    fn result(&mut self, op: Op) -> Known {
        if let Op::Binary(which, a, b) = op {
            let (from, by) = match (self.get(a), self.get(b), a, b) {
                (At(part, at), Other, _, Value::Literal(_, by)) => ((part, at), by as u32),
                (Other, At(part, at), Value::Literal(_, by), _) if which != Binary::Sub => {
                    ((part, at), by as u32)
                }
                (Other, Other, ..) => return Other,
                _ => return Lost,
            };
            let to = match which {
                // It goes to a method, or a field of it makes a call.
                Binary::Add if mark(by as i32) => None,
                Binary::Add => from.1.checked_add(by as i32),
                Binary::Sub => from.1.checked_sub(by as i32),
                // Down to a multiple of a power of two.
                Binary::And if from.0 == 0 && by != 0 && by == u32::MAX << by.trailing_zeros() => {
                    let rounding = *self.rounding.get_or_insert((from.1, by));
                    return if rounding == (from.1, by) {
                        At(1, 0)
                    } else {
                        Lost
                    };
                }
                _ => None,
            };
            return to.map_or(Lost, |to| At(from.0, to));
        }
        let (mut op, mut all) = (op, Other);
        op.map_values(&mut |v| {
            if self.get(v) != Other {
                all = Lost;
            }
            v
        });
        all
    }

    fn op(&mut self, op: &mut Op) -> Option<Known> {
        match op {
            Op::Load { address, ty } => {
                let ty = *ty;
                self.place(address, ty)?;
            }
            Op::Store { address, value } => {
                self.plain(*value)?;
                let ty = self.ty(*value);
                self.place(address, ty)?;
            }
            Op::Unary(..) | Op::Binary(..) | Op::Cast(..) | Op::Select { .. } => {
                let known = self.result(*op);
                op.map_values(&mut |v| self.dead(v));
                return Some(known);
            }
            op => {
                if self.result(*op) != Other {
                    return None;
                }
            }
        }
        Some(Other)
    }

    fn call(&mut self, target: Value, arguments: &mut [Value]) -> Option<()> {
        self.plain(target)?;
        self.calls += 1;
        if arguments.iter().all(|&v| self.get(v) == Other) {
            for v in arguments {
                *v = self.dead(*v);
            }
            return Some(());
        }
        let (id, callee) = direct(self.callees, target, arguments.len())?;
        // Nothing below the stack pointer is this function's.
        let low = match self.get(arguments[POINTER]) {
            At(0, low) => low,
            _ => i32::MIN,
        };
        for (i, v) in arguments.iter_mut().enumerate() {
            match self.get(*v) {
                At(part, at) if callee.used[i] => {
                    let (start, bytes) = callee.reach[i].range?;
                    // One that is only compared stays a number for others.
                    if start < 0 || bytes <= 0 || part == 0 && at < low {
                        return None;
                    }
                    self.spans.push((part, at, at.checked_add(bytes)?));
                    self.passed.push(Passed {
                        part,
                        at,
                        bytes,
                        callee: id,
                        input: i,
                        call: self.calls,
                    });
                    if !self.regions.is_empty() {
                        *v = self.moved(part, at)?;
                    }
                }
                Lost if callee.used[i] => return None,
                _ => *v = self.dead(*v),
            }
        }
        Some(())
    }

    fn block(&mut self, b: &mut Block) -> Option<Option<Yields>> {
        let outer = self.known.len();
        for op in &mut b.ops {
            let ty = ir::infer(*op, &self.types).ok().flatten();
            let known = self.op(op)?;
            if op.produces_value() {
                self.push(known, ty.unwrap_or(Type::U32));
            }
        }
        let extra = b.exit.child_slots();
        let yields = match &mut b.exit {
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                self.plain(*condition)?;
                let yes = self.block(yes)?;
                let no = self.block(no)?;
                let both = meet(yes, no).unwrap_or_default();
                for n in 0..extra {
                    let (known, ty) = *both.get(n)?;
                    self.push(known, ty);
                }
                self.block(next)?
            }
            Exit::Branch { condition, yes, no } => {
                self.plain(*condition)?;
                let yes = self.block(yes)?;
                let no = self.block(no)?;
                meet(yes, no)
            }
            Exit::Loop { initial, body } => {
                let id = self.loops;
                self.loops += 1;
                let mut entry = Vec::new();
                for (n, v) in initial.iter_mut().enumerate() {
                    let known = match self.broken.contains(&(id, n)) {
                        true => Lost,
                        false => self.get(*v),
                    };
                    entry.push((known, self.ty(*v)));
                    *v = self.dead(*v);
                }
                for &(known, ty) in &entry {
                    self.push(known, ty);
                }
                let entry = entry.into_iter().map(|(known, _)| known).collect();
                self.around.push((id, entry));
                let yields = self.block(body)?;
                self.around.pop();
                yields
            }
            Exit::Continue(values) => {
                let (id, entry) = self.around.last().cloned()?;
                for (n, v) in values.iter_mut().enumerate() {
                    if entry[n] != Lost && entry[n] != self.get(*v) {
                        self.broken.insert((id, n));
                        self.again = true;
                    }
                    *v = self.dead(*v);
                }
                None
            }
            Exit::Yield(values) => {
                let mut yields = Yields::new();
                for v in values {
                    yields.push((self.get(*v), self.ty(*v)));
                    *v = self.dead(*v);
                }
                Some(yields)
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                self.call(*target, arguments)?;
                self.push(Other, Type::U32);
                self.block(next)?
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                self.call(*target, arguments)?;
                for &ty in &*results {
                    self.push(Other, ty);
                }
                self.block(next)?
            }
            // The frame is gone by then.
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                self.plain(*target)?;
                if let Some(v) = pointer {
                    self.plain(*v)?;
                }
                let callee = direct(self.callees, *target, arguments.len());
                for (i, v) in arguments.iter_mut().enumerate() {
                    if callee.is_none_or(|(_, c)| c.used[i]) {
                        self.plain(*v)?;
                    }
                    *v = self.dead(*v);
                }
                None
            }
            Exit::Return(v) => {
                self.plain(*v)?;
                None
            }
            Exit::ReturnWithStack { value, pointer } => {
                self.plain(*value)?;
                self.plain(*pointer)?;
                None
            }
            Exit::ReturnMany { values, pointer } => {
                for &v in values.iter().chain(&*pointer) {
                    self.plain(v)?;
                }
                None
            }
        };
        self.known.truncate(outer);
        self.types.truncate(outer);
        Some(yields)
    }
}

/// What two arms hand on. An address survives only if both have the same.
fn meet(a: Option<Yields>, b: Option<Yields>) -> Option<Yields> {
    let (a, b) = match (a, b) {
        (Some(a), Some(b)) => (a, b),
        (a, b) => return a.or(b),
    };
    let both = a.into_iter().zip(b);
    let both = both.map(|(a, b)| (if a.0 == b.0 { a.0 } else { Lost }, a.1));
    Some(both.collect())
}

/// Runs of bytes that some use holds together.
fn regions(mut spans: Vec<(usize, i32, i32)>) -> Vec<Region> {
    spans.sort_unstable();
    let mut out: Vec<Region> = Vec::new();
    for (part, start, end) in spans {
        match out.last_mut() {
            Some(r) if r.part == part && start < r.end => r.end = r.end.max(end),
            _ => out.push(Region {
                part,
                start,
                end,
                address: 0,
            }),
        }
    }
    out
}

/// Give each local that a call can reach an address of its own. `next` is how
/// much of the made-up memory is taken. None if there is none, or if anything
/// about the frame is not certain. The function then stays as it is.
pub(super) fn settle(
    f: &Function,
    callees: &BTreeMap<u32, Callee>,
    next: &mut u32,
) -> Option<(Function, Vec<Local>)> {
    if *ir::checked_inputs(f, None).ok()?.get(POINTER)? == 0 {
        return None;
    }
    let mut broken = BTreeSet::new();
    let found = loop {
        let mut walk = Walk::new(f, callees, broken);
        walk.block(&mut f.body.clone())?;
        if !walk.again {
            break walk;
        }
        broken = walk.broken;
    };
    if found.passed.is_empty() {
        return None;
    }
    let mut regions = regions(found.spans);
    // The return address and the arguments are not this function's alone.
    let low = regions.iter().filter(|r| r.part == 0).map(|r| r.start);
    let low = low.min().unwrap_or(0);
    let mut taken = *next;
    for r in &mut regions {
        // Rounding only moves the pointer down, so this is as far up as its
        // part can be.
        let apart = match r.part {
            0 => r.end <= 0,
            _ => r.end.checked_add(found.rounding?.0)? <= low.min(0),
        };
        let bytes = r.end.checked_sub(r.start)? as u32;
        if !apart || bytes > LONGEST {
            return None;
        }
        loop {
            r.address = LOCALS + taken;
            let end = r.address + bytes.next_multiple_of(4);
            if end >= END {
                return None;
            }
            taken = (end - LOCALS + 31) & !15;
            // A number of the program must not look like one of these.
            if found.literals.range(r.address..end).next().is_none() {
                break;
            }
        }
    }
    let within = |p: &Passed, r: &Region| p.part == r.part && (r.start..r.end).contains(&p.at);
    let mut locals = Vec::new();
    for (n, r) in regions.iter().enumerate() {
        let passed: Vec<_> = found.passed.iter().filter(|p| within(p, r)).collect();
        // Two references to one object cannot both change it.
        let mut calls = BTreeSet::new();
        if !passed.iter().all(|p| calls.insert(p.call)) {
            return None;
        }
        let uses = passed.iter().map(|p| Use {
            offset: (p.at - r.start) as u32,
            callee: p.callee,
            input: callees[&p.callee].names[p.input].clone(),
            bytes: p.bytes as u32,
        });
        let uses: BTreeSet<_> = uses.collect();
        locals.push(Local {
            name: format!("local_{}", n + 1),
            address: r.address,
            bytes: (r.end - r.start) as u32,
            uses: uses.into_iter().collect(),
        });
    }
    let mut out = f.clone();
    let mut walk = Walk::new(f, callees, found.broken);
    walk.regions = regions;
    walk.block(&mut out.body)?;
    // Nothing is left of the frame.
    if ir::checked_inputs(&out, None).ok()?[POINTER] != 0 {
        return None;
    }
    *next = taken;
    Some((out, locals))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary::lift::INPUTS;

    const EAX: Value = Value::Slot(0);
    const ESP: Value = Value::Slot(POINTER);

    /// A function of the registers and some stack words.
    fn function(words: usize, ops: Vec<Op>, exit: Exit) -> Function {
        let names = INPUTS.iter().map(|n| (*n).to_owned());
        let names = names.chain((1..=words).map(|n| format!("arg_{n}")));
        Function {
            inputs: names.map(|n| (n, Type::U32)).collect(),
            body: Block { ops, exit },
        }
    }

    fn load(address: Value) -> Op {
        let ty = Type::U32;
        Op::Load { address, ty }
    }

    fn below(by: u32) -> Op {
        Op::Binary(Binary::Sub, ESP, by.into())
    }

    fn call(id: u32, arguments: &[(usize, Value)], next: Block) -> Exit {
        let mut all = vec![Value::from(0u32); 8];
        for &(n, v) in arguments {
            all[n] = v;
        }
        Exit::Call {
            target: id.into(),
            arguments: all,
            next: Box::new(next),
        }
    }

    /// Writes the words at EAX and EAX + 4, and returns the first.
    fn fill() -> Function {
        let ops = vec![
            load(EAX),
            Op::Binary(Binary::Add, EAX, 4u32.into()),
            Op::Store {
                address: Value::Slot(9),
                value: Value::Slot(8),
            },
        ];
        function(0, ops, Exit::Return(Value::Slot(8)))
    }

    fn callees(all: Vec<(u32, Function)>) -> BTreeMap<u32, Callee> {
        let mut out = BTreeMap::new();
        for (id, f) in all {
            let callee = Callee::new(id, &f, &out, &Extents::new()).unwrap();
            out.insert(id, callee);
        }
        out
    }

    fn settled(callee: Function, f: &Function) -> Option<(Function, Vec<Local>)> {
        settle(f, &callees(vec![(1, callee)]), &mut 0)
    }

    #[test]
    fn a_local_that_a_callee_fills_gets_an_address() {
        // Slot 9 is what the call returns, and 10 the address of its second word.
        let next = Block {
            ops: vec![below(12), load(Value::Slot(10))],
            exit: Exit::Return(Value::Slot(11)),
        };
        let ops = vec![below(16)];
        let f = function(
            0,
            ops,
            call(1, &[(0, Value::Slot(8)), (4, Value::Slot(8))], next),
        );
        let (out, locals) = settled(fill(), &f).unwrap();
        let use_of = Use {
            offset: 0,
            callee: 1,
            input: INPUTS[0].to_owned(),
            bytes: 8,
        };
        let local = Local {
            name: "local_1".into(),
            address: LOCALS,
            bytes: 8,
            uses: vec![use_of],
        };
        assert_eq!(locals, [local]);
        let Exit::Call {
            arguments, next, ..
        } = &out.body.exit
        else {
            panic!("{out:?}");
        };
        assert_eq!(arguments[0], Value::from(LOCALS));
        assert_eq!(next.ops[1], load((LOCALS + 4).into()));
    }

    #[test]
    fn each_local_has_its_own_address_and_numbers_are_avoided() {
        let ops = vec![below(32), below(16), load((LOCALS + 4).into())];
        let last = Block::returning(Value::Slot(10));
        let second = call(1, &[(0, Value::Slot(9))], last);
        let next = Block {
            ops: vec![],
            exit: second,
        };
        let f = function(0, ops, call(1, &[(0, Value::Slot(8))], next));
        let mut taken = 0;
        let (_, locals) = settle(&f, &callees(vec![(1, fill())]), &mut taken).unwrap();
        let at: Vec<_> = locals.iter().map(|l| l.address - LOCALS).collect();
        assert_eq!(at, [32, 64]);
        // The next function goes on from there.
        assert_eq!(taken, 96);
    }

    #[test]
    fn an_address_that_is_kept_or_compared_stays_in_the_frame() {
        let last = || Block::returning(0u32.into());
        let pass = || call(1, &[(0, Value::Slot(8))], last());
        let store = Op::Store {
            address: Value::Slot(1),
            value: Value::Slot(8),
        };
        let f = function(0, vec![below(16), store], pass());
        assert!(settled(fill(), &f).is_none());
        let back = Block::returning(Value::Slot(8));
        let f = function(0, vec![below(16)], call(1, &[(0, Value::Slot(8))], back));
        assert!(settled(fill(), &f).is_none());
        // A step that the code does not give.
        let ops = vec![Op::Binary(Binary::Add, ESP, Value::Slot(1))];
        assert!(settled(fill(), &function(0, ops, pass())).is_none());
        // A call of a method, or of the function in its third word.
        use crate::binary::methods::{BASE, held};
        for mark in [BASE, held::ARGUMENT + 8, held::MAKE + 8, held::ANSWER + 8] {
            let to = Op::Binary(Binary::Add, Value::Slot(8), mark.into());
            let store = Op::Store {
                address: Value::Slot(9),
                value: 0u32.into(),
            };
            let f = function(0, vec![below(16), to, store], pass());
            assert!(settled(fill(), &f).is_none(), "{mark:x}");
        }
        // Without the store it is fine.
        assert!(settled(fill(), &function(0, vec![below(16)], pass())).is_some());
    }

    #[test]
    fn a_callee_without_a_limit_keeps_the_frame() {
        let last = Block::returning(0u32.into());
        let f = function(
            0,
            vec![below(16)],
            call(1, &[(0, Value::Slot(8))], last.clone()),
        );
        // It keeps the address.
        let keep = Op::Store {
            address: Value::Slot(1),
            value: EAX,
        };
        let keeps = function(0, vec![keep], Exit::Return(0u32.into()));
        assert!(settled(keeps, &f).is_none());
        // It steps by a number that a caller gives.
        let ops = vec![
            Op::Binary(Binary::Add, EAX, Value::Slot(1)),
            load(Value::Slot(8)),
        ];
        let steps = function(0, ops, Exit::Return(Value::Slot(9)));
        assert!(settled(steps, &f).is_none());
        // It reads what is in front of it.
        let ops = vec![
            Op::Binary(Binary::Sub, EAX, 4u32.into()),
            load(Value::Slot(8)),
        ];
        let before = function(0, ops, Exit::Return(Value::Slot(9)));
        assert!(settled(before, &f).is_none());
        // It only compares the address.
        let ops = vec![
            Op::Binary(Binary::Eq, EAX, 0u32.into()),
            Op::Cast(ir::Cast::ZeroExtend, Value::Slot(8), Type::U32),
        ];
        let tests = function(0, ops, Exit::Return(Value::Slot(9)));
        assert!(settled(tests, &f).is_none());
        // Nothing is known about it.
        assert!(settle(&f, &BTreeMap::new(), &mut 0).is_none());
    }

    #[test]
    fn arguments_and_the_return_address_are_no_locals() {
        let last = || Block::returning(0u32.into());
        // The second word is the return address.
        let f = function(0, vec![below(4)], call(1, &[(0, Value::Slot(8))], last()));
        assert!(settled(fill(), &f).is_none());
        let up = Op::Binary(Binary::Add, ESP, 4u32.into());
        let f = function(0, vec![up], call(1, &[(0, Value::Slot(8))], last()));
        assert!(settled(fill(), &f).is_none());
    }

    #[test]
    fn one_call_gets_one_reference_to_a_local() {
        let ops = vec![
            load(EAX),
            load(Value::Slot(1)),
            Op::Binary(Binary::Add, Value::Slot(8), Value::Slot(9)),
        ];
        let both = || function(0, ops.clone(), Exit::Return(Value::Slot(10)));
        let given = |a: u32, b: u32| {
            let last = Block::returning(0u32.into());
            let arguments = [(0, Value::Slot(8)), (1, Value::Slot(9))];
            function(0, vec![below(a), below(b)], call(1, &arguments, last))
        };
        assert!(settled(both(), &given(16, 16)).is_none());
        let (_, locals) = settled(both(), &given(16, 12)).unwrap();
        assert_eq!(locals.len(), 2);
    }

    #[test]
    fn a_rounded_frame_is_followed_where_it_stays_apart() {
        let round = Op::Binary(Binary::And, Value::Slot(8), 0xffff_fff0u32.into());
        let at = Op::Binary(Binary::Sub, Value::Slot(9), 32u32.into());
        let last = || Block::returning(0u32.into());
        let ops = vec![below(8), round, at];
        let pass = call(1, &[(0, Value::Slot(10))], last());
        let (_, locals) = settled(fill(), &function(0, ops.clone(), pass.clone())).unwrap();
        assert_eq!((locals.len(), locals[0].bytes), (1, 8));
        // Another local, found from the entry stack pointer, could be there.
        let mut more = ops;
        more.extend([below(40), load(Value::Slot(11))]);
        assert!(settled(fill(), &function(0, more, pass)).is_none());
    }

    #[test]
    fn a_loop_keeps_an_address_that_it_does_not_change() {
        let turn = |step: u32| {
            // Slot 9 is the parameter, 10 the result of the call, 11 the test.
            let on = Block {
                ops: vec![Op::Binary(Binary::Add, Value::Slot(9), step.into())],
                exit: Exit::Continue(vec![Value::Slot(12)]),
            };
            let test = Block {
                ops: vec![Op::Binary(Binary::Eq, Value::Slot(10), 0u32.into())],
                exit: Exit::Branch {
                    condition: Value::Slot(11),
                    yes: Box::new(Block::returning(0u32.into())),
                    no: Box::new(on),
                },
            };
            let body = Block {
                ops: vec![],
                exit: call(1, &[(0, Value::Slot(9))], test),
            };
            let exit = Exit::Loop {
                initial: vec![Value::Slot(8)],
                body: Box::new(body),
            };
            function(0, vec![below(64)], exit)
        };
        assert!(settled(fill(), &turn(0)).is_some());
        assert!(settled(fill(), &turn(8)).is_none());
    }

    #[test]
    fn made_up_addresses_stay_apart() {
        use crate::binary::methods::{BASE, held};
        // Every address between two marks of a field belongs to the first.
        const { assert!(held::ANSWER + 0x1fff_ffff < LOCALS) };
        assert_eq!(held::split(LOCALS), None);
        assert_eq!(held::split(END - 1), None);
        const { assert!(LOCALS < END && END <= BASE) };
        // A step to one of them is no mark either.
        assert!(!mark(LOCALS as i32) && !mark((END - 1) as i32));
    }

    #[test]
    fn the_replay_has_the_same_addresses() {
        let line = format!("const LOCALS: u32 = 0x{:x};", LOCALS);
        assert!(include_str!("replay.rs.txt").contains(&line));
    }
}
