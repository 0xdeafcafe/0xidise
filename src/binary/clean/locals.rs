//! Locals that a function passes by address.
//!
//! The frame pass leaves such a local in memory, behind the stack pointer.
//! If each callee is known to touch only certain bytes of it, those bytes are
//! an object of this function alone. It gets a made-up address of its own
//! here, as the program's globals have, and [super::own] makes a variable of
//! it. An indexed access can do the same if its byte range is known. The replay
//! starts these regions at zero and compares borrowed locals at frame exit.
//!
//! Slots that the frame pass left in memory, because some callee was not
//! known then, get addresses the same way when no call reaches them now. A
//! function called through its declared signature gets only the declared
//! inputs, so the stack pointer handed to it is no use of the frame.
//!
//! Two calls of one function are never active at once, because a function
//! that leads back to itself goes through the host and is refused. So one
//! address for each local is enough.
use super::frames::{
    Extents, Reach,
    bounds::Bounds,
    initialization::{Effects, Initialization},
    local_reaches, mark,
};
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

thread_local! {
    static WHY: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Note why [settle] gives up; the first reason of a walk stands.
fn why(reason: impl FnOnce() -> String) {
    WHY.with(|w| {
        let mut w = w.borrow_mut();
        if w.is_none() {
            *w = Some(reason());
        }
    });
}

/// Why the last [settle] gave up, if it did and said.
pub(super) fn why_not() -> Option<String> {
    WHY.with(|w| w.borrow_mut().take())
}

/// A run of bytes in the frame that has an address of its own now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Local {
    pub name: String,
    pub address: u32,
    pub bytes: u32,
    /// Largest access width when no type is known.
    pub width: u32,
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
    mut record: impl FnMut(&Ident, &mut Expr, u32) -> Vec<Stmt>,
) -> usize {
    struct Addresses<F>(F, usize);
    impl<F: FnMut(&Ident, &mut Expr, u32) -> Vec<Stmt>> VisitMut for Addresses<F> {
        fn visit_block_mut(&mut self, b: &mut syn::Block) {
            let mut out = Vec::new();
            let mut end = 0;
            for mut stmt in std::mem::take(&mut b.stmts) {
                visit_mut::visit_stmt_mut(self, &mut stmt);
                let after = match &mut stmt {
                    Stmt::Local(l) => record_address(l, &mut self.0),
                    _ => None,
                };
                out.push(stmt);
                if let Some(after) = after {
                    out.extend(after);
                    end = out.len();
                }
            }
            b.stmts = out;
            self.1 = end;
        }
    }
    let mut visit = Addresses(&mut record, 0);
    visit.visit_block_mut(block);
    visit.1
}

fn record_address(
    decl: &mut syn::Local,
    record: &mut impl FnMut(&Ident, &mut Expr, u32) -> Vec<Stmt>,
) -> Option<Vec<Stmt>> {
    let (mark, at) = address(decl)?;
    decl.attrs.remove(mark);
    let Pat::Ident(p) = &decl.pat else {
        return None;
    };
    Some(record(&p.ident, &mut decl.init.as_mut()?.expr, at))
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

/// Run statements after the function body, including its early returns.
pub(super) fn on_return(block: &mut syn::Block, start: usize, after: Vec<Stmt>) {
    if after.is_empty() {
        return;
    }
    struct Returns;
    impl VisitMut for Returns {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if matches!(e, Expr::Closure(_) | Expr::Async(_) | Expr::Const(_)) {
                return;
            }
            visit_mut::visit_expr_mut(self, e);
            if let Expr::Return(r) = e {
                let result = &r.expr;
                *e = syn::parse_quote!(break '__oxidise_body #result);
            }
        }

        fn visit_item_mut(&mut self, _: &mut syn::Item) {}
    }
    let mut body = syn::Block {
        brace_token: block.brace_token,
        stmts: block.stmts.split_off(start),
    };
    Returns.visit_block_mut(&mut body);
    block.stmts.push(syn::parse_quote! {
        let __oxidise_result = '__oxidise_body: #body;
    });
    block.stmts.extend(after);
    block
        .stmts
        .push(Stmt::Expr(syn::parse_quote!(__oxidise_result), None));
}

/// What a caller has to know about a finished function.
pub(super) struct Callee {
    names: Vec<String>,
    types: Vec<Type>,
    reach: Vec<Reach>,
    initialization: Initialization,
    declared: Vec<Option<u32>>,
    used: Vec<bool>,
}

impl Callee {
    /// A fixed-size Rust borrow cannot outlive this call. Preserve the
    /// body's initialization evidence: mutability alone proves no write.
    pub fn typed_borrows(&mut self, sizes: &BTreeMap<String, u32>) {
        for (i, name) in self.names.iter().enumerate() {
            let Some(&size) = sizes.get(name) else { continue };
            let Ok(end) = i32::try_from(size) else { continue };
            let reach = &mut self.reach[i];
            if end > 0 && reach.range.is_none_or(|(a, b)| a >= 0 && b <= end) {
                reach.range = Some((0, end));
                reach.moves = false;
                reach.width = reach.width.max(1);
                self.declared[i] = Some(size);
            }
        }
    }

    pub fn new(
        id: u32,
        f: &Function,
        done: &BTreeMap<u32, Self>,
        extents: &Extents,
    ) -> Option<Self> {
        // An argument that its callee leaves alone is no use of it.
        let mut f = f.clone();
        unused(&mut f.body, done);
        // A bridge still has the lifted stack return. Validate that form
        // before measuring its pointer arguments, just as params::derive does.
        let uses = ir::checked_inputs(&f, None)
            .or_else(|_| ir::checked_inputs(&f, crate::binary::STACK))
            .ok()?;
        let reach = |id: u32| done.get(&id).map(|c: &Self| &c.reach[..]);
        let initialized = |id: u32| done.get(&id).map(|c| &c.initialization);
        let (reach, initialization) = local_reaches(&f, &reach, &initialized);
        let declared = f
            .inputs
            .iter()
            .map(|(name, _)| extents.get(&(id, name.clone())).copied());
        Some(Self {
            names: f.inputs.iter().map(|(name, _)| name.clone()).collect(),
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            reach,
            initialization,
            declared: declared.collect(),
            used: uses.into_iter().map(|n| n != 0).collect(),
        })
    }
}

impl Callee {
    /// What a caller has to know about a function that is called through its
    /// declared signature. The call hands over the declared inputs, `names`,
    /// and no other, so nothing of the caller's frame reaches the function
    /// but through one of those, and only as far as its lifted body `f`
    /// reaches. Whole-program optimisation can leave fewer stack words than
    /// the declaration. Only trust that shorter list if the body proves the
    /// missing words aren't accessed through ESP instead.
    // For the bridge, which calls refused functions through their signature.
    pub fn declared(
        id: u32,
        f: &Function,
        names: &[String],
        done: &BTreeMap<u32, Self>,
        extents: &Extents,
    ) -> Option<Self> {
        let has = |name: &String| f.inputs.iter().any(|(n, _)| n == name);
        if !names.iter().all(has) {
            let stack_word = |name: &str| {
                name.strip_prefix("arg_")
                    .and_then(|n| n.parse::<u32>().ok())
                    .is_some_and(|n| n != 0)
            };
            if names.iter().any(|name| !has(name) && !stack_word(name))
                || f.inputs.get(POINTER)?.0 != "stack"
            {
                return None;
            }
            let mut callee = Self::new(id, f, done, extents)?;
            if callee.used[POINTER] {
                let mut body = f.body.clone();
                super::forget_pointer(&mut body);
                let mut walk = Walk::new(f, done, BTreeSet::new());
                walk.checking_inputs = true;
                walk.block(&mut body)?;
                let mut spans = walk.spans.iter().chain(walk.indexed_uses.values());
                if walk.again || spans.any(|&(part, _, end, _)| part != 0 || end > 0) {
                    return None;
                }
            }
            // A bridge cannot carry a newly discovered stack word, or a
            // local through a register absent from the declaration. Keep
            // such registers opaque to the caller's frame analysis.
            callee.used[POINTER] = false;
            for (i, name) in callee.names.iter().enumerate() {
                if callee.used[i] && !names.contains(name) {
                    if stack_word(name) {
                        return None;
                    }
                    callee.reach[i].range = None;
                    callee.reach[i].moves = true;
                }
            }
            return Some(callee);
        }
        // A body that does not validate on its own reaches anywhere.
        let mut callee = Self::new(id, f, done, extents).unwrap_or_else(|| {
            let count = f.inputs.len();
            let anywhere = Reach {
                range: None,
                moves: true,
                width: 0,
            };
            let declared = f.inputs.iter();
            let declared = declared.map(|(name, _)| extents.get(&(id, name.clone())).copied());
            Self {
                names: f.inputs.iter().map(|(name, _)| name.clone()).collect(),
                types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
                reach: vec![anywhere; count],
                initialization: Initialization::default(),
                declared: declared.collect(),
                used: vec![true; count],
            }
        });
        for (used, name) in callee.used.iter_mut().zip(&callee.names) {
            *used &= names.contains(name);
        }
        Some(callee)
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
    /// Opaque predecessor of an exception registration. The identity
    /// belongs to the load of the old head, even in sibling arms.
    Link(usize),
    /// A distance from the entry stack pointer (0) or from the one that was
    /// rounded down (1).
    At(usize, i32),
    /// An address plus a nonnegative, bounded byte offset.
    Indexed {
        part: usize,
        at: i32,
        index: Value,
        origin: usize,
    },
    /// Computed from an address in some other way.
    Lost,
}
use Known::{At, Indexed, Link, Lost, Other};

/// A compiler registration scoped to this frame. Its predecessor never
/// becomes a guest address. The handler and unwind state remain ordinary
/// locals. Only balanced normal paths with no observer of FS:[0] qualify.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Registration {
    at: i32,
    previous: usize,
}

/// Bytes from one end to the other, and the address they have now.
struct Region {
    part: usize,
    start: i32,
    end: i32,
    address: u32,
    width: u32,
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
    /// Inspect a bridge body without rewriting any of its calls.
    checking_inputs: bool,
    fs: Option<Value>,
    registration: Option<Registration>,
    registered: bool,
    /// Words replaced by SSA values. No remaining access may overlap one.
    private: BTreeSet<i32>,
    regions: Vec<Region>,
    known: Vec<Known>,
    types: Vec<Type>,
    /// Identities for slots whose numbers can be reused in sibling arms.
    identities: Vec<usize>,
    next_identity: usize,
    bounds: Bounds,
    effects: Effects,
    /// Where the stack pointer was rounded down, and the mask.
    rounding: Option<(i32, u32)>,
    /// Loops so far, and those around this place with what they start with.
    loops: usize,
    around: Vec<(usize, Vec<Known>, Option<Registration>)>,
    /// Loop parameters that do not keep their address.
    broken: BTreeSet<(usize, usize)>,
    again: bool,
    calls: usize,
    /// Every use: part, first byte and end.
    spans: Vec<(usize, i32, i32, u32)>,
    /// Bounds of all accesses from each indexed address.
    indexed_uses: BTreeMap<usize, (usize, i32, i32, u32)>,
    /// The region used by each indexed address in the rewrite.
    indexed_regions: BTreeMap<usize, usize>,
    indexes: usize,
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
            checking_inputs: false,
            fs: f
                .inputs
                .iter()
                .position(|(name, ty)| name == "fs_base" && *ty == Type::U32)
                .map(Value::Slot),
            registration: None,
            registered: false,
            private: BTreeSet::new(),
            regions: Vec::new(),
            known,
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
            identities: (0..f.inputs.len()).collect(),
            next_identity: f.inputs.len(),
            bounds: Bounds::new(f.inputs.len()),
            effects: Effects::default(),
            rounding: None,
            loops: 0,
            around: Vec::new(),
            broken,
            again: false,
            calls: 0,
            spans: Vec::new(),
            indexed_uses: BTreeMap::new(),
            indexed_regions: BTreeMap::new(),
            indexes: 0,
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

    fn push(&mut self, known: Known, ty: Type, def: Option<Op>) {
        self.known.push(known);
        self.types.push(ty);
        self.identities.push(self.next_identity);
        self.next_identity += 1;
        self.bounds.defs.push(def);
    }

    /// A value that must have nothing to do with the frame.
    fn plain(&self, v: Value) -> Option<()> {
        let plain = self.get(v) == Other;
        if !plain {
            why(|| "an address goes where it cannot be followed".into());
        }
        plain.then_some(())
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
    fn place(&mut self, v: &mut Value, ty: Type, write: bool) -> Option<()> {
        let width = ty.bits().div_ceil(8);
        match self.get(*v) {
            Other => *v = self.dead(*v),
            Lost | Link(_) => {
                why(|| "reads or writes through a computed address".into());
                return None;
            }
            At(part, at) => {
                let end = at.checked_add(width as i32)?;
                self.spans.push((part, at, end, width));
                self.effects.access(part, at, width as i32, 0, None, write);
                if !self.regions.is_empty() {
                    *v = self.moved(part, at)?;
                }
            }
            Indexed {
                part,
                at,
                index,
                origin,
            } => {
                let Some(by) = self.bounds.upper(index, &self.types) else {
                    why(|| "indexes a local without a bound".into());
                    return None;
                };
                let Value::Slot(slot) = index else {
                    return None;
                };
                let same_index = 2 * self.identities[slot] + part;
                self.effects
                    .access(part, at, width as i32, by as i32, Some(same_index), write);
                let end = at
                    .checked_add(i32::try_from(by).ok()?)?
                    .checked_add(width as i32)?;
                let span = self
                    .indexed_uses
                    .entry(origin)
                    .or_insert((part, at, end, width));
                span.1 = span.1.min(at);
                span.2 = span.2.max(end);
                span.3 = span.3.max(width);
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
                self.place(address, ty, false)?;
            }
            Op::Store { address, value } => {
                if self.get(*value) != Other {
                    why(|| "stores an address".into());
                }
                self.plain(*value)?;
                let ty = self.ty(*value);
                self.place(address, ty, true)?;
            }
            Op::Binary(which @ (Binary::Eq | Binary::Ne), a, b)
                if let (At(x, left), At(y, right)) = (self.get(*a), self.get(*b))
                    && x == y =>
            {
                *op = Op::Binary(*which, (left as u32).into(), (right as u32).into());
            }
            Op::Binary(Binary::Add, a, b)
                if let (At(part, at), Other) = (self.get(*a), self.get(*b))
                    && matches!(b, Value::Slot(_)) =>
            {
                let (known, new) = self.indexed(part, at, *b);
                *op = new;
                return Some(known);
            }
            Op::Binary(Binary::Add, a, b)
                if let (Other, At(part, at)) = (self.get(*a), self.get(*b))
                    && matches!(a, Value::Slot(_)) =>
            {
                let (known, new) = self.indexed(part, at, *a);
                *op = new;
                return Some(known);
            }
            Op::Binary(which @ (Binary::Add | Binary::Sub), a, Value::Literal(_, n))
                if let Indexed {
                    part,
                    at,
                    index,
                    origin,
                } = self.get(*a) =>
            {
                let to = match which {
                    Binary::Add if !mark(*n as i32) => at.checked_add(*n as i32),
                    Binary::Sub => at.checked_sub(*n as i32),
                    _ => None,
                };
                return Some(to.map_or(Lost, |at| Indexed {
                    part,
                    at,
                    index,
                    origin,
                }));
            }
            Op::Unary(..) | Op::Binary(..) | Op::Cast(..) | Op::Select { .. } => {
                let known = self.result(*op);
                op.map_values(&mut |v| self.dead(v));
                return Some(known);
            }
            op => {
                if self.result(*op) != Other {
                    why(|| "an address goes into another operation".into());
                    return None;
                }
            }
        }
        Some(Other)
    }

    fn indexed(&mut self, part: usize, at: i32, index: Value) -> (Known, Op) {
        let origin = self.indexes;
        self.indexes += 1;
        let op = self.indexed_regions.get(&origin).map_or(
            Op::Binary(Binary::Add, 0u32.into(), index),
            |&i| {
                let r = &self.regions[i];
                Op::FrameOffset {
                    base: r.address,
                    bias: at.wrapping_sub(r.start) as u32,
                    index,
                }
            },
        );
        (
            Indexed {
                part,
                at,
                index,
                origin,
            },
            op,
        )
    }

    fn call(&mut self, target: Value, arguments: &mut [Value]) -> Option<()> {
        self.plain(target)?;
        if let Some(record) = self.registration {
            // The call must neither observe the installed head nor own
            // the slot holding its predecessor.
            if arguments.iter().any(|&v| Some(v) == self.fs)
                || matches!(arguments.get(POINTER), Some(&sp) if matches!(self.get(sp), At(0, at) if at >= record.at))
            {
                return None;
            }
        }
        self.calls += 1;
        // As in frames::Walk::call, a host call consumes its return slot
        // and the words it pops. The extended form repeats ESP at word 13.
        // This only proves containment inside a bridge, never drops the
        // host call's operands when rewriting a clean caller.
        if self.checking_inputs
            && ir::reserved_arity(arguments.len())
            && let At(0, sp) = self.get(arguments[POINTER])
            && let Value::Literal(Type::U32, bytes @ 1..=65534) = arguments[9]
            && sp.checked_add(4 + bytes as i32)? <= 0
        {
            for (i, &v) in arguments.iter().enumerate() {
                if i != POINTER && !(i == 13 && self.get(v) == At(0, sp)) {
                    self.plain(v)?;
                }
            }
            return Some(());
        }
        if arguments.iter().all(|&v| self.get(v) == Other) {
            for v in arguments {
                *v = self.dead(*v);
            }
            return Some(());
        }
        let Some((id, callee)) = direct(self.callees, target, arguments.len()) else {
            why(|| match target {
                Value::Literal(_, id) => format!("calls {:08x}, which has no summary", id as u32),
                Value::Slot(_) => "calls through a pointer".into(),
            });
            return None;
        };
        // Nothing below the stack pointer is this function's.
        let low = match self.get(arguments[POINTER]) {
            At(0, low) => low,
            _ => i32::MIN,
        };
        for (i, v) in arguments.iter_mut().enumerate() {
            match self.get(*v) {
                At(part, at) if callee.used[i] => {
                    let reach = callee.reach[i];
                    let Some((start, end)) = reach.range else {
                        why(|| {
                            format!(
                                "{id:08x} reaches anywhere from input {i} moves {} declared {:?}",
                                reach.moves, callee.declared[i]
                            )
                        });
                        return None;
                    };
                    // One that is only compared stays a number for others.
                    if start < 0 || end <= 0 || part == 0 && at < low {
                        why(|| format!("{id:08x} reaches {start}..{end} from input {i}"));
                        return None;
                    }
                    let declared = callee.declared[i].unwrap_or(0);
                    let bytes = end.max(i32::try_from(declared).ok()?);
                    self.spans
                        .push((part, at, at.checked_add(bytes)?, reach.width));
                    self.passed.push(Passed {
                        part,
                        at,
                        bytes: end,
                        callee: id,
                        input: i,
                        call: self.calls,
                    });
                    let init = &callee.initialization;
                    for (set, write) in [(&init.reads, false), (&init.writes, true)] {
                        for &(_, byte) in set.range((i, i32::MIN)..=(i, i32::MAX)) {
                            self.effects
                                .access(part, at.checked_add(byte)?, 1, 0, None, write);
                        }
                    }
                    if !self.regions.is_empty() {
                        *v = self.moved(part, at)?;
                    }
                }
                Lost | Link(_) | Indexed { .. } if callee.used[i] => {
                    why(|| format!("passes a computed address to {id:08x}"));
                    return None;
                }
                _ => *v = self.dead(*v),
            }
        }
        Some(())
    }

    fn block(&mut self, b: &mut Block) -> Option<Option<Yields>> {
        let outer = self.known.len();
        let inherited = self.registration;
        // A pushed address can be forwarded to an explicit argument in
        // this block. Anything reading its bytes another way disqualifies
        // the spill when all access ranges are known.
        let mut saved = BTreeMap::new();
        let mut handlers = BTreeSet::new();
        let mut removed = BTreeSet::new();
        let installs = self.fs.is_some()
            && b.ops
                .iter()
                .any(|op| matches!(op, Op::Store { address, .. } if Some(*address) == self.fs))
            && b.ops.iter().any(
                |op| matches!(op, Op::Load { address, ty: Type::U32 } if Some(*address) == self.fs),
            );
        let mut installed = false;
        for (n, op) in b.ops.iter_mut().enumerate() {
            let def = *op;
            let ty = ir::infer(*op, &self.types).ok().flatten();
            let known = match def {
                Op::Load {
                    address,
                    ty: Type::U32,
                } if installs && Some(address) == self.fs => {
                    if self.registration.is_some() {
                        return None;
                    }
                    // Keep the slot number. Every use of this token must
                    // disappear before the resulting function validates.
                    *op = Op::Binary(Binary::Add, 0u32.into(), 0u32.into());
                    Link(self.next_identity)
                }
                Op::Store { address, value }
                    if Some(address) == self.fs && (installs || self.registration.is_some()) =>
                {
                    self.registration = match (self.registration, self.get(value)) {
                        (None, At(0, at)) if handlers.contains(&at.checked_add(4)?) => {
                            let Link(previous) = *saved.get(&at)? else {
                                return None;
                            };
                            installed = true;
                            self.registered = true;
                            Some(Registration { at, previous })
                        }
                        (Some(record), Link(previous)) if record.previous == previous => None,
                        _ => return None,
                    };
                    removed.insert(n);
                    Other
                }
                Op::Store { address, value }
                    if let At(0, at) = self.get(address)
                        && matches!(self.get(value), At(..) | Link(_)) =>
                {
                    if self.checking_inputs || at > -4 || at % 4 != 0 || !self.private.insert(at) {
                        return None;
                    }
                    saved.insert(at, self.get(value));
                    removed.insert(n);
                    Other
                }
                Op::Load {
                    address,
                    ty: Type::U32,
                } if let At(0, at) = self.get(address)
                    && let Some(value) = saved.get(&at).copied().or_else(|| {
                        self.registration
                            .filter(|r| r.at == at)
                            .map(|r| Link(r.previous))
                    }) =>
                {
                    *op = Op::Binary(Binary::Add, 0u32.into(), 0u32.into());
                    value
                }
                _ => {
                    if installs
                        && let Op::Store {
                            address,
                            value: Value::Literal(Type::U32, 1..),
                        } = def
                        && let At(0, at) = self.get(address)
                    {
                        handlers.insert(at);
                    }
                    self.op(op)?
                }
            };
            if op.produces_value() {
                self.push(known, ty.unwrap_or(Type::U32), Some(def));
            }
            self.effects.advance();
        }
        if installs && !installed {
            return None;
        }
        if !removed.is_empty() {
            let mut n = 0;
            b.ops.retain(|_| {
                let keep = !removed.contains(&n);
                n += 1;
                keep
            });
        }
        if self.registration.is_some()
            && matches!(
                b.exit,
                Exit::Return(_)
                    | Exit::ReturnMany { .. }
                    | Exit::ReturnWithStack { .. }
                    | Exit::TailCall { .. }
            )
        {
            return None;
        }
        if !matches!(b.exit, Exit::Call { .. } | Exit::CallMany { .. }) {
            self.effects.advance();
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
                let yes = self.arm(yes, *condition, true)?;
                let no = self.arm(no, *condition, false)?;
                let both = meet(yes, no).unwrap_or_default();
                for n in 0..extra {
                    let (known, ty) = *both.get(n)?;
                    self.push(known, ty, None);
                }
                self.block(next)?
            }
            Exit::Branch { condition, yes, no } => {
                self.plain(*condition)?;
                let yes = self.arm(yes, *condition, true)?;
                let no = self.arm(no, *condition, false)?;
                meet(yes, no)
            }
            Exit::Loop { initial, body } => {
                let id = self.loops;
                self.loops += 1;
                let mut entry = Vec::new();
                for (n, v) in initial.iter_mut().enumerate() {
                    if matches!(self.get(*v), Indexed { .. }) {
                        why(|| "an indexed address goes round a loop".into());
                        return None;
                    }
                    let known = match self.broken.contains(&(id, n)) {
                        true => Lost,
                        false => self.get(*v),
                    };
                    entry.push((known, self.ty(*v)));
                }
                for &(known, ty) in &entry {
                    self.push(known, ty, None);
                }
                self.bounds.counters(initial, body, &self.types);
                for v in initial {
                    *v = self.dead(*v);
                }
                let entry = entry.into_iter().map(|(known, _)| known).collect();
                self.around.push((id, entry, self.registration));
                let yields = self.block(body)?;
                self.around.pop();
                yields
            }
            Exit::Continue(values) => {
                let (id, entry, registration) = self.around.last().cloned()?;
                if self.registration != registration {
                    return None;
                }
                for (n, v) in values.iter_mut().enumerate() {
                    if matches!(self.get(*v), Indexed { .. }) {
                        why(|| "an indexed address goes round a loop".into());
                        return None;
                    }
                    if entry[n] != Lost && entry[n] != self.get(*v) {
                        self.broken.insert((id, n));
                        self.again = true;
                    }
                    *v = self.dead(*v);
                }
                None
            }
            Exit::Yield(values) => {
                if self.registration != inherited {
                    return None;
                }
                let mut yields = Yields::new();
                for v in values {
                    if matches!(self.get(*v), Indexed { .. }) {
                        why(|| "an indexed address leaves an arm".into());
                        return None;
                    }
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
                self.effects.advance();
                self.push(Other, Type::U32, None);
                self.block(next)?
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                self.call(*target, arguments)?;
                self.effects.advance();
                for &ty in &*results {
                    self.push(Other, ty, None);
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
        if yields.is_some() && self.registration != inherited {
            return None;
        }
        self.known.truncate(outer);
        self.types.truncate(outer);
        self.identities.truncate(outer);
        self.bounds.truncate(outer);
        self.registration = inherited;
        Some(yields)
    }

    fn arm(&mut self, b: &mut Block, condition: Value, yes: bool) -> Option<Option<Yields>> {
        let limit = self.bounds.limit(condition, yes, &self.types);
        let old = limit.map(|(i, max)| (i, self.bounds.tighten(i, max)));
        let result = self.block(b);
        if let Some((i, was)) = old {
            self.bounds.restore(i, was);
        }
        result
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
fn regions(mut spans: Vec<(usize, i32, i32, u32)>) -> Vec<Region> {
    spans.sort_unstable();
    let mut out: Vec<Region> = Vec::new();
    for (part, start, end, width) in spans {
        match out.last_mut() {
            Some(r) if r.part == part && start < r.end => {
                r.end = r.end.max(end);
                r.width = r.width.max(width);
            }
            _ => out.push(Region {
                part,
                start,
                end,
                address: 0,
                width,
            }),
        }
    }
    out
}

pub(super) struct Settled {
    pub function: Function,
    pub locals: Vec<Local>,
    pub uninitialized: Option<String>,
}

/// Give each local that a call can reach an address of its own. `next` is how
/// much of the made-up memory is taken. None if there is none, or if anything
/// about the frame is not certain. The function then stays as it is.
pub(super) fn settle(
    f: &Function,
    callees: &BTreeMap<u32, Callee>,
    next: &mut u32,
) -> Option<Settled> {
    why_not();
    if *ir::checked_inputs(f, None).ok()?.get(POINTER)? == 0 {
        return None;
    }
    let mut broken = BTreeSet::new();
    let found = loop {
        let mut walk = Walk::new(f, callees, broken);
        if walk.block(&mut f.body.clone()).is_none() {
            why(|| "the walk fails".into());
            return None;
        }
        if !walk.again {
            break walk;
        }
        broken = walk.broken;
    };
    // Slots that the frame pass left in memory, though no call reaches them,
    // get addresses as well, and a stack pointer that only goes where it is
    // not used is dropped.
    let spans = found
        .spans
        .into_iter()
        .chain(found.indexed_uses.values().copied());
    let mut regions = regions(spans.collect());
    // The return address and the arguments are not this function's alone.
    let low = regions.iter().filter(|r| r.part == 0).map(|r| r.start);
    let low = low.chain(found.private.iter().copied()).min().unwrap_or(0);
    let mut taken = *next;
    for r in &mut regions {
        // Rounding only moves the pointer down, so this is as far up as its
        // part can be.
        let apart = match r.part {
            0 => {
                r.end <= 0
                    && found
                        .private
                        .range(r.start.saturating_sub(3)..r.end)
                        .next()
                        .is_none()
            }
            _ => r.end.checked_add(found.rounding?.0)? <= low.min(0),
        };
        let bytes = r.end.checked_sub(r.start)? as u32;
        if !apart || bytes > LONGEST {
            why(|| format!("a local of {bytes:#x} bytes, apart {apart}"));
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
            why(|| "passes one local twice to a call".into());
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
            width: r.width,
            uses: uses.into_iter().collect(),
        });
    }
    let mut out = f.clone();
    let uninitialized = found
        .effects
        .summarize(&f.body)
        .reads
        .first()
        .and_then(|&(part, at)| {
            let i = regions
                .iter()
                .position(|r| r.part == part && (r.start..r.end).contains(&at))?;
            let name = &locals[i].name;
            let offset = at - regions[i].start;
            Some(format!(
                "uses the stack pointer: reads `{name}` + {offset:#x} before it is written"
            ))
        });
    let mut walk = Walk::new(f, callees, found.broken);
    for (origin, (part, start, end, _)) in found.indexed_uses {
        let i = regions
            .iter()
            .position(|r| r.part == part && r.start <= start && end <= r.end)?;
        walk.indexed_regions.insert(origin, i);
    }
    walk.regions = regions;
    if walk.block(&mut out.body).is_none() {
        why(|| "the rewrite fails".into());
        return None;
    }
    // Nothing is left of the frame.
    let uses = ir::checked_inputs(&out, None).ok()?;
    if walk.registered
        && let Some(Value::Slot(fs)) = walk.fs
        && uses[fs] != 0
    {
        return None;
    }
    if uses[POINTER] != 0 {
        why(|| "the stack pointer is left".into());
        return None;
    }
    *next = taken;
    Some(Settled {
        function: out,
        locals,
        uninitialized,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary::lift::INPUTS;

    const EAX: Value = Value::Slot(0);
    const ESP: Value = Value::Slot(POINTER);

    fn settle(
        f: &Function,
        callees: &BTreeMap<u32, Callee>,
        next: &mut u32,
    ) -> Option<(Function, Vec<Local>)> {
        // The layout tests also exercise regions that would fail initialization.
        let out = super::settle(f, callees, next)?;
        Some((out.function, out.locals))
    }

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
            width: 4,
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
    fn two_callees_use_one_byte_row() {
        let end = Op::Binary(Binary::Add, EAX, 5u32.into());
        let write = Op::Store {
            address: Value::Slot(8),
            value: Value::Literal(Type::U8, 3),
        };
        let writer = function(0, vec![end, write], Exit::Return(0u32.into()));
        let read = Op::Load {
            address: EAX,
            ty: Type::U8,
        };
        let extend = Op::Cast(ir::Cast::ZeroExtend, Value::Slot(8), Type::U32);
        let reader = function(0, vec![read, extend], Exit::Return(Value::Slot(9)));
        let argument = [(0, Value::Slot(8))];
        let next = Block {
            ops: vec![],
            exit: call(2, &argument, Block::returning(Value::Slot(10))),
        };
        let f = function(0, vec![below(16)], call(1, &argument, next));
        let done = callees(vec![(1, writer), (2, reader)]);
        let (out, locals) = settle(&f, &done, &mut 0).unwrap();
        let [local] = &locals[..] else {
            panic!("{locals:?}")
        };
        assert_eq!((local.bytes, local.width, local.uses.len()), (6, 1, 2));
        let Exit::Call {
            arguments, next, ..
        } = &out.body.exit
        else {
            panic!("{out:?}")
        };
        assert_eq!(arguments[0], LOCALS.into());
        let Exit::Call { arguments, .. } = &next.exit else {
            panic!("{next:?}")
        };
        assert_eq!(arguments[0], LOCALS.into());
    }

    #[test]
    fn a_declared_object_reserves_its_whole_frame_range() {
        let extents = [((1, INPUTS[0].to_owned()), 16)].into();
        let callee = Callee::new(1, &fill(), &BTreeMap::new(), &extents).unwrap();
        let done = [(1, callee)].into();
        let make = |bytes| {
            let last = Block::returning(0u32.into());
            function(0, vec![below(bytes)], call(1, &[(0, Value::Slot(8))], last))
        };
        let (_, locals) = settle(&make(16), &done, &mut 0).unwrap();
        assert_eq!((locals[0].bytes, locals[0].uses[0].bytes), (16, 8));
        assert!(settle(&make(12), &done, &mut 0).is_none());
    }

    #[test]
    fn a_callee_can_index_the_array_it_is_given() {
        let mask = Op::Binary(Binary::And, Value::Slot(1), 3u32.into());
        let scale = Op::Binary(Binary::Shl, Value::Slot(8), 2u32.into());
        let at = Op::Binary(Binary::Add, EAX, Value::Slot(9));
        let write = Op::Store {
            address: Value::Slot(10),
            value: 7u32.into(),
        };
        let writer = function(0, vec![mask, scale, at, write], Exit::Return(0u32.into()));
        let argument = [(0, Value::Slot(8)), (1, Value::Slot(1))];
        let last = Block::returning(0u32.into());
        let f = function(0, vec![below(16)], call(1, &argument, last));
        let (_, locals) = settled(writer, &f).unwrap();
        assert_eq!((locals[0].bytes, locals[0].width), (16, 4));
    }

    #[test]
    fn a_mask_bounds_a_word_array_in_the_frame() {
        let mask = Op::Binary(Binary::And, EAX, 3u32.into());
        let scale = Op::Binary(Binary::Shl, Value::Slot(9), 2u32.into());
        let index = Op::Binary(Binary::Add, Value::Slot(8), Value::Slot(10));
        let read = load(Value::Slot(11));
        let make = |bytes| {
            function(
                0,
                vec![below(bytes), mask, scale, index, read],
                Exit::Return(Value::Slot(12)),
            )
        };
        let (out, locals) = settle(&make(16), &BTreeMap::new(), &mut 0).unwrap();
        assert_eq!((locals[0].bytes, locals[0].width), (16, 4));
        assert!(locals[0].uses.is_empty());
        assert_eq!(
            out.body.ops[3],
            Op::FrameOffset {
                base: LOCALS,
                bias: 0,
                index: Value::Slot(10)
            }
        );
        assert!(settle(&make(12), &BTreeMap::new(), &mut 0).is_none());
    }

    #[test]
    fn an_unsigned_guard_bounds_only_the_arm_it_checks() {
        let test = Op::Binary(Binary::Ult, EAX, 4u32.into());
        let scale = Op::Binary(Binary::Mul, EAX, 4u32.into());
        let index = Op::Binary(Binary::Add, Value::Slot(8), Value::Slot(10));
        let access = Block {
            ops: vec![scale, index, load(Value::Slot(11))],
            exit: Exit::Return(Value::Slot(12)),
        };
        let zero = Block::returning(0u32.into());
        let make = |yes, no| {
            function(
                0,
                vec![below(16), test],
                Exit::Branch {
                    condition: Value::Slot(9),
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
            )
        };
        let done = BTreeMap::new();
        assert!(settle(&make(access.clone(), zero.clone()), &done, &mut 0).is_some());
        assert!(settle(&make(zero, access), &done, &mut 0).is_none());
    }

    #[test]
    fn signed_bounds_need_a_nonnegative_index() {
        let access = Block {
            ops: vec![
                Op::Binary(Binary::Add, EAX, 1u32.into()),
                Op::Binary(Binary::Add, Value::Slot(8), Value::Slot(11)),
                load(Value::Slot(12)),
            ],
            exit: Exit::Return(Value::Slot(13)),
        };
        let stop = Box::new(Block::returning(0u32.into()));
        let guarded = Box::new(Block {
            ops: vec![Op::Binary(Binary::Slt, EAX, 4u32.into())],
            exit: Exit::Branch {
                condition: Value::Slot(10),
                yes: Box::new(access),
                no: stop.clone(),
            },
        });
        let make = |yes, no| {
            function(
                0,
                vec![below(8), Op::Binary(Binary::Slt, EAX, 0u32.into())],
                Exit::Branch {
                    condition: Value::Slot(9),
                    yes,
                    no,
                },
            )
        };
        let done = BTreeMap::new();
        let f = make(stop.clone(), guarded.clone());
        assert_eq!(settle(&f, &done, &mut 0).unwrap().1[0].bytes, 8);
        assert!(settle(&make(guarded, stop), &done, &mut 0).is_none());
    }

    #[test]
    fn a_guarded_back_edge_bounds_the_whole_counter_loop() {
        let make = |seed: u32, step: u32, other: Exit| {
            let body = Block {
                ops: vec![
                    Op::Binary(Binary::Shl, Value::Slot(9), 2u32.into()),
                    Op::Binary(Binary::Add, Value::Slot(8), Value::Slot(10)),
                    Op::Store {
                        address: Value::Slot(11),
                        value: EAX,
                    },
                    Op::Binary(Binary::Add, Value::Slot(9), step.into()),
                    Op::Binary(Binary::Slt, Value::Slot(12), 4u32.into()),
                ],
                exit: Exit::Branch {
                    condition: Value::Slot(13),
                    yes: Box::new(Block {
                        ops: vec![],
                        exit: Exit::Continue(vec![Value::Slot(12)]),
                    }),
                    no: Box::new(Block {
                        ops: vec![],
                        exit: other,
                    }),
                },
            };
            function(
                0,
                vec![below(16)],
                Exit::Loop {
                    initial: vec![seed.into()],
                    body: Box::new(body),
                },
            )
        };
        let stop = Exit::Return(0u32.into());
        let done = BTreeMap::new();
        let f = make(0, 1, stop.clone());
        let out = super::settle(&f, &done, &mut 0).unwrap();
        assert_eq!(out.locals[0].bytes, 16);
        assert_eq!(out.uninitialized, None);
        assert!(settle(&make(4, 1, stop.clone()), &done, &mut 0).is_none());
        assert!(settle(&make(0, u32::MAX, stop), &done, &mut 0).is_none());
        let unguarded = Exit::Continue(vec![Value::Slot(12)]);
        assert!(settle(&make(0, 1, unguarded), &done, &mut 0).is_none());
    }

    #[test]
    fn a_guard_can_follow_the_indexed_address_calculation() {
        let scale = Op::Binary(Binary::Shl, EAX, 2u32.into());
        let index = Op::Binary(Binary::Add, ESP, Value::Slot(8));
        let address = Op::Binary(Binary::Sub, Value::Slot(9), 16u32.into());
        let test = Op::Binary(Binary::Ult, EAX, 4u32.into());
        let exit = Exit::Branch {
            condition: Value::Slot(11),
            yes: Box::new(Block {
                ops: vec![load(Value::Slot(10))],
                exit: Exit::Return(Value::Slot(12)),
            }),
            no: Box::new(Block::returning(0u32.into())),
        };
        let f = function(0, vec![scale, index, address, test], exit);
        let (out, locals) = settle(&f, &BTreeMap::new(), &mut 0).unwrap();
        assert_eq!(locals[0].bytes, 16);
        assert_eq!(
            out.body.ops[1],
            Op::FrameOffset {
                base: LOCALS,
                bias: 16,
                index: Value::Slot(8)
            }
        );
    }

    #[test]
    fn equality_within_one_frame_survives_relocation() {
        let test = Op::Binary(Binary::Eq, Value::Slot(8), Value::Slot(9));
        let value = Op::Cast(ir::Cast::ZeroExtend, Value::Slot(10), Type::U32);
        let next = Block::returning(Value::Slot(11));
        let ops = vec![below(16), below(12), test, value];
        let f = function(0, ops, call(1, &[(0, Value::Slot(8))], next));
        let (out, _) = settled(fill(), &f).unwrap();
        assert_eq!(
            out.body.ops[2],
            Op::Binary(Binary::Eq, (-16i32 as u32).into(), (-12i32 as u32).into())
        );
    }

    #[test]
    fn a_read_needs_the_local_written_on_both_arms() {
        let test = Op::Binary(Binary::Ne, EAX, 0u32.into());
        let read = Block {
            ops: vec![load(Value::Slot(8))],
            exit: Exit::Return(Value::Slot(11)),
        };
        let store = Op::Store {
            address: Value::Slot(8),
            value: 7u32.into(),
        };
        let arm = |ops| {
            Box::new(Block {
                ops,
                exit: Exit::Yield(vec![]),
            })
        };
        let edge = |no| Exit::Join {
            condition: Value::Slot(9),
            yes: arm(vec![store]),
            no: arm(no),
            next: Box::new(Block {
                ops: vec![],
                exit: call(1, &[(0, Value::Slot(8))], read.clone()),
            }),
        };
        let done = callees(vec![(1, fill())]);
        let make = |no| function(0, vec![below(16), test], edge(no));
        let out = super::settle(&make(vec![]), &done, &mut 0).unwrap();
        assert_eq!(
            out.uninitialized.as_deref(),
            Some("uses the stack pointer: reads `local_1` + 0x0 before it is written")
        );
        let out = super::settle(&make(vec![store]), &done, &mut 0).unwrap();
        assert!(out.uninitialized.is_none());
    }

    #[test]
    fn an_unresolved_call_may_read_the_pointer_in_a_saved_register() {
        let ebx = Value::Slot(3);
        assert!(ir::reserved_arity(10));
        let mut arguments = vec![0u32.into(); 10];
        arguments[3] = ebx;
        let f = function(
            0,
            vec![load(ebx)],
            Exit::Call {
                target: 2u32.into(),
                arguments,
                next: Box::new(Block::returning(Value::Slot(8))),
            },
        );
        let (reach, _) = local_reaches(&f, &|_| None, &|_| None);
        assert!(reach[3].range.is_none());
    }

    #[test]
    fn an_escaping_address_names_the_store_destination() {
        let at = Op::Binary(Binary::Add, Value::Slot(1), 12u32.into());
        let store = Op::Store {
            address: Value::Slot(9),
            value: Value::Slot(8),
        };
        let next = Block::returning(0u32.into());
        let f = function(
            0,
            vec![below(16), at, store],
            call(1, &[(0, Value::Slot(8))], next),
        );
        assert!(settled(fill(), &f).is_none());
        let why = super::super::frame_use(&f, 2, None);
        assert_eq!(
            why,
            "uses the stack pointer: stores the address of a local into `ecx` + 0xc"
        );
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
        // A declared object size does not prove that the callee lets go of it.
        let keeps = function(0, vec![keep], Exit::Return(0u32.into()));
        let extents = [((1, INPUTS[0].to_owned()), 4)].into();
        let callee = Callee::new(1, &keeps, &BTreeMap::new(), &extents).unwrap();
        assert!(settle(&f, &[(1, callee)].into(), &mut 0).is_none());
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
    fn a_private_spilled_address_is_forwarded_without_publishing_a_pointer() {
        let spill = |other: Vec<Op>| {
            let mut ops = vec![
                below(16),
                below(20),
                Op::Store {
                    address: Value::Slot(9),
                    value: Value::Slot(8),
                },
                load(Value::Slot(9)),
            ];
            ops.extend(other);
            function(
                0,
                ops,
                call(1, &[(0, Value::Slot(10))], Block::returning(0u32.into())),
            )
        };
        let (out, locals) = settled(fill(), &spill(vec![])).unwrap();
        assert_eq!(locals.len(), 1);
        assert_eq!(locals[0].bytes, 8);
        let Exit::Call { arguments, .. } = out.body.exit else {
            panic!()
        };
        assert_eq!(arguments[0], LOCALS.into());
        assert!(!out.body.ops.iter().any(|op| matches!(op, Op::Store { .. })));
        assert!(settled(fill(), &spill(vec![below(19), load(Value::Slot(11))])).is_none());
        let publish = Op::Store {
            address: EAX,
            value: Value::Slot(10),
        };
        assert!(settled(fill(), &spill(vec![publish])).is_none());
    }

    #[test]
    fn a_registration_is_private_only_when_all_paths_restore_its_link() {
        let fs = Value::Slot(8);
        let link = Value::Slot(11);
        let save = vec![
            below(8),
            Op::Store {
                address: Value::Slot(9),
                value: 0x1234u32.into(),
            },
            load(fs),
            below(12),
            Op::Store {
                address: link,
                value: Value::Slot(10),
            },
            Op::Store {
                address: fs,
                value: link,
            },
            Op::Binary(Binary::Eq, EAX, 0u32.into()),
        ];
        let restore = Block {
            ops: vec![
                load(link),
                Op::Store {
                    address: fs,
                    value: Value::Slot(13),
                },
            ],
            exit: Exit::Return(EAX),
        };
        let make = |no| {
            let mut f = function(
                0,
                save.clone(),
                Exit::Branch {
                    condition: Value::Slot(12),
                    yes: Box::new(restore.clone()),
                    no: Box::new(no),
                },
            );
            f.inputs.push(("fs_base".into(), Type::U32));
            f
        };
        let run = |no| super::settle(&make(no), &BTreeMap::new(), &mut 0);
        let out = run(restore.clone()).unwrap();
        let uses = ir::checked_inputs(&out.function, None).unwrap();
        assert_eq!((uses[POINTER], uses[8]), (0, 0));
        assert_eq!(out.locals.len(), 1);
        assert_eq!(out.uninitialized, None);
        assert!(run(Block::returning(EAX)).is_none());
        let mut wrong = restore.clone();
        wrong.ops[1] = Op::Store {
            address: fs,
            value: EAX,
        };
        assert!(run(wrong).is_none());
        let mut exposed = restore.clone();
        exposed.exit = Exit::Return(Value::Slot(13));
        assert!(run(exposed).is_none());
        let mut overwritten = restore.clone();
        overwritten.ops.insert(
            0,
            Op::Store {
                address: link,
                value: EAX,
            },
        );
        assert!(run(overwritten).is_none());
    }

    #[test]
    fn slots_left_in_memory_get_addresses_without_a_call() {
        let ops = vec![
            below(8),
            Op::Store {
                address: Value::Slot(8),
                value: EAX,
            },
            load(Value::Slot(8)),
        ];
        let f = function(0, ops, Exit::Return(Value::Slot(9)));
        let (out, locals) = settle(&f, &BTreeMap::new(), &mut 0).unwrap();
        assert_eq!((locals.len(), locals[0].bytes), (1, 4));
        assert!(locals[0].uses.is_empty());
        assert_eq!(out.body.ops[2], load(LOCALS.into()));
        // A frame address that goes nowhere still keeps the frame.
        let f = function(0, vec![below(8)], Exit::Return(Value::Slot(8)));
        assert!(settle(&f, &BTreeMap::new(), &mut 0).is_none());
    }

    #[test]
    fn a_call_through_the_declared_signature_shares_no_frame() {
        // It reads EAX and the first stack argument, as declared, and its
        // lifted body also its stack pointer, which the declared call drops.
        let declared = || {
            let ops = vec![Op::Binary(Binary::Or, EAX, Value::Slot(8)), load(ESP)];
            function(1, ops, Exit::Return(Value::Slot(9)))
        };
        let names = |more: &str| vec![INPUTS[0].to_owned(), more.to_owned()];
        // The caller keeps a word in its frame and hands over its stack pointer.
        let next = Block {
            ops: vec![load(Value::Slot(8))],
            exit: Exit::Return(Value::Slot(10)),
        };
        let ops = vec![
            below(8),
            Op::Store {
                address: Value::Slot(8),
                value: EAX,
            },
        ];
        let mut f = function(0, ops, call(1, &[(4, ESP)], next));
        let Exit::Call { arguments, .. } = &mut f.body.exit else {
            unreachable!()
        };
        arguments.push(7u32.into());
        let none = BTreeMap::new();
        let callee = Callee::declared(1, &declared(), &names("arg_1"), &none, &Extents::new());
        let (out, locals) = settle(&f, &[(1, callee.unwrap())].into(), &mut 0).unwrap();
        assert_eq!(locals.len(), 1);
        let Exit::Call { arguments, .. } = &out.body.exit else {
            panic!("{out:?}");
        };
        assert_eq!(arguments[POINTER], Value::from(0u32));
        // So does one whose body does not validate on its own.
        let mut broken = declared();
        broken.body.exit = Exit::Return(Value::Slot(99));
        assert!(Callee::new(1, &broken, &none, &Extents::new()).is_none());
        let callee = Callee::declared(1, &broken, &names("arg_1"), &none, &Extents::new());
        assert!(settle(&f, &[(1, callee.unwrap())].into(), &mut 0).is_some());
        // A missing argument cannot be excused when the body reads ESP.
        let callee = Callee::declared(1, &declared(), &names("arg_2"), &none, &Extents::new());
        assert!(callee.is_none());
    }

    #[test]
    fn shorter_bridge_uses_only_proven_stack_words() {
        let names = ["arg_1".to_owned(), "arg_2".to_owned()];
        let bridge =
            |f: &Function| Callee::declared(1, f, &names, &BTreeMap::new(), &Extents::new());
        let make = |at| {
            function(
                1,
                vec![
                    at,
                    Op::Store {
                        address: Value::Slot(9),
                        value: EAX,
                    },
                    load(Value::Slot(9)),
                    Op::Binary(Binary::Add, Value::Slot(10), Value::Slot(8)),
                ],
                Exit::ReturnWithStack {
                    value: Value::Slot(11),
                    pointer: ESP,
                },
            )
        };
        let short = bridge(&make(below(4))).unwrap();
        assert!(short.used[8] && !short.used[POINTER]);
        let caller = |eax| {
            let mut exit = call(1, &[(0, eax), (4, ESP)], Block::returning(0u32.into()));
            let Exit::Call { arguments, .. } = &mut exit else {
                unreachable!()
            };
            arguments.push(5u32.into());
            function(0, vec![below(8)], exit)
        };
        let done = [(1, short)].into();
        assert!(settle(&caller(EAX), &done, &mut 0).is_some());
        assert!(settle(&caller(Value::Slot(8)), &done, &mut 0).is_none());
        assert!(bridge(&make(below(3))).is_none());
        assert!(bridge(&make(Op::Binary(Binary::Add, ESP, 8u32.into()))).is_none());
        let incoming = function(
            0,
            vec![
                Op::Binary(Binary::Add, ESP, 4u32.into()),
                load(Value::Slot(8)),
            ],
            Exit::Return(Value::Slot(9)),
        );
        assert!(bridge(&incoming).is_none());
        let broken = function(0, vec![], Exit::Return(Value::Slot(42)));
        assert!(bridge(&broken).is_none());
    }

    #[test]
    fn bridge_host_arguments_must_fit_below_entry() {
        let bridge = |pop: u32, other| {
            let mut arguments = vec![0u32.into(); 14];
            arguments[0] = other;
            arguments[POINTER] = Value::Slot(8);
            arguments[9] = pop.into();
            arguments[13] = Value::Slot(8);
            let f = function(
                0,
                vec![below(8)],
                Exit::Call {
                    target: Value::Slot(1),
                    arguments,
                    next: Box::new(Block::returning(0u32.into())),
                },
            );
            Callee::declared(1, &f, &["arg_1".into()], &BTreeMap::new(), &Extents::new())
        };
        assert!(bridge(4, EAX).is_some());
        assert!(bridge(8, EAX).is_none());
        assert!(bridge(4, ESP).is_none());
        assert!(bridge(0, EAX).is_none());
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
