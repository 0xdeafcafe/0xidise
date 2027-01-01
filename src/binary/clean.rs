//! Export functions whose whole call tree only computes: ordinary parameters,
//! one result, no guest memory, host or stack pointer. Anything else is
//! refused with a reason.
mod absent;
pub mod bind; // before-save module
pub mod callbacks; // before-save module
pub mod closed; // before-save module
mod context;
pub mod crates;
mod declared;
mod emit;
mod fixed; // before-save module
mod flags;
mod floats;
mod forward;
mod finished;
mod flow;
mod group;
mod handles;
mod hoist;
mod idioms;
mod kinds;
pub mod layout;
mod lift_cache; // before-save module
mod lifting; // before-save module
mod locals;
mod loops;
mod machine; // before-save module
mod names;
mod options;
mod params;
mod own;
pub mod pass;
mod plain; // before-save module
mod polish;
mod prepare;
mod preserved;
mod read;
mod registers;
mod returns;
mod runs;
mod singles; // before-save module
mod states; // before-save module
mod surface;
pub mod survey;
mod tidy;
mod total;
pub mod tree; // before-save module
pub mod unnamed; // before-save module
mod unfinished;
mod virtuals; // before-save module
mod walk; // before-save module
pub mod whole;
mod wide;
mod words;
use super::image::Image;
use super::lift::INPUTS;
use super::{Profile, calls, frames, methods, regions, workers};
use crate::ir::{self, Binary, Block, Cast, Exit, Function, Op, Type, Value};
use crate::signatures::{Contract, Place, Shape, Table};
// before-save
pub use lift_cache::LiftCache;
pub(super) use lifting::writes_integer_pair;
// end before-save
use lifting::{Interface, Parameter, Scalar, WORD};
use std::collections::{BTreeMap, BTreeSet};

pub struct Clean {
    pub entry: u32,
    pub name: String,
    /// The Rust signature on one line.
    pub signature: String,
    /// Path below `src`.
    pub file: String,
    pub source: String,
    /// Places the parameters for [super::replay] if there is no symbol to do it.
    pub adapter: Option<String>,
    /// Bit patterns that became a call or test. Both forms were compared on
    /// every word.
    pub idioms: Vec<&'static str>,
    /// It is a method in a file that [Export::extra] has whole.
    pub placed: bool,
    /// The type it is a method of, if any.
    pub owner: String,
}

// before-save
/// What the guest's own objects are, so accesses to them become fields.
#[derive(Clone, Default)]
pub struct Binding {
    pub owners: crate::owners::Table,
    pub globals: Vec<bind::Global>,
    pub methods: methods::Declared,
    /// Type a pointer input leads to, by entry and lifted name.
    pub inputs: BTreeMap<(u32, String), String>,
    /// Bits of the one integer that a function without a signature returns.
    pub results: BTreeMap<u32, u8>,
    /// Names for inputs that nothing in the code explains.
    pub names: BTreeMap<(u32, String), String>,
    /// What a pointer to one of several types may lead to.
    pub variants: BTreeMap<String, Vec<String>>,
    /// Pointer fields that own a run-time buffer.
    pub buffers: BTreeMap<(String, String), bind::Buffer>,
    /// Pointer fields that lead into the buffer of a field beside them.
    pub positions: BTreeMap<(String, String), String>,
    /// Number fields that hold the same in every object.
    pub constants: BTreeMap<(String, String), u32>,
    pub templates: BTreeMap<String, String>,
    /// Pointer fields that lead back to what owns the object.
    pub parents: BTreeMap<(String, String), bind::Parent>,
    /// Objects whose tables of functions are all known.
    pub closed: closed::Closed,
    /// Types, files and names for the finished functions.
    pub tree: tree::Tree,
    /// Fields that hold one of a few named values.
    pub enums: states::Enums,
    /// Functions that stay as they are for now. What calls one is written
    /// all the same, and calls it by its name.
    pub outside: BTreeSet<u32>,
    /// Write every wanted function in its place, also with its lifted body.
    pub all: bool,
    /// The crate of each module, as text. Only used with `all`.
    pub modules: String,
    /// Fields of the tables without a name of their own.
    pub unnamed: unnamed::Unnamed,
    /// The externals table for platform calls, as text.
    pub externals: String,
    /// The method of the imports object for each import slot.
    pub imports: BTreeMap<u32, u32>,
    /// The method of the imports object for each declared in-image entry.
    pub external_entries: BTreeMap<u32, u32>,
    /// Opaque pointer positions in each method of the imports object.
    pub opaque_external_args: BTreeMap<u32, BTreeSet<usize>>,
    /// Fields that hold a function.
    pub callbacks: callbacks::Callbacks,
    /// Where a call can go through one of those, or through a table of
    /// functions in memory.
    pub held: methods::held::Held,
}

// end before-save
#[derive(Default)]
pub struct Export {
    /// Implementations provided by the caller, counted separately from generated Rust.
    pub supplied: BTreeMap<u32, (String, String)>,
    pub functions: Vec<Clean>,
    /// Types of a bound group and a program that replays it: path, text.
    pub extra: Vec<(String, String)>,
    /// File-backed bytes for the replay, stored as replay/image.bin.
    pub replay_image: Vec<u8>,
    pub refused: BTreeMap<u32, String>,
    /// Declarations omitted from the export, by their original name.
    pub refused_types: BTreeMap<String, String>,
    /// Functions left outside the group, and why each is not written.
    pub outside: BTreeMap<u32, String>,
    /// With [Binding::all], the functions that are not clean, by entry.
    pub lifted: Vec<whole::Lifted>,
    /// What the replay of a bound group can compare the wanted functions with.
    pub references: Option<References>,
    /// The typed inputs once the code has corrected params.tsv. The binding
    /// should take them before anything else reads it.
    pub inputs: Option<BTreeMap<(u32, String), String>>,
    /// Functions among [Export::functions] that are not clean: clean callers
    /// call each through its declared signature, and its body is left to
    /// do. The number is how many clean functions call it.
    pub todo: BTreeMap<u32, usize>,
    /// Why the placeholder of a function of [Export::todo] cannot run its
    /// lifted code, for each that cannot. The others call it.
    pub unfinished: BTreeMap<u32, String>,
    /// What a group may call through its declared signature.
    pub bridge: Bridge,
    /// The extra-register words given beyond the old rule (to a function
    /// with a declared result, or read by a function with a declared
    /// signature), with the callers with a declared signature that read
    /// each.
    #[doc(hidden)]
    pub widened: BTreeMap<(u32, &'static str), BTreeSet<u32>>,
}

/// Whether a clean caller may call a function that is not clean through its
/// declared signature, instead of being refused with it. Asked for with
/// `OXIDISE_CALLEES_BY_SIGNATURE=yes`, for a run with tables.
pub fn callees_by_signature() -> bool {
    std::env::var("OXIDISE_CALLEES_BY_SIGNATURE").is_ok_and(|v| v == "yes")
}

/// Whether a function called through its signature gives back the registers
/// its callers read beside its declared result. On unless
/// `OXIDISE_BRIDGE_WORDS=no`, to measure against the declared result alone.
fn bridge_words() -> bool {
    std::env::var("OXIDISE_BRIDGE_WORDS").map_or(true, |v| v != "no")
}

/// The registers that the stand-in of a function called through its signature
/// may give back as words beside its result.
const STAND_IN_WORDS: [&str; 6] = ["ecx", "edx", "ebx", "ebp", "esi", "edi"];

/// The functions with a declared signature that clean callers may call
/// through it.
#[derive(Default)]
pub struct Bridge {
    /// What each returns.
    answers: BTreeMap<u32, own::Answer>,
    /// Binding failures to relink through the declaration, with their original reason.
    late: BTreeMap<u32, String>,
    /// Those entering binding as placeholders.
    forced: BTreeSet<u32>,
    supplied: BTreeSet<u32>,
    required: BTreeSet<(u32, String)>,
    scalars: BTreeMap<(u32, String), String>,
    /// Their inputs that the signature declares as pointers to change.
    changed: BTreeSet<(u32, String)>,
    /// How the placeholder of each reaches its lifted code.
    frames: BTreeMap<u32, unfinished::Frame>,
    /// The signatures of those that the table has none for, read from their
    /// decorated names.
    decorated: BTreeMap<u32, Contract>,
}

impl Bridge {
    /// Every function whose declared result a caller can take as a word: an
    /// integer of up to 32 bits, or an `f32` that it returns as its one word
    /// (`singles`). A function without a readable signature takes the one its
    /// decorated name says.
    fn new(
        table: &Table,
        singles: &BTreeSet<u32>,
        functions: &BTreeMap<u32, Function>,
        names: &BTreeMap<u32, String>,
    ) -> Self {
        let unread = (functions.iter())
            .filter(|(id, _)| !table.contracts.contains_key(id))
            .filter_map(|(&id, f)| Some((id, names.get(&id)?.as_str(), f)));
        let decorated = unfinished::decorated(unread);
        let mut out = Self::default();
        for (&id, contract) in table.contracts.iter().chain(&decorated) {
            let answer = match Scalar::new(&contract.result) {
                Some(Scalar::Unit) => own::Answer::Unit,
                Some(Scalar::Bool) => own::Answer::Bool,
                Some(Scalar::Integer { bits, .. }) if bits <= 32 => own::Answer::Word,
                Some(Scalar::Float) if singles.contains(&id) => own::Answer::Word,
                _ => continue,
            };
            if contract.variadic {
                continue;
            }
            out.answers.insert(id, answer);
            for (p, name) in contract.parameters.iter().zip(lifted_names(contract)) {
                if p.access == crate::signatures::Access::Mutable
                    && let Some(name) = name.into_iter().next()
                {
                    out.changed.insert((id, name));
                }
            }
        }
        out.decorated = decorated;
        out
    }
}

/// The lifted names of the words of each declared parameter: its register,
/// or the stack words it takes, counted from one in order.
fn lifted_names(contract: &crate::signatures::Contract) -> Vec<Vec<String>> {
    let mut next = Some(1);
    let mut out = Vec::new();
    for p in &contract.parameters {
        let names = match p.place {
            Place::Register(n) => INPUTS.get(n).map(|r| r.to_string()).into_iter().collect(),
            Place::Stack(_) => {
                let at = next;
                let words = p.shape.words();
                next = next.zip(words).map(|(at, words)| at + words);
                match at.zip(words) {
                    Some((at, words)) => (at..at + words.max(1))
                        .map(|n| format!("arg_{n}"))
                        .collect(),
                    None => Vec::new(),
                }
            }
        };
        out.push(names);
    }
    out
}

/// A body for a function that is called through its declared signature. It
/// reads exactly the declared parameters, so its callers hand over those, and
/// returns a word for each result that `kept` keeps: its declared result and
/// the registers it writes for its callers.
fn by_signature(f: &Function, contract: &crate::signatures::Contract, kept: &[bool]) -> Function {
    let declared: BTreeSet<String> = lifted_names(contract).into_iter().flatten().collect();
    by_inputs(f, &declared, kept)
}

fn by_inputs(f: &Function, declared: &BTreeSet<String>, kept: &[bool]) -> Function {
    let count = f.inputs.len();
    let mut ops = Vec::new();
    let mut all: Option<Value> = None;
    for (i, (name, ty)) in f.inputs.iter().enumerate() {
        if !declared.contains(name) {
            continue;
        }
        // This graph records liveness only. Keep the dependency on an
        // extended input without pretending it occupies an integer slot.
        let input = match ty {
            Type::U32 => Value::Slot(i),
            Type::F80 => {
                ops.push(Op::Unary(ir::Unary::F80ToF32, Value::Slot(i)));
                Value::Slot(count + ops.len() - 1)
            }
            _ => continue,
        };
        all = Some(match all {
            None => input,
            Some(before) => {
                ops.push(Op::Binary(Binary::Or, before, input));
                Value::Slot(count + ops.len() - 1)
            }
        });
    }
    let value = all.unwrap_or(Value::Literal(Type::U32, 0));
    let count = kept.iter().filter(|&&k| k).count().max(1);
    let exit = match count {
        1 => Exit::Return(value),
        _ => Exit::ReturnMany {
            values: vec![value; count],
            pointer: None,
        },
    };
    Function {
        inputs: f.inputs.clone(),
        body: Block { ops, exit },
    }
}

/// How many wanted functions have a lifted form in the replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct References {
    pub asked: usize,
    /// These call the lifted form of their callees.
    pub linked: usize,
    /// The calls of these are only recorded.
    pub alone: usize,
}

/// Why a body cannot stand alone, if it cannot.
fn obstacle(
    f: &Function,
    known: &BTreeSet<u32>,
    refused: &BTreeMap<u32, String>,
    bound: bool,
) -> Option<String> {
    let scan = Obstacles {
        f,
        known,
        refused,
        bound,
    };
    scan.block(&f.body, f.inputs.len(), &mut BTreeMap::new())
}

struct Obstacles<'a> {
    f: &'a Function,
    known: &'a BTreeSet<u32>,
    refused: &'a BTreeMap<u32, String>,
    bound: bool,
}

impl Obstacles<'_> {
    fn block(&self, b: &Block, first: usize, defs: &mut BTreeMap<usize, Op>) -> Option<String> {
        let mut next = first;
        for op in &b.ops {
            match op {
                Op::Load { .. } | Op::Store { .. } if self.bound => {}
                Op::Load { .. } | Op::Store { .. } | Op::Wide { .. } => {
                    return Some("reads or writes memory".into());
                }
                Op::Intrinsic(ir::Intrinsic::Timestamp, _) if self.bound => {}
                Op::Intrinsic(kind, _) => return Some(format!("needs the machine: {kind:?}")),
                _ => {}
            }
            if op.produces_value() {
                defs.insert(next, *op);
                next += 1;
            }
        }
        let extra = b.exit.child_slots();
        let children: Vec<(&Block, usize)> = match &b.exit {
            Exit::Join { yes, no, next, .. } => vec![(yes, 0), (no, 0), (next, extra)],
            Exit::Branch { yes, no, .. } => vec![(yes, 0), (no, 0)],
            Exit::Loop { body, .. } => vec![(body, extra)],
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
                if let Some(why) = self.call(target, arguments, defs) {
                    return Some(why);
                }
                vec![(next, extra)]
            }
            Exit::TailCall {
                target, arguments, ..
            } => return self.call(target, arguments, defs),
            _ => Vec::new(),
        };
        for (child, extra) in children {
            let why = self.block(child, next + extra, defs);
            defs.split_off(&next);
            if why.is_some() {
                return why;
            }
        }
        None
    }

    fn call(
        &self,
        target: &Value,
        arguments: &[Value],
        defs: &BTreeMap<usize, Op>,
    ) -> Option<String> {
        match *target {
            Value::Literal(_, id)
                if self.known.contains(&(id as u32)) && !ir::reserved_arity(arguments.len()) =>
            {
                None
            }
            Value::Literal(_, id) if self.refused.contains_key(&(id as u32)) => {
                Some(format!("calls {id:08x}, which is refused"))
            }
            Value::Literal(_, id) => Some(format!("calls {id:08x} through the host")),
            Value::Slot(slot) => Some(format!(
                "calls through a pointer: {}",
                self.pointer(slot, defs)
            )),
        }
    }

    /// Where the pointer of a call comes from, as far as one path shows.
    fn pointer(&self, slot: usize, defs: &BTreeMap<usize, Op>) -> String {
        let input = |i: usize| self.f.inputs.get(i).map(|(name, _)| name.to_string());
        let held = match defs.get(&slot) {
            Some(Op::Load { address, .. }) => methods::root(defs, *address),
            Some(_) => return "computed".into(),
            None => {
                return match input(slot) {
                    Some(name) => format!("the value of `{name}`"),
                    None => "from another path".into(),
                };
            }
        };
        match held {
            (Value::Literal(_, base), offset) => {
                format!("the word at {:#x}", (base as u32).wrapping_add(offset))
            }
            (Value::Slot(table), offset) => match defs.get(&table) {
                Some(Op::Load { address, .. }) => match methods::root(defs, *address) {
                    (Value::Literal(_, base), at) => format!(
                        "entry {offset:#x} of the table at {:#x}",
                        (base as u32).wrapping_add(at)
                    ),
                    (Value::Slot(object), at) => match input(object) {
                        Some(name) => {
                            format!("entry {offset:#x} of the table in `{name}` + {at:#x}")
                        }
                        None => format!("entry {offset:#x} of a table in an object"),
                    },
                },
                Some(_) => format!("a word at {offset:#x} from a computed place"),
                None => match input(table) {
                    Some(name) => format!("the word at `{name}` + {offset:#x}"),
                    None => "a word from another path".into(),
                },
            },
        }
    }
}

/// The stack is balanced, so no return needs the pointer.
fn forget_pointer(b: &mut Block) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        if let Exit::ReturnWithStack { value, .. } = b.exit {
            b.exit = Exit::Return(value);
            continue;
        }
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&mut **yes, no, next]),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            Exit::ReturnMany { pointer, .. } | Exit::TailCall { pointer, .. } => *pointer = None,
            _ => {}
        }
    }
}

/// Keep only the bits of a word that its type holds.
fn narrow(ops: &mut Vec<Op>, slots: &mut usize, v: Value, kind: Scalar) -> Value {
    let mut emit = |op| {
        ops.push(op);
        *slots += 1;
        Value::Slot(*slots - 1)
    };
    match kind {
        Scalar::Bool => {
            let byte = emit(Op::Cast(Cast::Truncate, v, Type::U8));
            let set = emit(Op::Binary(Binary::Ne, byte, Value::Literal(Type::U8, 0)));
            emit(Op::Cast(Cast::ZeroExtend, set, Type::U32))
        }
        Scalar::Integer { bits, .. } if bits < 32 => {
            let ty = if bits == 8 { Type::U8 } else { Type::U16 };
            let part = emit(Op::Cast(Cast::Truncate, v, ty));
            emit(Op::Cast(Cast::ZeroExtend, part, Type::U32))
        }
        _ => v,
    }
}

/// The bits that callers may read of each result of a function. Without a
/// declared result nothing says that some are left over.
fn read_of(result: Option<Scalar>, kept: &[bool]) -> Vec<u64> {
    let Some(result) = result else {
        return Vec::new();
    };
    let first = match result {
        Scalar::Unit => 0,
        Scalar::Bool => 0xff,
        Scalar::Integer { bits, .. } => u64::MAX >> (64 - u32::from(bits)),
        Scalar::Float => u64::MAX,
    };
    // The rest go with the interface, or refuse the caller that reads one.
    let extra = kept.iter().skip(1).map(|&k| if k { u64::MAX } else { 0 });
    std::iter::once(first).chain(extra).collect()
}

fn narrow_result(b: &mut Block, slots: usize, kind: Scalar) {
    let mut work = vec![(b, slots)];
    while let Some((b, mut slots)) = work.pop() {
        slots += b.ops.iter().filter(|op| op.produces_value()).count();
        let after = slots + b.exit.child_slots();
        match &mut b.exit {
            // An arm of a join yields, so it never returns.
            Exit::Join { next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. }
            | Exit::Loop { body: next, .. } => work.push((&mut **next, after)),
            Exit::Branch { yes, no, .. } => work.extend([(&mut **yes, after), (&mut **no, after)]),
            Exit::Return(v) => {
                *v = if kind == Scalar::Unit {
                    0u32.into()
                } else {
                    narrow(&mut b.ops, &mut slots, *v, kind)
                };
            }
            _ => {}
        }
    }
}

/// Narrow each parameter once on entry and use that everywhere.
fn narrow_inputs(f: &mut Function, kinds: &[(usize, Scalar)]) {
    let count = f.inputs.len();
    let mut slots = count;
    let mut ops = Vec::new();
    let mut env: Vec<_> = (0..count).map(Value::Slot).collect();
    for &(i, kind) in kinds {
        env[i] = narrow(&mut ops, &mut slots, Value::Slot(i), kind);
    }
    frames::renumber(&mut f.body, env, slots, &BTreeMap::new());
    ops.append(&mut f.body.ops);
    f.body.ops = ops;
}

/// What a function still needs its frame for, in the order of how much it
/// takes to do without.
fn frame_use(f: &Function, id: u32, binding: Option<&Binding>) -> String {
    // The input that holds ESP.
    const POINTER: usize = 4;
    // The distance from the entry stack pointer, or none if it is computed.
    type Slots = Vec<Option<Option<i32>>>;
    fn walk(
        b: &Block,
        slots: &mut Slots,
        defs: &mut BTreeMap<usize, Op>,
        destination: &impl Fn(&BTreeMap<usize, Op>, Value) -> String,
        note: &mut dyn FnMut(usize, String),
    ) {
        let at = |slots: &Slots, v: Value| match v {
            Value::Slot(i) => slots[i],
            Value::Literal(..) => None,
        };
        for op in &b.ops {
            let kind = match *op {
                Op::Binary(which @ (Binary::Add | Binary::Sub), x, y) => {
                    match (at(slots, x), at(slots, y), y) {
                        (Some(Some(from)), _, Value::Literal(_, by)) => Some(Some(match which {
                            Binary::Add => from.wrapping_add(by as i32),
                            _ => from.wrapping_sub(by as i32),
                        })),
                        (None, None, _) => None,
                        _ => {
                            note(2, "indexes its frame".into());
                            Some(None)
                        }
                    }
                }
                Op::Load { address, .. } => {
                    if at(slots, address).is_some() {
                        note(5, "keeps a slot of its frame in memory".into());
                    }
                    None
                }
                Op::Store { address, value } => {
                    if at(slots, value).is_some() {
                        let to = destination(defs, address);
                        note(0, format!("stores the address of a local into {to}"));
                    }
                    if at(slots, address).is_some() {
                        note(5, "keeps a slot of its frame in memory".into());
                    }
                    None
                }
                mut op => {
                    let mut any = false;
                    op.map_values(&mut |v| {
                        any |= at(slots, v).is_some();
                        v
                    });
                    if any {
                        note(3, "computes with the address of a local".into());
                    }
                    any.then_some(None)
                }
            };
            if op.produces_value() {
                defs.insert(slots.len(), *op);
                slots.push(kind);
            }
        }
        let inner = slots.len();
        let go = |b: &Block,
                  extra: usize,
                  slots: &mut Slots,
                  defs: &mut BTreeMap<usize, Op>,
                  note: &mut dyn FnMut(usize, String)| {
            slots.resize(inner + extra, None);
            walk(b, slots, defs, destination, note);
            slots.truncate(inner);
            defs.split_off(&inner);
        };
        match &b.exit {
            Exit::Join { yes, no, next, .. } => {
                go(yes, 0, slots, defs, note);
                go(no, 0, slots, defs, note);
                go(next, b.exit.child_slots(), slots, defs, note);
            }
            Exit::Branch { yes, no, .. } => {
                go(yes, 0, slots, defs, note);
                go(no, 0, slots, defs, note);
            }
            Exit::Loop { initial, body } => {
                slots.extend(initial.iter().map(|&v| at(slots, v)).collect::<Vec<_>>());
                walk(body, slots, defs, destination, note);
                slots.truncate(inner);
            }
            Exit::Call {
                target, arguments, ..
            }
            | Exit::CallMany {
                target, arguments, ..
            } => {
                let id = match *target {
                    Value::Literal(_, id) => id as u32,
                    Value::Slot(_) => 0,
                };
                for (n, &v) in arguments.iter().enumerate() {
                    if at(slots, v).is_none() {
                        continue;
                    }
                    if n == POINTER {
                        note(4, format!("shares its frame with {id:08x}"));
                    } else {
                        note(1, format!("passes the address of a local to {id:08x}"));
                    }
                }
                let (Exit::Call { next, .. } | Exit::CallMany { next, .. }) = &b.exit else {
                    unreachable!()
                };
                go(next, b.exit.child_slots(), slots, defs, note);
            }
            _ => {}
        }
    }
    let mut best: Option<(usize, String)> = None;
    let mut slots = vec![None; f.inputs.len()];
    slots[POINTER] = Some(Some(0));
    let destination = |defs: &BTreeMap<usize, Op>, address| {
        let (base, offset) = methods::root(defs, address);
        match base {
            Value::Literal(_, n) => {
                let at = (n as u32).wrapping_add(offset);
                if let Some(g) = binding.and_then(|b| b.globals.iter().find(|g| g.holds(at))) {
                    let inside = at - g.address;
                    return if inside == 0 {
                        format!("{}.{}", g.owner, g.field)
                    } else {
                        format!("{}.{} + {inside:#x}", g.owner, g.field)
                    };
                }
                format!("the word at {at:#x}")
            }
            Value::Slot(i) => {
                let Some((name, _)) = f.inputs.get(i) else {
                    return format!("a computed destination at slot {i} + {offset:#x}");
                };
                if let Some(b) = binding
                    && let Some(ty) = b.inputs.get(&(id, name.clone()))
                    && let Some(owner) = b.owners.types.get(ty)
                    && let Some(field) = owner.fields.iter().find(|f| f.offset == offset)
                {
                    format!("{ty}.{} through `{name}`", field.name)
                } else {
                    format!("`{name}` + {offset:#x}")
                }
            }
        }
    };
    walk(
        &f.body,
        &mut slots,
        &mut BTreeMap::new(),
        &destination,
        &mut |rank, why| {
            if best.as_ref().is_none_or(|b| rank < b.0) {
                best = Some((rank, why));
            }
        },
    );
    let why = best.map_or("moves it".to_owned(), |b| b.1);
    format!("uses the stack pointer: {why}")
}

fn interface(
    f: &Function,
    names: &[&'static str],
    contract: Option<&Contract>,
    known: Option<Interface>,
    declared: Option<Scalar>,
) -> Result<Interface, String> {
    let uses = ir::checked_inputs(f, None).map_err(|e| e.to_string())?;
    if uses[4] != 0 {
        return Err("uses the stack pointer".into());
    }
    let mut wide = f.inputs.iter().zip(&uses);
    if wide.any(|((_, ty), uses)| *ty == Type::F80 && *uses != 0) {
        return Err("takes a floating-point value on the x87 stack".into());
    }
    let used = |name: &str| {
        let at = f.inputs.iter().position(|(n, _)| n == name);
        at.filter(|&i| uses[i] != 0).map(|_| name.to_owned())
    };
    let word = |place: &Place| match *place {
        Place::Register(r) => used(INPUTS[r]),
        Place::Stack(at) => used(&format!("arg_{at}")),
    };
    if let Some(mut face) = known {
        for p in &mut face.parameters {
            p.words = p.places.iter().map(word).collect();
        }
        return Ok(face);
    }
    let mut parameters = Vec::new();
    let result;
    if let Some(c) = contract {
        for p in &c.parameters {
            let kind = Scalar::new(&p.shape)
                .ok_or_else(|| format!("takes {} by value", p.shape.rust()))?;
            let places: Vec<_> = (0..kind.words() as u32)
                .map(|n| match p.place {
                    Place::Stack(at) => Place::Stack(at + n),
                    Place::Register(r) => Place::Register(r),
                })
                .collect();
            parameters.push(Parameter {
                name: p.name.clone(),
                kind,
                words: places.iter().map(word).collect(),
                places,
            });
        }
        result = Scalar::new(&c.result).ok_or("returns a double or a record")?;
    } else {
        let live = |name: &str| used(name).is_some();
        let mut places: Vec<_> = (0..8)
            .filter(|&r| r != 4 && live(INPUTS[r]))
            .map(Place::Register)
            .collect();
        let stack = f.inputs.iter().enumerate().filter_map(|(i, (name, _))| {
            let n = name.strip_prefix("arg_")?.parse().ok()?;
            (uses[i] != 0).then_some(Place::Stack(n))
        });
        places.extend(stack);
        for place in places {
            parameters.push(Parameter {
                name: String::new(),
                kind: WORD,
                words: vec![word(&place)],
                places: vec![place],
            });
        }
        result = match names {
            _ if declared.is_some() => declared.unwrap(),
            // It never sets EAX, so there is nothing to return.
            [] if keeps_eax(&f.body) => Scalar::Unit,
            [] => WORD,
            ["edx"] => Scalar::Integer {
                bits: 64,
                signed: false,
            },
            _ => return Err(format!("also returns {}", names.join(", "))),
        };
    }

    Ok(Interface { parameters, result })
}

/// Every return hands back the caller's own EAX.
fn keeps_eax(b: &Block) -> bool {
    match &b.exit {
        Exit::Return(v) => *v == Value::Slot(0),
        Exit::Branch { yes, no, .. } => keeps_eax(yes) && keeps_eax(no),
        Exit::Join { next, .. }
        | Exit::Call { next, .. }
        | Exit::CallMany { next, .. }
        | Exit::Loop { body: next, .. } => keeps_eax(next),
        Exit::Continue(_) => true,
        _ => false,
    }
}

/// The module of the object file holding this address, when the nearest named
/// functions on both sides agree.
fn module(entry: u32, table: Option<&Table>) -> String {
    let modules = table.map(|t| &t.contracts);
    let of = |c: &Contract| {
        let last = c.unit.rsplit(['/', '\\']).next().unwrap_or_default();
        crate::signatures::snake(last.split('.').next().unwrap_or_default())
    };
    let found = modules.and_then(|m| {
        if let Some(c) = m.get(&entry) {
            return Some(of(c));
        }
        let before = of(m.range(..entry).next_back()?.1);
        let after = of(m.range(entry..).next()?.1);
        (before == after).then_some(before)
    });
    found
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| "unplaced".into())
}

/// Names from a table may end in the address to keep them unique.
fn plain_name(name: &str, entry: u32) -> String {
    let name = crate::signatures::snake(name);
    let name = name.trim_start_matches('_');
    name.strip_suffix(&format!("_{entry:08x}"))
        .unwrap_or(name)
        .to_owned()
}

pub fn clean(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
) -> Result<Export, String> {
    let mut export = Export::default();
    export.clean(bytes, entries, profile, signatures, names, binding)?;
    Ok(export)
}

// before-save
impl Export {
    /// Fill the export, keeping the reports collected before any run-wide error.
    pub fn clean(
        &mut self,
        bytes: &[u8],
        entries: &BTreeSet<u32>,
        profile: &Profile,
        signatures: Option<Table>,
        names: &BTreeMap<u32, String>,
        binding: Option<&Binding>,
    ) -> Result<(), String> {
        self.clean_with_cache(bytes, entries, profile, signatures, names, binding, None)
    }

    /// Run an export with the CLI's recorded lift inputs.
    #[allow(clippy::too_many_arguments)]
    pub fn clean_with_cache(
        &mut self,
        bytes: &[u8],
        entries: &BTreeSet<u32>,
        profile: &Profile,
        signatures: Option<Table>,
        names: &BTreeMap<u32, String>,
        binding: Option<&Binding>,
        cache: Option<&LiftCache>,
    ) -> Result<(), String> {
        // Words are given to declared functions too, and read by declared
        // callers. Where one costs a function that was clean without it, or
        // a caller its stand-in (refused for the register before binding, a
        // declared caller is called through its signature, e3763f3), the
        // word is withheld and the group is made again: those functions are
        // then as they were without words (registers lane, 30 Dec).
        let mut withheld = BTreeSet::new();
        for pass in 1..=WIDENING_PASSES {
            *self = Self::default();
            let result = run(
                bytes,
                entries,
                profile,
                signatures.clone(),
                names,
                binding,
                None,
                self,
                cache,
                &withheld,
            );
            let costly = self.costly_words();
            if result.is_err() || costly.is_empty() || pass == WIDENING_PASSES {
                if binding.is_some() {
                    eprintln!(
                        "extra-register words: {} kept beyond the old rule, {} withheld after {pass} passes",
                        self.widened.len(),
                        withheld.len() + costly.len() * usize::from(pass == WIDENING_PASSES),
                    );
                }
                // end before-save
                // Only commit to placeholders once narrowing has had its
                // chance to save the real bodies. Rebuild from the lift:
                // callers missing a word never reached the binder, and
                // linked callers already have their result slots numbered.
                if result.is_ok() && !self.bridge.late.is_empty() {
                    let late = std::mem::take(&mut self.bridge.late);
                    eprintln!("late bridges: relinking {} binding failures", late.len());
                    *self = Self::default();
                    self.bridge.late = late;
                    run(
                        bytes, entries, profile, signatures, names, binding, None, self, cache,
                        &withheld,
                    )?;
                }
                if result.is_ok() && binding.is_some() {
                    eprint!("{}", group::register_refusals(self));
                }
                // before-save
                return result;
            }
            withheld.extend(costly);
        }
        unreachable!()
    }

    /// The widened words whose function, or a declared caller reading them,
    /// is not clean.
    fn costly_words(&self) -> BTreeSet<(u32, &'static str)> {
        let clean: BTreeSet<u32> = (self.functions.iter())
            .map(|f| f.entry)
            .filter(|id| !self.todo.contains_key(id) && !self.refused.contains_key(id))
            .collect();
        (self.widened.iter())
            .filter(|((id, _), readers)| {
                !clean.contains(id) || readers.iter().any(|r| !clean.contains(r))
            })
            .map(|(&key, _)| key)
            .collect()
    }
}

/// How many times a group is made while words cost functions.
const WIDENING_PASSES: usize = 3;

// end before-save
impl Export {
    /// Add the lifted form of the functions that did not link to the replay,
    /// and list those that have none.
    fn refer(
        &mut self,
        asked: &BTreeSet<u32>,
        mut unlinked: BTreeSet<u32>,
        mut references: BTreeMap<u32, Result<String, String>>,
        failed: &BTreeMap<u32, String>,
        external: &BTreeSet<u32>,
        lifted_already: &BTreeSet<u32>,
    ) {
        let unread = asked.iter().filter(|id| {
            let why = self.refused.get(id);
            why.is_some_and(|w| w.starts_with(&format!("cannot parse {id:#x}")))
        });
        unlinked.extend(unread);
        let mut lifted = String::new();
        let mut list = String::from("entry\treason\n");
        let mut alone = 0;
        for id in &unlinked {
            let why = match references.remove(id) {
                Some(Ok(source)) => {
                    // The replay's lifted crate has the linked form of a
                    // function it bridges already: a second would clash.
                    if !lifted_already.contains(id) {
                        lifted.push_str(&source);
                        lifted.push('\n');
                    }
                    alone += 1;
                    continue;
                }
                Some(Err(why)) => why,
                None if external.contains(id) => "declared as external".into(),
                None => {
                    let why = failed.get(id).or_else(|| self.outside.get(id));
                    let why = why.or_else(|| self.refused.get(id));
                    why.map_or("it has no lifted body", String::as_str).into()
                }
            };
            let why = why.replace(['\n', '\r', '\t'], " ");
            list.push_str(&format!("{id:08x}\t{why}\n"));
        }
        let path = "replay/lifted/src/lib.rs";
        if let Some((_, text)) = self.extra.iter_mut().find(|(name, _)| name == path) {
            text.push_str(&lifted);
        }
        self.extra.push(("not-linked.tsv".into(), list));
        self.references = Some(References {
            asked: asked.len(),
            linked: asked.len() - unlinked.len(),
            alone,
        });
    }
}

/// Returns without the stack pointer, to show a function that keeps its
/// frame as text. Not for running.
fn plain_returns(b: &mut Block) {
    match &mut b.exit {
        Exit::ReturnWithStack { value, .. } => b.exit = Exit::Return(*value),
        Exit::ReturnMany { pointer, .. } | Exit::TailCall { pointer, .. } => *pointer = None,
        Exit::Join { yes, no, next, .. } => {
            plain_returns(yes);
            plain_returns(no);
            plain_returns(next);
        }
        Exit::Branch { yes, no, .. } => {
            plain_returns(yes);
            plain_returns(no);
        }
        Exit::Loop { body: next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            plain_returns(next);
        }
        _ => {}
    }
}

/// The lifted text of one function. What it calls is not there: a call gives
/// words.
fn alone(id: u32, f: &Function, diagnostic: impl FnOnce(String)) -> Result<String, String> {
    let mut linker = ir::Linker::default().with_word_calls();
    linker.keep_nesting();
    let mut resolve = |other: u32| {
        Ok(match other == id {
            true => {
                let mut f = f.clone();
                plain_returns(&mut f.body);
                Some((f, None))
            }
            false => None,
        })
    };
    let linked = linker.link_from([id], &mut resolve);
    if let Err((at, e)) = &linked
        && std::env::var_os("OXIDISE_PEEK").is_some()
    {
        diagnostic(format!("LINK {id:08x} at {at:08x}: {e}"));
    }
    let graph = linked.map_err(|(at, e)| format!("link at {at:08x}: {e}"))?;
    let f = graph.functions.get(&id).ok_or("it did not link")?;
    Ok(f.source.clone())
}

/// A body with the inputs of a function whose result says nothing.
fn stand_in(f: &Function) -> Function {
    let address = Value::Literal(Type::U32, 4);
    Function {
        inputs: f.inputs.clone(),
        body: Block {
            ops: vec![Op::Load {
                address,
                ty: Type::U32,
            }],
            exit: Exit::Return(Value::Slot(f.inputs.len())),
        },
    }
}

/// Like [clean], but only find out what keeps each function from it. Nothing
/// that goes wrong with one function ends it. `survey` has the functions to
/// report on, and comes back filled.
pub fn survey(
    bytes: &[u8],
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: &Binding,
    survey: &mut survey::Survey,
) -> Result<(), String> {
    survey_with_cache(bytes, profile, signatures, names, binding, survey, None)
}

// before-save
/// Run a survey with the CLI's recorded lift inputs.
pub fn survey_with_cache(
    bytes: &[u8],
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: &Binding,
    survey: &mut survey::Survey,
    cache: Option<&LiftCache>,
) -> Result<(), String> {
    let entries = survey.wanted.clone();
    let all = Some(survey);
    run(
        bytes,
        &entries,
        profile,
        signatures,
        names,
        Some(binding),
        all,
        &mut Export::default(),
        cache,
        &BTreeSet::new(),
    )
}

// end before-save
/// Give `run` the bytes of the image that nothing in the program can change.
pub fn constants<T>(
    bytes: &[u8],
    profile: &Profile,
    run: impl FnOnce(&pass::Word) -> T,
) -> Result<T, String> {
    let image = Image::parse(bytes)?;
    let discovery = image.discover(&profile.analysis)?;
    let fixed = fixed::Fixed::new(&image, &discovery);
    Ok(run(&|at, size| {
        let ty = match size {
            1 => Type::U8,
            2 => Type::U16,
            4 => Type::U32,
            _ => return None,
        };
        fixed.number(at, ty)
    }))
}

// before-save
/// The original decoded instructions of an entry, using the same cached lift as export.
#[allow(clippy::too_many_arguments)]
pub fn plain(
    id: u32,
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<&Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
    surveyed: bool,
    cache: Option<&LiftCache>,
) -> Result<String, String> {
    let mut state = lift_state(
        bytes,
        entries,
        profile,
        signatures,
        names,
        binding,
        surveyed,
        cache,
        true,
        &mut None,
    )?;
    state
        .plain
        .remove(&id)
        .ok_or_else(|| format!("no decoded function at {id:#x}"))
}

#[allow(clippy::too_many_arguments)]
fn lift_state(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<&Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
    survey: bool,
    cache: Option<&LiftCache>,
    list_plain: bool,
    externals_check: &mut Option<String>,
) -> Result<lift_cache::State, String> {
    let supplied = if binding.is_some() && !survey {
        finished::read()?
    } else {
        BTreeMap::new()
    };
    let key = cache.map(|input| {
        let key = input.key(bytes, binding, survey);
        if supplied.is_empty() { return key; }
        input.with_declarations(&key, &supplied)
    });

    let state = match cache
        .zip(key.as_deref())
        .and_then(|(cache, key)| cache.load(key, entries))
    {
        Some((covered, mut state)) => {
            *externals_check = state.externals_check.take();
            if !list_plain && entries != &covered {
                state.restrict(entries);
            }
            state
        }
        None => {
            let lifted = lifting::run(
                bytes,
                entries,
                profile,
                signatures,
                names,
                binding,
                survey,
                &supplied,
                list_plain || cache.is_some(),
                externals_check,
            );
            if lifted.is_err() && cache.is_some() {
                eprintln!("lift cache: miss");
            }
            let state = lifted?;
            if let Some((cache, key)) = cache.zip(key.as_deref()) {
                cache.save(key, entries, &state);
            }
            state
        }
    };
    Ok(state)
}

#[allow(clippy::too_many_arguments)]
fn run(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
    mut survey: Option<&mut survey::Survey>,
    export: &mut Export,
    cache: Option<&LiftCache>,
    withheld: &BTreeSet<(u32, &'static str)>,
) -> Result<(), String> {
    let mut externals_check = None;
    let state = lift_state(
        bytes,
        entries,
        profile,
        signatures.as_ref(),
        names,
        binding,
        survey.is_some(),
        cache,
        false,
        &mut externals_check,
    );
    if let Some(report) = externals_check {
        if let Some(survey) = &mut survey {
            survey.externals_check = Some(report);
        } else {
            export.extra.push(("externals-check.tsv".into(), report));
        }
    }
    let lift_cache::State {
        batch,
        closed_objects,
        tree,
        extra,
        shared,
        blocks,
        contracts,
        mut helpers,
        singles,
        order,
        survey: surveyed,
        plain,
        external,
        dependencies,
        ..
    } = state?;
    drop((plain, dependencies));
    let by_signature_on = binding.is_some() && survey.is_none() && callees_by_signature();
    let forwarding = match (&signatures, by_signature_on) {
        (Some(t), true) => forward::find(&Image::parse(bytes)?, t),
        _ => BTreeMap::new(),
    };
    let mut verified = if binding.is_some() && survey.is_none() {
        finished::read()?
    } else {
        BTreeMap::new()
    };
    let mut generated = String::new();
    for (&id, rule) in &forwarding {
        if batch.functions.contains_key(&id) {
            verified.entry(id).or_insert_with(|| finished::Boundary::forwarding(rule));
            generated.push_str(&rule.source(id));
        }
    }
    if !generated.is_empty() {
        export.extra.push(("variadic.rs".into(), generated));
    }
    verified.retain(|id, _| batch.functions.contains_key(id));
    let mut report = String::from("entry\tkind\tsignature\tinputs\n");
    for (&id, spec) in &verified {
        export.supplied.insert(id, (spec.kind.into(), spec.signature.clone()));
        report.push_str(&format!("{id:08x}\t{}\t{}\t{}\n", spec.kind, spec.signature, spec.names.join(",")));
    }
    if !verified.is_empty() {
        export.extra.push(("finished.tsv".into(), report));
    }
    // The code says which input each typed parameter is.
    let corrected;
    let mut values = BTreeSet::new();
    let binding = match binding {
        Some(b) => {
            let mut derived = params::derive(
                &batch.functions,
                &batch.failed.keys().copied().collect(),
                signatures.as_ref(),
                &b.owners,
                &b.inputs,
            );
            eprintln!(
                "params: {} assigned, {} refused, {} params.tsv rows ignored, from {} functions ({} unread)",
                derived.assigned, derived.refused, derived.ignored, derived.read, derived.unread
            );
            export.extra.push(("params-derived.tsv".into(), derived.report));
            values = derived.values;
            for (&id, spec) in &mut verified {
                spec.bind_owners(id, &derived.inputs, &b.owners);
            }
            derived.inputs.retain(|(id, _), _| !verified.contains_key(id));
            for (&id, spec) in &mut verified {
                for (name, ty) in &spec.pointers {
                    derived.inputs.insert((id, name.clone()), ty.clone());
                    if let Some(size) = b.owners.types.get(ty).and_then(|o| o.size) {
                        spec.sizes.insert(name.clone(), size);
                    }
                }
            }
            export.inputs = Some(derived.inputs.clone());
            corrected = Binding {
                inputs: derived.inputs,
                ..b.clone()
            };
            Some(&corrected)
        }
        None => None,
    };
    let asked = entries;
    let wanted: BTreeSet<_> = entries.difference(&external).copied().collect();
    let entries = &wanted;
    if let (Some(survey), Some(saved)) = (&mut survey, surveyed) {
        survey.wanted.retain(|id| !external.contains(id));
        survey.calls = saved.calls;
        survey.roots = saved.roots;
    }
    crate::tick("done");
    // end before-save
    let (mut batch, mut singles) = (batch, singles);
    let mut proofs = String::from("entry\trule\tcaller\n");
    let mut note = |id: u32, rule: &str, caller: Option<u32>| {
        let caller = caller.map(|n| format!("{n:08x}")).unwrap_or_default();
        proofs.push_str(&format!("{id:08x}\t{rule}\t{caller}\n"));
    };
    if binding.is_some() {
        let mut candidates: BTreeSet<_> = order
            .iter()
            .copied()
            .filter(|id| {
                !shared.contains(id)
                    && !blocks.contains(id)
                    && !verified.contains_key(id)
                    && !batch.failed.contains_key(id)
                    && !singles.contains_key(id)
                    && lifting::declared(binding, signatures.as_ref(), id).is_none()
                    && returns::observed(&batch, *id)
            })
            .collect();
        if !candidates.is_empty() {
            for f in batch.functions.values() {
                calls_read(f, &mut |id, n| {
                    if n == 0 {
                        candidates.remove(&id);
                    }
                });
            }
        }
        if !candidates.is_empty() {
            let more = singles::settle(
                &mut batch.functions,
                &mut batch.extra_registers,
                |id| candidates.contains(&id).then_some(true),
                |_| true,
            );
            singles.extend(more);
        }
        for (&id, single) in &singles {
            if verified.contains_key(&id) {
                continue;
            }
            let rule = if candidates.contains(&id) {
                "xmm0-f32-reader"
            } else if single.x87 {
                "st0-f32"
            } else {
                "xmm0-f32"
            };
            note(id, rule, None);
        }
    }
    let mut closed = binding.map(|b| b.closed.clone()).unwrap_or_default();
    closed.objects = closed_objects;
    if let Some(binding) = binding {
        closed.hold_named(&binding.owners, &binding.globals, &binding.variants, |field| {
            binding.unnamed.original(field)
        });
    }
    let mut signatures = signatures;
    let relocated = match (&mut signatures, binding) {
        (Some(table), Some(b)) if by_signature_on => registers::placements(
            table, &contracts, &batch.functions, &b.inputs,
            |id| verified.contains_key(&id) || batch.failed.contains_key(&id)
                || shared.contains(&id) || blocks.contains(&id) || b.outside.contains(&id),
        ),
        _ => BTreeSet::new(),
    };
    let declared = |id: &u32| lifting::declared(binding, signatures.as_ref(), id);
    let record = |id: &u32| {
        let contract = signatures.as_ref().and_then(|t| t.contracts.get(id));
        binding.is_some() && contract.is_some_and(|c| matches!(c.result, Shape::Record(_)))
    };
    let mut reads = BTreeMap::<u32, Vec<u64>>::new();
    let mut done = BTreeMap::<u32, Function>::new();
    let mut faces = BTreeMap::<u32, Interface>::new();
    let extra_of = |id| {
        batch
            .extra_registers
            .get(&id)
            .map_or(&[][..], Vec::as_slice)
    };
    let returns_of = |id| match declared(&id) {
        _ if singles.contains_key(&id) => Some(Some(Scalar::Float)),
        _ if record(&id) => None,
        returns => returns,
    };
    let mut bridge = match (&signatures, by_signature_on) {
        (Some(table), true) => Bridge::new(
            table,
            &singles.keys().copied().collect(),
            &batch.functions,
            names,
        ),
        _ => Bridge::default(),
    };
    for (&id, spec) in &verified {
        bridge.supplied.insert(id);
        bridge.required.extend(spec.required.iter().map(|name| (id, name.clone())));
        for (word, ty) in &spec.scalars {
            bridge.scalars.insert((id,word.clone()),ty.clone());
        }
        bridge.answers.insert(id, spec.answer.clone());
        bridge.changed.retain(|(entry, _)| *entry != id);
        bridge.changed.extend(spec.changed.iter().map(|name| (id, name.clone())));
    }
    for key in values {
        if !verified.contains_key(&key.0) {
            bridge.scalars.insert(key, "u32".into());
        }
    }
    // Registers each caller keeps across a call: no read of the callee.
    let preserved = match binding {
        Some(_) => preserved::Preserved::new(&batch.functions, &batch.extra_registers, |id| {
            (signatures.as_ref()).is_some_and(|t| t.contracts.contains_key(&id))
                || bridge.decorated.contains_key(&id) || verified.contains_key(&id)
        }),
        None => preserved::Preserved::default(),
    };
    if binding.is_some() {
        eprintln!(
            "registers kept across calls: {} proven by the callee, {} by its convention",
            preserved.proven, preserved.convention
        );
    }
    let can_bridge = |id: u32| {
        bridge.answers.contains_key(&id)
            && !binding.is_some_and(|b| b.outside.contains(&id))
            && !shared.contains(&id)
            && !blocks.contains(&id)
    };
    let mut late = std::mem::take(&mut export.bridge.late);
    late.retain(|&id, _| can_bridge(id));
    // Both early and late placeholders return EAX and only integer words
    // that a caller reads and the caller does not preserve itself.
    let bridge_word = |id, name: &'static str| {
        bridge_words()
            && (STAND_IN_WORDS.contains(&name)
                || verified.contains_key(&id) && (name.starts_with("xmm") || name.starts_with("out_")))
            && !preserved.contains(id, name)
            && batch.result_readers.contains_key(&(id, name))
    };
    let bridge_flags = |id| {
        std::iter::once(true)
            .chain(extra_of(id).iter().map(|&name| bridge_word(id, name)))
            .collect::<Vec<_>>()
    };
    let mut pairs = BTreeSet::new();
    let mut speculative = BTreeSet::new();
    if binding.is_some() {
        let image = Image::parse(bytes)?;
        for &id in &order {
            if verified.contains_key(&id) || batch.failed.contains_key(&id) {
                continue;
            }
            let decorated = bridge.decorated.contains_key(&id);
            if decorated && returns::speculative(&batch, &image, id) {
                speculative.insert(id);
                note(id, "c-abi-no-xmm-write", None);
            }
            if returns::pair(&batch, id, decorated) {
                pairs.insert(id);
                note(id, if decorated { "c-abi-both-words" } else { "edx-reader" }, None);
            }
            if let Some(contract) = signatures.as_ref().and_then(|t| t.contracts.get(&id)) {
                match contract.result {
                    Shape::Integer { bits: 64, .. } if extra_of(id).contains(&"edx") =>
                        note(id, "int64-pair", None),
                    Shape::Record(_) if extra_of(id).contains(&"edx")
                        && batch.result_readers.contains_key(&(id, "edx")) =>
                        note(id, "record-edx-reader", None),
                    _ => {}
                }
            }
        }
    }
    let flags = |id| {
        // A caller can precede its callee in a cycle. Give it the final
        // mask before shortening or renumbering any calls.
        if late.contains_key(&id) || verified.contains_key(&id) {
            return Ok((bridge_flags(id), false, Vec::new()));
        }
        let extra = extra_of(id);
        let wide = helpers
            .get(&id)
            .filter(|_| extra.contains(&"edx"))
            .map(|face| face.result.words())
            .or_else(|| returns_of(id).flatten().map(Scalar::words));
        let reader = |name| {
            let result = (id, name);
            batch
                .result_readers
                .get(&result)
                .and_then(|callers| callers.first())
                .or_else(|| batch.external_readers.get(&result))
        };
        let double = match wide {
            Some(words) => words == 2,
            None => {
                (pairs.contains(&id) || reader("edx").is_some()
                    || profile.target.result == super::profile::ResultRegisters::EaxEdx)
                    && extra
                        .iter()
                        .copied()
                        .filter(|n| !n.starts_with("out_"))
                        .eq(["edx"])
            }
        };
        // With tables, a register the function writes and a caller here reads
        // comes back as one more word beside its result. The x87 stack and
        // the stack pointer do not fit a word, and what only an unknown caller
        // might read says nothing about what to return.
        //
        // Only for a function whose result nothing declares: those were
        // refused for the register, so a word costs nothing. A declared one
        // keeps its declared result alone and was clean without the word,
        // which is often an address (ECX left on an object, a root loaded
        // from a global) that a plain word refuses ("uses the address in
        // `word` as a number"). Giving those words too lost the function,
        // the refused callees it bridged and the types only they declare:
        // 651 clean functions fell to 127 (halo12 against halo13).
        //
        // Nor when a caller that reads it could be called through its
        // declared signature. Refused for the register, this function refuses
        // that caller before binding, and the bridge gives the caller a body
        // that reads only its declared parameters. With the word this one
        // may still be refused by binding (the word is an address), and the
        // caller with it, but then its placeholder runs its lifted code and
        // takes every register that code reads, which its own callers often
        // cannot give (reg1 against halo16m: 003a0650 took 0006cd50 out of
        // the bridge and 0006c7e0 and 0006f2b0 with it).
        //
        // Both are given now, typed: binding gives a word that is an address
        // the type of what it leads to, as it does a result. Where one still
        // costs a function that was clean without it, or a caller its
        // stand-in, the next pass withholds it (see `clean_with_cache`).
        let bridged = |caller: &u32| bridge.answers.contains_key(caller);
        let readers = |name: &'static str| batch.result_readers.get(&(id, name));
        let word = |name: &'static str| {
            binding.is_some()
                && !matches!(name, "st0" | "st1" | "esp")
                && !(wide == Some(2) && name == "edx")
                && !withheld.contains(&(id, name))
                && readers(name).is_some()
        };
        // What the rule before gave.
        let narrow = |name: &'static str| {
            wide.is_none() && readers(name).is_some_and(|callers| !callers.iter().any(bridged))
        };
        // A register every caller keeps is no result.
        let own = |name: &'static str| preserved.contains(id, name);
        let fits = |name: &'static str| {
            !own(name)
                && (name.starts_with("out_")
                    || (double || pairs.contains(&id)) && name == "edx"
                    || word(name))
        };
        let mut unsupported = BTreeMap::<_, Vec<_>>::new();
        if wide.is_none() {
            for &name in extra.iter().filter(|&&name| !fits(name) && !own(name)) {
                unsupported.entry(reader(name)).or_default().push(name);
            }
        }
        if !unsupported.is_empty() {
            let groups: Vec<_> = unsupported
                .into_iter()
                .map(|(reader, names)| {
                    let names = names.join(", ");
                    match reader {
                        Some(reader) => format!("{names}, read by {reader:08x}"),
                        None => names,
                    }
                })
                .collect();
            return Err(format!("also returns {}", groups.join(" and ")));
        }
        if wide == Some(2) && !extra.contains(&"edx") {
            return Err("never sets the high half of its result".into());
        }
        let flags: Vec<_> = std::iter::once(true)
            .chain(extra.iter().map(|name| fits(name)))
            .collect();
        let widened: Vec<&'static str> = (extra.iter().copied())
            .filter(|&name| fits(name) && word(name) && !narrow(name))
            .filter(|&name| !name.starts_with("out_") && !(double && name == "edx"))
            .collect();
        Ok((flags, double, widened))
    };
    let checks: BTreeMap<_, _> = order.iter().map(|&id| (id, flags(id))).collect();
    // Those whose EDX is the high half of their result, not a word beside it.
    let doubles: BTreeSet<u32> = (checks.iter())
        .filter(|(_, c)| c.as_ref().is_ok_and(|c| c.1))
        .map(|(&id, _)| id)
        .collect();
    for (&id, check) in &checks {
        for &name in check.as_ref().map_or(&[][..], |c| c.2.as_slice()) {
            let readers = batch.result_readers.get(&(id, name)).into_iter().flatten();
            let declared = readers.filter(|r| bridge.answers.contains_key(r)).copied();
            export.widened.insert((id, name), declared.collect());
        }
    }
    let checks: BTreeMap<_, _> = checks
        .into_iter()
        .map(|(id, c)| (id, c.map(|c| c.0)))
        .collect();
    let decorated = bridge.decorated.clone();
    let contract_of = |id: u32| {
        (signatures.as_ref())
            .and_then(|t| t.contracts.get(&id))
            .or_else(|| decorated.get(&id))
            .expect("a function called through its signature has one")
    };
    let mut keep: BTreeMap<_, _> = checks
        .iter()
        .filter_map(|(&id, result)| Some((id, result.as_ref().ok()?.clone())))
        .collect();
    let mut available = tree.clone();
    available.extend(verified.keys().copied());
    // What each finished function does behind its inputs, and the locals that
    // some pass to one.
    let mut callees = BTreeMap::<u32, locals::Callee>::new();
    let mut passed_locals = BTreeMap::<u32, Vec<locals::Local>>::new();
    let mut taken = 0;
    // Install typed boundaries before the walk, including cycles. Keep the
    // real body for frame reach and register provenance, never the linkage IR.
    for (&id, spec) in &verified {
        let inputs = &spec.names;
        let body = &batch.functions[&id];
        let flags = bridge_flags(id);
        let f = by_inputs(body, &inputs.iter().cloned().collect(), &flags);
        if let Some(mut callee) = locals::Callee::declared(id, body, inputs, &callees, &batch.extents) {
            callee.typed_borrows(&spec.sizes);
            callees.insert(id, callee);
        }
        reads.insert(id, machine::inputs(&f, &reads));
        keep.insert(id, flags);
        done.insert(id, f);
        bridge.forced.insert(id);
    }
    for id in order {
        if verified.contains_key(&id) { continue }
        let mut f = batch.functions[&id].clone();
        preserved.apply(&mut f);
        let mut held = Vec::new();
        let extra = extra_of(id);
        let known = helpers.remove(&id).filter(|_| extra.contains(&"edx"));
        let returns = returns_of(id);
        let made = (|| {
            if let Some(why) = batch.failed.get(&id) {
                return Err(why.clone());
            }
            if shared.contains(&id) || blocks.contains(&id) {
                return Err("runs in its caller's frame".to_owned());
            }
            if let Some(why) = late.get(&id) {
                return Err(why.clone());
            }
            if declared(&id).is_none()
                && known.is_none()
                && !speculative.contains(&id)
                && (batch.address_taken.contains(&id) || batch.outside.contains(&id))
            {
                let lanes: Vec<_> = batch.unproven_lanes(id).collect();
                if !lanes.is_empty() {
                    return Err(format!(
                        "cannot prove it returns {} on every path",
                        lanes.join(", ")
                    ));
                }
            }
            match returns {
                Some(None | Some(Scalar::Float)) if binding.is_none() => {
                    return Err("returns a floating-point value or a record".into());
                }
                Some(None) => return Err("returns a floating-point value of 64 bits".into()),
                Some(Some(Scalar::Float)) if !singles.contains_key(&id) => {
                    let why = "returns a floating-point value that may not fit its type";
                    return Err(why.into());
                }
                _ => {}
            }
            forget_pointer(&mut f.body);
            if binding.is_some() {
                let kept = keep.get(&id).map_or(&[][..], Vec::as_slice);
                machine::settle(&mut f, &read_of(returns.flatten(), kept), &reads);
            }
            // A host exchange includes all 32 XMM lanes. Remove only
            // outputs the caller's own interface has already dropped
            // before asking which host results it actually consumes.
            if let Some(flags) = keep.get(&id) {
                frames::shorten_returns(&mut f.body, flags);
            }
            if binding.is_some()
                && keep.contains_key(&id)
                && batch.host_reasons.range((id, 0)..=(id, u32::MAX))
                    .any(|(_, &why)| why == "unavailable XMM result")
            {
                let linked = returns::relink(id, &mut f, &batch, &done, &singles, |to, eax| {
                    let Some(c) = signatures.as_ref().and_then(|t| t.contracts.get(&to)) else {
                        return bridge.decorated.contains_key(&to);
                    };
                    match c.result {
                        Shape::Unit => !eax,
                        Shape::Float => singles.contains_key(&to),
                        Shape::Double => false,
                        Shape::Record(None | Some(2)) => batch.result_readers.contains_key(&(to, "edx")),
                        Shape::Record(_) => false,
                        _ => true,
                    }
                });
                for to in linked {
                    note(to, "host-xmm-checked", Some(id));
                }
            }
            if let Some(why) = obstacle(&f, &available, &export.refused, binding.is_some()) {
                return Err(why);
            }
            if batch.unproven_integer_pairs.contains(&id)
                && extra.contains(&"edx")
                && !pairs.contains(&id)
            {
                return Err("returns edx:eax, and its callers through a pointer are unknown".into());
            }
            if returns.is_none()
                && known.is_none()
                && batch.address_taken.contains(&id)
                && let Some(register) = extra
                    .iter()
                    .copied()
                    .filter(|name| !matches!(*name, "ecx" | "edx") && !name.starts_with("out_"))
                    .min_by_key(|name| match *name {
                        "st0" => 0,
                        "xmm0_0" => 1,
                        _ => 2,
                    })
            {
                return Err(format!(
                    "returns {register}, and its callers through a pointer are unknown"
                ));
            }
            // Results the interface leaves out must not matter to a caller.
            let face = {
                checks[&id].as_ref().map_err(Clone::clone)?;
                let lost = registers::refusal(
                    &f,
                    &keep,
                    &reads,
                    || {
                        by_signature_on
                            && (!can_bridge(id) || registers::covers(&keep[&id], &bridge_flags(id)))
                    },
                    |target, n| {
                        // During the final relink the signatures are settled.
                        late.is_empty() && can_bridge(target)
                            && n.checked_sub(1).and_then(|i| extra_of(target).get(i))
                                .is_some_and(|&name| bridge_word(target, name))
                    },
                );
                if let Some(callee) = lost {
                    return Err(format!("reads another register from {callee:08x}"));
                }
                let env = (0..f.inputs.len()).map(Value::Slot).collect();
                frames::renumber(&mut f.body, env, f.inputs.len(), &keep);
                if binding.is_some()
                    && let Some(settled) = locals::settle(&f, &callees, &mut taken)
                {
                    if let Some(why) = settled.uninitialized {
                        return Err(why);
                    }
                    (f, held) = (settled.function, settled.locals);
                }
                let contract = contracts.get(&id).map(|c| &**c);
                let contract = contract.filter(|_| !record(&id));
                // What it writes through a pointer comes back beside these.
                // With tables so does every other register a caller reads,
                // except EDX as the high half of the result.
                let beside = |name: &str| {
                    name.starts_with("out_")
                        || binding.is_some() && !(name == "edx" && doubles.contains(&id))
                };
                let own: Vec<_> = extra
                    .iter()
                    .copied()
                    .zip(&keep[&id][1..])
                    .filter_map(|(name, &kept)| (kept && !beside(name)).then_some(name))
                    .collect();
                interface(&f, &own, contract, known, returns.flatten()).map_err(|why| match why
                    .as_str()
                {
                    "uses the stack pointer" => {
                        if std::env::var("OXIDISE_PEEK").ok().and_then(|s| u32::from_str_radix(&s, 16).ok()) == Some(id) {
                            eprintln!("FRAME {:#?}", f);
                        }
                        frame_use(&f, id, binding)
                    }
                    _ => why,
                })?
            };
            if face.result.words() < 2 {
                narrow_result(&mut f.body, f.inputs.len(), face.result);
            }
            let kinds: Vec<_> = face
                .parameters
                .iter()
                .filter_map(|p| {
                    if p.words.len() != 1 {
                        return None;
                    }
                    let name = p.words[0].as_ref()?;
                    let at = f.inputs.iter().position(|(n, _)| n == name)?;
                    Some((at, p.kind))
                })
                .collect();
            narrow_inputs(&mut f, &kinds);
            Ok(face)
        })();
        match made {
            Ok(face) => {
                if binding.is_some() {
                    reads.insert(id, machine::inputs(&f, &reads));
                }
                faces.insert(id, face);
                if binding.is_some() {
                    let callee = locals::Callee::new(id, &f, &callees, &batch.extents);
                    callees.extend(callee.map(|callee| (id, callee)));
                }
                if !held.is_empty() {
                    passed_locals.insert(id, held);
                }
                done.insert(id, f);
            }
            Err(why) => {
                let outside = binding.is_some_and(|b| b.outside.contains(&id));
                // Its callers call it through its declared signature.
                if can_bridge(id) {
                    let flags = bridge_flags(id);
                    let f = by_signature(&batch.functions[&id], contract_of(id), &flags);
                    if !batch.failed.contains_key(&id) {
                        let needed = registers::bridge_reads(
                            &batch.functions[&id], &f, &flags, &preserved, &reads,
                        );
                        reads.insert(id, needed);
                    }
                    keep.insert(id, flags);
                    // A function called through its declared signature uses
                    // its caller's frame only through its declared inputs, so
                    // its callers' locals can settle (frames lane, 30 Dec).
                    if binding.is_some() {
                        let names = lifted_names(contract_of(id)).concat();
                        let body = &batch.functions[&id];
                        let callee = locals::Callee::declared(id, body, &names, &callees, &batch.extents);
                        callees.extend(callee.map(|callee| (id, callee)));
                    }
                    done.insert(id, f);
                    bridge.forced.insert(id);
                    export.refused.insert(id, why);
                    continue;
                }
                if survey.is_some() || outside {
                    // Its callers can still show reasons of their own.
                    let mut flags = vec![false; 1 + extra.len()];
                    flags[0] = true;
                    keep.insert(id, flags);
                    done.insert(id, stand_in(&batch.functions[&id]));
                }
                if survey.is_none() && !outside {
                    available.remove(&id);
                }
                if outside && survey.is_none() {
                    export.outside.insert(id, why);
                } else {
                    export.refused.insert(id, why);
                }
            }
        }
    }

    // A definition in the same cycle may have been refused after its caller.
    if survey.is_none() {
        let edges = done.iter().map(|(&id, f)| {
            let targets = regions::targets(&f.body);
            (id, targets.intersection(&tree).copied().collect::<Vec<_>>())
        });
        let mut ready = done.keys().copied().collect();
        refuse_callers(&mut ready, edges, &mut export.refused);
        done.retain(|id, _| ready.contains(id));
        faces.retain(|id, _| ready.contains(id));
    }

    // Nothing here needs a frame, so the bodies link as plain functions.
    crate::tick("graph-loop");
    let graph = if survey.is_some() {
        loop {
            let mut functions = done.clone();
            let mut linker = ir::Linker::default();
            linker.keep_nesting();
            let linked = linker.link_from(done.keys().copied(), |id| {
                Ok(functions.remove(&id).map(|f| (f, None)))
            });
            match linked {
                Ok(graph) => break graph,
                Err((id, error)) => {
                    let why = format!("link at {id:#x}: {error}");
                    if export.refused.insert(id, why.clone()).is_some() {
                        return Err(why);
                    }
                    done.insert(id, stand_in(&batch.functions[&id]));
                }
            }
        }
    } else {
        let (graph, refused) = loop {
            let mut linker = ir::Linker::default();
            if binding.is_some() {
                linker.keep_nesting();
            }
            let (graph, refused) = linker
                .link_clean(&done, binding.is_none())
                .map_err(|(id, error)| format!("link at {id:#x}: {error}"))?;
            // What does not link is called through its declared signature,
            // and the rest links again.
            let again: Vec<u32> = (refused.iter())
                .filter(|(id, why)| {
                    why.starts_with("link at ")
                        && bridge.answers.contains_key(id)
                        && !bridge.forced.contains(id)
                })
                .map(|(&id, _)| id)
                .collect();
            if again.is_empty() {
                break (graph, refused);
            }
            for id in again {
                let flags = keep.get(&id).map_or(&[true][..], Vec::as_slice);
                let f = by_signature(&batch.functions[&id], contract_of(id), flags);
                done.insert(id, f);
                bridge.forced.insert(id);
                export.refused.insert(id, refused[&id].clone());
            }
        };
        for (id, why) in refused {
            done.remove(&id);
            faces.remove(&id);
            export.outside.remove(&id);
            export.refused.insert(id, why);
        }
        graph
    };
    for (&id, f) in &graph.functions {
        if f.source.contains(".timestamp(") {
            note(id, "timestamp-u64", None);
        }
        if f.source.contains(&format!("{:#x}", methods::CLOBBERED)) {
            let why = "reads a register that a call left undefined";
            export.refused.insert(id, why.into());
            if bridge.answers.contains_key(&id) {
                bridge.forced.insert(id);
            }
        }
    }
    if binding.is_some() {
        export.extra.push(("return-proofs.tsv".into(), proofs));
    }
    if let (Some(survey), Some(binding)) = (survey, binding) {
        let sources = graph.functions.iter();
        let sources = sources.map(|(&id, f)| (id, f.source.clone())).collect();
        let stubs = export.refused.keys().copied().collect();
        survey.own = group::reasons(
            binding,
            &closed,
            signatures.as_ref(),
            &sources,
            stubs,
            &passed_locals,
            singles.keys().copied().collect(),
        )?;
        survey.own.extend(std::mem::take(&mut export.refused));
        for why in survey.own.values_mut() {
            *why = binding.unnamed.original(why);
        }
        // Arguments stay in memory for a callee that is refused itself.
        let shares = |why: &str| {
            let id = why.split("shares its frame with ").nth(1)?;
            u32::from_str_radix(id, 16).ok()
        };
        let refused: BTreeSet<_> = survey.own.keys().copied().collect();
        (survey.own).retain(|_, why| shares(why).is_none_or(|id| !refused.contains(&id)));
        missing(&mut survey.own, entries, &batch);
        return Ok(());
    }
    let named = |id: u32| {
        signatures
            .as_ref()
            .and_then(|t| t.contracts.get(&id))
            .map(|c| c.name.clone())
            .or_else(|| names.get(&id).map(|n| plain_name(n, id)))
            .or_else(|| closed.called(id).map(str::to_owned))
            .filter(|n| syn::parse_str::<syn::Ident>(n).is_ok())
            .unwrap_or_else(|| format!("sub_{id:08x}"))
    };
    let mut taken = BTreeSet::new();
    let mut homes = BTreeMap::new();
    for &id in done.keys() {
        let named = named(id);
        let module = module(id, signatures.as_ref());
        let mut name = named.clone();
        // The program that replays a bound group has them all side by side.
        let within = if binding.is_some() { "" } else { &module };
        if !taken.insert((within.to_owned(), name.clone())) {
            name = format!("{named}_{id:08x}");
            taken.insert((within.to_owned(), name.clone()));
        }
        homes.insert(id, (module, name));
    }
    crate::tick("lifted-all");
    if std::env::var_os("OXIDISE_TIMES").is_some() {
        eprintln!("          lowered {}, linked {}, done {}", batch.functions.len(), graph.functions.len(), done.len());
    }
    let linked: BTreeSet<u32> = (graph.functions.keys().copied())
        .filter(|id| {
            let why = export.refused.get(id);
            why.is_none_or(|w| w.starts_with("reads a register"))
        })
        .collect();
    let mut references = BTreeMap::new();
    if binding.is_some() {
        // Every function in its lifted form, one to a line, also those that
        // are refused: the programs that build owner tables read what the
        // code does with each pointer from this.
        let functions: Vec<_> = batch.functions.iter().collect();
        let finished = &graph.functions;
        let refused = &export.refused;
        let parts = workers::chunks(&functions, workers::count(), |chunk| {
            let mut text = String::new();
            let mut diagnostics = Vec::new();
            let mut references = Vec::new();
            for &(&id, f) in chunk {
                let source = match finished.get(&id) {
                    // Linkage bodies only express dependencies. Never give one
                    // to the replay harness as an independent reference.
                    _ if batch.skipped.get(&id) == Some(&lifting::DECLARATION) => continue,
                    Some(f) if !refused.contains_key(&id) && !verified.contains_key(&id) => Ok(f.source.clone()),
                    _ => alone(id, f, |message| diagnostics.push(message)),
                };
                let body = source.and_then(|s| {
                    let mut f = syn::parse_str(&s).map_err(|e| format!("cannot parse it: {e}"))?;
                    prepare::memory(&mut f);
                    Ok(emit::concrete(f))
                });
                if let Ok(f) = &body {
                    text.push_str(&flow::text(f));
                    text.push('\n');
                }
                // The body of a failed function is made up.
                let failed = batch.failed.contains_key(&id);
                if entries.contains(&id) && !linked.contains(&id) && !failed {
                    references.push((id, body.and_then(group::alone)));
                }
            }
            (text, diagnostics, references)
        });
        let all = parts
            .into_iter()
            .map(|(text, diagnostics, found)| {
                references.extend(found);
                for message in diagnostics {
                    eprintln!("{message}");
                }
                text
            })
            .collect();
        export.extra.push(("lifted-all.txt".into(), all));
        // Direct calls use the linked ABI even when the only independent
        // reference for their target is a stand-alone lift (or absent).
        // Publish the declarations separately. A linkage body is never an
        // executable reference, even if it happens to type-check.
        let mut abi = String::from("entry\tsignature\n");
        for (&id, linked) in finished {
            if !refused.contains_key(&id) && !verified.contains_key(&id)
                && batch.skipped.get(&id) != Some(&lifting::DECLARATION)
            {
                continue;
            }
            let mut f = syn::parse_str(&linked.source)
                .map_err(|e| format!("linked signature {id:08x}: {e}"))?;
            prepare::memory(&mut f);
            let signature = flow::text(&emit::concrete(f).sig);
            abi.push_str(&format!("{id:08x}\tpub {signature}\n"));
        }
        export.extra.push(("lifted-abi.tsv".into(), abi));
        export.extra.push(("lifted-machine.txt".into(), emit::processor()));
        crate::tick("group-sources");
    }
    if let Some(binding) = binding {
        let image = Image::parse(bytes)?;
        let sources = (graph.functions.iter())
            .filter(|(id, _)| linked.contains(id) || bridge.forced.contains(id));
        let sources: BTreeMap<u32, (&str, &str)> = sources
            .map(|(&id, f)| (id, (f.symbol.as_str(), f.source.as_str())))
            .collect();
        let mut results: BTreeMap<u32, String> = (done.keys())
            .filter_map(|id| Some((*id, declared(id)??)))
            .filter(|(_, result)| matches!(result, Scalar::Integer { bits: ..=32, .. }))
            .map(|(id, result)| (id, result.rust()))
            .collect();
        results.extend(singles.keys().map(|&id| (id, Scalar::Float.rust())));
        for (&id, spec) in &verified {
            if singles.contains_key(&id) { continue; }
            results.remove(&id);
            if let Some(ty) = &spec.result
                && matches!(ty.as_str(), "u8" | "i8" | "u16" | "i16" | "i32" | "u32" | "f32") {
                results.insert(id, ty.clone());
            }
        }
        let edx_eax = batch
            .extra_registers
            .iter()
            .filter(|(id, extra)| {
                doubles.contains(id)
                    && extra.as_slice() == ["edx"]
                    && matches!(
                        declared(id),
                        None | Some(Some(Scalar::Integer {
                            bits: 64,
                            signed: false
                        }))
                    )
            })
            .map(|(&id, _)| id)
            .collect();
        let around = group::Around {
            signatures: signatures.as_ref(),
            image: Some(&image),
            homes: &homes,
            program: names,
            results: &results,
            edx_eax: &edx_eax,
            locals: &passed_locals,
            extra: &extra,
        };
        crate::tick("group");
        if by_signature_on {
            let mut placed = 0;
            for &id in relocated.intersection(&bridge.forced) {
                placed += 1;
                let c = contract_of(id);
                for p in &c.parameters {
                    if let Place::Register(n) = p.place
                        && matches!(p.shape, Shape::Bool | Shape::Integer { .. })
                        && let Some(kind) = Scalar::new(&p.shape)
                    {
                        bridge.scalars.insert((id, INPUTS[n].into()), kind.rust());
                    }
                }
            }
            eprintln!(
                "register conventions: {placed} relocated declarations",
            );
        }

        // A placeholder runs the lifted code of its function with the words
        // that code takes, and keeps the results its signature keeps.
        let frames = (done.keys())
            .filter(|id| bridge.answers.contains_key(id))
            .filter_map(|&id| {
                let kept = keep.get(&id).cloned().unwrap_or_else(|| vec![true]);
                let mut frame = unfinished::Frame::new(batch.functions.get(&id)?, kept);
                if let Some(spec) = verified.get(&id) {
                    frame.inputs.retain(|name| spec.names.contains(name));
                    frame.passed.clear();
                }
                Some((id, frame))
            })
            .collect();
        bridge.frames = frames;
        let mut written = Export {
            bridge: std::mem::take(&mut bridge),
            ..Export::default()
        };
        let sourced: BTreeSet<u32> = sources.keys().copied().collect();
        let grouped = group::group(binding, &closed, &sources, &around, &mut written);
        crate::tick("after-group");
        export.bridge.late = written.bridge.late;
        for f in &written.functions {
            if !written.todo.contains_key(&f.entry) {
                export.refused.remove(&f.entry);
            }
        }
        export.todo = std::mem::take(&mut written.todo);
        export.unfinished = std::mem::take(&mut written.unfinished);
        export.functions.extend(written.functions);
        export.extra.extend(written.extra);
        export.replay_image = written.replay_image;
        export.refused.extend(written.refused);
        export.refused_types.extend(written.refused_types);
        missing(&mut export.refused, entries, &batch);
        grouped?;
        // Imported definitions are neither generated bodies nor unfinished
        // work. Keep their adapter in the group for callers and replay.
        export.supplied.retain(|id, _| !export.refused.contains_key(id) || export.todo.contains_key(id));
        for id in export.supplied.keys() {
            export.todo.remove(id);
            export.unfinished.remove(id);
            export.refused.remove(id);
            export.outside.remove(id);
        }
        // The body of an entry that is left outside says nothing.
        let unlinked = (asked.iter().copied())
            .filter(|id| !linked.contains(id) || export.outside.contains_key(id))
            .collect();
        export.refer(asked, unlinked, references, &batch.failed, &external, &sourced);
        // What nobody asked for and nothing here calls is no loss.
        let mentioned: BTreeSet<u32> = (export.refused.values())
            .flat_map(|why| group::words(why))
            .filter_map(|word| u32::from_str_radix(word, 16).ok())
            .collect();
        let todo = &export.todo;
        // A whole-game export keeps them all: a function nothing here calls
        // may still be reached through a vtable or a function pointer.
        export.refused.retain(|id, _| {
            binding.all
                || !extra.contains(id)
                || entries.contains(id)
                || mentioned.contains(id)
                || todo.contains_key(id)
        });
        if by_signature_on {
            let list = todo_list(export, signatures.as_ref());
            export.extra.push(("todo.tsv".into(), list));
        }
        if binding.all {
            let clean: BTreeSet<u32> = (export.functions.iter())
                .map(|f| f.entry)
                .filter(|id| !export.todo.contains_key(id))
                .collect();
            let mut wanted = BTreeMap::new();
            for &id in entries.iter().chain(export.refused.keys()) {
                if clean.contains(&id) || export.supplied.contains_key(&id) {
                    continue;
                }
                let why = export.outside.get(&id).or_else(|| export.refused.get(&id));
                let why = why.map_or("it has no clean form", String::as_str);
                wanted.insert(id, why.to_owned());
            }
            let mut bodies = BTreeMap::new();
            for &id in wanted.keys() {
                let source = batch
                    .functions
                    .get(&id)
                    .and_then(|f| alone(id, f, |message| eprintln!("{message}")).ok());
                if let Some(Ok(mut f)) = source.map(|s| syn::parse_str::<syn::ItemFn>(&s)) {
                    prepare::memory(&mut f);
                    bodies.insert(id, emit::concrete(f));
                }
                let home = || (module(id, signatures.as_ref()), named(id));
                homes.entry(id).or_insert_with(home);
            }
            let table = signatures.as_ref();
            whole::write(export, binding, table, &wanted, &homes, bodies)?;
        }
        return Ok(());
    }
    // The simplified body may no longer read everything it was given.
    let mut fallback_inputs = BTreeMap::new();
    for (id, face) in &mut faces {
        let inputs = &done[id].inputs;
        let used = graph.functions[id].used_inputs.iter();
        let used: BTreeSet<_> = used.map(|&i| inputs[i].0.as_str()).collect();
        for word in face.parameters.iter_mut().flat_map(|p| &mut p.words) {
            word.take_if(|w| !used.contains(w.as_str()));
        }
        let owned: BTreeSet<_> = face
            .parameters
            .iter()
            .flat_map(|p| p.words.iter().flatten().map(String::as_str))
            .collect();
        if let Some(name) = used.difference(&owned).next() {
            let why = format!("reads {name}, which is no parameter");
            export.refused.insert(*id, why);
        }
        if !contracts.contains_key(id) && face.parameters.iter().all(|p| p.name.is_empty()) {
            face.parameters.retain(|p| p.words[0].is_some());
            let single = face.parameters.len() == 1;
            for (n, p) in face.parameters.iter_mut().enumerate() {
                p.name = if single {
                    "value".into()
                } else {
                    names::position(n)
                };
            }
        } else {
            fallback_inputs.insert(
                *id,
                face.parameters.iter().map(|p| p.name.clone()).collect(),
            );
        }
    }
    let symbols: BTreeMap<String, u32> = graph
        .functions
        .iter()
        .map(|(&id, f)| (f.symbol.rsplit("::").next().unwrap().to_owned(), id))
        .collect();
    let mut tighter = Vec::new();
    for (&id, f) in &graph.functions {
        let world = surface::World {
            symbols: &symbols,
            faces: &faces,
            homes: &homes,
        };
        if !contracts.contains_key(&id)
            && !export.refused.contains_key(&id)
            && let Ok(f) = surface::finish(id, &f.source, &world)
        {
            let source = f.source(&homes[&id].0);
            tighter.push((id, surface::tighter(&source, &faces[&id])));
        }
    }
    for (id, kinds) in tighter {
        for (n, kind) in kinds {
            faces.get_mut(&id).unwrap().parameters[n].kind = kind;
        }
    }
    // Give unresolved inputs temporary names for the final naming pass after
    // the same type probes as before.
    for face in faces.values_mut() {
        for (n, p) in face.parameters.iter_mut().enumerate() {
            p.name = format!("argument_{}", n + 1);
        }
    }
    let world = surface::World {
        symbols: &symbols,
        faces: &faces,
        homes: &homes,
    };
    let mut finished = BTreeMap::new();
    for (&id, f) in &graph.functions {
        if export.refused.contains_key(&id) {
            continue;
        }
        match surface::finish(id, &f.source, &world) {
            Ok(f) => _ = finished.insert(id, f),
            Err(why) => {
                export.refused.insert(id, why);
            }
        }
    }
    let mut ready = finished.keys().copied().collect();
    let edges = graph
        .functions
        .iter()
        .map(|(&id, f)| (id, f.linked_targets.clone()));
    refuse_callers(&mut ready, edges, &mut export.refused);
    finished.retain(|id, _| ready.contains(id));
    surface::spell(&mut finished, &homes, &fallback_inputs);
    for (id, f) in finished {
        let (module, name) = &homes[&id];
        let (signature, source, idioms) = f.write(module);
        let symbol = contracts.contains_key(&id);
        export.functions.push(Clean {
            entry: id,
            name: name.clone(),
            signature,
            file: format!("{module}/{name}.rs"),
            source,
            adapter: (!symbol).then(|| surface::adapter(name, &faces[&id])),
            idioms,
            placed: false,
            owner: String::new(),
        });
    }
    // A callee comes along only for an exported caller.
    let mut wanted = BTreeSet::new();
    let mut work: Vec<_> = export
        .functions
        .iter()
        .map(|f| f.entry)
        .filter(|id| entries.contains(id))
        .collect();
    while let Some(id) = work.pop() {
        if wanted.insert(id) {
            work.extend(&graph.functions[&id].linked_targets);
        }
    }
    export.functions.retain(|f| wanted.contains(&f.entry));
    missing(&mut export.refused, entries, &batch);
    Ok(())
}

/// Every function that a clean one calls through its declared signature:
/// its typed signature, the declared one, how many clean functions call it
/// and why it is not clean.
fn todo_list(export: &Export, signatures: Option<&Table>) -> String {
    let mut list =
        String::from("entry\tname\tsignature\tdeclared\tcallers\treason\tplaceholder\n");
    let plain = |s: &str| s.replace(['\n', '\r', '\t'], " ");
    for f in &export.functions {
        let Some(callers) = export.todo.get(&f.entry) else {
            continue;
        };
        let declared = signatures
            .and_then(|t| t.contracts.get(&f.entry))
            .map_or(String::new(), |c| plain(&c.text));
        let why = export.refused.get(&f.entry).map_or("", String::as_str);
        // What its placeholder does: run the lifted code, or nothing yet.
        let placeholder = match export.unfinished.get(&f.entry) {
            Some(why) => format!("todo: {}", plain(why)),
            None => "calls the lifted code".to_owned(),
        };
        list.push_str(&format!(
            "{:08x}\t{}\t{}\t{declared}\t{callers}\t{}\t{placeholder}\n",
            f.entry,
            f.name,
            plain(&f.signature),
            plain(why)
        ));
    }
    list
}

/// A refused definition takes its callers with it, including within a cycle.
fn refuse_callers(
    ready: &mut BTreeSet<u32>,
    edges: impl Iterator<Item = (u32, Vec<u32>)>,
    refused: &mut BTreeMap<u32, String>,
) {
    let mut callers = BTreeMap::<u32, Vec<u32>>::new();
    for (caller, targets) in edges.filter(|(id, _)| ready.contains(id)) {
        for target in targets {
            callers.entry(target).or_default().push(caller);
        }
    }
    let mut work: Vec<_> = callers
        .keys()
        .copied()
        .filter(|id| !ready.contains(id))
        .collect();
    while let Some(id) = work.pop() {
        for &caller in callers.get(&id).into_iter().flatten() {
            if ready.remove(&caller) {
                refused.insert(caller, format!("calls {id:08x}, which is refused"));
                work.push(caller);
            }
        }
    }
}

fn missing(refused: &mut BTreeMap<u32, String>, entries: &BTreeSet<u32>, batch: &calls::Batch) {
    let skipped = |id: &u32| {
        batch.skipped.get(id).filter(|why| **why != lifting::DECLARATION).map(|why| {
            batch.failed.get(id).map_or(*why, String::as_str)
        })
    };
    for id in entries {
        if let Some(why) = skipped(id) {
            refused.insert(*id, why.to_string());
        } else if !batch.functions.contains_key(id) {
            refused.insert(*id, "no function starts here".into());
        }
    }
    let mut work: Vec<_> = refused.keys().copied().collect();
    while let Some(id) = work.pop() {
        let why = refused.get_mut(&id).unwrap();
        let host = why
            .strip_prefix("calls ")
            .and_then(|rest| rest.strip_suffix(" through the host"))
            .and_then(|target| u32::from_str_radix(target, 16).ok());
        let target = if let Some(target) = host {
            if let Some(reason) = skipped(&target) {
                *why = format!("{why}: {reason}");
            } else if let Some(reason) = batch.host_reasons.get(&(id, target)) {
                *why = format!("{why}: {reason}");
            }
            target
        } else if let Some(cause) = batch.blocked_by.get(&id) {
            let target = cause.target;
            if let Some(reason) = skipped(&target) {
                *why = format!("calls {target:08x}, which could not be lowered: {reason}");
            }
            target
        } else {
            continue;
        };
        if let Some(reason) = skipped(&target)
            && let std::collections::btree_map::Entry::Vacant(slot) = refused.entry(target)
        {
            slot.insert(reason.to_string());
            work.push(target);
        }
    }
}

/// Every call result that some later operation reads.
fn calls_read(f: &Function, seen: &mut dyn FnMut(u32, usize)) {
    call_reads(f, false, seen)
}

fn call_reads(f: &Function, host: bool, seen: &mut dyn FnMut(u32, usize)) {
    let mut work = vec![(&f.body, vec![None; f.inputs.len()])];
    let mut reads = BTreeSet::new();
    let mut read = |v, from: &[Option<(u32, usize)>]| {
        if let Value::Slot(i) = v {
            reads.extend(from[i]);
        }
    };
    while let Some((b, mut from)) = work.pop() {
        for &op in &b.ops {
            let mut op = op;
            op.map_values(&mut |v| {
                read(v, &from);
                v
            });
            if op.produces_value() {
                from.push(None);
            }
        }
        let count = b.exit.child_slots();
        match &b.exit {
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                read(*condition, &from);
                work.extend([(&**no, from.clone()), (&**yes, from.clone())]);
                from.extend(std::iter::repeat_n(None, count));
                work.push((next, from));
            }
            Exit::Branch { condition, yes, no } => {
                read(*condition, &from);
                work.extend([(&**no, from.clone()), (&**yes, from)]);
            }
            Exit::Loop { initial, body } => {
                initial.iter().for_each(|&v| read(v, &from));
                from.extend(std::iter::repeat_n(None, count));
                work.push((body, from));
            }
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
                read(*target, &from);
                arguments.iter().for_each(|&v| read(v, &from));
                let callee = match target {
                    Value::Literal(_, id) if ir::reserved_arity(arguments.len()) == host => {
                        Some(*id as u32)
                    }
                    _ => None,
                };
                from.extend((0..count).map(|i| callee.map(|id| (id, i))));
                work.push((next, from));
            }
            Exit::TailCall {
                target, arguments, ..
            } => {
                read(*target, &from);
                arguments.iter().for_each(|&v| read(v, &from));
            }
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => read(*v, &from),
            Exit::ReturnMany { values, .. } | Exit::Yield(values) | Exit::Continue(values) => {
                values.iter().for_each(|&v| read(v, &from));
            }
        }
    }
    for (id, index) in reads {
        seen(id, index);
    }
}
