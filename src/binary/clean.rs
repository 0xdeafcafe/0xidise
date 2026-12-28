//! Export functions whose whole call tree only computes: ordinary parameters,
//! one result, no guest memory, host or stack pointer. Anything else is
//! refused with a reason.
mod absent;
pub mod bind;
pub mod callbacks;
pub mod closed;
mod context;
pub mod crates;
mod declared;
mod emit;
mod fixed;
mod flags;
mod floats;
mod flow;
mod group;
mod handles;
mod hoist;
mod idioms;
mod kinds;
pub mod layout;
mod locals;
mod loops;
mod machine;
mod names;
mod options;
mod own;
mod polish;
pub mod pass;
mod prepare;
mod read;
mod runs;
mod singles;
mod states;
mod surface;
pub mod survey;
mod tidy;
mod total;
pub mod tree;
pub mod unnamed;
mod virtuals;
mod walk;
pub mod whole;
mod wide;
mod words;
use super::image::Image;
use super::lift::INPUTS;
use super::methods::passed::{self, Passed};
use super::{Externals, Profile, STACK, calls, frames, methods, regions, shape, workers};
use crate::ir::{self, Binary, Block, Cast, Exit, Function, Op, Symbols, Type, Value};
use crate::signatures::{Contract, Place, Shape, Table};
use iced_x86::FlowControl;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// How far up a chain of calls an argument is followed.
const ROUNDS: usize = 4;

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

/// What the guest's own objects are, so accesses to them become fields.
#[derive(Default)]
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

#[derive(Default)]
pub struct Export {
    pub functions: Vec<Clean>,
    /// Types of a bound group and a program that replays it: path, text.
    pub extra: Vec<(String, String)>,
    pub refused: BTreeMap<u32, String>,
    /// Declarations omitted from the export, by their original name.
    pub refused_types: BTreeMap<String, String>,
    /// Functions left outside the group, and why each is not written.
    pub outside: BTreeMap<u32, String>,
    /// With [Binding::all], the functions that are not clean, by entry.
    pub lifted: Vec<whole::Lifted>,
}

/// A parameter or result of the finished function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scalar {
    Unit,
    Bool,
    Integer { bits: u8, signed: bool },
    Float,
}

const WORD: Scalar = Scalar::Integer {
    bits: 32,
    signed: false,
};

impl Scalar {
    fn new(shape: &Shape) -> Option<Self> {
        Some(match shape {
            Shape::Unit => Self::Unit,
            Shape::Bool => Self::Bool,
            Shape::Integer { bits, signed } => Self::Integer {
                bits: *bits,
                signed: *signed,
            },
            Shape::Float => Self::Float,
            Shape::Handle(_) => WORD,
            Shape::Enum(_) => Self::Integer {
                bits: 32,
                signed: true,
            },
            Shape::Double | Shape::Record(_) => return None,
        })
    }

    fn words(self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Integer { bits: 64, .. } => 2,
            _ => 1,
        }
    }

    fn rust(self) -> String {
        match self {
            Self::Unit => "()".into(),
            Self::Bool => "bool".into(),
            Self::Integer { bits, signed } => {
                format!("{}{bits}", if signed { "i" } else { "u" })
            }
            Self::Float => "f32".into(),
        }
    }
}

struct Parameter {
    name: String,
    kind: Scalar,
    /// The lifted input holding each word, if the code reads it.
    words: Vec<Option<String>>,
    /// Register or stack word each arrives in.
    places: Vec<Place>,
}

struct Interface {
    parameters: Vec<Parameter>,
    result: Scalar,
}

/// Arithmetic on 64-bit integers that Microsoft's compiler calls by name.
/// Shifts take the value in EDX:EAX and the count in CL. The others take both
/// operands on the stack. All return EDX:EAX.
fn helper(name: &str) -> Option<Interface> {
    let wide = |signed| Scalar::Integer { bits: 64, signed };
    let (signed, names, shift) = match name.trim_start_matches('_') {
        "allmul" => (true, ["a", "b"], false),
        "alldiv" | "allrem" => (true, ["dividend", "divisor"], false),
        "aulldiv" | "aullrem" => (false, ["dividend", "divisor"], false),
        "allshl" | "allshr" => (true, ["value", "count"], true),
        "aullshr" => (false, ["value", "count"], true),
        _ => return None,
    };
    let second = if shift {
        Scalar::Integer {
            bits: 8,
            signed: false,
        }
    } else {
        wide(signed)
    };
    let places = if shift {
        [
            vec![Place::Register(0), Place::Register(2)],
            vec![Place::Register(1)],
        ]
    } else {
        [
            vec![Place::Stack(1), Place::Stack(2)],
            vec![Place::Stack(3), Place::Stack(4)],
        ]
    };
    let kinds = [wide(signed), second];
    let parameters = names.into_iter().zip(kinds).zip(places);
    Some(Interface {
        parameters: parameters
            .map(|((name, kind), places)| Parameter {
                name: name.into(),
                kind,
                words: Vec::new(),
                places,
            })
            .collect(),
        result: wide(signed),
    })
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
fn read_of(result: Option<Scalar>, extra: &[&str]) -> Vec<u64> {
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
    let kept = |name: &str| name.starts_with("out_") || name == "edx" && result.words() == 2;
    let extra = extra.iter().map(|n| if kept(n) { u64::MAX } else { 0 });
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

/// Whether the provisional ABI may be carrying an EDX:EAX result.
pub(super) fn writes_integer_pair(f: &Function, blocks: bool) -> bool {
    use walk::{Graph, Root, Source, What};

    let graph = Graph::new(f);
    [0, 2].into_iter().all(|register| {
        let mut work: Vec<_> = graph
            .roots
            .iter()
            .filter_map(|&(source, root)| (root == Root::Returned(register)).then_some(source))
            .collect();
        let mut seen = BTreeSet::new();
        let mut written = false;
        while let Some(source) = work.pop() {
            let replaced = match source {
                Source::Literal(_, n) => n != u64::from(methods::CLOBBERED),
                Source::Node(n) if n == register => false,
                Source::Node(n) => {
                    if !seen.insert(n) {
                        continue;
                    }
                    let node = &graph.nodes[n];
                    work.extend(match node.what {
                        What::Phi => &node.from[..],
                        What::Op(Op::Select { .. }) => &node.from[1..],
                        _ => {
                            written = true;
                            continue;
                        }
                    });
                    continue;
                }
            };
            // Block dispatch shares loop slots between entry and return paths.
            if !replaced && !blocks {
                return false;
            }
            written |= replaced;
        }
        written
    })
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

/// The entries that the code of a function calls or jumps to. Another entry can
/// lie inside its body, so its code does not end at the next one.
fn near(d: &super::discover::Discovery, id: u32, external: &BTreeSet<u32>) -> BTreeSet<u32> {
    let end = d.entries.range(id + 1..).next().copied();
    // Cases of a switch are not followed, but mostly lie before the next entry.
    let listed = d.code.range(id..end.unwrap_or(u32::MAX));
    let mut work: Vec<u32> = listed.map(|(&at, _)| at).collect();
    let (mut seen, mut out) = (BTreeSet::new(), BTreeSet::new());
    while let Some(at) = work.pop() {
        if external.contains(&at) || !seen.insert(at) {
            continue;
        }
        let Some(i) = d.code.get(&at) else { continue };
        let to = i.near_branch_target() as u32;
        let flow = i.flow_control();
        if d.entries.contains(&to) {
            if !external.contains(&to) {
                out.insert(to);
            }
        } else if to != 0 && flow != FlowControl::Call {
            work.push(to);
        }
        let ends = [
            FlowControl::UnconditionalBranch,
            FlowControl::IndirectBranch,
            FlowControl::Return,
            FlowControl::Exception,
        ];
        if !ends.contains(&flow) {
            work.push(i.next_ip() as u32);
        }
    }
    out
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
        *self = Self::default();
        run(
            bytes, entries, profile, signatures, names, binding, None, self,
        )
    }
}

/// Direct calls and jumps between the known functions.
fn direct(d: &super::discover::Discovery, external: &BTreeSet<u32>) -> BTreeMap<u32, BTreeSet<u32>> {
    let calls = |&id: &u32| {
        let mut to = near(d, id, external);
        to.remove(&id);
        (id, to)
    };
    d.entries.difference(external).map(calls).collect()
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
fn alone(id: u32, f: &Function, diagnostic: impl FnOnce(String)) -> Option<String> {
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
    let graph = linked.ok()?;
    graph.functions.get(&id).map(|f| f.source.clone())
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
    )
}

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

fn run(
    bytes: &[u8],
    entries: &BTreeSet<u32>,
    profile: &Profile,
    signatures: Option<Table>,
    names: &BTreeMap<u32, String>,
    binding: Option<&Binding>,
    mut survey: Option<&mut survey::Survey>,
    export: &mut Export,
) -> Result<(), String> {
    let mut image = Image::parse(bytes)?;
    crate::tick("start");
    let mut closed = binding.map(|b| b.closed.clone()).unwrap_or_default();
    // Virtual methods that lead to one function each.
    let single = match binding {
        Some(b) => virtuals::settle(b, signatures.as_ref())?.direct,
        None => Default::default(),
    };
    let table_targets: BTreeSet<_> = closed.entries().chain(single.values().copied()).collect();
    for &id in entries.union(&table_targets) {
        image.seed(id);
    }
    let externals = match binding {
        Some(b) if !b.externals.is_empty() => Externals::from_toml(&b.externals)?,
        _ => Externals::default(),
    };
    externals.seed(&mut image)?;
    let discovery = image.discover(&profile.analysis)?;
    let mut slots = externals.resolve(&image, profile, &discovery)?;
    if let Some(report) = super::externals::check(&mut slots, &discovery, &image, profile)? {
        if let Some(survey) = &mut survey {
            survey.externals_check = Some(report);
        } else {
            export.extra.push(("externals-check.tsv".into(), report));
        }
    }
    let external: BTreeSet<_> = slots.values().filter_map(|sig| sig.entry).collect();
    let wanted: BTreeSet<_> = entries.difference(&external).copied().collect();
    let entries = &wanted;
    for sig in slots.values_mut() {
        sig.clean = true;
    }
    let imports = image.imports().unwrap_or_default();
    if let Some(survey) = &mut survey {
        survey.wanted.retain(|id| !external.contains(id));
        survey.calls = direct(&discovery, &external);
        for &id in entries {
            survey.calls.entry(id).or_default();
        }
    }
    // The helpers and declared results hold even when no caller reads them.
    let declared = |id: &u32| {
        if let Some(c) = signatures.as_ref().and_then(|t| t.contracts.get(id)) {
            return Some(Scalar::new(&c.result));
        }
        let bits = *binding?.results.get(id)?;
        Some(Some(Scalar::Integer {
            bits,
            signed: false,
        }))
    };
    let mut helpers: BTreeMap<_, _> = names
        .iter()
        .filter_map(|(&id, name)| Some((id, helper(name)?)))
        .collect();
    let declared_entries: BTreeSet<_> = signatures
        .iter()
        .flat_map(|t| t.contracts.keys().copied())
        .chain(binding.into_iter().flat_map(|b| b.results.keys().copied()))
        .chain(helpers.keys().copied())
        .collect();
    let clean_results = calls::CleanResults {
        table_targets,
        wide: declared_entries
            .iter()
            .copied()
            .filter(|id| {
                helpers.contains_key(id)
                    || declared(id)
                        .flatten()
                        .is_some_and(|result| result.words() == 2)
            })
            .collect(),
        floats: declared_entries
            .iter()
            .copied()
            .filter(|id| declared(id) == Some(Some(Scalar::Float)))
            .collect(),
        declared: declared_entries,
        trim_x87: binding.is_some(),
    };
    let mut lowering = *profile;
    lowering.analysis.recover_frames = false;
    lowering.analysis.drop_results = false;
    crate::tick("lower");
    // Keep callers outside the requested export in the result analysis.
    // Declared platform entries are filtered by the lowerer.
    let mut batch = calls::lower_clean(&discovery, &lowering, &slots, &image, &clean_results)?;
    if !slots.is_empty() || !imports.is_empty() {
        for f in batch.functions.values() {
            for target in regions::targets(&f.body) {
                if !batch.functions.contains_key(&target)
                    && super::externals::entry_at(&slots, target).is_none()
                    && (slots.contains_key(&target) || imports.contains_key(&target))
                {
                    batch.skipped.insert(target, "import has no guest body");
                }
            }
        }
    }
    // Code before a loop comes out of it first, or the loop keeps the frame.
    for f in batch.functions.values_mut() {
        super::peel::settle(f);
    }
    // One function whose results cannot be followed is refused; the rest go on.
    batch.tolerant = binding.is_some();
    if binding.is_some() {
        // The export tree omits callers elsewhere in the image.
        calls::clean_results(&mut batch, profile)?;
    }
    if let Some(binding) = binding {
        let methods: BTreeMap<_, _> = binding
            .imports
            .iter()
            .chain(&binding.external_entries)
            .map(|(&target, &method)| (target, method))
            .collect();
        if !methods.is_empty() {
            for f in batch.functions.values_mut() {
                methods::imports(&mut f.body, &methods);
            }
        }
    }
    if let Some(binding) = binding
        && !closed.is_empty()
    {
        closed.check(&image, &discovery, &binding.globals)?;
        let results = batch.extra_registers.iter();
        let results = results.map(|(&id, names)| (id, 1 + names.len())).collect();
        for id in closed.settle(&mut batch.functions, &results)? {
            batch.extra_registers.insert(id, Vec::new());
        }
    }
    if let Some(binding) = binding {
        batch.extents = binding.extents();
    }
    if let Some(survey) = &mut survey {
        batch.tolerant = true;
        let slots = image.pointer_slots(&discovery, entries.iter().copied());
        let named = batch.address_taken.intersection(entries).map(|&id| {
            let table = batch
                .clean
                .as_ref()
                .is_some_and(|c| c.table_targets.contains(&id));
            let why = if table || slots.contains(&id) {
                "known pointer slot"
            } else {
                "possible pointer value in the image"
            };
            (id, why)
        });
        let unknown = calls::results::called_from_unknown_code(&discovery, &image, &batch);
        survey.roots = (unknown.into_iter())
            .map(|id| (id, "called from code that is not decoded"))
            .chain(named)
            .filter(|(id, _)| entries.contains(id))
            .collect();
    }
    crate::tick("export");
    // The functions that a place in a table can lead to. Which type the
    // object has shows only later.
    let mut through = BTreeSet::new();
    let mut gather = |single: &virtuals::Direct| {
        let mut tree = BTreeSet::new();
        let mut work: Vec<_> = entries.iter().copied().collect();
        while let Some(id) = work.pop() {
            if let Some(f) = batch.functions.get(&id)
                && tree.insert(id)
            {
                regions::callees(&f.body, &batch.functions, &mut work);
                // The rules below can turn a call in host form into a plain one.
                if binding.is_some() {
                    work.extend(regions::targets(&f.body));
                }
                if single.is_empty() {
                    continue;
                }
                let places = methods::places(f);
                for (key, &to) in single {
                    let arguments = binding.map_or(0, |b| b.methods[key].arguments);
                    if places.contains(&(key.0, u64::from(arguments * 4))) {
                        through.insert(to);
                        work.push(to);
                    }
                }
            }
        }
        tree
    };
    // Everything the wanted functions call.
    let plain = gather(&virtuals::Direct::new());
    let tree = match single.is_empty() {
        true => plain.clone(),
        false => gather(&single),
    };
    // These come along only if a function here does call them.
    let extra: BTreeSet<u32> = tree.difference(&plain).copied().collect();
    if let Some(survey) = &mut survey {
        for (&id, f) in &batch.functions {
            let mut to = regions::targets(&f.body);
            to.remove(&id);
            survey.calls.entry(id).or_default().extend(to);
        }
    }
    // Check the symbols against the original frame accesses.
    let mut contracts = BTreeMap::new();
    if let Some(table) = &signatures {
        let cleanups = tree
            .iter()
            .filter(|id| table.contracts.contains_key(id))
            .filter_map(|&id| {
                Some((
                    id,
                    calls::return_cleanup(&discovery, id, &lowering, &image, &slots)?,
                ))
            })
            .collect();
        let symbols = Symbols {
            cleanups,
            signatures: Some(Arc::new(table.clone())),
            ..Symbols::default()
        };
        let mut left = tree.clone();
        let graph = loop {
            let mut functions: BTreeMap<_, _> = left
                .iter()
                .map(|id| (*id, batch.functions[id].clone()))
                .collect();
            let linked = calls::linker(&lowering, &batch.host_reasons, &batch.stack_results)
                .with_symbols(symbols.clone())
                .link_named(left.iter().copied(), |id| {
                    let layout = (!batch.stack_results.contains(&id)).then_some(STACK);
                    Ok(functions.remove(&id).map(|f| (f, layout)))
                });
            match linked {
                Ok(graph) => break graph,
                Err((id, e)) => {
                    let why = format!("link at {id:#x}: {e}");
                    if survey.is_none() || !left.remove(&id) {
                        return Err(why);
                    }
                    // Its symbol stays unchecked.
                    batch.failed.insert(id, why);
                }
            }
        };
        contracts = graph.contracts;
    }
    let shared: BTreeSet<u32> = batch.stack_results.clone();
    let blocks: BTreeSet<u32> = batch.frame_blocks.keys().copied().collect();
    let mut passed = Passed::new();
    let mut result_bodies = ir::ResultBodies::default();
    if let Some(binding) = binding {
        // Callers outside the tree still need their registers. Recompute the
        // needs of callers in the tree as frames and call sites change.
        batch.external_readers = batch
            .result_readers
            .iter()
            .filter_map(|(&result, callers)| {
                let caller = callers.iter().find(|id| !tree.contains(*id))?;
                Some((result, *caller))
            })
            .collect();
        batch.functions.retain(|id, _| tree.contains(id));
        let constants = fixed::Fixed::new(&image, &discovery);
        for f in batch.functions.values_mut() {
            machine::plain(f);
            constants.fold(f);
        }
        let directs: methods::Directs = batch
            .functions
            .iter()
            .filter(|(id, _)| !shared.contains(id) && !blocks.contains(id))
            .filter_map(|(&id, f)| {
                let extra = batch.extra_registers.get(&id);
                let mut names = extra.cloned().unwrap_or_default();
                if batch.clean.as_ref().is_some_and(|c| c.wide.contains(&id)) {
                    names
                        .iter_mut()
                        .filter(|n| **n == "edx")
                        .for_each(|n| *n = "");
                }
                Some((id, methods::Direct::new(f, &names)?))
            })
            .collect();
        // Unproven recursive edges still use a checked host contract.
        let cyclic: BTreeSet<_> = batch
            .host_reasons
            .iter()
            .filter(|(_, why)| **why == "recursive call")
            .map(|((from, _), _)| *from)
            .collect();
        let none = methods::Directs::new();
        let rewrite = |batch: &mut calls::Batch, passed: &Passed| {
            for (id, f) in &mut batch.functions {
                let known = if cyclic.contains(id) { &none } else { &directs };
                methods::rewrite(
                    f,
                    &binding.methods,
                    &binding.imports,
                    &binding.held,
                    passed,
                    known,
                );
                shape::unroll(f);
            }
        };
        batch.instructions.clear();
        batch
            .functions
            .values_mut()
            .for_each(|f| methods::clear(&mut f.body));
        // What lies behind an argument shows once the frames are gone. Start
        // again from the original bodies with that knowledge. A function that
        // hands its argument on can follow when its callee takes values.
        let original = (batch.functions.clone(), batch.extra_registers.clone());
        let mixed: BTreeSet<u32> = cyclic
            .iter()
            .filter_map(|id| batch.functions.get(id))
            .flat_map(|f| {
                let mut all = Vec::new();
                regions::callees(&f.body, &batch.functions, &mut all);
                all
            })
            .collect();
        for _ in 0..ROUNDS {
            rewrite(&mut batch, &passed);
            // This round's recovered bodies will be replaced by the originals.
            calls::recover_frames(&mut batch, profile, true, &mut ir::ResultBodies::default())?;
            let typed = |id: u32, name: &str| binding.inputs.contains_key(&(id, name.to_owned()));
            let mut found = passed::find(&batch.functions, typed);
            // Calls in a cycle keep the form of the host.
            for (id, regions) in &mut found {
                // A call through a table hands over the pointer itself.
                regions.retain(|r| {
                    !cyclic.contains(id)
                        && !through.contains(id)
                        && (r.result() || !mixed.contains(id))
                });
            }
            (batch.functions, batch.extra_registers) = original.clone();
            let mut more = false;
            for (id, regions) in found.into_iter().filter(|(_, r)| !r.is_empty()) {
                let known: &mut Vec<_> = passed.entry(id).or_default();
                for region in regions {
                    if known.iter().all(|r| r.argument != region.argument)
                        && passed::fit(known, &region)
                    {
                        known.push(region);
                        more = true;
                    }
                }
            }
            for (id, regions) in &passed {
                let names = batch.extra_registers.entry(*id).or_default();
                methods::pass_values(batch.functions.get_mut(id).unwrap(), names, regions);
            }
            if !more {
                break;
            }
        }
        rewrite(&mut batch, &passed);
        // Shows which registers come back unchanged. The one below uses it.
        calls::recover_frames(&mut batch, profile, true, &mut result_bodies)?;
    }
    calls::recover_frames(&mut batch, profile, true, &mut result_bodies)?;
    drop(result_bodies);
    let mut singles = singles::Singles::new();
    if binding.is_some() {
        let calls::Batch {
            functions,
            extra_registers,
            failed,
            outside,
            address_taken,
            ..
        } = &mut batch;
        singles = singles::settle(functions, extra_registers, |id| {
            let fixed = shared.contains(&id) || blocks.contains(&id) || failed.contains_key(&id);
            match declared(&id) {
                _ if fixed => None,
                Some(Some(Scalar::Float)) => Some(true),
                None => (!outside.contains(&id) && !address_taken.contains(&id)).then_some(false),
                Some(_) => None,
            }
        });
    }
    // The original returns one through a pointer that its caller passes, and
    // hands that pointer back. The code shows both.
    let record = |id: &u32| {
        let contract = signatures.as_ref().and_then(|t| t.contracts.get(id));
        binding.is_some() && contract.is_some_and(|c| matches!(c.result, Shape::Record(_)))
    };
    // The bits that finished functions read of their inputs.
    let mut reads = BTreeMap::<u32, Vec<u64>>::new();

    let mut order = regions::callee_first(&batch.functions);
    order.retain(|id| tree.contains(id));
    crate::tick("done");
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
    let flags = |id| {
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
                (reader("edx").is_some()
                    || profile.target.result == super::profile::ResultRegisters::EaxEdx)
                    && extra
                        .iter()
                        .copied()
                        .filter(|n| !n.starts_with("out_"))
                        .eq(["edx"])
            }
        };
        let fits = |name: &str| name.starts_with("out_") || double && name == "edx";
        let mut unsupported = BTreeMap::<_, Vec<_>>::new();
        if wide.is_none() {
            for &name in extra.iter().filter(|name| !fits(name)) {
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
        Ok(flags)
    };
    let checks: BTreeMap<_, _> = order.iter().map(|&id| (id, flags(id))).collect();
    let mut keep: BTreeMap<_, _> = checks
        .iter()
        .filter_map(|(&id, result)| Some((id, result.as_ref().ok()?.clone())))
        .collect();
    let mut available = tree.clone();
    // What each finished function does behind its inputs, and the locals that
    // some pass to one.
    let mut callees = BTreeMap::<u32, locals::Callee>::new();
    let mut passed_locals = BTreeMap::<u32, Vec<locals::Local>>::new();
    let mut taken = 0;
    for id in order {
        let mut f = batch.functions[&id].clone();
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
            if declared(&id).is_none()
                && known.is_none()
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
                machine::settle(&mut f, &read_of(returns.flatten(), extra), &reads);
            }
            if let Some(why) = obstacle(&f, &available, &export.refused, binding.is_some()) {
                return Err(why);
            }
            if batch.unproven_integer_pairs.contains(&id) && extra.contains(&"edx") {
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
                frames::shorten_returns(&mut f.body, &keep[&id]);
                let mut lost = None;
                calls_read(&f, &mut |callee, index| {
                    if keep
                        .get(&callee)
                        .is_some_and(|k| !k.get(index).copied().unwrap_or(false))
                    {
                        lost = Some(callee);
                    }
                });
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
                let own: Vec<_> = extra
                    .iter()
                    .copied()
                    .zip(&keep[&id][1..])
                    .filter_map(|(name, &kept)| (kept && !name.starts_with("out_")).then_some(name))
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
        let mut linker = ir::Linker::default();
        if binding.is_some() {
            linker.keep_nesting();
        }
        let (graph, refused) = linker
            .link_clean(&done, binding.is_none())
            .map_err(|(id, error)| format!("link at {id:#x}: {error}"))?;
        for (id, why) in refused {
            done.remove(&id);
            faces.remove(&id);
            export.outside.remove(&id);
            export.refused.insert(id, why);
        }
        graph
    };
    for (&id, f) in &graph.functions {
        if f.source.contains(&format!("{:#x}", methods::CLOBBERED)) {
            let why = "reads a register that a call left undefined";
            export.refused.insert(id, why.into());
        }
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
    if binding.is_some() {
        // Every function in its lifted form, one to a line, also those that
        // are refused: the programs that build owner tables read what the
        // code does with each pointer from this.
        let entries: Vec<_> = batch.functions.iter().collect();
        let linked = &graph.functions;
        let refused = &export.refused;
        let parts = workers::chunks(&entries, workers::count(), |chunk| {
            let mut text = String::new();
            let mut diagnostics = Vec::new();
            for &(&id, f) in chunk {
                let source = match linked.get(&id) {
                    Some(f) if !refused.contains_key(&id) => Some(f.source.clone()),
                    _ => alone(id, f, |message| diagnostics.push(message)),
                };
                if let Some(Ok(mut f)) = source.map(|s| syn::parse_str::<syn::ItemFn>(&s)) {
                    prepare::memory(&mut f);
                    text.push_str(&flow::text(&emit::concrete(f)));
                    text.push('\n');
                }
            }
            (text, diagnostics)
        });
        let all = parts
            .into_iter()
            .map(|(text, diagnostics)| {
                for message in diagnostics {
                    eprintln!("{message}");
                }
                text
            })
            .collect();
        export.extra.push(("lifted-all.txt".into(), all));
        crate::tick("group-sources");
    }
    if let Some(binding) = binding {
        let sources = graph.functions.iter().filter(|(id, _)| {
            let why = export.refused.get(id);
            why.is_none_or(|w| w.starts_with("reads a register"))
        });
        let sources = sources
            .map(|(&id, f)| (id, (f.symbol.as_str(), f.source.as_str())))
            .collect();
        let mut results: BTreeMap<u32, String> = (done.keys())
            .filter_map(|id| Some((*id, declared(id)??)))
            .filter(|(_, result)| matches!(result, Scalar::Integer { bits: ..=32, .. }))
            .map(|(id, result)| (id, result.rust()))
            .collect();
        results.extend(singles.keys().map(|&id| (id, Scalar::Float.rust())));
        let edx_eax = batch
            .extra_registers
            .iter()
            .filter(|(id, extra)| {
                extra.as_slice() == ["edx"]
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
            homes: &homes,
            program: names,
            results: &results,
            edx_eax: &edx_eax,
            locals: &passed_locals,
            extra: &extra,
        };
        crate::tick("group");
        let mut written = Export::default();
        let grouped = group::group(binding, &closed, &sources, &around, &mut written);
        crate::tick("after-group");
        for f in &written.functions {
            export.refused.remove(&f.entry);
        }
        export.functions.extend(written.functions);
        export.extra.extend(written.extra);
        export.refused.extend(written.refused);
        export.refused_types.extend(written.refused_types);
        missing(&mut export.refused, entries, &batch);
        grouped?;
        // What nobody asked for and nothing here calls is no loss.
        let mentioned: BTreeSet<u32> = (export.refused.values())
            .flat_map(|why| group::words(why))
            .filter_map(|word| u32::from_str_radix(word, 16).ok())
            .collect();
        export.refused.retain(|id, _| {
            !extra.contains(id) || entries.contains(id) || mentioned.contains(id)
        });
        if binding.all {
            let clean: BTreeSet<u32> = export.functions.iter().map(|f| f.entry).collect();
            let mut wanted = BTreeMap::new();
            for &id in entries.iter().chain(export.refused.keys()) {
                if clean.contains(&id) {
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
                    .and_then(|f| alone(id, f, |message| eprintln!("{message}")));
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
        batch.skipped.get(id).map(|why| {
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
                    Value::Literal(_, id) if !ir::reserved_arity(arguments.len()) => {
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
