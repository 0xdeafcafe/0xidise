//! Calls through a declared virtual method. The host form of a call carries
//! every register and leaves its arguments on the guest stack. A declared
//! method needs only its object, its arguments and its result.
use super::lift::INPUTS;
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};
use std::collections::BTreeMap;

/// Position of the stack pointer among the inputs and call arguments.
const STACK: usize = 4;

/// A method becomes accesses at `object + BASE + slot * 16`: one write per
/// argument, then a read of the result. No guest object reaches this far.
pub const BASE: u32 = 0xf000_0000;
/// Stands for a register that the callee leaves undefined.
pub const CLOBBERED: u32 = 0xc10b_be5d;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Method {
    pub owner: String,
    pub name: String,
    /// Words of stack arguments, which the callee removes.
    pub arguments: u32,
    /// The owner it returns a pointer to, a scalar, or nothing.
    pub result: Option<String>,
}

/// Byte offset in the table of functions to its method.
pub type Methods = BTreeMap<u32, Method>;

/// Columns `owner slot name arguments result`. An empty result means none.
pub fn from_tsv(text: &str) -> Result<Methods, String> {
    let mut out = Methods::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = || format!("methods.tsv line {}: {line:?}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [owner, slot, name, arguments, result, ..] = f[..] else {
            return Err(bad());
        };
        let slot: u32 = slot.parse().map_err(|_| bad())?;
        let method = Method {
            owner: owner.into(),
            name: name.into(),
            arguments: arguments.parse().map_err(|_| bad())?,
            result: (!result.is_empty()).then(|| result.into()),
        };
        if slot > 0x1000 || method.arguments > 15 || out.insert(slot, method).is_some() {
            return Err(bad());
        }
    }
    Ok(out)
}

/// The definition behind each slot, enough to see through added constants.
fn root(defs: &BTreeMap<usize, Op>, v: Value) -> (Value, u32) {
    let (mut v, mut offset) = (v, 0u32);
    while let Value::Slot(i) = v {
        let (next, by) = match defs.get(&i) {
            Some(Op::Binary(Binary::Add, x, Value::Literal(_, n))) => (*x, *n as u32),
            Some(Op::Binary(Binary::Sub, x, Value::Literal(_, n))) => {
                (*x, (*n as u32).wrapping_neg())
            }
            _ => break,
        };
        (v, offset) = (next, offset.wrapping_add(by));
    }
    (v, offset)
}

/// Stack arguments, counted from one, that a function only writes through.
pub(super) type Outs = BTreeMap<u32, Vec<u32>>;

const NAMES: [&str; 4] = ["out_1", "out_2", "out_3", "out_4"];

/// The value last pushed at an offset from the stack pointer of a call.
fn pushed(defs: &BTreeMap<usize, Op>, ops: &[Op], stack: Value, offset: u32) -> Option<Value> {
    let (base, at) = root(defs, stack);
    // A store in between could only change a word it names.
    ops.iter().rev().find_map(|op| match *op {
        Op::Store { address, value } if root(defs, address) == (base, at.wrapping_add(offset)) => {
            Some(value)
        }
        _ => None,
    })
}

/// What a function reads and returns, for calls that could name it directly.
pub(super) struct Direct {
    /// Inputs after the eight registers: the vector lane, if it is read.
    lanes: Vec<Option<usize>>,
    /// Names of the results after EAX. A helper really returns EDX, so its
    /// name for that is left blank.
    results: Vec<&'static str>,
}

pub(super) type Directs = BTreeMap<u32, Direct>;

impl Direct {
    /// Nothing if it reads more than registers and vector lanes.
    pub(super) fn new(f: &Function, results: &[&'static str]) -> Option<Self> {
        let uses = ir::checked_inputs(f, super::STACK).ok()?;
        let mut lanes = Vec::new();
        for ((name, _), uses) in f.inputs.iter().zip(uses).skip(INPUTS.len()) {
            let lane = lane(name);
            if uses != 0 && lane.is_none() {
                return None;
            }
            lanes.push(lane.filter(|_| uses != 0));
        }
        Some(Self {
            lanes,
            results: results.to_vec(),
        })
    }
}

/// Position of `xmmR_L` among the lanes.
fn lane(name: &str) -> Option<usize> {
    let (reg, lane) = name.strip_prefix("xmm")?.split_once('_')?;
    Some(reg.parse::<usize>().ok()? * 4 + lane.parse::<usize>().ok()?)
}

/// The host form lists its lanes after fourteen words and a mask of those
/// that hold a value.
const LANES: usize = 15;

/// A result of the direct call by position, or a value from before it.
type Returned = Vec<Result<usize, Value>>;

/// Arguments of the direct call, and what each result of the host form is.
fn direct(callee: &Direct, args: &[Value], count: usize) -> Option<(Vec<Value>, Returned)> {
    // Calls with x87 values stay with the host.
    let wide = args.len() == LANES + 32;
    if !wide && args.len() > 12 && args.len() != 14 {
        return None;
    }
    if let Some(Value::Literal(_, flags)) = args.get(12)
        && flags & 0xffff != 0
    {
        return None;
    }
    let given = |n: usize| {
        let Value::Literal(_, present) = *args.get(LANES - 1)? else {
            return None;
        };
        (present >> n & 1 != 0).then(|| args[LANES + n])
    };
    let mut out = args[..INPUTS.len()].to_vec();
    for lane in &callee.lanes {
        out.push(match *lane {
            // Often only passed through, to be returned unchanged.
            Some(n) => given(n).unwrap_or(CLOBBERED.into()),
            None => 0u32.into(),
        });
    }
    let place = |name: &str| callee.results.iter().position(|r| *r == name);
    let saved = |name: &str| {
        INPUTS
            .iter()
            .position(|n| *n == name)
            .filter(|r| *r != 1 && *r != 2)
    };
    let mut results = vec![Ok(0), Err(CLOBBERED.into()), Err(CLOBBERED.into())];
    for name in ["ebx", "ebp", "esi", "edi"] {
        results.push(match (place(name), saved(name)) {
            (Some(n), _) => Ok(n + 1),
            (None, Some(r)) => Err(args[r]),
            (None, None) => Err(CLOBBERED.into()),
        });
    }
    for n in 0..count.checked_sub(results.len())? {
        let name = format!("xmm{}_{}", n / 4, n % 4);
        results.push(match place(&name) {
            Some(n) => Ok(n + 1),
            None => Err(given(n).unwrap_or(CLOBBERED.into())),
        });
    }
    Some((out, results))
}

type Linked<'a> = (u32, Vec<Value>, Returned, usize, &'a Block);

/// A call of a known function: its arguments, what each result the caller
/// sees now is, and how many the callee returns.
fn linked<'a>(exit: &'a Exit, map: &dyn Fn(Value) -> Value, known: &Directs) -> Option<Linked<'a>> {
    let (target, arguments, count, next) = match exit {
        Exit::Call {
            target,
            arguments,
            next,
        } => (target, arguments, 1, next),
        Exit::CallMany {
            target,
            arguments,
            results,
            next,
        } => (target, arguments, results.len(), next),
        _ => return None,
    };
    let Value::Literal(_, id) = *target else {
        return None;
    };
    let callee = known.get(&(id as u32))?;
    let arguments: Vec<_> = arguments.iter().map(|&v| map(v)).collect();
    if ir::reserved_arity(arguments.len()) {
        let (arguments, results) = direct(callee, &arguments, count)?;
        let count = 1 + callee.results.len();
        return Some((id as u32, arguments, results, count, next));
    }
    // A callee need not keep ECX and EDX. If the caller does read one, the
    // marker stays in its body and refuses it.
    let results = (0..count).map(|n| {
        let name = n.checked_sub(1).and_then(|n| callee.results.get(n));
        match name {
            Some(&("ecx" | "edx")) => Err(CLOBBERED.into()),
            _ => Ok(n),
        }
    });
    Some((id as u32, arguments, results.collect(), count, next))
}

struct Rewrite<'a> {
    methods: &'a Methods,
    outs: &'a Outs,
    directs: &'a Directs,
    found: usize,
}

fn copy(
    mut from: &Block,
    mut env: Vec<Value>,
    mut next: usize,
    mut defs: BTreeMap<usize, Op>,
    all_ops: &[Op],
    to: &mut Rewrite<'_>,
) -> Block {
    let methods = to.methods;
    let mut out = Block::returning(0u32.into());
    loop {
        let map = |env: &[Value], v: Value| match v {
            Value::Slot(i) => env[i],
            v => v,
        };
        for op in &from.ops {
            let mut op = *op;
            op.map_values(&mut |v| map(&env, v));
            if op.produces_value() {
                env.push(Value::Slot(next));
                defs.insert(next, op);
                next += 1;
            }
            out.ops.push(op);
        }
        let call = match &from.exit {
            Exit::CallMany {
                target,
                arguments,
                results,
                next: after,
            } if ir::reserved_arity(arguments.len()) => {
                let args: Vec<_> = arguments.iter().map(|&v| map(&env, v)).collect();
                method(&defs, &out.ops, map(&env, *target), &args, methods)
                    .map(|m| (m, args, results, after))
            }
            _ => None,
        };
        let Some(((slot, words, result), args, results, after)) = call else {
            break;
        };
        to.found += 1;
        // eax ecx edx ebx ebp esi edi, then vector lanes.
        let mut returned = vec![Value::from(CLOBBERED); results.len()];
        let mut emit = |op: Op, out: &mut Block| {
            out.ops.push(op);
            if op.produces_value() {
                defs.insert(next, op);
                next += 1;
            }
            Value::Slot(next.wrapping_sub(1))
        };
        let at = |n: u32| Value::from(BASE + slot * 16 + n);
        for (n, word) in words.into_iter().enumerate() {
            let address = emit(Op::Binary(Binary::Add, args[1], at(n as u32)), &mut out);
            emit(
                Op::Store {
                    address,
                    value: word,
                },
                &mut out,
            );
        }
        if result {
            let address = emit(Op::Binary(Binary::Add, args[1], at(15)), &mut out);
            returned[0] = emit(
                Op::Load {
                    address,
                    ty: Type::U32,
                },
                &mut out,
            );
        }
        for (name, to) in ["ebx", "ebp", "esi", "edi"].iter().zip(3..) {
            let from = INPUTS.iter().position(|n| n == name).unwrap();
            if let Some(slot) = returned.get_mut(to) {
                *slot = args[from];
            }
        }
        env.extend(returned);
        from = after;
    }
    let map = |v: Value| match v {
        Value::Slot(i) => env[i],
        v => v,
    };
    if let Some((id, arguments, results, count, after)) = linked(&from.exit, &map, to.directs) {
        let mut pointers = Vec::new();
        for &n in to.outs.get(&id).into_iter().flatten() {
            // The word is still where the caller pushed it.
            out.ops
                .push(Op::Binary(Binary::Add, arguments[STACK], (4 * n).into()));
            out.ops.push(Op::Load {
                address: Value::Slot(next),
                ty: Type::U32,
            });
            pointers.push(Value::Slot(next + 1));
            next += 2;
        }
        let mut inner = env.clone();
        inner.extend(results.into_iter().map(|r| match r {
            Ok(n) => Value::Slot(next + n),
            Err(v) => v,
        }));
        let first = next + count;
        let seen = [all_ops, &out.ops].concat();
        let mut after = Box::new(copy(after, inner, first + pointers.len(), defs, &seen, to));
        let stores = pointers.iter().enumerate().map(|(n, &address)| Op::Store {
            address,
            value: Value::Slot(first + n),
        });
        after.ops.splice(..0, stores);
        let (target, count) = (id.into(), count + pointers.len());
        out.exit = if count == 1 {
            Exit::Call {
                target,
                arguments,
                next: after,
            }
        } else {
            Exit::CallMany {
                target,
                arguments,
                results: vec![Type::U32; count],
                next: after,
            }
        };
        return out;
    }
    let mut part = |b: &Block, extra: usize| {
        let mut inner = env.clone();
        inner.extend((next..next + extra).map(Value::Slot));
        let seen = [all_ops, &out.ops].concat();
        Box::new(copy(b, inner, next + extra, defs.clone(), &seen, to))
    };
    let all = |v: &[Value]| v.iter().map(|&v| map(v)).collect::<Vec<_>>();
    out.exit = match &from.exit {
        Exit::Join {
            condition,
            yes,
            no,
            next: after,
        } => Exit::Join {
            condition: map(*condition),
            yes: part(yes, 0),
            no: part(no, 0),
            next: part(after, from.exit.child_slots()),
        },
        Exit::Branch { condition, yes, no } => Exit::Branch {
            condition: map(*condition),
            yes: part(yes, 0),
            no: part(no, 0),
        },
        Exit::Loop { initial, body } => Exit::Loop {
            initial: all(initial),
            body: part(body, initial.len()),
        },
        Exit::Call {
            target,
            arguments,
            next: after,
        } => Exit::Call {
            target: map(*target),
            arguments: all(arguments),
            next: part(after, 1),
        },
        Exit::CallMany {
            target,
            arguments,
            results,
            next: after,
        } => Exit::CallMany {
            target: map(*target),
            arguments: all(arguments),
            results: results.clone(),
            next: part(after, results.len()),
        },
        Exit::Yield(v) => Exit::Yield(all(v)),
        Exit::Continue(v) => Exit::Continue(all(v)),
        Exit::Return(v) => Exit::Return(map(*v)),
        Exit::ReturnMany { values, pointer } => Exit::ReturnMany {
            values: all(values),
            pointer: pointer.map(map),
        },
        Exit::TailCall {
            target,
            arguments,
            pointer,
        } => Exit::TailCall {
            target: map(*target),
            arguments: all(arguments),
            pointer: pointer.map(map),
        },
        Exit::ReturnWithStack { value, pointer } => Exit::ReturnWithStack {
            value: map(*value),
            pointer: map(*pointer),
        },
    };
    out
}

/// The slot, the argument words and whether there is a result, if this is
/// `[[ecx] + slot]` with as much cleanup as the declaration has arguments.
fn method(
    defs: &BTreeMap<usize, Op>,
    ops: &[Op],
    target: Value,
    args: &[Value],
    methods: &Methods,
) -> Option<(u32, Vec<Value>, bool)> {
    let load = |v: Value| match v {
        Value::Slot(i) => match defs.get(&i) {
            Some(Op::Load {
                address,
                ty: Type::U32,
            }) => Some(*address),
            _ => None,
        },
        Value::Literal(..) => None,
    };
    let (table, slot) = root(defs, load(target)?);
    if load(table)? != args[1] {
        return None;
    }
    let declared = methods.get(&slot)?;
    let Some(&Value::Literal(_, cleanup)) = args.get(9) else {
        return None;
    };
    if cleanup != u64::from(declared.arguments * 4) {
        return None;
    }
    // The return address is at the stack pointer, the arguments above it.
    let words = (1..=declared.arguments)
        .map(|n| pushed(defs, ops, args[STACK], n * 4))
        .collect::<Option<_>>()?;
    Some((slot, words, declared.result.is_some()))
}

/// Rewrite every declared method call and every host call of a function in
/// `directs`, and store what callees now return where their pointer argument
/// said. Returns the number of method calls.
pub(super) fn rewrite(
    f: &mut Function,
    methods: &Methods,
    outs: &Outs,
    directs: &Directs,
) -> usize {
    let mut to = Rewrite {
        methods,
        outs,
        directs,
        found: 0,
    };
    let count = f.inputs.len();
    let env = (0..count).map(Value::Slot).collect();
    let body = copy(&f.body, env, count, BTreeMap::new(), &[], &mut to);
    f.body = body;
    to.found
}

/// Find the inputs that are only written through, one word each, and written
/// before every return.
/// Gives the types that a join arm yields.
fn only_written(
    b: &Block,
    mut written: Vec<usize>,
    types: &mut Vec<Type>,
    bad: &mut Vec<usize>,
) -> Vec<Type> {
    let count = types.len();
    let mut use_of = |v: Value| {
        if let Value::Slot(i) = v {
            bad.push(i);
        }
    };
    for op in &b.ops {
        if let Op::Store {
            address: Value::Slot(i),
            value,
        } = *op
        {
            let word = match value {
                Value::Literal(ty, _) => ty == Type::U32,
                Value::Slot(v) => types.get(v) == Some(&Type::U32),
            };
            if word {
                written.push(i);
            } else {
                use_of(Value::Slot(i));
            }
            use_of(value);
        } else if !matches!(op, Op::Binary(Binary::Xor | Binary::Sub, x, y) if x == y) {
            let mut op = *op;
            op.map_values(&mut |v| {
                use_of(v);
                v
            });
        }
        if let Ok(Some(ty)) = ir::infer(*op, types) {
            types.push(ty);
        }
    }
    let returns = match &b.exit {
        Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
            use_of(*value);
            true
        }
        Exit::ReturnMany { values, .. } => {
            values.iter().for_each(|&v| use_of(v));
            true
        }
        Exit::Yield(v) | Exit::Continue(v) | Exit::Loop { initial: v, .. } => {
            v.iter().for_each(|&v| use_of(v));
            false
        }
        Exit::Call { arguments, .. } | Exit::CallMany { arguments, .. } => {
            arguments.iter().for_each(|&v| use_of(v));
            false
        }
        Exit::TailCall { .. } => {
            bad.extend(0..count);
            false
        }
        Exit::Join { .. } | Exit::Branch { .. } => false,
    };
    if returns {
        bad.extend((0..count).filter(|k| !written.contains(k)));
    }
    let of = |types: &[Type], v: &Value| match *v {
        Value::Literal(ty, _) => ty,
        Value::Slot(i) => types[i],
    };
    let yielded = |types: &[Type], v: &[Value]| v.iter().map(|v| of(types, v)).collect::<Vec<_>>();
    let mut go = |types: &mut Vec<Type>, b: &Block, extra: &[Type]| {
        let inner = types.len();
        types.extend(extra);
        let out = only_written(b, written.clone(), types, bad);
        types.truncate(inner);
        out
    };
    let out = match &b.exit {
        Exit::Join { yes, no, next, .. } => {
            let joined = go(types, yes, &[]);
            go(types, no, &[]);
            go(types, next, &joined)
        }
        Exit::Branch { yes, no, .. } => {
            go(types, yes, &[]);
            go(types, no, &[])
        }
        Exit::Loop { initial, body } => {
            let extra = yielded(types, initial);
            go(types, body, &extra)
        }
        Exit::Call { next, .. } => go(types, next, &[Type::U32]),
        Exit::CallMany { next, results, .. } => go(types, next, results),
        Exit::Yield(v) => yielded(types, v),
        _ => Vec::new(),
    };
    types.truncate(count);
    out
}

/// Far below any frame, so the frame pass keeps it apart from everything.
fn hidden(k: u32) -> u32 {
    0x8000 + 4 * k
}

fn return_outs(b: &mut Block, mut next: usize, cells: &[usize]) {
    next += b.ops.iter().filter(|op| op.produces_value()).count();
    let extra = b.exit.child_slots();
    let (values, pointer) = match &mut b.exit {
        Exit::Join {
            yes,
            no,
            next: after,
            ..
        } => {
            return_outs(yes, next, cells);
            return_outs(no, next, cells);
            return return_outs(after, next + extra, cells);
        }
        Exit::Branch { yes, no, .. } => {
            return_outs(yes, next, cells);
            return return_outs(no, next, cells);
        }
        Exit::Loop { body, .. } => return return_outs(body, next + extra, cells),
        Exit::Call { next: after, .. } | Exit::CallMany { next: after, .. } => {
            return return_outs(after, next + extra, cells);
        }
        Exit::ReturnMany { values, pointer } => (std::mem::take(values), *pointer),
        Exit::ReturnWithStack { value, pointer } => (vec![*value], Some(*pointer)),
        Exit::Return(value) => (vec![*value], None),
        _ => return,
    };
    let mut values = values;
    for &cell in cells {
        b.ops.push(Op::Load {
            address: Value::Slot(cell),
            ty: Type::U32,
        });
        values.push(Value::Slot(next));
        next += 1;
    }
    b.exit = Exit::ReturnMany { values, pointer };
}

/// `x ^ x` clears a register whatever it held, so it is no use of `x`.
pub(super) fn clear(b: &mut Block) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        for op in &mut b.ops {
            if let Op::Binary(Binary::Xor, x @ Value::Slot(_), y) = op
                && x == y
            {
                (*x, *y) = (0u32.into(), 0u32.into());
            }
        }
        match &mut b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&mut **yes, no, next]),
            Exit::Branch { yes, no, .. } => work.extend([&mut **yes, no]),
            Exit::Loop { body, .. } => work.push(body),
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
}

/// Find the stack arguments that a function only writes through. This needs
/// a body whose frame was recovered.
pub(super) fn outputs(f: &Function) -> Vec<u32> {
    let mut types: Vec<_> = f.inputs.iter().map(|(_, ty)| *ty).collect();
    let mut bad = Vec::new();
    only_written(&f.body, Vec::new(), &mut types, &mut bad);
    let names = f
        .inputs
        .iter()
        .enumerate()
        .filter(|(k, _)| !bad.contains(k));
    let found: Vec<_> = names
        .filter_map(|(_, (name, _))| name.strip_prefix("arg_")?.parse().ok())
        .collect();
    if found.len() > NAMES.len() {
        return Vec::new();
    }
    found
}

/// Return what the function writes through these arguments. It gets hidden
/// words to write to, which the frame pass then removes. Callers need
/// [rewrite] with the same arguments.
pub(super) fn return_outputs(f: &mut Function, names: &mut Vec<&'static str>, found: &[u32]) {
    let count = f.inputs.len();
    let env = (0..count).map(Value::Slot).collect();
    let cells: Vec<_> = (0..found.len()).map(|n| count + 2 * n).collect();
    super::frames::renumber(&mut f.body, env, count + 2 * found.len(), &BTreeMap::new());
    let stack = Value::Slot(STACK);
    let first = found.iter().enumerate().flat_map(|(n, &at)| {
        [
            Op::Binary(Binary::Sub, stack, hidden(n as u32).into()),
            Op::Binary(Binary::Add, stack, (4 * at).into()),
            Op::Store {
                address: Value::Slot(cells[n] + 1),
                value: Value::Slot(cells[n]),
            },
        ]
    });
    f.body.ops.splice(..0, first);
    return_outs(&mut f.body, count, &cells);
    names.extend(&NAMES[..found.len()]);
}
