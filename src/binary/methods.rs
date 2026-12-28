//! Calls through a declared virtual method. The host form of a call carries
//! every register and leaves its arguments on the guest stack. A declared
//! method needs only its object, its arguments and its result.
pub mod held;
pub(super) mod passed;

use super::lift::INPUTS;
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};
use held::Held;
use passed::{Passed, Region, SPAN};
use std::collections::{BTreeMap, BTreeSet};

/// Position of the stack pointer among the inputs and call arguments.
pub(super) const STACK: usize = 4;

/// A method becomes accesses at `object + BASE + slot * 16`: one write per
/// argument, then a read of the result. A method that takes nothing has the
/// read in any case, or no trace of the call would be left. No guest object
/// reaches this far.
pub const BASE: u32 = 0xf000_0000;
/// Stands for a register that the callee leaves undefined.
pub const CLOBBERED: u32 = 0xc10b_be5d;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Method {
    pub owner: String,
    pub name: String,
    /// Words of stack arguments, which the callee removes.
    pub arguments: u32,
    /// The owner it returns a pointer to, a scalar, or nothing.
    pub result: Option<String>,
    /// Declared name and handle type of each argument, if any are.
    pub parameters: Vec<(String, String)>,
}

/// Whether generated code can call something this.
pub(super) fn is_name(name: &str) -> bool {
    syn::parse_str::<syn::Ident>(name).is_ok()
}

/// Byte offset in the table of functions to its method, for one owner.
pub type Methods = BTreeMap<u32, Method>;

/// The methods of every owner, by place in the table and then owner. Two
/// owners can each have a method in the same place.
pub type Declared = BTreeMap<(u32, String), Method>;

/// What a call through a place of a table can be, if anything declared there
/// takes that many bytes of arguments: the argument words and whether
/// something comes back.
pub(super) trait Places {
    fn place(&self, slot: u32, cleanup: u64) -> Option<(u32, bool)>;
}

impl Places for Methods {
    fn place(&self, slot: u32, cleanup: u64) -> Option<(u32, bool)> {
        let m = self.get(&slot)?;
        (cleanup == u64::from(m.arguments * 4)).then_some((m.arguments, m.result.is_some()))
    }
}

impl Places for Declared {
    fn place(&self, slot: u32, cleanup: u64) -> Option<(u32, bool)> {
        let here = self.range((slot, String::new())..(slot + 1, String::new()));
        let mut same = here.map(|(_, m)| m).filter(|m| cleanup == u64::from(m.arguments * 4));
        let first = same.next()?;
        // The read of a result that one owner does not have is never used.
        let result = first.result.is_some() || same.any(|m| m.result.is_some());
        Some((first.arguments, result))
    }
}

/// Columns `owner slot name arguments result parameters`. An empty result means
/// none. The last is optional and lists `name: Type` for every argument.
pub fn from_tsv(text: &str) -> Result<Declared, String> {
    let mut out = Declared::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = || format!("methods.tsv line {}: {line:?}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [owner, slot, name, arguments, result, ref rest @ ..] = f[..] else {
            return Err(bad());
        };
        let slot: u32 = slot.parse().map_err(|_| bad())?;
        let parameters = rest.first().copied().unwrap_or_default();
        let parameters = parameters.split(',').filter(|p| !p.trim().is_empty());
        let parameters = parameters.map(|p| {
            let (name, ty) = p.split_once(':')?;
            Some((name.trim().into(), ty.trim().into()))
        });
        let method = Method {
            owner: owner.into(),
            name: name.into(),
            arguments: arguments.parse().map_err(|_| bad())?,
            result: (!result.is_empty()).then(|| result.into()),
            parameters: parameters.collect::<Option<_>>().ok_or_else(bad)?,
        };
        if slot > 0x1000
            || method.arguments > 15
            || !matches!(method.parameters.len() as u32, n if n == 0 || n == method.arguments)
            || out.insert((slot, method.owner.clone()), method).is_some()
        {
            return Err(bad());
        }
    }
    Ok(out)
}

/// The definition behind each slot, enough to see through added constants.
pub(super) fn root(defs: &BTreeMap<usize, Op>, v: Value) -> (Value, u32) {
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

/// Names for the words that come back.
const NAMES: [&str; 16] = [
    "out_1", "out_2", "out_3", "out_4", "out_5", "out_6", "out_7", "out_8", "out_9", "out_10",
    "out_11", "out_12", "out_13", "out_14", "out_15", "out_16",
];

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

/// What the host form of a call returns: eax ecx edx ebx ebp esi edi, then
/// vector lanes. A callee keeps the saved registers and nothing else.
fn returned(arguments: &[Value], count: usize) -> Vec<Value> {
    let mut out = vec![Value::from(CLOBBERED); count];
    for (name, to) in ["ebx", "ebp", "esi", "edi"].iter().zip(3..) {
        let from = INPUTS.iter().position(|n| n == name).unwrap();
        if let Some(slot) = out.get_mut(to) {
            *slot = arguments[from];
        }
    }
    out
}

struct Rewrite<'a> {
    /// Calls through fields and tables that hold functions.
    hits: &'a [held::Hit],
    methods: &'a Declared,
    imports: &'a BTreeMap<u32, u32>,
    passed: &'a Passed,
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
    let (methods, hits) = (to.methods, to.hits);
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
        if let Exit::CallMany {
            target,
            arguments,
            results,
            next: after,
        } = &from.exit
            && let Some(hit) = held::hit(*target, hits)
        {
            to.found += 1;
            let args: Vec<_> = arguments.iter().map(|&v| map(&env, v)).collect();
            let mut emit = |op: Op| {
                out.ops.push(op);
                if op.produces_value() {
                    defs.insert(next, op);
                    next += 1;
                }
                Value::Slot(next.wrapping_sub(1))
            };
            let result = hit.write(&|v| map(&env, v), &mut emit);
            let mut returned = returned(&args, results.len());
            if let (Some(result), Some(first)) = (result, returned.first_mut()) {
                *first = result;
            }
            env.extend(returned);
            from = after;
            continue;
        }
        let call = match &from.exit {
            Exit::CallMany {
                target,
                arguments,
                results,
                next: after,
            } if ir::reserved_arity(arguments.len()) => {
                let args: Vec<_> = arguments.iter().map(|&v| map(&env, v)).collect();
                let target = map(&env, *target);
                let found = method(&defs, &out.ops, target, &args, methods)
                    .map(|m| (m, args[1], false))
                    .or_else(|| {
                        // An import whose address a register holds.
                        let (method, words) =
                            import(&defs, &out.ops, target, &args, methods, to.imports)?;
                        Some(((method, words, true), IMPORTS.into(), true))
                    });
                found.map(|(m, object, made)| (m, args, results, after, object, made))
            }
            _ => None,
        };
        let Some(((slot, words, result), args, results, after, object, made)) = call else {
            break;
        };
        to.found += 1;
        let mut returned = returned(&args, results.len());
        let mut emit = |op: Op, out: &mut Block| {
            out.ops.push(op);
            if op.produces_value() {
                defs.insert(next, op);
                next += 1;
            }
            Value::Slot(next.wrapping_sub(1))
        };
        let stride = if made { IMPORT_STRIDE } else { 16 };
        let at = |n: u32| Value::from(BASE + slot * stride + n);
        let bare = words.is_empty();
        for (n, word) in words.into_iter().enumerate() {
            let address = emit(Op::Binary(Binary::Add, object, at(n as u32)), &mut out);
            emit(
                Op::Store {
                    address,
                    value: word,
                },
                &mut out,
            );
        }
        if made {
            let address = emit(Op::Binary(Binary::Add, object, at(IMPORT_CALL)), &mut out);
            emit(
                Op::Store {
                    address,
                    value: 0u32.into(),
                },
                &mut out,
            );
        }
        if result || bare {
            let word = if made { IMPORT_RESULT } else { 15 };
            let address = emit(Op::Binary(Binary::Add, object, at(word)), &mut out);
            let value = emit(
                Op::Load {
                    address,
                    ty: Type::U32,
                },
                &mut out,
            );
            if result {
                returned[0] = value;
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
        let mut arguments = arguments;
        let (mut pointers, stack) = (Vec::new(), arguments[STACK]);
        for region in to.passed.get(&id).into_iter().flatten() {
            // The word is still where the caller pushed it.
            let mut emit = |op| {
                out.ops.push(op);
                next += 1;
                Value::Slot(next - 1)
            };
            let word = |address| Op::Load {
                address,
                ty: Type::U32,
            };
            let at = emit(Op::Binary(Binary::Add, stack, (4 * region.argument).into()));
            let pointer = emit(word(at));
            for &n in &region.reads {
                let at = emit(Op::Binary(Binary::Add, pointer, n.into()));
                arguments.push(emit(word(at)));
            }
            for &n in &region.writes {
                pointers.push(emit(Op::Binary(Binary::Add, pointer, n.into())));
            }
        }
        if to.passed.contains_key(&id) {
            // As in [pass_values].
            while ir::reserved_arity(arguments.len()) {
                arguments.push(0u32.into());
            }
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
        // The x87 stack is wider than a word.
        let names = to.directs[&id].results.iter();
        let mut types = vec![Type::U32];
        types.extend(names.map(|name| match *name {
            "st0" | "st1" => Type::F80,
            _ => Type::U32,
        }));
        types.resize(count, Type::U32);
        let (target, count) = (id.into(), count + pointers.len());
        types.resize(count, Type::U32);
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
                results: types,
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

/// The place in the table of functions that a host call goes through, and the
/// value that holds the table.
pub(super) fn through_table(
    defs: &BTreeMap<usize, Op>,
    ops: &[Op],
    target: usize,
    arguments: &[Value],
    known: &Methods,
) -> Option<(u32, usize)> {
    if !ir::reserved_arity(arguments.len()) {
        return None;
    }
    let (slot, ..) = method(defs, ops, Value::Slot(target), arguments, known)?;
    let Some(Op::Load { address, .. }) = defs.get(&target) else {
        return None;
    };
    match root(defs, *address).0 {
        Value::Slot(table) => Some((slot, table)),
        Value::Literal(..) => None,
    }
}

/// The slot, the argument words and whether there is a result, if this is
/// `[[ecx] + slot]` with as much cleanup as the declaration has arguments.
fn method(
    defs: &BTreeMap<usize, Op>,
    ops: &[Op],
    target: Value,
    args: &[Value],
    methods: &impl Places,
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
    let Some(&Value::Literal(_, cleanup)) = args.get(9) else {
        return None;
    };
    let (arguments, result) = methods.place(slot, cleanup)?;
    // The return address is at the stack pointer, the arguments above it.
    let words = (1..=arguments)
        .map(|n| pushed(defs, ops, args[STACK], n * 4))
        .collect::<Option<_>>()?;
    Some((slot, words, result))
}

/// Every place of a table that a body calls through, with the bytes of
/// arguments that the callee removes.
pub(super) fn places(f: &Function) -> BTreeSet<(u32, u64)> {
    let mut out = BTreeSet::new();
    let mut work = vec![(&f.body, f.inputs.len(), BTreeMap::new())];
    while let Some((b, mut next, mut defs)) = work.pop() {
        for &op in &b.ops {
            if op.produces_value() {
                defs.insert(next, op);
                next += 1;
            }
        }
        let after = next + b.exit.child_slots();
        match &b.exit {
            Exit::Join {
                yes,
                no,
                next: rest,
                ..
            } => work.extend([
                (&**yes, next, defs.clone()),
                (&**no, next, defs.clone()),
                (&**rest, after, defs),
            ]),
            Exit::Branch { yes, no, .. } => {
                work.extend([(&**yes, next, defs.clone()), (&**no, next, defs)]);
            }
            Exit::Loop { body, .. } => work.push((&**body, after, defs)),
            Exit::Call { next: rest, .. } => work.push((&**rest, after, defs)),
            Exit::CallMany {
                target,
                arguments,
                next: rest,
                ..
            } => {
                if let Value::Slot(i) = target
                    && let Some(Op::Load { address, .. }) = defs.get(i)
                    && let Some(&Value::Literal(_, cleanup)) = arguments.get(9)
                {
                    out.insert((root(&defs, *address).1, cleanup));
                }
                work.push((&**rest, after, defs));
            }
            _ => {}
        }
    }
    out
}

/// Rewrite every declared call of a method, field or table and every host call
/// of a function in `directs`, and store what callees now return where their
/// pointer argument said. Returns the number of method calls.
pub(super) fn rewrite(
    f: &mut Function,
    methods: &Declared,
    imports: &BTreeMap<u32, u32>,
    held: &Held,
    passed: &Passed,
    directs: &Directs,
) -> usize {
    let hits = held::find(&mut f.body, f.inputs.len(), held);
    let mut to = Rewrite {
        hits: &hits,
        methods,
        imports,
        passed,
        directs,
        found: 0,
    };
    let count = f.inputs.len();
    let env = (0..count).map(Value::Slot).collect();
    let body = copy(&f.body, env, count, BTreeMap::new(), &[], &mut to);
    f.body = body;
    to.found
}

/// Far below any frame, also a rounded one, so the frame pass keeps it apart
/// from everything.
/// The step there is none of the marks in [held], which 0x4000_0000 would be.
fn hidden(k: u32) -> u32 {
    0x4000_0000 + 2 * SPAN * (k + 1)
}

fn return_outs(b: &mut Block, mut next: usize, cells: &[(usize, u32)]) {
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
    for &(cell, at) in cells {
        b.ops
            .push(Op::Binary(Binary::Add, Value::Slot(cell), at.into()));
        b.ops.push(Op::Load {
            address: Value::Slot(next),
            ty: Type::U32,
        });
        values.push(Value::Slot(next + 1));
        next += 2;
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

/// Take what lies behind these arguments as values, and return what the
/// function writes there. It works on hidden words, which the frame pass then
/// removes. Callers need [rewrite] with the same regions.
pub(super) fn pass_values(f: &mut Function, names: &mut Vec<&'static str>, regions: &[Region]) {
    let old = f.inputs.len();
    for region in regions {
        let word = |at: &u32| (format!("in_{}_{at}", region.argument), Type::U32);
        f.inputs.extend(region.reads.iter().map(word));
    }
    while ir::reserved_arity(f.inputs.len()) {
        f.inputs
            .push((format!("unused_{}", f.inputs.len()), Type::U32));
    }
    let count = f.inputs.len();
    let (mut ops, mut next) = (Vec::new(), count);
    let mut emit = |op: Op| {
        ops.push(op);
        next += usize::from(op.produces_value());
        Value::Slot(next - 1)
    };
    let stack = Value::Slot(STACK);
    let (mut cells, mut input) = (Vec::new(), old);
    for (n, region) in regions.iter().enumerate() {
        let base = emit(Op::Binary(Binary::Sub, stack, hidden(n as u32).into()));
        for &at in &region.reads {
            let address = emit(Op::Binary(Binary::Add, base, at.into()));
            emit(Op::Store {
                address,
                value: Value::Slot(input),
            });
            input += 1;
        }
        let address = emit(Op::Binary(Binary::Add, stack, (4 * region.argument).into()));
        emit(Op::Store {
            address,
            value: base,
        });
        let Value::Slot(base) = base else {
            unreachable!()
        };
        cells.extend(region.writes.iter().map(|&at| (base, at)));
    }
    let env = (0..old).map(Value::Slot).collect();
    super::frames::renumber(&mut f.body, env, next, &BTreeMap::new());
    f.body.ops.splice(..0, ops);
    return_outs(&mut f.body, count, &cells);
    names.extend(&NAMES[..cells.len()]);
}

/// Where the object for the imports of the image stands. No image and no
/// memory of the machine reaches this address.
pub const IMPORTS: u32 = 0x0800_0000;
/// The owner whose methods are the imports.
pub const IMPORTS_OWNER: &str = "Kernel";
/// The imports have room for 32 argument words and two control words.
pub const IMPORT_STRIDE: u32 = 64;
pub const IMPORT_CALL: u32 = 62;
pub const IMPORT_RESULT: u32 = 63;
/// A write to this word of a dispatch method makes the call.
pub const CALL: u32 = 14;

/// Write each external call as a method on the imports object: one
/// write per argument, one that makes the call and a read of the result.
pub fn imports(b: &mut Block, slots: &BTreeMap<u32, u32>) {
    loop {
        let hit = match &b.exit {
            Exit::Call {
                target: Value::Literal(_, id),
                ..
            } => slots.get(&(*id as u32)).copied(),
            _ => None,
        };
        let Some(method) = hit else { break };
        let exit = std::mem::replace(&mut b.exit, Exit::Return(0u32.into()));
        let Exit::Call {
            arguments, next, ..
        } = exit
        else {
            unreachable!()
        };
        let at = |n: u32| Value::from(BASE + IMPORTS + method * IMPORT_STRIDE + n);
        for (n, value) in arguments.into_iter().enumerate() {
            b.ops.push(Op::Store {
                address: at(n as u32),
                value,
            });
        }
        b.ops.push(Op::Store {
            address: at(IMPORT_CALL),
            value: 0u32.into(),
        });
        // The result takes the slot that the call gave it.
        b.ops.push(Op::Load {
            address: at(IMPORT_RESULT),
            ty: Type::U32,
        });
        let next = *next;
        b.ops.extend(next.ops);
        b.exit = next.exit;
    }
    match &mut b.exit {
        Exit::Join { yes, no, next, .. } => {
            imports(yes, slots);
            imports(no, slots);
            imports(next, slots);
        }
        Exit::Branch { yes, no, .. } => {
            imports(yes, slots);
            imports(no, slots);
        }
        Exit::Loop { body: to, .. }
        | Exit::Call { next: to, .. }
        | Exit::CallMany { next: to, .. } => imports(to, slots),
        _ => {}
    }
}

/// The method and argument words of a call through a register that holds the
/// address of an import, if it cleans up as the import declares.
fn import(
    defs: &BTreeMap<usize, Op>,
    ops: &[Op],
    target: Value,
    args: &[Value],
    methods: &Declared,
    imports: &BTreeMap<u32, u32>,
) -> Option<(u32, Vec<Value>)> {
    let Value::Slot(held) = target else {
        return None;
    };
    let Some(Op::Load {
        address: Value::Literal(_, at),
        ty: Type::U32,
    }) = defs.get(&held)
    else {
        return None;
    };
    let method = *imports.get(&(*at as u32))?;
    let declared = methods.get(&(method, IMPORTS_OWNER.to_owned()))?;
    let Some(&Value::Literal(_, cleanup)) = args.get(9) else {
        return None;
    };
    if cleanup != u64::from(declared.arguments * 4) {
        return None;
    }
    let words = (1..=declared.arguments)
        .map(|n| pushed(defs, ops, args[STACK], n * 4))
        .collect::<Option<_>>()?;
    Some((method, words))
}
