//! Which input of a function each typed C parameter arrives in. params.tsv
//! names inputs by laying the C parameters out in textbook order, but the
//! compiler passed some of them in registers, so a parameter in EAX moves
//! every stack word after it. Here the lift says what a function really
//! takes, and the fields of each parameter's struct say which input it is:
//! the one live input whose every access lies inside a field of that type.
//! Rows of params.tsv that name an input the function does not take are
//! left out, and every decision goes to `params-derived.tsv`.
use super::super::lift::INPUTS;
use super::super::methods::root;
use crate::ir::{self, Block, Exit, Function, Op, Type, Value};
use crate::owners::{Reject, Table as Owners};
use crate::signatures::{Table, Type as CType, parse};
use std::collections::{BTreeMap, BTreeSet};

/// The typed inputs after the code has had its say, and why.
pub(super) struct Derived {
    pub inputs: BTreeMap<(u32, String), String>,
    /// Words proved to be values despite a duplicate pointer annotation.
    pub values: BTreeSet<(u32, String)>,
    pub report: String,
    pub assigned: usize,
    pub refused: usize,
    pub ignored: usize,
    /// Lifted functions whose inputs were read, and those whose were not.
    pub read: usize,
    pub unread: usize,
}

/// An input passed unchanged to a direct call: (input, callee, argument,
/// arguments).
type Passed = (usize, u32, usize, usize);

/// Header of the report.
const HEADER: &str = "entry\tinput\ttype\tparameter\toutcome\twhy\n";

/// Correct `given` (params.tsv) against the lifted `functions`: drop rows for
/// inputs a function does not take, and give each pointer-to-struct
/// parameter of a signature the one live input that fits its fields.
pub(super) fn derive(
    functions: &BTreeMap<u32, Function>,
    skip: &BTreeSet<u32>,
    signatures: Option<&Table>,
    owners: &Owners,
    given: &BTreeMap<(u32, String), String>,
) -> Derived {
    let mut out = Derived {
        inputs: given.clone(),
        values: BTreeSet::new(),
        report: HEADER.into(),
        assigned: 0,
        refused: 0,
        ignored: 0,
        read: 0,
        unread: 0,
    };
    // Inputs nothing goes through and no parameter points at, and the inputs
    // each function passes on: (input, callee, callee's input).
    let mut unread: Vec<(u32, String, String)> = Vec::new();
    let mut forwards: BTreeMap<u32, Vec<Passed>> = BTreeMap::new();
    for (&id, f) in functions.iter().filter(|(id, _)| !skip.contains(id)) {
        // A lifted body still returns with its stack pointer.
        let uses =
            ir::checked_inputs(f, super::super::STACK).or_else(|_| ir::checked_inputs(f, None));
        let Ok(uses) = uses else {
            out.unread += 1;
            continue;
        };
        out.read += 1;
        let live: Vec<usize> = (0..f.inputs.len())
            .filter(|&i| uses[i] != 0 && f.inputs[i].0 != INPUTS[4])
            .collect();
        let taken = |name: &str| live.iter().any(|&i| f.inputs[i].0 == name);
        // A parameter comes in a general register or a stack word, never in
        // the stack pointer or such as the thread block.
        let carriers: Vec<usize> = (live.iter().copied())
            .filter(|&i| {
                let name = f.inputs[i].0.as_str();
                word(name).is_some() || INPUTS.contains(&name)
            })
            .collect();
        let rows: Vec<_> = given
            .range((id, String::new())..)
            .take_while(|((at, _), _)| *at == id)
            .collect();
        let text = signatures
            .and_then(|t| t.contracts.get(&id))
            .map(|c| c.text.as_str());
        let carriers_of = text.and_then(|text| pointers(text, owners));
        let mut numeric = BTreeSet::new();
        let (accesses, calls) = accesses(f, &mut numeric);
        forwards.insert(id, calls);
        for ((_, input), ty) in rows {
            if !taken(input) {
                out.inputs.remove(&(id, input.clone()));
                out.ignored += 1;
                let why = "params.tsv names an input the function does not take";
                out.row(id, input, ty, "", "ignored", why);
                continue;
            }
            // The C signature is the evidence for what is a pointer. An input
            // that nothing reads or writes through, where no parameter of the
            // signature could hold a pointer to that type, is a number.
            let through = !accesses[at(f, input)].is_empty();
            if !through
                && let Some(carriers) = &carriers_of
                && !carriers.iter().any(|c| c.as_ref().is_none_or(|c| c == ty))
            {
                // Settled below: an input passed on to a callee whose own
                // input is that type stays.
                out.inputs.remove(&(id, input.clone()));
                unread.push((id, input.clone(), ty.clone()));
            }
        }
        let Some(params) = text.and_then(|text| struct_params(text, owners)) else {
            continue;
        };
        let fit = |ty: &str, i: usize| fits(owners, ty, &accesses[i]);
        let chosen = choose(&params, &carriers, |name| name_of(f, name), &fit);
        // A relocated receiver can be listed twice. When the only pointer
        // was positively located, don't let an unused copy of that label
        // turn a separately masked, narrowed or compared integer into
        // a second receiver. A null check alone is not scalar evidence.
        if let Some([Some(only)]) = carriers_of.as_deref()
            && let [owner] = chosen.iter().filter_map(|c| c.as_ref().ok()).collect::<Vec<_>>()[..]
            && given.get(&(id, name_of(f, *owner).to_owned())) == Some(only)
        {
            for i in numeric {
                let key = (id, name_of(f, i).to_owned());
                if i != *owner && accesses[i].is_empty() && given.get(&key) == Some(only) {
                    out.inputs.remove(&key);
                    out.ignored += 1;
                    out.row(id, &key.1, only, "", "ignored", "sole pointer located elsewhere, numeric use");
                    out.values.insert(key);
                }
            }
        }
        for (k, choice) in chosen.into_iter().enumerate() {
            let Some(ty) = &params[k] else { continue };
            let parameter = format!("{}", k + 1);
            let input = match choice {
                Ok(i) => &f.inputs[i].0,
                Err(why) => {
                    out.refused += 1;
                    out.row(id, "", ty, &parameter, "refused", &why);
                    continue;
                }
            };
            let key = (id, input.clone());
            match out.inputs.get(&key).cloned() {
                Some(old) if old == *ty => {
                    out.row(
                        id,
                        input,
                        ty,
                        &parameter,
                        "agrees",
                        "params.tsv says the same",
                    );
                }
                Some(old) if !owners.types.contains_key(&old) || fit(&old, at(f, input)) => {
                    let why = format!("params.tsv's {old} also fits, so it stays");
                    out.row(id, input, ty, &parameter, "kept", &why);
                }
                Some(old) => {
                    out.assigned += 1;
                    let why = format!("only input that fits; params.tsv's {old} does not");
                    out.row(id, input, ty, &parameter, "replaced", &why);
                    out.inputs.insert(key, ty.clone());
                }
                None => {
                    out.assigned += 1;
                    out.row(
                        id,
                        input,
                        ty,
                        &parameter,
                        "assigned",
                        "only input that fits",
                    );
                    out.inputs.insert(key, ty.clone());
                }
            }
        }
    }
    keep_passed_on(functions, &forwards, unread, &mut out);
    out
}

/// Give back the rows of inputs that are only passed on, where the callee's
/// input they become is typed the same (in the end, after the same rule ran
/// on the callee), and drop the rest.
fn keep_passed_on(
    functions: &BTreeMap<u32, Function>,
    forwards: &BTreeMap<u32, Vec<Passed>>,
    mut unread: Vec<(u32, String, String)>,
    out: &mut Derived,
) {
    // A linked call passes one argument per input of the callee.
    let callee_input = |callee: u32, k: usize, arity: usize| {
        let g = functions.get(&callee).filter(|g| g.inputs.len() == arity)?;
        g.inputs.get(k).map(|(name, _)| name.clone())
    };
    loop {
        let mut changed = false;
        unread.retain(|(id, input, ty)| {
            let key = (*id, input.clone());
            if out.inputs.contains_key(&key) {
                // The signature gave this input a type of its own.
                return false;
            }
            let Some(f) = functions.get(id) else {
                return true;
            };
            let i = at(f, input);
            let to = forwards
                .get(id)
                .into_iter()
                .flatten()
                .find(|&&(from, callee, k, arity)| {
                    from == i
                        && callee_input(callee, k, arity)
                            .is_some_and(|name| out.inputs.get(&(callee, name)) == Some(ty))
                });
            let Some(&(_, callee, k, arity)) = to else {
                return true;
            };
            let name = callee_input(callee, k, arity).unwrap_or_default();
            let why = format!("passed on to {callee:08x}'s {name}, which is a {ty}");
            out.row(*id, input, ty, "", "kept", &why);
            out.inputs.insert(key, ty.clone());
            changed = true;
            false
        });
        if !changed {
            break;
        }
    }
    for (id, input, ty) in unread {
        if out.inputs.contains_key(&(id, input.clone())) {
            continue;
        }
        out.ignored += 1;
        let why = "no parameter of the signature points at it, nothing goes through the input, and no callee takes it as one";
        out.row(id, &input, &ty, "", "ignored", why);
    }
}

impl Derived {
    fn row(&mut self, id: u32, input: &str, ty: &str, parameter: &str, outcome: &str, why: &str) {
        let line = format!("{id:08x}\t{input}\t{ty}\t{parameter}\t{outcome}\t{why}\n");
        self.report.push_str(&line);
    }
}

fn at(f: &Function, name: &str) -> usize {
    f.inputs.iter().position(|(n, _)| n == name).unwrap()
}

fn name_of(f: &Function, i: usize) -> &str {
    &f.inputs[i].0
}

/// The stack word an input is, if it is one.
fn word(name: &str) -> Option<u32> {
    name.strip_prefix("arg_")?.parse().ok()
}

/// For each C parameter in order, `this` first, the table type it points to,
/// if it is a pointer to a struct that a table declares. None if the
/// signature cannot be read.
fn struct_params(text: &str, owners: &Owners) -> Option<Vec<Option<String>>> {
    let signature = parse(text).ok()?;
    if signature.variadic {
        return None;
    }
    let owner = |path: &str| {
        let ty = owners.originals.get(path).map_or(path, String::as_str);
        let fields = owners.types.get(ty).is_some_and(|o| !o.fields.is_empty());
        fields.then(|| ty.to_owned())
    };
    let mut out = Vec::new();
    let receiver = !signature.is_static
        && matches!(
            signature.convention,
            crate::signatures::Convention::Thiscall
        );
    if receiver {
        out.push(signature.class.as_deref().and_then(owner));
    }
    for p in &signature.parameters {
        out.push(match p {
            CType::Pointer { to, .. } => match &**to {
                CType::Named(_, path) => owner(path),
                _ => None,
            },
            _ => None,
        });
    }
    Some(out)
}

/// What each parameter of a signature that can hold a pointer points at, `this`
/// and the place for a result by value included: the table type, or None where
/// it could be any. Numbers and pointers to numbers hold none. None if the
/// signature cannot be read.
fn pointers(text: &str, owners: &Owners) -> Option<Vec<Option<String>>> {
    let signature = parse(text).ok()?;
    if signature.variadic {
        return None;
    }
    let owner = |path: &str| {
        let ty = owners.originals.get(path).map_or(path, String::as_str);
        owners.types.contains_key(ty).then(|| ty.to_owned())
    };
    let named = |ty: &CType| match ty {
        CType::Named(_, path) => Some(owner(path)),
        CType::Void | CType::Function | CType::Pointer { .. } => Some(None),
        CType::Array(..) => Some(None),
        _ => None,
    };
    let mut out = Vec::new();
    let receiver = !signature.is_static
        && matches!(
            signature.convention,
            crate::signatures::Convention::Thiscall
        );
    if receiver {
        out.push(signature.class.as_deref().and_then(owner));
    }
    if let Some(result @ CType::Named(..)) = &signature.result {
        out.extend(named(result));
    }
    for p in &signature.parameters {
        match p {
            CType::Pointer { to, .. } => out.extend(named(to)),
            // A struct by value is copied in place; it is no address.
            CType::Named(crate::signatures::Kind::Enum, _) => {}
            CType::Named(..) | CType::Array(..) => out.push(None),
            _ => {}
        }
    }
    Some(out)
}

/// The input each struct parameter is, or why none can be said to be. An
/// input fits a parameter when it is read or written through and every such
/// access lies inside a field of the parameter's type. A parameter takes the
/// input only it fits; one taken this way leaves the others, and stack words
/// keep the order of their parameters.
fn choose<'a>(
    params: &[Option<String>],
    live: &[usize],
    name: impl Fn(usize) -> &'a str,
    fit: impl Fn(&str, usize) -> bool,
) -> Vec<Result<usize, String>> {
    let mut candidates: Vec<Vec<usize>> = params
        .iter()
        .map(|p| match p {
            Some(ty) => live.iter().copied().filter(|&i| fit(ty, i)).collect(),
            None => Vec::new(),
        })
        .collect();
    let before = candidates.clone();
    loop {
        let mut changed = false;
        for k in 0..candidates.len() {
            let [only] = candidates[k][..] else { continue };
            let only_word = word(name(only));
            for (other, list) in candidates.iter_mut().enumerate() {
                if other == k || list.len() < 2 {
                    continue;
                }
                let len = list.len();
                list.retain(|&i| {
                    let in_order = match (only_word, word(name(i))) {
                        (Some(a), Some(b)) => (other < k) == (b < a),
                        _ => true,
                    };
                    i != only && in_order
                });
                changed |= list.len() != len;
            }
        }
        if !changed {
            break;
        }
    }
    let mut out = Vec::new();
    for (k, list) in candidates.iter().enumerate() {
        let names = |l: &[usize]| l.iter().map(|&i| name(i)).collect::<Vec<_>>().join(", ");
        out.push(match list[..] {
            [] if before[k].is_empty() => Err("no input fits its fields".into()),
            [] => Err(format!("{} fit, but each is another's", names(&before[k]))),
            [only] => Ok(only),
            _ => Err(format!("{} all fit", names(list))),
        });
    }
    // Two parameters with one input, or stack words out of order, are no answer.
    let unique: Vec<_> = out.iter().map(|r| r.as_ref().ok().copied()).collect();
    for k in 0..out.len() {
        let Some(i) = unique[k] else { continue };
        let clash = unique.iter().enumerate().find(|&(other, &j)| {
            let Some(j) = j.filter(|_| other != k) else {
                return false;
            };
            let disorder = match (word(name(i)), word(name(j))) {
                (Some(a), Some(b)) => (other < k) != (b < a),
                _ => false,
            };
            i == j || disorder
        });
        if let Some((other, _)) = clash {
            out[k] = Err(format!(
                "{} also suits parameter {}, or the stack order breaks",
                name(i),
                other + 1
            ));
        }
    }
    out
}

/// Whether every access is inside a field of `ty`, and there is one.
fn fits(owners: &Owners, ty: &str, accesses: &[(u32, u32)]) -> bool {
    !accesses.is_empty()
        && accesses.iter().all(|&(offset, bytes)| {
            matches!(
                owners.resolve_bytes(ty, offset, bytes),
                Ok(_) | Err(Reject::Union | Reject::Ambiguous | Reject::Opaque)
            )
        })
}

/// Offset and width of each read or write through each input, and each input
/// passed unchanged to a direct callee as (input, callee, callee's input).
fn accesses(f: &Function, numeric: &mut BTreeSet<usize>) -> (Vec<Vec<(u32, u32)>>, Vec<Passed>) {
    let mut out = vec![Vec::new(); f.inputs.len()];
    let mut calls = Vec::new();
    let mut types: Vec<Type> = f.inputs.iter().map(|(_, ty)| *ty).collect();
    walk(
        &f.body,
        &mut types,
        &mut BTreeMap::new(),
        &mut out,
        &mut calls,
        numeric,
    );
    (out, calls)
}

fn walk(
    b: &Block,
    types: &mut Vec<Type>,
    defs: &mut BTreeMap<usize, Op>,
    out: &mut [Vec<(u32, u32)>],
    calls: &mut Vec<Passed>,
    numeric: &mut BTreeSet<usize>,
) {
    let width = |types: &[Type], v: Value| match v {
        Value::Slot(i) => types.get(i).map_or(4, |t| t.bits() / 8),
        Value::Literal(ty, _) => ty.bits() / 8,
    };
    for &op in &b.ops {
        let mut record = |v| {
            if let Value::Slot(i) = v && i < out.len() {
                numeric.insert(i);
            }
        };
        match op {
            Op::Binary(ir::Binary::And, a, b) => {
                record(a);
                record(b);
            }
            Op::Binary(ir::Binary::Eq | ir::Binary::Ne, a, Value::Literal(_, 1..=0xffff))
            | Op::Binary(ir::Binary::Eq | ir::Binary::Ne, Value::Literal(_, 1..=0xffff), a)
            | Op::Cast(ir::Cast::Truncate, a, Type::U8 | Type::U16) => record(a),
            _ => {}
        }
        let access = match op {
            Op::Load { address, ty } => Some((address, ty.bits() / 8)),
            Op::Store { address, value } => Some((address, width(types, value))),
            _ => None,
        };
        if let Some((address, bytes)) = access
            && let (Value::Slot(i), offset) = root(defs, address)
            && i < out.len()
        {
            out[i].push((offset, bytes));
        }
        if op.produces_value() {
            defs.insert(types.len(), op);
            let ty = ir::infer(op, types).ok().flatten();
            types.push(ty.unwrap_or(Type::U32));
        }
    }
    if let Exit::Call {
        target: Value::Literal(_, callee),
        arguments,
        ..
    }
    | Exit::CallMany {
        target: Value::Literal(_, callee),
        arguments,
        ..
    }
    | Exit::TailCall {
        target: Value::Literal(_, callee),
        arguments,
        ..
    } = &b.exit
        && !ir::reserved_arity(arguments.len())
    {
        for (k, &argument) in arguments.iter().enumerate() {
            if let (Value::Slot(i), 0) = root(defs, argument)
                && i < out.len()
            {
                calls.push((i, *callee as u32, k, arguments.len()));
            }
        }
    }
    let inner = types.len();
    let mut go = |b: &Block, extra: Vec<Type>, types: &mut Vec<Type>| {
        types.truncate(inner);
        types.extend(extra);
        walk(b, types, defs, out, calls, numeric);
        types.truncate(inner);
        defs.split_off(&inner);
    };
    let of = |types: &[Type], values: &[Value]| -> Vec<Type> {
        values
            .iter()
            .map(|&v| match v {
                Value::Slot(i) => types.get(i).copied().unwrap_or(Type::U32),
                Value::Literal(ty, _) => ty,
            })
            .collect()
    };
    match &b.exit {
        Exit::Join { yes, no, next, .. } => {
            let mut arm = &**yes;
            while let Exit::Join { next, .. } = &arm.exit {
                arm = next;
            }
            // The results are not known by type here; they are words.
            let results = match &arm.exit {
                Exit::Yield(values) => vec![Type::U32; values.len()],
                _ => Vec::new(),
            };
            go(yes, Vec::new(), types);
            go(no, Vec::new(), types);
            go(next, results, types);
        }
        Exit::Branch { yes, no, .. } => {
            go(yes, Vec::new(), types);
            go(no, Vec::new(), types);
        }
        Exit::Loop { initial, body } => {
            let extra = of(types, initial);
            go(body, extra, types);
        }
        Exit::Call { next, .. } => go(next, vec![Type::U32], types),
        Exit::CallMany { results, next, .. } => go(next, results.clone(), types),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWNERS: &str = "type\toriginal\tsize\tcrate\tside\tsource\nDoor\tdoor\t16\t\t\t\nHall\thall\t32\t\t\t\nLamp\tlamp\t8\t\t\t\n";
    const FIELDS: &str = "type\tfield\toffset\twidth\trust_type\tpointee\tsource\nDoor\twidth\t0\t4\tu32\t\t\nDoor\theight\t4\t4\tu32\t\t\nHall\tlength\t24\t4\tu32\t\t\nHall\tdoors\t28\t4\tu32\t\t\nLamp\tlit\t0\t4\tu32\t\t\n";

    fn owners() -> Owners {
        Owners::from_tsv(OWNERS, FIELDS).unwrap()
    }

    fn signatures(text: &str) -> Table {
        Table::from_tsv(&format!("00000001\tunit\t?f@@\t{text}\n")).unwrap()
    }

    /// A function with these inputs that reads a word at each offset from
    /// each input named.
    fn reads(inputs: &[&str], loads: &[(&str, u32)]) -> Function {
        let mut ops = Vec::new();
        let mut next = inputs.len();
        for &(input, offset) in loads {
            let at = inputs.iter().position(|n| *n == input).unwrap();
            ops.push(Op::Binary(
                ir::Binary::Add,
                Value::Slot(at),
                Value::Literal(Type::U32, offset.into()),
            ));
            ops.push(Op::Load {
                address: Value::Slot(next),
                ty: Type::U32,
            });
            next += 2;
        }
        Function {
            inputs: inputs.iter().map(|n| (n.to_string(), Type::U32)).collect(),
            body: Block {
                ops,
                exit: Exit::Return(Value::Literal(Type::U32, 0)),
            },
        }
    }

    fn run(f: Function, sig: &str, given: &[(&str, &str)]) -> Derived {
        let functions = BTreeMap::from([(1, f)]);
        let given = given
            .iter()
            .map(|(i, t)| ((1, i.to_string()), t.to_string()))
            .collect();
        derive(
            &functions,
            &BTreeSet::new(),
            Some(&signatures(sig)),
            &owners(),
            &given,
        )
    }

    fn typed(d: &Derived) -> Vec<(String, String)> {
        d.inputs
            .iter()
            .map(|((_, i), t)| (i.clone(), t.clone()))
            .collect()
    }

    fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
        list.iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect()
    }

    #[test]
    fn a_relocated_pointer_does_not_override_a_numeric_input() {
        let slot = Value::Slot(1);
        let n = |n| Value::Literal(Type::U32, n);
        for (op, scalar) in [
            (Op::Binary(ir::Binary::And, slot, n(1023)), true),
            (Op::Binary(ir::Binary::Eq, slot, n(3)), true),
            (Op::Cast(ir::Cast::Truncate, slot, Type::U16), true),
            (Op::Binary(ir::Binary::Ne, slot, n(0)), false),
        ] {
            let mut f = reads(&["eax", "ecx"], &[("eax", 4)]);
            f.body.ops.push(op);
            f.body.exit = Exit::Return(Value::Slot(4));
            let given = [("eax", "Door"), ("ecx", "Door")];
            let d = run(f, "void __cdecl f(struct door *, int)", &given);
            let key = (1, "ecx".to_owned());
            assert_eq!(d.values.contains(&key), scalar, "{op:?} {}", d.report);
            assert_eq!(d.inputs.contains_key(&key), !scalar);
        }
    }

    #[test]
    fn a_parameter_in_eax_moves_the_stack_words_after_it() {
        // C has door, hall, lamp; the compiler put hall in EAX, so lamp is
        // the second stack word and not the third.
        let f = reads(
            &["eax", "arg_1", "arg_2"],
            &[("arg_1", 4), ("eax", 24), ("eax", 28), ("arg_2", 0)],
        );
        let sig = "void __cdecl f(struct door *, struct hall *, struct lamp *)";
        // Textbook order, as params.tsv has it.
        let given = [("arg_1", "Door"), ("arg_2", "Hall"), ("arg_3", "Lamp")];
        let d = run(f, sig, &given);
        assert_eq!(
            typed(&d),
            pairs(&[("arg_1", "Door"), ("arg_2", "Lamp"), ("eax", "Hall")])
        );
        assert_eq!((d.ignored, d.refused), (1, 0));
        assert!(d.report.contains("00000001\targ_3\tLamp\t\tignored\t"));
        assert!(d.report.contains("00000001\teax\tHall\t2\tassigned\t"));
        assert!(d.report.contains("00000001\targ_2\tLamp\t3\treplaced\t"));
    }

    #[test]
    fn two_inputs_that_both_fit_are_refused() {
        // Lamp's one field is at 0, and both inputs read only there.
        let f = reads(&["eax", "arg_1"], &[("eax", 0), ("arg_1", 0)]);
        let d = run(f, "void __cdecl f(struct lamp *)", &[]);
        assert!(d.inputs.is_empty());
        assert_eq!((d.assigned, d.refused), (0, 1));
        assert!(d.report.contains("refused\teax, arg_1 all fit"));
    }

    #[test]
    fn a_row_for_an_input_the_function_lacks_is_ignored() {
        let f = reads(&["arg_1"], &[("arg_1", 24)]);
        let d = run(f, "void __cdecl f(struct hall *)", &[("esi", "Hall")]);
        assert_eq!(typed(&d), pairs(&[("arg_1", "Hall")]));
        assert_eq!(d.ignored, 1);
        assert!(d.report.contains("00000001\tesi\tHall\t\tignored\t"));
    }

    #[test]
    fn only_registers_and_stack_words_carry_parameters() {
        let f = reads(&["fs_base", "arg_1"], &[("fs_base", 0), ("arg_1", 4)]);
        let d = run(f, "void __cdecl f(struct lamp *)", &[]);
        assert!(d.inputs.is_empty());
        assert!(d.report.contains("refused\tno input fits its fields"));
    }

    /// A function whose one input `input` goes straight to `callee`.
    fn passes(input: &str, callee: u32) -> Function {
        Function {
            inputs: vec![(input.into(), Type::U32)],
            body: Block {
                ops: Vec::new(),
                exit: Exit::Call {
                    target: Value::Literal(Type::U32, callee.into()),
                    arguments: vec![Value::Slot(0)],
                    next: Box::new(Block {
                        ops: Vec::new(),
                        exit: Exit::Return(Value::Slot(1)),
                    }),
                },
            },
        }
    }

    /// Run the rule over functions 1, 2, … with these signatures and rows.
    fn run_all(fs: Vec<Function>, sigs: &[&str], given: &[(u32, &str, &str)]) -> Derived {
        let functions: BTreeMap<u32, Function> = (1..).zip(fs).collect();
        let table: String = (1..)
            .zip(sigs)
            .map(|(id, text)| format!("{id:08x}\tunit\t?f{id}@@\t{text}\n"))
            .collect();
        let given = given
            .iter()
            .map(|(id, i, t)| ((*id, i.to_string()), t.to_string()))
            .collect();
        derive(
            &functions,
            &BTreeSet::new(),
            Some(&Table::from_tsv(&table).unwrap()),
            &owners(),
            &given,
        )
    }

    #[test]
    fn an_input_only_passed_on_keeps_the_type_its_callee_gives_it() {
        // Table-driven: (what the callee does with ecx, its row, caller's row kept).
        let cases: [(&[(&str, u32)], Option<&str>, bool); 4] = [
            // The callee reads a door's height through it: the caller's row stays.
            (&[("ecx", 4)], Some("Door"), true),
            // The callee's input has no row: nothing says it is a door.
            (&[("ecx", 4)], None, false),
            // The callee's row is another type.
            (&[("ecx", 0)], Some("Lamp"), false),
            // The callee does nothing with it either: both rows go.
            (&[], Some("Door"), false),
        ];
        for (loads, callee_row, kept) in cases {
            let caller = passes("eax", 2);
            let callee = reads(&["ecx"], loads);
            let mut given = vec![(1, "eax", "Door")];
            if let Some(ty) = callee_row {
                given.push((2, "ecx", ty));
            }
            let sigs = ["void __cdecl f(int)", "void __cdecl g(int)"];
            let d = run_all(vec![caller, callee], &sigs, &given);
            let has = d.inputs.get(&(1, "eax".into())).map(String::as_str);
            assert_eq!(has, kept.then_some("Door"), "{loads:?} {callee_row:?}");
            if kept {
                assert!(
                    d.report
                        .contains("00000001\teax\tDoor\t\tkept\tpassed on to 00000002's ecx")
                );
            } else {
                assert!(d.report.contains("00000001\teax\tDoor\t\tignored\t"));
            }
        }
    }

    #[test]
    fn a_chain_of_inputs_passed_on_keeps_every_link() {
        // 1 passes to 2, 2 passes to 3, 3 reads a door through it.
        let fs = vec![
            passes("eax", 2),
            passes("edx", 3),
            reads(&["ecx"], &[("ecx", 4)]),
        ];
        let sigs = ["void __cdecl f(int)"; 3];
        let given = [(1, "eax", "Door"), (2, "edx", "Door"), (3, "ecx", "Door")];
        let d = run_all(fs, &sigs, &given);
        assert_eq!(d.inputs.len(), 3);
        assert_eq!(d.ignored, 0);
    }

    #[test]
    fn a_row_that_agrees_with_the_code_stays() {
        let f = reads(&["ecx"], &[("ecx", 4)]);
        let d = run(f, "void __cdecl f(struct door *)", &[("ecx", "Door")]);
        assert_eq!(typed(&d), pairs(&[("ecx", "Door")]));
        assert!(d.report.contains("agrees"));
    }
}
