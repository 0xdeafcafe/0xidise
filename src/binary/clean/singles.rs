//! Functions that return a float.
//!
//! The ABI returns one on the x87 stack, where it could have more precision
//! than its type. Mostly the last thing the function does is load an `f32`
//! there, and then its bits say everything. Such a function returns them as
//! its one word, and its callers go on with what loading them would give. If
//! a value can come from arithmetic on the x87 stack, it stays refused.

use super::super::frames;
use super::walk::{Def, Graph, Out, Root, Rule, Source, What, direct, rewrite};
use crate::ir::{Binary, Block, Exit, Function, Op, Type, Unary, Value};
use std::collections::BTreeMap;

/// Which result of a function is its float.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Single {
    pub at: usize,
    /// It is ST(0), not a lane of XMM0.
    pub x87: bool,
}

pub(super) type Singles = BTreeMap<u32, Single>;

/// An integer that an `f32` holds exactly.
fn small(n: u64) -> bool {
    (n as u32).cast_signed().unsigned_abs() <= 1 << 24
}

/// Whether every value of this result is a loaded `f32`: `quiet` of
/// `from_f32` of some word, bit for bit.
fn loaded(graph: &Graph, at: usize, known: &Singles) -> bool {
    let mut holds = vec![true; graph.nodes.len()];
    let is = |holds: &[bool], s: Source| matches!(s, Source::Node(n) if holds[n]);
    let fits = |holds: &[bool], n: usize| {
        let node = &graph.nodes[n];
        match node.what {
            What::Op(Op::Unary(Unary::F80Quiet, _)) => {
                let raw = |s| {
                    matches!(s, Source::Node(n)
                    if matches!(graph.nodes[n].what, What::Op(Op::Unary(Unary::F32ToF80, _))))
                };
                raw(node.from[0]) || is(holds, node.from[0])
            }
            What::Op(Op::Unary(Unary::I32ToF80, _)) => {
                matches!(node.from[0], Source::Literal(_, n) if small(n))
            }
            What::Op(Op::Unary(Unary::F80Abs | Unary::F80Neg, _)) => is(holds, node.from[0]),
            What::Op(Op::Select { .. }) => node.from[1..].iter().all(|&s| is(holds, s)),
            What::Phi => node.from.iter().all(|&s| is(holds, s)),
            What::Result(Some(id), n) => known.get(&id) == Some(&Single { at: n, x87: true }),
            _ => false,
        }
    };
    loop {
        let mut changed = false;
        for n in 0..holds.len() {
            if holds[n] && !fits(&holds, n) {
                holds[n] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut ends = graph.roots.iter();
    ends.all(|&(s, root)| root != Root::Returned(at) || is(&holds, s))
}

fn ends<'a>(b: &'a Block, seen: &mut dyn FnMut(&'a Exit)) {
    let mut work = vec![b];
    while let Some(b) = work.pop() {
        seen(&b.exit);
        match &b.exit {
            Exit::Join { yes, no, next, .. } => work.extend([&**yes, &**no, &**next]),
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Loop { body: next, .. }
            | Exit::Call { next, .. }
            | Exit::CallMany { next, .. } => work.push(next),
            _ => {}
        }
    }
}

/// Let functions that return a float return its bits as their one word.
/// `wanted` tells whether the program's symbols say that a function does, or
/// nothing if it is not to be touched.
pub(super) fn settle(
    functions: &mut BTreeMap<u32, Function>,
    names: &mut BTreeMap<u32, Vec<&'static str>>,
    wanted: impl Fn(u32) -> Option<bool>,
) -> Singles {
    let mut found = Singles::new();
    for (&id, list) in names.iter() {
        let Some(declared) = wanted(id) else { continue };
        let place = |name: &str| Some(1 + list.iter().position(|n| *n == name)?);
        let only = |n: &&str| *n == "st0" || n.starts_with("out_");
        let single = match (place("st0"), place("xmm0_0")) {
            (Some(at), _) if place("st1").is_none() && (declared || list.iter().all(only)) => {
                Single { at, x87: true }
            }
            (None, Some(at)) if declared => Single { at, x87: false },
            _ => continue,
        };
        let results = functions.get(&id).and_then(|f| frames::results(&f.body));
        if results == Some(list.len() + 1) {
            found.insert(id, single);
        }
    }
    // Every call has to see the results that the function has.
    for (&caller, f) in functions.iter() {
        ends(&f.body, &mut |exit| match exit {
            Exit::Call {
                target, arguments, ..
            } => {
                if let Some(id) = direct(target, arguments) {
                    found.remove(&id);
                }
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                ..
            } => {
                if let Some(id) = direct(target, arguments)
                    && let Some(single) = found.get(&id)
                {
                    let ty = if single.x87 { Type::F80 } else { Type::U32 };
                    let count = names[&id].len() + 1;
                    if results.len() != count || results[single.at] != ty {
                        found.remove(&id);
                    }
                }
            }
            Exit::TailCall { target, .. } => {
                found.remove(&caller);
                if let Value::Literal(_, id) = target {
                    found.remove(&(*id as u32));
                }
            }
            _ => {}
        });
    }
    let graphs: BTreeMap<u32, Graph> = (found.iter())
        .filter(|(_, single)| single.x87)
        .map(|(&id, _)| (id, Graph::new(&functions[&id])))
        .collect();
    loop {
        let wide: Vec<u32> = (graphs.iter())
            .filter(|(id, graph)| {
                (found.get(id)).is_some_and(|single| !loaded(graph, single.at, &found))
            })
            .map(|(&id, _)| id)
            .collect();
        if wide.is_empty() {
            break;
        }
        for id in wide {
            found.remove(&id);
        }
    }
    for (id, f) in functions.iter_mut() {
        let mut floats = Floats {
            known: &found,
            own: found.get(id).copied(),
        };
        rewrite(f, &mut floats);
    }
    for (id, single) in &found {
        names.get_mut(id).unwrap().remove(single.at - 1);
    }
    found
}

struct Floats<'a> {
    known: &'a Singles,
    own: Option<Single>,
}

/// The word of an `f32` that was loaded onto the x87 stack.
fn word(out: &Out, mut v: Value) -> Option<Value> {
    loop {
        match out.def(v) {
            Def::Op(Op::Unary(Unary::F80Quiet, x)) => v = x,
            Def::Op(Op::Unary(Unary::F32ToF80, x)) => return Some(x),
            Def::Op(Op::Unary(Unary::I32ToF80, Value::Literal(_, n))) if small(n) => {
                let value = (n as u32).cast_signed() as f32;
                return Some(value.to_bits().into());
            }
            _ => return None,
        }
    }
}

/// Whether these bits are certainly no signalling NaN.
fn quiet(out: &Out, v: Value) -> bool {
    if let Value::Literal(_, n) = v {
        return !f32::from_bits(n as u32).is_nan() || n & 0x40_0000 != 0;
    }
    match out.def(v) {
        Def::Quiet => true,
        Def::Op(Op::Unary(
            Unary::F32QuietSqrt | Unary::F32Sqrt | Unary::I32ToF32 | Unary::F80ToF32,
            _,
        )) => true,
        Def::Op(Op::Binary(op, ..)) => matches!(
            op,
            Binary::F32QuietAdd
                | Binary::F32QuietSub
                | Binary::F32QuietMul
                | Binary::F32QuietDiv
                | Binary::F32Add
                | Binary::F32Sub
                | Binary::F32Mul
                | Binary::F32Div
        ),
        Def::Op(Op::Select { yes, no, .. }) => quiet(out, yes) && quiet(out, no),
        _ => false,
    }
}

/// A test of how two numbers on the x87 stack compare, on the words they came
/// from. Loading keeps the order, and what is no number stays none.
fn compared(out: &Out, op: Binary, x: Value, y: Value) -> Option<Op> {
    let sides = |v| match out.def(v) {
        Def::Op(Op::Binary(Binary::F80Relation, a, b)) => Some((word(out, a)?, word(out, b)?)),
        _ => None,
    };
    let zero = |v| matches!(v, Value::Literal(_, 0));
    if zero(y)
        && let Some((a, b)) = sides(x)
    {
        return Some(Op::Binary(op, a, b));
    }
    if zero(x)
        && let Some((a, b)) = sides(y)
    {
        return Some(Op::Binary(op, b, a));
    }
    None
}

impl Rule for Floats<'_> {
    fn op(&mut self, _: usize, op: Op, out: &mut Out) -> Value {
        match op {
            // Loaded and stored again: a move, but for a signalling NaN.
            Op::Unary(Unary::F80ToF32, v) => {
                if let Some(from) = word(out, v).filter(|&from| quiet(out, from)) {
                    return from;
                }
            }
            Op::Binary(kind @ (Binary::F32Lt | Binary::F32Eq | Binary::F32Unordered), x, y) => {
                if let Some(new) = compared(out, kind, x, y) {
                    return out.emit(new);
                }
            }
            _ => {}
        }
        out.emit(op)
    }

    fn end(&mut self, exit: &mut Exit, out: &mut Out) {
        let Some(single) = self.own else { return };
        let Exit::ReturnMany { values, pointer } = exit else {
            return;
        };
        let value = values.remove(single.at);
        values[0] = if single.x87 {
            self.op(0, Op::Unary(Unary::F80ToF32, value), out)
        } else {
            value
        };
        if let [value] = values[..] {
            *exit = match *pointer {
                Some(pointer) => Exit::ReturnWithStack { value, pointer },
                None => Exit::Return(value),
            };
        }
    }

    fn callee(&self, id: u32) -> Option<Single> {
        self.known.get(&id).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir;
    use Value::Slot;

    fn many(values: Vec<Value>) -> Exit {
        let pointer = None;
        Exit::ReturnMany { values, pointer }
    }

    fn function(ops: Vec<Op>, exit: Exit) -> Function {
        Function {
            inputs: ["eax", "arg_1"].map(|n| (n.to_owned(), Type::U32)).into(),
            body: Block { ops, exit },
        }
    }

    fn load(from: usize) -> [Op; 2] {
        let next = from + 1;
        [
            Op::Unary(Unary::F32ToF80, Slot(1)),
            Op::Unary(Unary::F80Quiet, Slot(next - 1)),
        ]
    }

    /// Function 1 returns a float, and 2 stores what 1 gives it.
    fn settled(ops: Vec<Op>, float: usize, declared: bool) -> (BTreeMap<u32, Function>, Singles) {
        let one = function(ops, many(vec![Slot(0), Slot(float)]));
        let after = Block {
            ops: vec![Op::Unary(Unary::F80ToF32, Slot(3))],
            exit: Exit::Return(Slot(4)),
        };
        let two = function(
            vec![],
            Exit::CallMany {
                target: 1u32.into(),
                arguments: vec![Slot(0), Slot(1)],
                results: vec![Type::U32, Type::F80],
                next: Box::new(after),
            },
        );
        let mut functions = BTreeMap::from([(1, one), (2, two)]);
        let mut names = BTreeMap::from([(1, vec!["st0"])]);
        let found = settle(&mut functions, &mut names, |_| Some(declared));
        assert_eq!(names[&1].is_empty(), !found.is_empty());
        (functions, found)
    }

    #[test]
    fn a_loaded_float_is_returned_as_its_bits() {
        for declared in [true, false] {
            let (functions, found) = settled(load(2).into(), 3, declared);
            assert_eq!(found[&1], Single { at: 1, x87: true });
            let one = &functions[&1];
            ir::checked_inputs(one, None).unwrap();
            // The input can be a signalling NaN, so it is still loaded.
            assert_eq!(
                one.body.ops.last(),
                Some(&Op::Unary(Unary::F80ToF32, Slot(3)))
            );
            assert_eq!(one.body.exit, Exit::Return(Slot(4)));
            let Exit::Call { next, .. } = &functions[&2].body.exit else {
                panic!("{:?}", functions[&2]);
            };
            // The caller stores the word it gets.
            assert_eq!(next.exit, Exit::Return(Slot(2)));
        }
    }

    #[test]
    fn a_sum_on_the_x87_stack_is_no_f32() {
        let mut ops = Vec::from(load(2));
        ops.push(Op::Binary(Binary::F80Add, Slot(3), Slot(3)));
        let (functions, found) = settled(ops, 4, true);
        assert!(found.is_empty());
        assert!(matches!(functions[&2].body.exit, Exit::CallMany { .. }));
        // Nor is what an f64 leaves there.
        let ops = vec![
            Op::Cast(ir::Cast::ZeroExtend, Slot(1), Type::U64),
            Op::Unary(Unary::F64ToF80, Slot(2)),
            Op::Unary(Unary::F80Quiet, Slot(3)),
        ];
        assert!(settled(ops, 4, true).1.is_empty());
    }

    #[test]
    fn a_constant_or_a_changed_sign_is_still_an_f32() {
        let mut ops = Vec::from(load(2));
        ops.push(Op::Unary(Unary::F80Neg, Slot(3)));
        assert_eq!(settled(ops, 4, true).1.len(), 1);
        let one = |n: u32| vec![Op::Unary(Unary::I32ToF80, n.into())];
        assert_eq!(settled(one(1), 2, true).1.len(), 1);
        assert!(settled(one(0x100_0001), 2, true).1.is_empty());
    }

    #[test]
    fn a_result_of_sse_arithmetic_is_not_loaded_again() {
        let ops = vec![
            Op::Binary(Binary::F32QuietMul, Slot(1), Slot(1)),
            Op::Unary(Unary::F32ToF80, Slot(2)),
            Op::Unary(Unary::F80Quiet, Slot(3)),
        ];
        let (functions, _) = settled(ops, 4, true);
        assert_eq!(functions[&1].body.exit, Exit::Return(Slot(2)));
    }

    #[test]
    fn an_x87_comparison_of_two_floats_is_one_of_their_words() {
        let compare = |last: Op| {
            let mut ops = Vec::from(load(2));
            ops.extend([
                Op::Unary(Unary::F32ToF80, Slot(0)),
                last,
                Op::Binary(Binary::F32Lt, 0u32.into(), Slot(5)),
                Op::Select {
                    condition: Slot(6),
                    yes: 1u32.into(),
                    no: 0u32.into(),
                },
            ]);
            let mut f = BTreeMap::from([(1, function(ops, Exit::Return(Slot(7))))]);
            settle(&mut f, &mut BTreeMap::new(), |_| None);
            ir::checked_inputs(&f[&1], None).unwrap();
            f[&1].body.ops[4]
        };
        let plain = compare(Op::Binary(Binary::F80Relation, Slot(3), Slot(4)));
        assert_eq!(plain, Op::Binary(Binary::F32Lt, Slot(0), Slot(1)));
        // Against another kind of number the order stays with the x87 one.
        let ops = vec![
            Op::Unary(Unary::I32ToF80, Slot(0)),
            Op::Binary(Binary::F80Relation, Slot(2), Slot(2)),
            Op::Binary(Binary::F32Lt, Slot(3), 0u32.into()),
            Op::Select {
                condition: Slot(4),
                yes: 1u32.into(),
                no: 0u32.into(),
            },
        ];
        let before = function(ops, Exit::Return(Slot(5)));
        let mut f = BTreeMap::from([(1, before.clone())]);
        settle(&mut f, &mut BTreeMap::new(), |_| None);
        assert_eq!(f[&1].body, before.body);
    }
}
