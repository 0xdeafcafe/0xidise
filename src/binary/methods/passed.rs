//! What a function does behind its pointer arguments, and so which words can
//! go in and come back as values.
//!
//! A pointer qualifies if it is only read and written through, at distances
//! that the code gives. Then a caller can read those words, pass them, and put
//! back what comes out. For the address of a local nothing else can tell the
//! difference: no other pointer leads there. For any other address the callee
//! must touch nothing but its arguments, in an order that gives the same
//! values even if two of them are the same object.
use super::STACK;
use crate::binary::frames::{ROUNDED, rounded};
use crate::ir::{self, Binary, Block, Exit, Function, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Bytes behind a pointer that are followed.
pub(super) const SPAN: u32 = 0x100;
/// Words that the arguments of a function may add to either side.
const MOST: usize = 16;

/// One stack argument, counted from one, that goes as values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Region {
    pub argument: u32,
    /// Byte distances of the words to read before the call.
    pub reads: Vec<u32>,
    /// Those to write after it.
    pub writes: Vec<u32>,
}

impl Region {
    /// It only gives a word back, whatever was there before.
    pub(crate) fn result(&self) -> bool {
        self.reads.is_empty() && self.writes == [0]
    }

    fn end(&self) -> u32 {
        let last = self.reads.iter().chain(&self.writes).max();
        last.map_or(0, |at| at + 4)
    }

    fn start(&self) -> u32 {
        let first = self.reads.iter().chain(&self.writes).min();
        first.copied().unwrap_or(0)
    }
}

/// By function, in the order of the arguments.
pub(crate) type Passed = BTreeMap<u32, Vec<Region>>;

/// Where a value points to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Root {
    /// So far behind an input.
    Argument(usize, u32),
    /// So far from the stack pointer at the entry, or from the rounded one as
    /// in the frame pass.
    Local(i32),
    Other,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Uses {
    reads: BTreeSet<u32>,
    writes: BTreeSet<u32>,
    /// Something else happens to the pointer.
    bad: bool,
}

type Written = BTreeSet<(usize, u32)>;

/// What a body does behind its arguments and with whom.
#[derive(Debug, Default)]
struct Reach {
    uses: BTreeMap<usize, Uses>,
    /// It calls something or uses other memory.
    more: bool,
    /// It reads through one argument after it wrote through another.
    late: bool,
    /// Words written on the way to each return.
    returns: Vec<Written>,
    /// The functions it calls and what it gives them.
    calls: Vec<(u32, Vec<Root>)>,
    /// Where it rounds the stack pointer down, and to what.
    alignment: Option<(i32, u64)>,
}

/// What a block that yields has written and yields.
struct End {
    written: Option<Written>,
    types: Vec<Type>,
}

struct Scope {
    roots: Vec<Root>,
    types: Vec<Type>,
}

impl Scope {
    fn root(&self, v: Value) -> Root {
        match v {
            Value::Slot(i) => self.roots[i],
            Value::Literal(..) => Root::Other,
        }
    }

    fn ty(&self, v: Value) -> Type {
        match v {
            Value::Slot(i) => self.types[i],
            Value::Literal(ty, _) => ty,
        }
    }
}

impl Reach {
    fn new(f: &Function) -> Self {
        let mut out = Self::default();
        let mut scope = Scope {
            roots: vec![Root::Other; f.inputs.len()],
            types: f.inputs.iter().map(|(_, ty)| *ty).collect(),
        };
        scope.roots[STACK] = Root::Local(0);
        for (i, (name, _)) in f.inputs.iter().enumerate() {
            if name.starts_with("arg_") {
                scope.roots[i] = Root::Argument(i, 0);
                out.uses.insert(i, Uses::default());
            }
        }
        out.block(&f.body, &mut scope, Written::new());
        // What some path leaves alone has to come out as it went in.
        for (input, uses) in &mut out.uses {
            let always = |at: &u32| out.returns.iter().all(|w| w.contains(&(*input, *at)));
            let sometimes = uses.writes.iter().copied().filter(|at| !always(at));
            uses.reads.extend(sometimes.collect::<Vec<_>>());
            uses.bad |= out.returns.is_empty();
        }
        out
    }

    fn spoil(&mut self, scope: &Scope, v: Value) {
        if let Root::Argument(input, _) = scope.root(v) {
            self.uses.entry(input).or_default().bad = true;
        }
    }

    fn access(&mut self, input: usize, at: u32, ty: Type, store: bool, written: &mut Written) {
        let bytes = ty.bits() / 8;
        let uses = self.uses.entry(input).or_default();
        if !matches!(bytes, 1 | 2 | 4) || at >= SPAN || at + bytes > SPAN {
            uses.bad = true;
            return;
        }
        let whole = store && bytes == 4 && at.is_multiple_of(4);
        for word in (at & !3..at + bytes).step_by(4) {
            // A part of a word leaves the rest as it was.
            if !whole && !written.contains(&(input, word)) {
                uses.reads.insert(word);
            }
            if store {
                uses.writes.insert(word);
                written.insert((input, word));
            }
        }
        self.late |= !store && written.iter().any(|(other, _)| *other != input);
    }

    fn block(&mut self, b: &Block, scope: &mut Scope, mut written: Written) -> End {
        let outer = scope.roots.len();
        for op in &b.ops {
            let mut root = Root::Other;
            match *op {
                Op::Binary(which @ (Binary::Add | Binary::Sub), x, Value::Literal(_, n))
                    if scope.root(x) != Root::Other =>
                {
                    let n = match which {
                        Binary::Add => n as u32,
                        _ => (n as u32).wrapping_neg(),
                    };
                    root = match scope.root(x) {
                        Root::Argument(input, at) => Root::Argument(input, at.wrapping_add(n)),
                        Root::Local(at) => Root::Local(at.wrapping_add(n as i32)),
                        Root::Other => Root::Other,
                    };
                }
                Op::Binary(Binary::And, x, Value::Literal(_, mask))
                    if let Root::Local(at) = scope.root(x)
                        && !rounded(at)
                        && (mask as u32).wrapping_neg().is_power_of_two()
                        && *self.alignment.get_or_insert((at, mask)) == (at, mask) =>
                {
                    root = Root::Local(ROUNDED);
                }
                Op::Load { address, ty } => match scope.root(address) {
                    Root::Argument(input, at) => self.access(input, at, ty, false, &mut written),
                    Root::Local(_) => {}
                    Root::Other => self.more = true,
                },
                Op::Store { address, value } => {
                    self.spoil(scope, value);
                    match scope.root(address) {
                        Root::Argument(input, at) => {
                            self.access(input, at, scope.ty(value), true, &mut written);
                        }
                        Root::Local(_) => {}
                        Root::Other => self.more = true,
                    }
                }
                // These clear a register, whatever it held.
                Op::Binary(Binary::Xor | Binary::Sub, x, y) if x == y => {}
                mut op => {
                    self.more |= matches!(op, Op::Intrinsic(..) | Op::Wide { .. });
                    op.map_values(&mut |v| {
                        self.spoil(scope, v);
                        v
                    });
                }
            }
            if op.produces_value() {
                // A form that does not check still has to keep its numbering.
                let ty = ir::infer(*op, &scope.types).ok().flatten();
                scope.types.push(ty.unwrap_or(Type::U32));
                scope.roots.push(root);
            }
        }
        let end = self.exit(&b.exit, scope, written);
        scope.roots.truncate(outer);
        scope.types.truncate(outer);
        end
    }

    fn inner(&mut self, b: &Block, scope: &mut Scope, extra: &[Type], written: Written) -> End {
        let outer = scope.roots.len();
        scope.types.extend(extra);
        scope.roots.resize(scope.types.len(), Root::Other);
        let end = self.block(b, scope, written);
        scope.roots.truncate(outer);
        scope.types.truncate(outer);
        end
    }

    fn exit(&mut self, exit: &Exit, scope: &mut Scope, written: Written) -> End {
        let left = End {
            written: None,
            types: Vec::new(),
        };
        let mut arms = |all: &mut Self, yes: &Block, no: &Block| {
            let yes = all.inner(yes, scope, &[], written.clone());
            let no = all.inner(no, scope, &[], written.clone());
            let types = if yes.types.is_empty() {
                no.types
            } else {
                yes.types
            };
            let written = match (yes.written, no.written) {
                (Some(a), Some(b)) => Some(a.intersection(&b).copied().collect()),
                (a, b) => a.or(b),
            };
            End { written, types }
        };
        match exit {
            Exit::Join { yes, no, next, .. } => {
                let joined = arms(self, yes, no);
                let written = joined.written.unwrap_or(written);
                self.inner(next, scope, &joined.types, written)
            }
            Exit::Branch { yes, no, .. } => arms(self, yes, no),
            Exit::Loop { initial, body } => {
                initial.iter().for_each(|&v| self.spoil(scope, v));
                let types: Vec<_> = initial.iter().map(|&v| scope.ty(v)).collect();
                self.inner(body, scope, &types, written)
            }
            Exit::Yield(values) => {
                values.iter().for_each(|&v| self.spoil(scope, v));
                End {
                    written: Some(written),
                    types: values.iter().map(|&v| scope.ty(v)).collect(),
                }
            }
            Exit::Continue(values) => {
                values.iter().for_each(|&v| self.spoil(scope, v));
                left
            }
            Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                self.spoil(scope, *value);
                self.returns.push(written);
                left
            }
            Exit::ReturnMany { values, .. } => {
                values.iter().for_each(|&v| self.spoil(scope, v));
                self.returns.push(written);
                left
            }
            Exit::Call {
                target,
                arguments,
                next,
            } => {
                self.call(*target, arguments, scope);
                self.inner(next, scope, &[Type::U32], written)
            }
            Exit::CallMany {
                target,
                arguments,
                results,
                next,
            } => {
                self.call(*target, arguments, scope);
                self.inner(next, scope, results, written)
            }
            // Its end is that of another function.
            Exit::TailCall { .. } => {
                self.more = true;
                self.uses.values_mut().for_each(|u| u.bad = true);
                left
            }
        }
    }

    fn call(&mut self, target: Value, arguments: &[Value], scope: &Scope) {
        self.more = true;
        self.spoil(scope, target);
        arguments.iter().for_each(|&v| self.spoil(scope, v));
        if let Value::Literal(_, id) = target
            && !ir::reserved_arity(arguments.len())
        {
            let given = arguments.iter().map(|&v| scope.root(v));
            self.calls.push((id as u32, given.collect()));
        }
    }

    /// The arguments that could go as values, by input.
    fn regions(&self, f: &Function) -> BTreeMap<usize, Region> {
        let region = |(&input, uses): (&usize, &Uses)| {
            let argument = f.inputs[input].0.strip_prefix("arg_")?.parse().ok()?;
            let used = !uses.reads.is_empty() || !uses.writes.is_empty();
            let region = Region {
                argument,
                reads: uses.reads.iter().copied().collect(),
                writes: uses.writes.iter().copied().collect(),
            };
            (used && !uses.bad).then_some((input, region))
        };
        self.uses.iter().filter_map(region).collect()
    }
}

/// Whether a function can take one more argument as values.
pub(crate) fn fit(known: &[Region], region: &Region) -> bool {
    let all = || known.iter().chain([region]);
    let reads: usize = all().map(|r| r.reads.len()).sum();
    let writes: usize = all().map(|r| r.writes.len()).sum();
    reads <= MOST && writes <= MOST
}

/// Find the arguments that can go as values. The bodies need recovered
/// frames. `typed` ones have a type to point to and stay as they are.
pub(crate) fn find(
    functions: &BTreeMap<u32, Function>,
    typed: impl Fn(u32, &str) -> bool,
) -> Passed {
    let reach: BTreeMap<u32, Reach> = (functions.iter())
        .map(|(&id, f)| (id, Reach::new(f)))
        .collect();
    let mut regions: BTreeMap<u32, BTreeMap<usize, Region>> = (functions.iter())
        .map(|(id, f)| {
            let mut all = reach[id].regions(f);
            all.retain(|&input, r| r.result() || !typed(*id, &f.inputs[input].0));
            (*id, all)
        })
        .collect();
    // What the callers give: the address of a local, or something else.
    let mut local = BTreeSet::new();
    for (callee, given) in reach.values().flat_map(|r| &r.calls) {
        let Some(all) = regions.get_mut(callee) else {
            continue;
        };
        let to = &reach[callee];
        let values = all.values().filter(|r| !r.writes.is_empty()).count();
        // Even if two arguments are one object, the order does not show.
        let ordered = !to.late && values <= 1;
        let root = |input: usize| given.get(input).copied().unwrap_or(Root::Other);
        let spans: Vec<_> = (all.iter())
            .filter_map(|(&input, r)| match root(input) {
                Root::Local(at) => Some((
                    input,
                    at + r.start().cast_signed(),
                    at + r.end().cast_signed(),
                )),
                _ => None,
            })
            .collect();
        let meets = |&(input, from, to): &(usize, i32, i32)| {
            // How far apart the two parts of a rounded frame are is not known.
            let meet = |a, b| (a < to && from < b) || rounded(a) != rounded(from);
            let other = |&&(n, a, b): &&(usize, i32, i32)| n != input && meet(a, b);
            spans.iter().any(|s| other(&s))
        };
        let clash: BTreeSet<_> = spans.iter().filter(|s| meets(s)).map(|s| s.0).collect();
        all.retain(|&input, r| {
            r.result()
                || match root(input) {
                    Root::Local(_) => ordered || !clash.contains(&input),
                    _ => ordered && !to.more,
                }
        });
        local.extend(spans.iter().map(|s| (*callee, s.0)));
    }
    let mut out = Passed::new();
    for (id, all) in regions {
        let mut kept: Vec<Region> = Vec::new();
        for (input, region) in all {
            let wanted = region.result() || local.contains(&(id, input));
            if wanted && fit(&kept, &region) {
                kept.push(region);
            }
        }
        if !kept.is_empty() {
            out.insert(id, kept);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Ten inputs would mark a call by the host, so there are three more.
    const BASE: usize = 13;

    /// A function with the registers and two arguments, slots 8 and 9.
    fn function(ops: Vec<Op>, exit: Exit) -> Function {
        let mut inputs: Vec<_> = super::super::INPUTS
            .iter()
            .map(|n| ((*n).to_owned(), Type::U32))
            .collect();
        inputs.push(("arg_1".into(), Type::U32));
        inputs.push(("arg_2".into(), Type::U32));
        inputs.extend((10..BASE).map(|n| (format!("unused_{n}"), Type::U32)));
        assert_eq!(inputs.len(), BASE);
        Function {
            inputs,
            body: Block { ops, exit },
        }
    }

    fn slot(n: usize) -> Value {
        Value::Slot(n)
    }

    fn add(v: Value, n: u32) -> Op {
        Op::Binary(Binary::Add, v, n.into())
    }

    fn load(address: Value) -> Op {
        Op::Load {
            address,
            ty: Type::U32,
        }
    }

    fn store(address: Value, value: Value) -> Op {
        Op::Store { address, value }
    }

    /// Calls 1 with the address of a local and another value.
    fn caller(other: Value) -> Function {
        let mut arguments: Vec<_> = (0..8).map(slot).collect();
        arguments.extend([slot(BASE), other]);
        arguments.resize(BASE, 0u32.into());
        let exit = Exit::Call {
            target: 1u32.into(),
            arguments,
            next: Box::new(Block::returning(0u32.into())),
        };
        let ops = vec![
            Op::Binary(Binary::Sub, slot(STACK), 16u32.into()),
            Op::Binary(Binary::Sub, slot(STACK), 12u32.into()),
        ];
        function(ops, exit)
    }

    fn passed(callee: Function, other: Value) -> Vec<Region> {
        let functions = [(1, callee), (2, caller(other))].into();
        let mut all = find(&functions, |_, _| false);
        all.remove(&1).unwrap_or_default()
    }

    /// Adds the word 4 behind the argument to the one it leads to.
    fn sum() -> Vec<Op> {
        vec![
            add(slot(8), 4),
            load(slot(BASE)),
            load(slot(8)),
            Op::Binary(Binary::Add, slot(BASE + 1), slot(BASE + 2)),
            store(slot(8), slot(BASE + 3)),
        ]
    }

    #[test]
    fn words_read_go_in_and_words_written_come_back() {
        let found = passed(function(sum(), Exit::Return(0u32.into())), 0u32.into());
        let want = Region {
            argument: 1,
            reads: vec![0, 4],
            writes: vec![0],
        };
        assert_eq!(found, [want]);
    }

    #[test]
    fn a_pointer_that_is_kept_stays_a_pointer() {
        let mut ops = sum();
        ops.push(store(0x40_0000u32.into(), slot(8)));
        assert!(passed(function(ops, Exit::Return(0u32.into())), 0u32.into()).is_empty());
        // Returned as well.
        assert!(passed(function(sum(), Exit::Return(slot(8))), 0u32.into()).is_empty());
        // The distance depends on a value.
        let ops = vec![Op::Binary(Binary::Add, slot(8), slot(9)), load(slot(BASE))];
        assert!(passed(function(ops, Exit::Return(0u32.into())), 0u32.into()).is_empty());
    }

    #[test]
    fn a_local_of_a_rounded_frame_goes_as_values_too() {
        // 16 below the entry, that rounded down, and 8 below there.
        let caller = |other| {
            let mut f = caller(other);
            f.body.ops = vec![
                Op::Binary(Binary::Sub, slot(STACK), 16u32.into()),
                Op::Binary(Binary::And, slot(BASE), 0xffff_fff0u32.into()),
                Op::Binary(Binary::Sub, slot(BASE + 1), 8u32.into()),
            ];
            let Exit::Call { arguments, .. } = &mut f.body.exit else {
                unreachable!()
            };
            arguments[8] = slot(BASE + 2);
            f
        };
        let found = |callee, other| {
            let functions = [(1, callee), (2, caller(other))].into();
            find(&functions, |_, _| false).remove(&1).unwrap_or_default()
        };
        let one = function(sum(), Exit::Return(0u32.into()));
        assert_eq!(found(one, 0u32.into())[0].reads, [0, 4]);
        // Two parts of the frame are some unknown bytes apart.
        let ops = vec![
            load(slot(9)),
            store(slot(8), slot(BASE)),
            add(slot(9), 4),
            load(slot(BASE + 1)),
            add(slot(8), 4),
            store(slot(BASE + 3), slot(BASE + 2)),
        ];
        let two = function(ops, Exit::Return(0u32.into()));
        assert!(found(two, slot(BASE)).is_empty());
    }

    #[test]
    fn a_word_that_one_path_leaves_alone_goes_in_too() {
        let arm = |ops| {
            Box::new(Block {
                ops,
                exit: Exit::Return(0u32.into()),
            })
        };
        let exit = Exit::Branch {
            condition: 1u32.into(),
            yes: arm(vec![store(slot(8), 5u32.into())]),
            no: arm(Vec::new()),
        };
        let found = passed(function(Vec::new(), exit), 0u32.into());
        assert_eq!(
            (&found[0].reads[..], &found[0].writes[..]),
            (&[0][..], &[0][..])
        );
    }

    #[test]
    fn two_arguments_that_can_overlap_need_an_order_that_does_not_show() {
        // Copies two words from the second to the first, one after the other.
        let copy = || {
            let ops = vec![
                load(slot(9)),
                store(slot(8), slot(BASE)),
                add(slot(9), 4),
                load(slot(BASE + 1)),
                add(slot(8), 4),
                store(slot(BASE + 3), slot(BASE + 2)),
            ];
            function(ops, Exit::Return(0u32.into()))
        };
        // 16 and 12 bytes below the entry: the words meet.
        assert!(passed(copy(), slot(BASE + 1)).is_empty());
        // An address from elsewhere is no local, and could be anything.
        let found = passed(copy(), slot(0));
        assert_eq!(found.iter().map(|r| r.argument).collect::<Vec<_>>(), [1]);
    }
}
