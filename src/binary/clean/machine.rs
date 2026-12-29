//! Instructions that a finished function has no use for the machine for.
//!
//! [plain] writes accesses of several words, and locked operations, as reads
//! and writes of single words. A finished function borrows what it changes, so
//! nobody else can look in between, and its objects have no alignment that an
//! access could miss.
//!
//! [settle] follows which bits of each value anything reads. The word FNSTSW
//! stores has bits that only the processor knows, but code tests the ones that
//! the comparison before it set. The rest is left in EAX until something else
//! goes there. So a status word becomes those known bits where nothing reads
//! the others, and a read of the processor that nothing reads at all goes.
//! The same goes for a mask that keeps only bits nothing reads: writing AL or
//! AX keeps the rest of EAX, which may be an address, but what reads the
//! result reads the low part. So `(eax & 0xffffff00) | flag` is `flag` there.

use super::walk::{Graph, Out, Root, Rule, Source, What, rewrite};
use crate::ir::{
    AtomicKind, Binary, Cast, Function, Intrinsic, Op, Type, Unary, Value, X87Function,
};
use std::collections::BTreeMap;

/// C0, C2 and C3, which a comparison sets.
const CONDITIONS: u64 = 0x4500;

/// It changes nothing that another operation could see, so it is only there
/// for its value.
pub(super) fn reads_only(kind: Intrinsic) -> bool {
    match kind {
        // These leave their answer for the next read of the status word.
        Intrinsic::X87(X87Function::PartialRemainder | X87Function::Examine) => false,
        Intrinsic::X87(_)
        | Intrinsic::X87Status
        | Intrinsic::Timestamp
        | Intrinsic::Reciprocal { .. }
        | Intrinsic::ReadMxcsr
        | Intrinsic::ReadX87Control
        | Intrinsic::ReadX87Status
        | Intrinsic::Cpuid(_)
        | Intrinsic::ReadFlags
        | Intrinsic::DescriptorTable => true,
        _ => false,
    }
}

struct Plain;

impl Rule for Plain {
    fn op(&mut self, _: usize, op: Op, out: &mut Out) -> Value {
        match op {
            // The words of one store were all worked out before its first, and
            // those of one load have nothing between them.
            Op::Wide {
                address,
                lane,
                store,
                ..
            } => {
                let by = 4 * u32::from(lane);
                let address = match address {
                    v if by == 0 => v,
                    Value::Literal(_, at) => (at as u32).wrapping_add(by).into(),
                    v => out.emit(Op::Binary(Binary::Add, v, by.into())),
                };
                out.emit(match store {
                    Some(value) => Op::Store { address, value },
                    None => Op::Load {
                        address,
                        ty: Type::U32,
                    },
                })
            }
            Op::Intrinsic(Intrinsic::Atomic(kind, ty), [address, operand, expected]) => {
                let old = out.emit(Op::Load { address, ty });
                let op = match kind {
                    AtomicKind::Exchange => None,
                    AtomicKind::CompareExchange => {
                        // It writes the old value back if it is another one.
                        let same = out.emit(Op::Binary(Binary::Eq, old, expected));
                        Some(Op::Select {
                            condition: same,
                            yes: operand,
                            no: old,
                        })
                    }
                    AtomicKind::Add => Some(Op::Binary(Binary::Add, old, operand)),
                    AtomicKind::And => Some(Op::Binary(Binary::And, old, operand)),
                    AtomicKind::Or => Some(Op::Binary(Binary::Or, old, operand)),
                    AtomicKind::Xor => Some(Op::Binary(Binary::Xor, old, operand)),
                };
                let value = op.map_or(operand, |op| out.emit(op));
                out.emit(Op::Store { address, value });
                old
            }
            op => out.emit(op),
        }
    }
}

pub(super) fn plain(f: &mut Function) {
    rewrite(f, &mut Plain);
}

fn mask(ty: Type) -> u64 {
    u64::MAX >> 64u32.saturating_sub(ty.bits())
}

/// The bits of one operand that can change these bits of the value.
fn through(op: Op, n: usize, from: &[Source], bits: u64) -> u64 {
    if bits == 0 {
        return 0;
    }
    let other = match from {
        [a, b] => match [b, a][n] {
            Source::Literal(_, m) => Some(*m),
            Source::Node(_) => None,
        },
        _ => None,
    };
    match op {
        Op::Binary(Binary::And, ..) => bits & other.unwrap_or(u64::MAX),
        Op::Binary(Binary::Or, ..) => bits & !other.unwrap_or(0),
        Op::Binary(Binary::Xor, ..) | Op::Unary(Unary::Not, _) | Op::Cast(Cast::ZeroExtend, ..) => {
            bits
        }
        Op::Cast(Cast::Truncate, _, to) => bits & mask(to),
        // Carries only go up.
        Op::Binary(Binary::Add | Binary::Sub | Binary::Mul, ..) => u64::MAX >> bits.leading_zeros(),
        Op::Binary(kind @ (Binary::Shl | Binary::Shr), ..) if n == 0 => match (kind, other) {
            (Binary::Shl, Some(by @ 0..32)) => bits >> by,
            (Binary::Shr, Some(by @ 0..32)) => bits << by,
            _ => u64::MAX,
        },
        Op::Select { .. } if n > 0 => bits,
        _ => u64::MAX,
    }
}

/// The bits of each value that something reads. `returned` has those of each
/// result, `inputs` those that known functions read of their inputs. Whatever
/// is not in there is read whole.
fn needs(graph: &Graph, returned: &[u64], inputs: &BTreeMap<u32, Vec<u64>>) -> Vec<u64> {
    fn need(all: &mut [u64], work: &mut Vec<usize>, of: Source, bits: u64) {
        if let Source::Node(n) = of
            && bits & !all[n] != 0
        {
            all[n] |= bits;
            work.push(n);
        }
    }
    let mut all = vec![0; graph.nodes.len()];
    let mut work = Vec::new();
    for &(of, root) in &graph.roots {
        let bits = match root {
            Root::Effect => None,
            Root::Argument(id, n) => inputs.get(&id).and_then(|all| all.get(n)),
            Root::Returned(n) => returned.get(n),
        };
        need(&mut all, &mut work, of, bits.copied().unwrap_or(u64::MAX));
    }
    while let Some(at) = work.pop() {
        let node = &graph.nodes[at];
        for (n, &of) in node.from.iter().enumerate() {
            let bits = match node.what {
                What::Op(op) => through(op, n, &node.from, all[at]),
                _ => all[at],
            };
            need(&mut all, &mut work, of, bits);
        }
    }
    all
}

/// The bits that a finished function reads of each of its inputs.
pub(super) fn inputs(f: &Function, known: &BTreeMap<u32, Vec<u64>>) -> Vec<u64> {
    let mut all = needs(&Graph::new(f), &[], known);
    all.truncate(f.inputs.len());
    all
}

struct Settle {
    /// The bits read of the value of each operation.
    needs: Vec<u64>,
}

/// The mask in an `and` with a literal, and its type.
fn masked(op: Op) -> Option<(Type, u64)> {
    match op {
        Op::Binary(Binary::And, _, Value::Literal(ty, m))
        | Op::Binary(Binary::And, Value::Literal(ty, m), _) => Some((ty, m)),
        _ => None,
    }
}

impl Rule for Settle {
    fn op(&mut self, site: usize, op: Op, out: &mut Out) -> Value {
        if let Some((ty, m)) = masked(op)
            && self.needs[site] & m & mask(ty) == 0
        {
            // What it keeps, nothing reads.
            return Value::Literal(ty, 0);
        }
        if let Op::Binary(Binary::Or | Binary::Xor, a, b) = op {
            match (a, b) {
                (Value::Literal(_, 0), v) | (v, Value::Literal(_, 0)) => return v,
                _ => {}
            }
        }
        let Op::Intrinsic(kind, operands) = op else {
            return out.emit(op);
        };
        if !reads_only(kind) {
            return out.emit(op);
        }
        match (kind, self.needs[site]) {
            (Intrinsic::X87(_), 0) => out.emit(Op::Unary(Unary::I32ToF80, 0u32.into())),
            (Intrinsic::Timestamp | Intrinsic::DescriptorTable, 0) => Value::Literal(Type::U64, 0),
            (Intrinsic::ReadX87Control | Intrinsic::ReadX87Status, 0) => {
                Value::Literal(Type::U16, 0)
            }
            (Intrinsic::X87Status, bits) if bits & mask(Type::U16) & !CONDITIONS == 0 => {
                operands[0]
            }
            (Intrinsic::X87Status, _) => out.emit(op),
            (_, 0) => 0u32.into(),
            _ => out.emit(op),
        }
    }
}

/// Write what the machine is not needed for without it. Takes the same as
/// [needs].
pub(super) fn settle(f: &mut Function, returned: &[u64], known: &BTreeMap<u32, Vec<u64>>) {
    let graph = Graph::new(f);
    let reads = |what: &What| match what {
        What::Op(op) => {
            matches!(op, Op::Intrinsic(kind, _) if reads_only(*kind)) || masked(*op).is_some()
        }
        _ => false,
    };
    if !graph.nodes.iter().any(|n| reads(&n.what)) {
        return;
    }
    let all = needs(&graph, returned, known);
    let needs = graph.sites.iter().map(|n| n.map_or(u64::MAX, |n| all[n]));
    let mut rule = Settle {
        needs: needs.collect(),
    };
    rewrite(f, &mut rule);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{self, Block, Exit, Wide};
    use Value::{Literal, Slot};

    fn function(inputs: usize, ops: Vec<Op>, exit: Exit) -> Function {
        let name = |n| (format!("arg_{n}"), Type::U32);
        Function {
            inputs: (0..inputs).map(name).collect(),
            body: Block { ops, exit },
        }
    }

    fn valid(f: &Function) {
        ir::checked_inputs(f, None).unwrap();
    }

    fn load(address: Value) -> Op {
        let ty = Type::U32;
        Op::Load { address, ty }
    }

    #[test]
    fn four_words_at_once_are_four_words() {
        let lane = |address, lane, store| Op::Wide {
            address,
            width: Wide::AlignedQuad,
            lane,
            store,
        };
        let mut ops: Vec<_> = (0..4).map(|n| lane(Slot(0), n, None)).collect();
        let at = Value::from(0x40_0000);
        ops.extend((0..4).map(|n| lane(at, n, Some(Slot(1 + usize::from(n))))));
        let mut f = function(1, ops, Exit::Return(Slot(4)));
        valid(&f);
        plain(&mut f);
        valid(&f);
        assert_eq!(f.body.ops[0], load(Slot(0)));
        assert_eq!(
            f.body.ops[1..3],
            [Op::Binary(Binary::Add, Slot(0), 4u32.into()), load(Slot(2))]
        );
        let last = Op::Store {
            address: 0x40_000cu32.into(),
            value: Slot(7),
        };
        assert_eq!(f.body.ops.last(), Some(&last));
        assert_eq!(f.body.exit, Exit::Return(Slot(7)));
    }

    #[test]
    fn a_locked_operation_is_a_read_and_a_write() {
        let atomic = |kind, expected| {
            let kind = Intrinsic::Atomic(kind, Type::U32);
            Op::Intrinsic(kind, [Slot(0), Slot(1), expected])
        };
        let run = |op| {
            let mut f = function(3, vec![op], Exit::Return(Slot(3)));
            valid(&f);
            plain(&mut f);
            valid(&f);
            // What it gives is the old value.
            assert_eq!(f.body.exit, Exit::Return(Slot(3)));
            f.body.ops
        };
        let store = |value| Op::Store {
            address: Slot(0),
            value,
        };
        let none = 0u32.into();
        let add = Op::Binary(Binary::Add, Slot(3), Slot(1));
        assert_eq!(
            run(atomic(AtomicKind::Add, none)),
            [load(Slot(0)), add, store(Slot(4))]
        );
        assert_eq!(
            run(atomic(AtomicKind::Exchange, none)),
            [load(Slot(0)), store(Slot(1))]
        );
        let select = Op::Select {
            condition: Slot(4),
            yes: Slot(1),
            no: Slot(3),
        };
        assert_eq!(
            run(atomic(AtomicKind::CompareExchange, Slot(2))),
            [
                load(Slot(0)),
                Op::Binary(Binary::Eq, Slot(3), Slot(2)),
                select,
                store(Slot(5))
            ]
        );
    }

    /// `eax = (eax & 0xffff0000) | status`, and the function goes on with
    /// `eax & mask`, which it returns.
    fn status(mask: u32) -> Function {
        let ops = vec![
            Op::Cast(Cast::Truncate, Slot(1), Type::U16),
            Op::Intrinsic(Intrinsic::X87Status, [Slot(2), 0u32.into(), 0u32.into()]),
            Op::Cast(Cast::ZeroExtend, Slot(3), Type::U32),
            Op::Binary(Binary::And, Slot(0), 0xffff_0000u32.into()),
            Op::Binary(Binary::Or, Slot(5), Slot(4)),
            Op::Binary(Binary::And, Slot(6), mask.into()),
        ];
        let f = function(2, ops, Exit::Return(Slot(7)));
        valid(&f);
        f
    }

    fn asks(f: &Function) -> bool {
        let machine = |op: &Op| matches!(op, Op::Intrinsic(..));
        f.body.ops.iter().any(machine)
    }

    #[test]
    fn known_bits_of_a_status_word_need_no_machine() {
        let settled = |mask: u32, returned: &[u64]| {
            let mut f = status(mask);
            settle(&mut f, returned, &BTreeMap::new());
            valid(&f);
            !asks(&f)
        };
        assert!(settled(0x4100, &[]));
        // The top of the stack is not known, nor are the exceptions.
        assert!(!settled(0x7100, &[]));
        assert!(!settled(0x41ff, &[]));
        // Whoever returns nothing may leave anything in EAX.
        assert!(settled(u32::MAX, &[0]));
        assert!(!settled(u32::MAX, &[0xff]));
    }

    /// `eax = (eax & keep) | byte` of an input, returned whole or as a bool.
    #[test]
    fn a_mask_that_keeps_only_unread_bits_is_zero() {
        let run = |keep: u32, returned: &[u64]| {
            let ops = vec![
                Op::Load {
                    address: Slot(1),
                    ty: Type::U8,
                },
                Op::Cast(Cast::ZeroExtend, Slot(2), Type::U32),
                Op::Binary(Binary::And, Slot(0), keep.into()),
                Op::Binary(Binary::Or, Slot(4), Slot(3)),
            ];
            let mut f = function(2, ops, Exit::Return(Slot(5)));
            valid(&f);
            settle(&mut f, returned, &BTreeMap::new());
            valid(&f);
            let and = |op: &Op| matches!(op, Op::Binary(Binary::And | Binary::Or, ..));
            !f.body.ops.iter().any(and)
        };
        // A bool reads AL alone; AH is read by a word of 16 bits.
        assert!(run(0xffff_ff00, &[0xff]));
        assert!(run(0xffff_0000, &[0xffff]));
        assert!(!run(0xffff_00ff, &[0xffff]));
        assert!(!run(0xffff_ff00, &[u64::MAX]));
    }

    #[test]
    fn a_status_word_that_a_callee_ignores_needs_no_machine() {
        let mut f = status(u32::MAX);
        f.body.exit = Exit::Call {
            target: Literal(Type::U32, 0x1000),
            arguments: vec![Slot(7), Slot(0)],
            next: Box::new(Block::returning(Slot(8))),
        };
        let run = |reads: u64| {
            let mut f = f.clone();
            settle(&mut f, &[], &[(0x1000, vec![reads, u64::MAX])].into());
            !asks(&f)
        };
        assert!(run(0) && run(0xffff_0000) && !run(0xffff));
    }

    #[test]
    fn a_loop_that_keeps_the_status_word_and_reads_it_needs_the_machine() {
        let run = |mask: u32| {
            let mut f = status(u32::MAX);
            let test = Op::Binary(Binary::And, Slot(8), mask.into());
            let zero = Op::Binary(Binary::Eq, Slot(9), 0u32.into());
            f.body.exit = Exit::Loop {
                initial: vec![0u32.into()],
                body: Box::new(Block {
                    ops: vec![test, zero],
                    exit: Exit::Branch {
                        condition: Slot(10),
                        yes: Box::new(Block {
                            ops: vec![],
                            exit: Exit::Continue(vec![Slot(7)]),
                        }),
                        no: Box::new(Block::returning(1u32.into())),
                    },
                }),
            };
            valid(&f);
            settle(&mut f, &[], &BTreeMap::new());
            valid(&f);
            !asks(&f)
        };
        assert!(run(0x4000) && !run(0x8000));
    }

    #[test]
    fn a_clock_that_nobody_reads_goes() {
        let run = |exit| {
            let clock = Op::Intrinsic(Intrinsic::Timestamp, [0u32.into(); 3]);
            let low = Op::Cast(Cast::Truncate, Slot(1), Type::U32);
            let mut f = function(1, vec![clock, low], Exit::Return(exit));
            settle(&mut f, &[], &BTreeMap::new());
            valid(&f);
            !asks(&f)
        };
        assert!(run(Slot(0)) && !run(Slot(2)));
    }
}
