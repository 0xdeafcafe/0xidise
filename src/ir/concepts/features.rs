//! Shared by inference and the synthetic IR trainer. Slot numbers and
//! constants identify relationships within a function, never model inputs.
use crate::ir::{Binary::*, Block, Cast, Exit, Function, Op, Type, Unary, Value};
use Value::{Literal, Slot};

// The order is part of the bundled model's binary format.
enum Feature {
    Ordered,
    SecondTest,
    SharedOperand,
    OppositeSides,
    MixedSigns,
    LowerOnOneEdge,
    UpperOnOneEdge,
    LowerOnBoth,
    UpperOnBoth,
    FirstFallbackZero,
    AcceptsOne,
    OtherFallback,
    OtherResult,
    Reads,
    Writes,
    Arithmetic,
    UnitStep,
    FromRead,
    SameAddress,
    ExtraAccesses,
}
use Feature::*;
const COUNT: usize = ExtraAccesses as usize + 1;
pub type Model = crate::mlp::Mlp<COUNT, 6, 24>;
type Sample = [f32; COUNT];

#[derive(Clone, Copy)]
struct Test(Value, Value, bool);

impl Test {
    fn invert(self) -> Self {
        Self(self.1, self.0, self.2)
    }
}

#[derive(Clone, Copy)]
enum Node {
    Atom,
    Test(Test),
    Choice(Test, Value, Value),
    Read(Value),
    Delta(Value, bool),
}

#[derive(Default)]
struct Graph {
    nodes: Vec<Node>,
    reads: usize,
    stores: Vec<(Value, Value)>,
}

impl Graph {
    fn node(&self, v: Value) -> Node {
        match v {
            Slot(i) => self.nodes[i],
            Literal(..) => Node::Atom,
        }
    }

    fn test(&self, v: Value) -> Option<Test> {
        match self.node(v) {
            Node::Test(t) => Some(t),
            _ => None,
        }
    }

    fn push(&mut self, n: Node) -> Value {
        self.nodes.push(n);
        Slot(self.nodes.len() - 1)
    }

    // A branch and a conditional select expose the same alternatives.
    // Allocate fresh identities for sibling blocks that reuse slot numbers.
    fn lower(&mut self, b: &Block, outer: &[Value]) -> Option<Value> {
        let mut scope = outer.to_vec();
        let resolve = |v, s: &[Value]| match v {
            Slot(i) => s[i],
            _ => v,
        };
        for &op in &b.ops {
            let get = |v| resolve(v, &scope);
            let n = match op {
                Op::Divide { .. }
                | Op::Wide { .. }
                | Op::CheckFrame { .. }
                | Op::CheckTarget { .. }
                | Op::Intrinsic(..)
                | Op::StoreFence => {
                    return None;
                }
                Op::Binary(c @ (Ult | Ule | Slt | Sle), a, b) => {
                    Node::Test(Test(get(a), get(b), matches!(c, Slt | Sle)))
                }
                Op::Unary(Unary::Not, v) if self.test(get(v)).is_some() => {
                    Node::Test(self.test(get(v))?.invert())
                }
                Op::Select { condition, yes, no } => {
                    Node::Choice(self.test(get(condition))?, get(yes), get(no))
                }
                Op::Binary(And, a, b) if self.test(get(a)).is_some() => {
                    Node::Choice(self.test(get(a))?, get(b), Literal(Type::Bool, 0))
                }
                Op::Cast(Cast::ZeroExtend, v, _) if self.test(get(v)).is_some() => {
                    scope.push(get(v));
                    continue;
                }
                Op::Load { address, .. } => {
                    self.reads += 1;
                    Node::Read(get(address))
                }
                Op::Store { address, value } => {
                    self.stores.push((get(address), get(value)));
                    continue;
                }
                Op::Binary(Add | Sub, v, Literal(t, n)) | Op::Binary(Add, Literal(t, n), v) => {
                    Node::Delta(get(v), n == 1 || n == (u64::MAX >> (64 - t.bits())))
                }
                _ => Node::Atom,
            };
            scope.push(self.push(n));
        }
        match &b.exit {
            Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                Some(resolve(*value, &scope))
            }
            Exit::Branch { condition, yes, no } => {
                let t = self.test(resolve(*condition, &scope))?;
                let yes = self.lower(yes, &scope)?;
                let no = self.lower(no, &scope)?;
                Some(self.push(Node::Choice(t, yes, no)))
            }
            _ => None,
        }
    }

    fn choice(&self, v: Value) -> Option<(Test, Value, Value)> {
        match self.node(v) {
            Node::Choice(t, yes, no) => Some((t, yes, no)),
            Node::Test(t) => Some((t, 1u32.into(), 0u32.into())),
            _ => None,
        }
    }
}

pub fn observe(f: &Function) -> Option<Sample> {
    let mut g = Graph::default();
    let inputs: Vec<_> = f.inputs.iter().map(|_| g.push(Node::Atom)).collect();
    let result = g.lower(&f.body, &inputs)?;
    let mut x = [0.; COUNT];
    let mut mark = |feature: Feature, condition| {
        if condition {
            x[feature as usize] = 1.;
        }
    };
    // The provenance of a scalar is irrelevant to a pure comparison.
    mark(Reads, !g.stores.is_empty() && g.reads > 0);
    mark(Writes, !g.stores.is_empty());
    if let Some(&(address, value)) = g.stores.first() {
        let source = if let Node::Delta(v, unit) = g.node(value) {
            mark(Arithmetic, true);
            mark(UnitStep, unit);
            v
        } else {
            value
        };
        if let Node::Read(base) = g.node(source) {
            mark(FromRead, true);
            mark(SameAddress, address == base);
        }
    }
    mark(
        ExtraAccesses,
        !g.stores.is_empty() && (g.reads > 1 || g.stores.len() > 1),
    );
    // Compare the values selected on each edge with the operands that
    // determined it. The model learns how those votes combine across tests.
    let mut current = result;
    let mut previous: Option<Test> = None;
    for _ in 0..2 {
        let Some((mut t, mut yes, mut no)) = g.choice(current) else {
            break;
        };
        let left = g.choice(yes).is_some();
        let right = g.choice(no).is_some();
        if (left && right) || (previous.is_some() && (left || right)) {
            return None;
        }
        if right || (!left && matches!((yes, no), (Literal(_, 0), Literal(_, 1)))) {
            t = t.invert();
            std::mem::swap(&mut yes, &mut no);
        }
        let Test(a, b, signed) = t;
        mark(Ordered, true);
        if let Some(Test(c, d, other)) = previous {
            mark(SecondTest, true);
            let same = |u, v| u == v && matches!(u, Slot(_));
            mark(
                SharedOperand,
                same(a, c)
                    || same(a, d)
                    || same(b, c)
                    || same(b, d)
                    || c == current
                    || d == current,
            );
            mark(OppositeSides, same(a, d) || same(b, c));
            mark(MixedSigns, signed != other);
        }
        mark(LowerOnOneEdge, yes == a || no == b);
        mark(UpperOnOneEdge, yes == b || no == a);
        mark(LowerOnBoth, yes == a && no == b);
        mark(UpperOnBoth, yes == b && no == a);
        mark(
            FirstFallbackZero,
            previous.is_none() && matches!(no, Literal(_, 0)),
        );
        mark(AcceptsOne, matches!(yes, Literal(_, 1)));
        mark(OtherFallback, no != a && no != b);
        mark(OtherResult, !left && !right && yes != a && yes != b);
        previous = Some(t);
        if !left && !right {
            break;
        }
        current = yes;
    }
    Some(x)
}
