mod ends;
mod epilogue;
mod exits;
mod flat;
mod nest;
mod structured;
use super::{validate::Plan, *};
use std::collections::BTreeMap;
use std::fmt::Write;

impl Type {
    pub(super) fn rust(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::F80 => "Extended",
        }
    }
    fn signed(self) -> &'static str {
        match self {
            Self::U8 => "i8",
            Self::U16 => "i16",
            Self::U32 => "i32",
            Self::U64 => "i64",
            Self::Bool | Self::F80 => unreachable!(),
        }
    }
}

#[derive(Clone)]
struct Expr {
    text: String,
    ty: Type,
    atomic: bool,
    float: Option<String>,
    // Same bits interpreted as the signed integer of this width.
    // Only inline casts carry this. A binding always reads its own value.
    signed: Option<String>,
    // Only inline integer comparisons carry their exact complement. A
    // negated ordered float comparison must still accept unordered inputs.
    inverse: Option<String>,
    view: Option<String>,
}
impl Expr {
    fn from_float(value: String) -> Self {
        Self {
            text: format!("{value}.to_bits()"),
            ty: Type::U32,
            atomic: true,
            float: Some(value),
            signed: None,
            inverse: None,
            view: None,
        }
    }

    fn as_float(&self) -> String {
        self.float
            .clone()
            .unwrap_or_else(|| format!("f32::from_bits({})", self.text))
    }
    fn negated(&self) -> String {
        self.inverse
            .clone()
            .unwrap_or_else(|| format!("!{}", self.atom()))
    }
    fn as_signed(&self) -> String {
        self.signed
            .clone()
            .unwrap_or_else(|| format!("{} as {}", self.atom(), self.ty.signed()))
    }

    fn atom(&self) -> String {
        if self.atomic {
            self.text.clone()
        } else {
            format!("({})", self.text)
        }
    }
}

fn case_labels(ty: Type, mut labels: Vec<u64>) -> String {
    labels.sort_unstable();
    let mut patterns = Vec::new();
    let mut it = labels.into_iter().peekable();
    while let Some(lo) = it.next() {
        let mut hi = lo;
        while hi
            .checked_add(1)
            .is_some_and(|next| it.peek() == Some(&next))
        {
            hi = it.next().unwrap();
        }
        let first = literal(ty, lo).text;
        if hi - lo >= 2 {
            patterns.push(format!("{first}..={}", literal(ty, hi).text));
        } else {
            patterns.push(first);
            if hi != lo {
                patterns.push(literal(ty, hi).text);
            }
        }
    }
    patterns.join(" | ")
}

fn literal(t: Type, n: u64) -> Expr {
    let text = match t {
        Type::Bool => (n != 0).to_string(),
        _ if n == t.mask() => format!("{}::MAX", t.rust()),
        _ if n < 256 => format!("{n}{}", t.rust()),
        _ => format!("{n:#x}_{}", t.rust()),
    };
    Expr {
        text,
        ty: t,
        atomic: true,
        float: None,
        signed: None,
        inverse: None,
        view: None,
    }
}

// The whole function shares one calling convention, including arms that
// contain no effects or only reads.
enum Access {
    Pure,
    Arithmetic,
    Reader,
    Memory(String),
}

impl Access {
    fn read(&self, address: &str, width: u32) -> String {
        match self {
            Self::Memory(name) => format!("{name}.read({address}, {width})"),
            Self::Reader => format!("read({address}, {width})"),
            Self::Pure | Self::Arithmetic => unreachable!(),
        }
    }
}

fn intrinsic(
    op: Intrinsic,
    operands: [Value; 3],
    host: &str,
    get: impl Fn(Value) -> Expr,
) -> String {
    let word = |n: usize| {
        let v = get(operands[n]);
        if v.ty == Type::U32 {
            v.text
        } else {
            format!("u32::from({})", v.text)
        }
    };
    let narrow = |call: String, ty: Type| {
        if ty == Type::U32 {
            call
        } else {
            format!("({call} as {})", ty.rust())
        }
    };
    match op {
        Intrinsic::Atomic(kind, ty) => {
            let operation = match kind {
                AtomicKind::CompareExchange => {
                    format!("CompareExchange {{ expected: {} }}", word(2))
                }
                kind => format!("{kind:?}"),
            };
            let call = format!(
                "{host}.atomic({}, {}, Atomic::{operation}, {})?",
                word(0),
                ty.bits() / 8,
                word(1)
            );
            narrow(call, ty)
        }
        Intrinsic::Timestamp => format!("{host}.timestamp()?"),
        Intrinsic::Breakpoint => format!("{host}.breakpoint({})?", word(0)),
        Intrinsic::X87(function) => {
            let operands = operands[..op.operands()]
                .iter()
                .map(|&v| format!("{}.to_bytes()", get(v).atom()))
                .collect::<Vec<_>>()
                .join(", ");
            format!("Extended::from_bytes({host}.x87(X87Function::{function:?}, &[{operands}])?)")
        }
        Intrinsic::X87Status => format!("{host}.x87_status({})?", get(operands[0]).text),
        Intrinsic::Reciprocal { square_root } => {
            format!("{host}.reciprocal({square_root}, {})?", word(0))
        }
        Intrinsic::ReadMxcsr => format!("{host}.mxcsr()?"),
        Intrinsic::ReadX87Control => format!("{host}.x87_control()?"),
        Intrinsic::Cpuid(n) => format!("{host}.cpuid({}, {})?[{n}]", word(0), word(1)),
        Intrinsic::Interrupt(vector) => format!(
            "{host}.interrupt({vector:#x}, [{}, {}, {}])?",
            word(0),
            word(1),
            word(2)
        ),
        Intrinsic::SetInterrupts(on) => format!("{host}.set_interrupts({on})?"),
        Intrinsic::FlushCaches => format!("{host}.flush_caches()?"),
        Intrinsic::ReadFlags => format!("{host}.flags_word({})?", word(0)),
        Intrinsic::WriteFlags => format!("{host}.set_flags_word({})?", word(0)),
        Intrinsic::DescriptorTable => format!("{host}.descriptor_table()?"),
        Intrinsic::ReadX87Status => format!("{host}.x87_status_word()?"),
        Intrinsic::SaveX87 => format!("{host}.save_x87({})?", word(0)),
        Intrinsic::RestoreX87 => format!("{host}.restore_x87({})?", word(0)),
        Intrinsic::ClearX87Exceptions => format!("{host}.clear_x87_exceptions()?"),
        Intrinsic::WriteX87Control => {
            format!("{host}.set_x87_control({})?", get(operands[0]).text)
        }
        Intrinsic::WriteMxcsr => format!("{host}.set_mxcsr({})?", word(0)),
        Intrinsic::PortRead(ty) => narrow(
            format!(
                "{host}.port_read({}, {})?",
                get(operands[0]).text,
                ty.bits() / 8
            ),
            ty,
        ),
        Intrinsic::PortWrite => format!(
            "{host}.port_write({}, {}, {})?",
            get(operands[0]).text,
            get(operands[1]).ty.bits() / 8,
            word(1)
        ),
    }
}

fn expression(op: Op, ty: Type, access: &Access, get: impl Fn(Value) -> Expr) -> Expr {
    use Binary::*;
    let mut signed = None;
    let mut inverse = None;
    let mut comparison = |lhs: &str, cmp: &str, rhs: &str| {
        let opposite = match cmp {
            "==" => "!=",
            "!=" => "==",
            "<" => ">=",
            ">" => "<=",
            "<=" => ">",
            ">=" => "<",
            _ => unreachable!(),
        };
        inverse = Some(format!("{lhs} {opposite} {rhs}"));
        (format!("{lhs} {cmp} {rhs}"), false)
    };
    let (text, atomic) = match op {
        Op::FrameOffset { base, bias, index } => (
            format!("core::convert::identity({base:#x}u32).wrapping_add({bias:#x}u32).wrapping_add({})", get(index).text),
            true,
        ),
        Op::CheckTarget { .. }
        | Op::CheckFrame { .. }
        | Op::Wide { .. }
        | Op::Store { .. }
        | Op::StoreFence => {
            unreachable!("memory effect has no result")
        }
        Op::Intrinsic(op, operands) => {
            let Access::Memory(name) = access else {
                unreachable!()
            };
            (intrinsic(op, operands, name, get), true)
        }
        Op::Divide {
            high,
            low,
            divisor,
            signed,
        } => {
            let method = if signed { "signed" } else { "unsigned" };
            (
                format!(
                    "DivideError::{method}({}, {}, {})?",
                    get(high).text,
                    get(low).text,
                    get(divisor).text
                ),
                true,
            )
        }
        Op::Load { address, .. } => {
            let addr = get(address).text;
            let load = format!("{}?", access.read(&addr, ty.bits() / 8));
            if ty == Type::U32 {
                (load, true)
            } else {
                (format!("{load} as {}", ty.rust()), false)
            }
        }
        Op::Unary(op, a) => {
            let v = get(a);
            let x = v.atom();
            let count = |method: &str| {
                let s = format!("{x}.{method}()");
                if ty == Type::U32 {
                    (s, true)
                } else {
                    (format!("{s} as {}", ty.rust()), false)
                }
            };
            match op {
                Unary::F32ToF80 => (format!("Extended::from_f32({})", v.text), true),
                Unary::F64ToF80 => (format!("Extended::from_f64({})", v.text), true),
                Unary::F80ToF64 => (format!("{x}.to_f64()"), true),
                Unary::I64ToF80 => (format!("Extended::from_i64({})", v.text), true),
                Unary::F80RoundToI64 => (format!("{x}.round_i64()"), true),
                Unary::F80TruncToI64 => (format!("{x}.trunc_i64()"), true),
                Unary::I32ToF80 => (format!("Extended::from_i32({})", v.text), true),
                Unary::F80Quiet => (format!("{x}.quiet()"), true),
                Unary::F80Neg => (format!("{x}.flipped()"), true),
                Unary::F80Abs => (format!("{x}.abs()"), true),
                Unary::F80Significand => (format!("{x}.significand()"), true),
                Unary::F80SignExponent => (format!("{x}.sign_exponent()"), true),
                Unary::F80Sqrt => (format!("{x}.sqrt()"), true),
                Unary::F80ToF32 => (format!("{x}.to_f32()"), true),
                Unary::F80TruncToI32 => (format!("{x}.trunc_i32()"), true),
                Unary::F80RoundToI32 => (format!("{x}.round_i32()"), true),
                Unary::Not => (v.negated(), false),
                Unary::Neg => (format!("{x}.wrapping_neg()"), true),
                Unary::SwapBytes => (format!("{x}.swap_bytes()"), true),
                Unary::CountOnes => count("count_ones"),
                Unary::TrailingZeros => count("trailing_zeros"),
                Unary::LeadingZeros => count("leading_zeros"),
                Unary::EvenParity8 => (format!("({x} as u8).count_ones() & 1 == 0"), false),
                Unary::I32ToF32 => return Expr::from_float(format!("({} as f32)", v.as_signed())),
                Unary::F32Sqrt => return Expr::from_float(format!("{}.sqrt()", v.as_float())),
                Unary::F32QuietSqrt => (format!("Float32::sqrt({})", v.text), true),
                Unary::F32TruncToI32 => (format!("Float32::trunc_i32({})", v.text), true),
                Unary::F32RoundToI32 => (format!("Float32::round_i32({})", v.text), true),
            }
        }
        Op::Cast(kind, a, to) => {
            let v = get(a);
            let x = v.atom();
            let target = to.rust();
            if v.ty == to {
                return v;
            }
            match kind {
                Cast::Truncate if to == Type::Bool => (format!("{x} & 1 != 0"), false),
                Cast::Truncate => {
                    signed = Some(format!("{x} as {}", to.signed()));
                    (format!("{x} as {target}"), false)
                }
                Cast::ZeroExtend => (format!("{target}::from({})", v.text), true),
                Cast::SignExtend if v.ty == Type::Bool => {
                    (format!("{target}::from({}).wrapping_neg()", v.text), true)
                }
                Cast::SignExtend => {
                    let source = v.as_signed();
                    signed = Some(format!("{source} as {}", to.signed()));
                    (format!("{source} as {target}"), false)
                }
            }
        }
        Op::Select { condition, yes, no } => (
            format!(
                "if {} {{ {} }} else {{ {} }}",
                get(condition).text,
                get(yes).text,
                get(no).text
            ),
            false,
        ),
        Op::Binary(op, a, b) => {
            // Prefer a small positive magnitude for negative displacements.
            // Keep the IR and operand order intact for frame and field recovery.
            let (op, b) = match (op, b) {
                (Add | Sub, Value::Literal(t, n)) if n.wrapping_neg() & t.mask() < n => (
                    if op == Add { Sub } else { Add },
                    Value::Literal(t, n.wrapping_neg() & t.mask()),
                ),
                pair => pair,
            };
            let (left, right) = (get(a), get(b));
            let (x, y) = (left.atom(), right.atom());
            let method = |m: &str| {
                let arg = match b {
                    Value::Literal(t, n) if n < t.mask() && n < 256 => n.to_string(),
                    _ => right.text.clone(),
                };
                (format!("{x}.{m}({arg})"), true)
            };
            match op {
                F80Add => method("plus"),
                F80Sub => method("minus"),
                F80ReverseSub => method("reverse_minus"),
                F80Mul => method("times"),
                F80Div => method("over"),
                F80ReverseDiv => method("reverse_over"),
                F80Relation => method("relation"),
                F80FromParts => (
                    format!("Extended::from_parts({}, {})", left.text, right.text),
                    true,
                ),
                Add => method("wrapping_add"),
                Sub => method("wrapping_sub"),
                Mul => method("wrapping_mul"),
                F32Eq | F32Lt => {
                    let cmp = if op == F32Eq { "==" } else { "<" };
                    (
                        format!("{} {cmp} {}", left.as_float(), right.as_float()),
                        false,
                    )
                }
                // Evaluate both operands even for NaNs. A short-circuit OR
                // could skip a fallible load in a loop condition.
                F32Unordered => (
                    format!(
                        "{}.partial_cmp(&{}).is_none()",
                        left.as_float(),
                        right.as_float()
                    ),
                    true,
                ),
                F32QuietAdd | F32QuietSub | F32QuietMul | F32QuietDiv | F32ProductToI32 => {
                    let name = match op {
                        F32QuietAdd => "add",
                        F32QuietSub => "sub",
                        F32QuietMul => "mul",
                        F32ProductToI32 => "round_product_i32",
                        F32QuietDiv => "div",
                        _ => unreachable!(),
                    };
                    (
                        format!("Float32::{name}({}, {})", left.text, right.text),
                        true,
                    )
                }
                F32Add | F32Sub | F32Mul | F32Div => {
                    let symbol = match op {
                        F32Add => "+",
                        F32Sub => "-",
                        F32Mul => "*",
                        F32Div => "/",
                        _ => unreachable!(),
                    };
                    return Expr::from_float(format!(
                        "({} {symbol} {})",
                        left.as_float(),
                        right.as_float()
                    ));
                }
                Shl | Shr | Sar | RotateLeft | RotateRight => {
                    let width = left.ty.bits();
                    let count = match b {
                        Value::Literal(_, n) => match op {
                            Shl | Shr if n >= u64::from(width) => return literal(ty, 0),
                            Sar => n.min(u64::from(width - 1)).to_string(),
                            _ => (n % u64::from(width)).to_string(),
                        },
                        _ if right.ty == Type::U64 && !matches!(op, RotateLeft | RotateRight) => {
                            format!("{y}.min({width}) as u32")
                        }
                        _ if right.ty == Type::U32 => right.text.clone(),
                        _ => format!("{y} as u32"),
                    };
                    match op {
                        RotateLeft => (format!("{x}.rotate_left({count})"), true),
                        RotateRight => (format!("{x}.rotate_right({count})"), true),
                        Sar => {
                            let n = if matches!(b, Value::Literal(..)) {
                                count
                            } else {
                                format!("({count}).min({})", width - 1)
                            };
                            (
                                format!("(({}) >> {n}) as {}", left.as_signed(), ty.rust()),
                                false,
                            )
                        }
                        _ if matches!(b, Value::Literal(..)) => {
                            let symbol = if op == Shl { "<<" } else { ">>" };
                            (format!("{x} {symbol} {count}"), false)
                        }
                        _ => {
                            let m = if op == Shl {
                                "checked_shl"
                            } else {
                                "checked_shr"
                            };
                            (format!("{x}.{m}({count}).unwrap_or(0)"), true)
                        }
                    }
                }
                Slt | Sle => {
                    // Put a constant on the right, with its signed value.
                    let (lhs, rhs, cmp) = match (a, b, op) {
                        (Value::Literal(..), Value::Slot(_), Slt) => (right.as_signed(), a, ">"),
                        (Value::Literal(..), Value::Slot(_), Sle) => (right.as_signed(), a, ">="),
                        (_, _, Slt) => (left.as_signed(), b, "<"),
                        _ => (left.as_signed(), b, "<="),
                    };
                    let rhs = match rhs {
                        Value::Literal(_, n) => {
                            let shift = 64 - left.ty.bits();
                            (((n << shift) as i64) >> shift).to_string()
                        }
                        _ => format!("({})", right.as_signed()),
                    };
                    comparison(&format!("({lhs})"), cmp, &rhs)
                }
                And | Or | Xor | Eq | Ne | Ult | Ule => {
                    let symbol = match op {
                        And => "&",
                        Or => "|",
                        Xor => "^",
                        Eq => "==",
                        Ne => "!=",
                        Ult => "<",
                        Ule => "<=",
                        _ => unreachable!(),
                    };
                    match op {
                        And | Or | Xor => (format!("{x} {symbol} {y}"), false),
                        _ if matches!((a, b), (Value::Literal(..), Value::Slot(_))) => {
                            let reversed = match op {
                                Ult => ">",
                                Ule => ">=",
                                _ => symbol,
                            };
                            comparison(&y, reversed, &x)
                        }
                        _ => comparison(&x, symbol, &y),
                    }
                }
            }
        }
    };
    Expr {
        text,
        ty,
        atomic,
        float: None,
        signed,
        inverse,
        view: None,
    }
}

fn fresh_name(prefix: &str, scope: &[Option<Expr>]) -> String {
    // One pass over the scope: a function with thousands of values asks for
    // thousands of names, and a scan for each candidate made that cubic.
    let mut plain = false;
    let mut taken = std::collections::HashSet::new();
    let mut note = |name: &str| {
        let Some(rest) = name.strip_prefix(prefix) else { return };
        if rest.is_empty() {
            plain = true;
        } else if let Some(n) = rest.strip_prefix('_').and_then(|n| n.parse::<u64>().ok()) {
            // `word_02` is not the name `word_2`.
            if format!("_{n}") == rest {
                taken.insert(n);
            }
        }
    };
    for e in scope.iter().flatten() {
        // A shared handle appears in expressions as its address, `name.0`.
        note(e.text.strip_suffix(".0").unwrap_or(&e.text));
        if let Some(view) = &e.view {
            note(view);
        }
    }
    if !plain {
        return prefix.to_owned();
    }
    let n = (2..).find(|n| !taken.contains(n)).unwrap();
    format!("{prefix}_{n}")
}

fn forwards_result(next: &Block, result: usize) -> bool {
    let value = match next.exit {
        Exit::Return(value) | Exit::ReturnWithStack { value, .. } => value,
        _ => return false,
    };
    value == Value::Slot(result) && !next.ops.iter().any(|op| op.has_effect())
}

// Follow all arms and call continuations. A nested loop owns its own
// continue slots, so its updates cannot rename an enclosing parameter.
#[derive(Clone, Copy, Default)]
struct LoopBinding {
    role: Option<&'static str>,
    changed: bool,
}

fn loop_bindings(body: &Block, start: usize, bindings: &mut [LoopBinding]) {
    for &op in &body.ops {
        let (slot, role) = match op {
            Op::Load { address, .. } => (address, "source"),
            Op::Store { address, .. } => (address, "destination"),
            Op::Binary(Binary::Sub, v, Value::Literal(_, 1)) => (v, "remaining"),
            Op::Binary(Binary::Add, v, Value::Literal(_, 1)) => (v, "index"),
            _ => continue,
        };
        if let Value::Slot(i) = slot
            && let Some(n) = i.checked_sub(start)
            && let Some(binding) = bindings.get_mut(n)
            && (binding.role.is_none() || matches!(role, "source" | "destination"))
        {
            binding.role = Some(role);
        }
    }
    match &body.exit {
        Exit::Continue(values) => {
            for (i, (binding, &v)) in bindings.iter_mut().zip(values).enumerate() {
                binding.changed |= v != Value::Slot(start + i);
            }
        }
        Exit::Branch { yes, no, .. } => {
            loop_bindings(yes, start, bindings);
            loop_bindings(no, start, bindings);
        }
        Exit::Join { yes, no, next, .. } => {
            loop_bindings(yes, start, bindings);
            loop_bindings(no, start, bindings);
            loop_bindings(next, start, bindings);
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            loop_bindings(next, start, bindings)
        }
        _ => {}
    }
}

// A guard must leave the current path explicitly. At the end of a loop
// body a back edge can instead fall through, after its parallel updates.
#[derive(Clone, Copy)]
enum End<'a> {
    Value,
    Guard,
    Iteration,
    While {
        after: &'a Block,
        start: usize,
    },
    Yield(&'a [usize]),
    Decision(&'a epilogue::Epilogue<'a>),
    LoopExit {
        epilogue: &'a epilogue::Epilogue<'a>,
        guard: bool,
    },
}

impl<'a> End<'a> {
    fn epilogue(self) -> Option<&'a epilogue::Epilogue<'a>> {
        match self {
            Self::Decision(epilogue) | Self::LoopExit { epilogue, .. } => Some(epilogue),
            _ => None,
        }
    }

    fn guard(self) -> Self {
        match self {
            Self::LoopExit { epilogue, .. } => Self::LoopExit {
                epilogue,
                guard: true,
            },
            _ => Self::Guard,
        }
    }

    fn decision_value(self, out: &mut String, indent: &str, value: &str) {
        match self {
            Self::Decision(_) => writeln!(out, "{indent}{value}").unwrap(),
            Self::LoopExit { .. } if value == "()" => writeln!(out, "{indent}break;").unwrap(),
            Self::LoopExit { .. } => writeln!(out, "{indent}break {value};").unwrap(),
            _ => unreachable!(),
        }
    }
}

fn resolve(v: Value, scope: &[Option<Expr>]) -> Expr {
    match v {
        Value::Slot(i) => scope[i].as_ref().expect("live dependency").clone(),
        Value::Literal(t, n) => literal(t, n),
    }
}

// The recogniser guarantees that all live header expressions are single
// use and none escape to the arms. Preserve slot numbering for both arms.
fn inline_condition(
    header: &Block,
    plan: &Plan,
    condition: Value,
    negate: bool,
    scope: &mut Vec<Option<Expr>>,
    access: &Access,
) -> String {
    for &op in &header.ops {
        let i = scope.len();
        if plan.uses[i] == 0 {
            scope.push(None);
            continue;
        }
        let expr = expression(op, plan.types[i], access, |v| resolve(v, scope));
        scope.push(Some(expr));
    }
    let test = resolve(condition, scope);
    if negate { test.negated() } else { test.text }
}

// A nested if can supply the enclosing arm's value directly. Compare only
// live results, in order. A permutation or repeated slot needs its own let.
fn forwards_yields(next: &Block, plan: &Plan, start: usize, end: End<'_>) -> bool {
    let (Exit::Yield(values), End::Yield(uses)) = (&next.exit, end) else {
        return false;
    };
    next.ops.is_empty()
        && values
            .iter()
            .zip(uses)
            .filter(|&(_, &n)| n != 0)
            .map(|(&v, _)| v)
            .eq((start..plan.uses.len())
                .filter(|&i| plan.uses[i] != 0)
                .map(Value::Slot))
}

// Each arm inherits the same outer slots. Only the yielded values used by
// the continuation escape. Even an arm with no live results can fault.
fn join(
    exit: &Exit,
    plan: &Plan,
    scope: &mut Vec<Option<Expr>>,
    access: &Access,
    indent: &str,
    out: &mut String,
    forward: bool,
) {
    let Exit::Join {
        condition, yes, no, ..
    } = exit
    else {
        unreachable!()
    };
    let [a, b, next] = plan.children.as_slice() else {
        unreachable!()
    };
    let start = scope.len();
    let uses = &next.uses[start..start + a.outputs.len()];
    let inner = format!("{indent}    ");
    let mut left = String::new();
    let mut right = String::new();
    block(yes, a, scope, access, &inner, &mut left, End::Yield(uses));
    block(no, b, scope, access, &inner, &mut right, End::Yield(uses));
    if left.is_empty() && right.is_empty() {
        scope.resize(start + uses.len(), None);
        return;
    }
    let test = resolve(*condition, scope);
    let mut names = Vec::new();
    if !forward {
        for (&ty, &count) in a.outputs.iter().zip(uses) {
            if count == 0 {
                scope.push(None);
                continue;
            }
            let name = fresh_name(if ty == Type::Bool { "flag" } else { "selected" }, scope);
            names.push(name.clone());
            scope.push(Some(Expr {
                text: name,
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }));
        }
    }
    if left.is_empty() {
        writeln!(out, "{indent}if {} {{\n{right}{indent}}}", test.negated()).unwrap();
    } else if right.is_empty() {
        writeln!(out, "{indent}if {} {{\n{left}{indent}}}", test.text).unwrap();
    } else {
        let binding = match names.as_slice() {
            [] => String::new(),
            [name] => format!("let {name} = "),
            _ => format!("let ({}) = ", names.join(", ")),
        };
        let terminator = if names.is_empty() { "" } else { ";" };
        writeln!(
            out,
            "{indent}{binding}if {} {{\n{left}{indent}}} else {{\n{right}{indent}}}{terminator}",
            test.text
        )
        .unwrap();
    }
}

// The replaced stores no longer need one temporary address per field.
// Keep any address that is still live outside the group, including child arms.
#[derive(Default)]
struct Compact {
    clears: BTreeMap<usize, Option<(Value, usize, usize)>>,
    hidden: std::collections::BTreeSet<usize>,
    handles: std::collections::BTreeSet<usize>,
    table_slots: BTreeMap<usize, Option<String>>,
    locals: BTreeMap<usize, (usize, u32)>,
}

impl Compact {
    // Hide only the canonical address calculation. Keep every guest operation
    // in place, including a reload after an intervening, possibly aliased store.
    fn stack_locals(&mut self, body: &Block, plan: &Plan, outer: usize) {
        let Some(frame) = &plan.frame else { return };
        let mut covered = std::collections::BTreeMap::<usize, usize>::new();
        for (index, &op) in body.ops.iter().enumerate() {
            let address = match op {
                Op::Load {
                    address,
                    ty: Type::U32,
                } => address,
                Op::Store { address, value } => {
                    let ty = match value {
                        Value::Slot(i) => plan.types[i],
                        Value::Literal(ty, _) => ty,
                    };
                    if ty != Type::U32 {
                        continue;
                    }
                    address
                }
                _ => continue,
            };
            if let Value::Slot(slot) = address
                && let Some(local) = frame.word_local(address)
                && !plan.fields.contains_key(&index)
                && !plan.lookups.contains_key(&index)
                && !self.clears.contains_key(&index)
                && !plan
                    .transfer
                    .as_ref()
                    .is_some_and(|t| t.hidden.contains(&index))
            {
                // Reuse a known displacement across arms and calls without
                // hiding the address. It may also be passed as a raw pointer.
                if slot < outer
                    || plan.children.iter().any(|child| child.uses[slot] != 0)
                    || matches!(&body.exit, Exit::Call { arguments, .. } | Exit::CallMany { arguments, .. } | Exit::TailCall { arguments, .. } if arguments.contains(&address))
                {
                    self.locals.insert(slot, local);
                }
                *covered.entry(slot).or_default() += 1;
            }
        }
        if covered.is_empty() {
            return;
        }
        // The use count includes addresses escaping to other blocks, calls,
        // stores of the address itself and accesses of a different width.
        for (i, &op) in body.ops.iter().filter(|op| op.produces_value()).enumerate() {
            let slot = outer + i;
            if covered.get(&slot) == Some(&plan.uses[slot])
                && frame.canonical(slot) == Some(op)
                && let Some(local) = frame.word_local(Value::Slot(slot))
            {
                self.locals.insert(slot, local);
                self.hidden.insert(slot);
            }
        }
    }
}

fn compact(
    body: &Block,
    plan: &Plan,
    outer: usize,
    indices: &BTreeMap<usize, handles::Action>,
) -> Compact {
    let mut result = Compact::default();
    if !plan.structure {
        return result;
    }
    for l in plan.lookups.values() {
        result.hidden.extend(&l.hidden);
        if let Some(Value::Slot(slot)) = l.saved {
            result
                .table_slots
                .insert(slot, l.read_slot.then(|| l.name.clone()));
        }
    }
    for action in indices.values() {
        if let handles::Action::Index {
            handle: Value::Slot(i),
            ..
        } = action
        {
            result.handles.insert(*i);
        }
    }
    let mut removed = std::collections::BTreeMap::<usize, usize>::new();
    let mut discard = |address: Value| {
        if let Value::Slot(i) = address {
            *removed.entry(i).or_default() += 1;
        }
    };
    let mut previous: Option<(usize, usize)> = None;
    for run in zero_runs::runs(body, plan, outer) {
        let start = run.stores[0];
        let last = *run.stores.last().unwrap();
        // Keep the number of passes. The second clear can fault independently.
        if let Some((head, end)) = previous
            && !body.ops[end + 1..start].iter().any(|op| op.has_effect())
            && let Some(Some((base, count, passes))) = result.clears.get_mut(&head)
            && *base == run.base
            && *count == run.stores.len()
        {
            *passes += 1;
            result.clears.insert(start, None);
            previous = Some((head, last));
        } else {
            result
                .clears
                .insert(start, Some((run.base, run.stores.len(), 1)));
            previous = Some((start, last));
        }
        for &i in &run.stores[1..] {
            let Op::Store { address, .. } = body.ops[i] else {
                unreachable!()
            };
            result.clears.insert(i, None);
            discard(address);
        }
    }
    if let Some(t) = &plan.transfer
        && let Some(base) = t.destination
    {
        for &v in &t.addresses {
            if v != base {
                discard(v);
            }
        }
    }
    if !removed.is_empty() {
        for (i, op) in body.ops.iter().filter(|op| op.produces_value()).enumerate() {
            let slot = outer + i;
            if removed.get(&slot) == Some(&plan.uses[slot])
                && matches!(op, Op::Binary(Binary::Add | Binary::Sub, ..))
            {
                result.hidden.insert(slot);
            }
        }
    }
    result
}

fn guard_check(op: Op, scope: &[Option<Expr>], indent: &str, out: &mut String) -> bool {
    let (actual, expected, error) = match op {
        Op::CheckTarget { actual, expected } => (
            resolve(actual, scope).text,
            format!("{expected:#010x}u32"),
            "TargetError",
        ),
        Op::CheckFrame { actual, expected } => (
            resolve(actual, scope).text,
            resolve(expected, scope).text,
            "FrameError",
        ),
        _ => return false,
    };
    guard_error(&actual, &expected, error, indent, out);
    true
}

fn guard_error(actual: &str, expected: &str, error: &str, indent: &str, out: &mut String) {
    writeln!(out, "{indent}if {actual} != {expected} {{").unwrap();
    writeln!(
        out,
        "{indent}    return Err({error} {{ expected: {expected}, actual: {actual} }}.into());"
    )
    .unwrap();
    writeln!(out, "{indent}}}").unwrap();
}

/// Give the loop written since `at` its natural shape and drop the variable
/// that held its state.
fn nest_states(out: &mut String, at: usize, indent: &str) {
    let declaration = |out: &str, name: &str| {
        let start = out[..at].rfind(&format!("{indent}let mut {name} = "))?;
        let end = start + out[start..at].find('\n')? + 1;
        Some(start..end)
    };
    let declared = |name: &str| {
        let line = out[declaration(out, name)?].trim_end();
        Some(line.strip_suffix(';')?.rsplit_once(" = ")?.1.to_owned())
    };
    if let Some((text, name)) = nest::rebuild(&out[at..], indent.len() / 4, declared) {
        let line = declaration(out, &name).unwrap();
        out.truncate(at);
        out.push_str(&text);
        out.replace_range(line, "");
    }
}

fn block(
    body: &Block,
    plan: &Plan,
    outer: &[Option<Expr>],
    access: &Access,
    indent: &str,
    out: &mut String,
    end: End<'_>,
) {
    if let End::While { after, start } = end
        && suffix::same_cleanup(after, start, body, outer.len())
    {
        writeln!(out, "{indent}break;").unwrap();
        return;
    }
    let finish = |out: &mut String, text: &str| {
        if !matches!(end, End::Value) {
            writeln!(out, "{indent}return {text};").unwrap();
        } else {
            writeln!(out, "{indent}{text}").unwrap();
        }
    };
    let epilogue = end.epilogue();
    let arm = epilogue.and_then(|e| e.arm(plan));
    let cases = flow::cases(body, plan);
    let summary = epilogue
        .is_none()
        .then(|| interval::recognise(body, plan))
        .flatten();
    let own_epilogue = if epilogue.is_none()
        && cases.is_none()
        && summary.is_none()
        && matches!(body.exit, Exit::Branch { .. } | Exit::Loop { .. })
    {
        epilogue::Epilogue::find(body, plan, outer.len(), access)
    } else {
        None
    };
    let cleanups = if arm.is_none() {
        cleanup::actions(body, plan, outer.len())
    } else {
        Default::default()
    };
    let indices = if plan.structure && arm.is_none() {
        handles::actions(body, plan, outer.len())
    } else {
        Default::default()
    };
    let ordered = if arm.is_none() {
        structured::ordered_tests(body, plan, outer.len())
    } else {
        Default::default()
    };
    let mut compact = compact(body, plan, outer.len(), &indices);
    if let Some(epilogue) = epilogue.or(own_epilogue.as_ref()) {
        compact.hidden.extend(epilogue.elided(plan));
    }
    if !ordered.is_empty() {
        for (i, op) in body.ops.iter().filter(|op| op.produces_value()).enumerate() {
            if ordered.contains_key(&(outer.len() + i))
                && let Op::Binary(_, Value::Slot(a), Value::Slot(b)) = op
            {
                compact.hidden.extend([*a, *b]);
            }
        }
    }
    if plan.structure && matches!(access, Access::Memory(_)) {
        compact.stack_locals(body, plan, outer.len());
    }
    let cleanup_start = arm.and_then(|a| a.cleanup_start);
    let runs = structured::StackRuns::find(body, plan, &compact, cleanup_start);
    let mut scope = outer.to_vec();
    let last_access = body.ops.iter().rposition(|op| op.has_effect());
    // Construct a consumed record at the load site. Raw uses can still
    // access the same guest address via the view's transparent word.
    let mut records = std::collections::BTreeMap::new();
    if plan.structure {
        for (&index, site) in &plan.fields {
            if site.slot >= outer.len() {
                records.entry(site.slot).or_insert_with(|| {
                    plan.labels
                        .get(&index)
                        .and_then(|label| label.owner.clone())
                        .unwrap_or_else(|| site.name())
                });
            }
        }
    }
    // A symbol names this stack argument, wherever the body reads it.
    let parameter = |op: Op, ty: Type| {
        let Op::Load { address, .. } = op else {
            return None;
        };
        let n = plan.frame.as_ref()?.argument(address, ty.bits() / 8)?;
        plan.contract.as_ref()?.stack_word(n)
    };
    let addresses: BTreeMap<_, _> = plan
        .labels
        .iter()
        .filter_map(|(index, label)| {
            let stem = label.stem.as_ref()?;
            Some((plan.fields[index].slot, format!("{stem}_addr")))
        })
        .collect();
    for (index, &op) in body.ops.iter().enumerate() {
        if summary.as_ref().is_some_and(|s| index >= s.start) {
            break;
        }
        if cleanup_start.is_some_and(|start| index >= start && op.has_effect()) {
            if op.produces_value() {
                scope.push(None);
            }
            continue;
        }
        if arm.is_some_and(|arm| op.produces_value() && arm.dead.contains(&scope.len())) {
            scope.push(None);
            continue;
        }
        if let Access::Memory(memory) = access
            && runs.emit(index, plan, &mut scope, memory, indent, out)
        {
            continue;
        }
        if let Op::Wide {
            address,
            width,
            lane,
            store,
        } = op
        {
            // Validation guarantees a complete consecutive group. Emit one
            // operation even if the caller only consumes a single word.
            if lane != 0 {
                continue;
            }
            let Access::Memory(memory) = access else {
                unreachable!()
            };
            let address = resolve(address, &scope).text;
            let n = width.words();
            let alignment = width.alignment();
            if store.is_some() {
                let words = body.ops[index..index + n]
                    .iter()
                    .map(|op| {
                        let Op::Wide { store: Some(v), .. } = *op else {
                            unreachable!()
                        };
                        resolve(v, &scope).text
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    out,
                    "{indent}{memory}.write_words({address}, {alignment}, [{words}])?;"
                )
                .unwrap();
            } else {
                let mut pattern = Vec::new();
                for _ in 0..n {
                    if plan.uses[scope.len()] == 0 {
                        pattern.push("_".to_string());
                        scope.push(None);
                    } else {
                        let name = fresh_name("word", &scope);
                        pattern.push(name.clone());
                        scope.push(Some(Expr {
                            text: name,
                            ty: Type::U32,
                            atomic: true,
                            float: None,
                            signed: None,
                            inverse: None,
                            view: None,
                        }));
                    }
                }
                writeln!(
                    out,
                    "{indent}let [{}] = {memory}.read_words::<{n}>({address}, {alignment})?;",
                    pattern.join(", ")
                )
                .unwrap();
            }
            continue;
        }
        if op.produces_value() && compact.hidden.contains(&scope.len()) {
            scope.push(None);
            continue;
        }
        if let Some(clear) = compact.clears.get(&index) {
            if let Some((base, count, passes)) = clear {
                let Access::Memory(memory) = access else {
                    unreachable!()
                };
                let base = resolve(*base, &scope).atom();

                let pad = if *passes > 1 {
                    writeln!(out, "{indent}for _ in 0..{passes} {{").unwrap();
                    "    "
                } else {
                    ""
                };
                writeln!(out, "{indent}{pad}{memory}.clear_words({base}, {count})?;").unwrap();
                if *passes > 1 {
                    writeln!(out, "{indent}}}").unwrap();
                }
            }
            continue;
        }
        let transfer = plan.transfer.as_ref().filter(|t| t.hidden.contains(&index));
        if transfer.is_some_and(|t| index != t.first) {
            if op.produces_value() {
                scope.push(None);
            }
            continue;
        }
        let lookup = transfer.and_then(|t| t.lookup).map(|i| &plan.lookups[&i]);
        let label = plan.labels.get(&index);
        let field = plan
            .fields
            .get(&index)
            .filter(|_| lookup.is_none())
            .map(|site| {
                let base = resolve(Value::Slot(site.slot), &scope);
                let name = if let Some(name) = base.view {
                    name
                } else {
                    let base = base.text;
                    let stem = base.strip_suffix(".0").unwrap_or(&base);
                    // An element address can be an expression with no name.
                    let stem = if validate::valid_name(stem) {
                        stem
                    } else {
                        "element"
                    };
                    let name = fresh_name(&format!("{stem}_view"), &scope);
                    let ty = label
                        .and_then(|l| l.owner.clone())
                        .unwrap_or_else(|| site.name());
                    writeln!(out, "{indent}let {name} = {ty}({base});").unwrap();
                    // Reserve the binding alongside its base so later locals
                    // cannot shadow a view still needed by this or a child block.
                    scope[site.slot].as_mut().unwrap().view = Some(name.clone());
                    name
                };
                (
                    name,
                    label
                        .and_then(|l| l.field.clone())
                        .unwrap_or_else(|| site.field_name()),
                )
            });
        if let Some(transfer) = transfer {
            let Access::Memory(memory) = access else {
                unreachable!()
            };
            if let Some(lookup) = lookup {
                let view = plan.labels[&index].owner.as_deref().unwrap();
                let table = &lookup.name;
                let handle = resolve(lookup.handle, &scope).text;
                let destination = resolve(transfer.destination.unwrap(), &scope).text;
                if let Some(slot) = lookup.saved {
                    let slot = resolve(slot, &scope).text;
                    writeln!(out, "{indent}{view}::copy_from_slot({memory}, {table}, {slot}, {handle}, {destination})?;").unwrap();
                } else {
                    writeln!(
                        out,
                        "{indent}{view}::copy_from({memory}, {table}, {handle}, {destination})?;"
                    )
                    .unwrap();
                }
            } else {
                let (view, _) = field.expect("validated field projection");
                let destinations = if let Some(destination) = transfer.destination {
                    resolve(destination, &scope).text
                } else {
                    let values = transfer
                        .addresses
                        .iter()
                        .map(|&v| resolve(v, &scope).text)
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("[{values}]")
                };
                writeln!(
                    out,
                    "{indent}{view}.copy_fields_to({memory}, {destinations})?;"
                )
                .unwrap();
            }
            scope.push(None); // first field load
            continue;
        }
        if guard_check(op, &scope, indent, out) {
            continue;
        }
        if op == Op::StoreFence {
            let Access::Memory(name) = access else {
                unreachable!()
            };
            writeln!(out, "{indent}{name}.store_fence()?;").unwrap();
            continue;
        }
        if let Op::Intrinsic(intrinsic_op, operands) = op
            && !op.produces_value()
        {
            let Access::Memory(name) = access else {
                unreachable!()
            };
            let call = intrinsic(intrinsic_op, operands, name, |v| resolve(v, &scope));
            writeln!(out, "{indent}{call};").unwrap();
            continue;
        }
        if let Op::Store { address, value } = op {
            if plan
                .steps
                .iter()
                .any(|s| s.store == index && s.action.writes())
            {
                continue;
            }
            let Access::Memory(name) = access else {
                unreachable!()
            };
            let value = resolve(value, &scope);
            if let Some((view, field)) = field {
                writeln!(out, "{indent}{view}.set_{field}({name}, {})?;", value.text).unwrap();
                continue;
            }
            if value.ty == Type::U32
                && let Value::Slot(addr) = address
                && let Some(&(base, depth)) = compact.locals.get(&addr)
            {
                let stack = resolve(Value::Slot(base), &scope).text;
                writeln!(
                    out,
                    "{indent}{name}.write_local({stack}, {depth}, {})?;",
                    value.text
                )
                .unwrap();
                continue;
            }
            let address = resolve(address, &scope).text;
            let width = value.ty.bits() / 8;
            let word = if value.ty == Type::U32 {
                value.text
            } else {
                format!("u32::from({})", value.text)
            };
            writeln!(out, "{indent}{name}.write({address}, {width}, {word})?;").unwrap();
            continue;
        }
        let i = scope.len();
        if cases.is_some()
            && matches!(body.exit, Exit::Branch { condition: Value::Slot(j), .. } if j == i)
        {
            scope.push(None);
            continue;
        }
        let cleanup = cleanups.get(&i);
        let handle = indices.get(&i);
        if matches!(cleanup, Some(cleanup::Action::Hide))
            || matches!(handle, Some(handles::Action::Hide))
        {
            scope.push(None);
            continue;
        }
        let ty = plan.types[i];
        if let Some(step) = plan.steps.iter().find(|step| step.load == i) {
            let (view, field) = field.expect("counter field");
            let Access::Memory(memory) = access else {
                unreachable!()
            };
            let method = step.action.method(&field);
            let call = format!("{view}.{method}({memory})?");
            if step.action.writes() && plan.uses[step.result] == 1 {
                writeln!(out, "{indent}{call};").unwrap();
                scope.push(None);
            } else {
                let name = fresh_name(
                    if step.action.writes() {
                        "count"
                    } else {
                        "next_count"
                    },
                    &scope,
                );
                writeln!(out, "{indent}let {name} = {call};").unwrap();
                scope.push(Some(Expr {
                    text: name,
                    ty,
                    atomic: true,
                    float: None,
                    signed: None,
                    inverse: None,
                    view: None,
                }));
            }
            continue;
        }
        if let Some(step) = plan.steps.iter().find(|step| step.result == i) {
            // Only the arithmetic consumed this load. Its slot temporarily
            // holds the new value until the original result slot is reached.
            scope.push(scope[step.load].clone());
            continue;
        }
        let load = matches!(op, Op::Load { .. } | Op::Divide { .. } | Op::Intrinsic(..));
        if (!load || !op.has_effect()) && plan.uses[i] == 0 {
            scope.push(None);
            continue;
        }
        let returned = matches!(body.exit, Exit::Return(Value::Slot(j)) | Exit::ReturnWithStack{value:Value::Slot(j),..} if j == i);
        // Keep the child view across branches. Operations that need the raw
        // guest address (including null checks and calls) use its word.
        let nested = load && plan.fields.get(&index).is_some_and(|s| s.typed_pointer);
        let suffix = if nested { "_view" } else { "" };
        let getter = if let Some(lookup) = plan.lookups.get(&index) {
            let handle = resolve(lookup.handle, &scope).text;
            let name = &lookup.name;
            let (method, slot) = lookup.saved.map_or(("lookup", String::new()), |slot| {
                (
                    "lookup_from_slot",
                    format!("{}, ", resolve(slot, &scope).text),
                )
            });
            Some(match access {
                Access::Memory(memory) => format!("{name}.{method}({memory}, {slot}{handle})"),
                Access::Reader => format!("{name}.{method}_with(&mut read, {slot}{handle})"),
                _ => unreachable!(),
            })
        } else if let Some(Some(name)) = compact.table_slots.get(&i) {
            Some(match access {
                Access::Memory(memory) => format!("{name}.slot_address({memory})"),
                Access::Reader => format!("{name}.slot_address_with(&mut read)"),
                _ => unreachable!(),
            })
        } else if field.is_none()
            && let Access::Memory(memory) = access
            && let Op::Load {
                address: Value::Slot(addr),
                ty: Type::U32,
            } = op
            && let Some(&(base, depth)) = compact.locals.get(&addr)
        {
            let stack = resolve(Value::Slot(base), &scope).text;
            Some(format!("{memory}.read_local({stack}, {depth})"))
        } else if plan.structure
            && field.is_none()
            && let Access::Memory(memory) = access
            && let Op::Load {
                address: Value::Slot(addr),
                ty: Type::U32,
            } = op
            && let Some((base, n)) = plan
                .frame
                .as_ref()
                .and_then(|f| f.word_argument(Value::Slot(addr)))
            && let Some(stack) = scope[base].as_ref()
        {
            Some(format!("{memory}.read_arg({}, {n})", stack.text))
        } else {
            field.as_ref().map(|(view, field)| match access {
                Access::Reader => format!("{view}.read_{field}{suffix}(&mut read)"),
                Access::Memory(name) => format!("{view}.{field}{suffix}({name})"),
                Access::Pure | Access::Arithmetic => unreachable!(),
            })
        };
        if nested {
            let name = fresh_name(&format!("{}_record", field.as_ref().unwrap().1), &scope);
            writeln!(out, "{indent}let {name} = {}?;", getter.unwrap()).unwrap();
            scope.push(Some(Expr {
                text: format!("{name}.0"),
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: Some(name),
            }));
            continue;
        }
        // All remaining operations are pure and unused if this load is
        // returned directly. Earlier reads must still run in order.
        if returned
            && arm.is_none()
            && last_access == Some(index)
            && let Op::Load {
                address,
                ty: Type::U32,
            } = op
        {
            let read = getter.unwrap_or_else(|| access.read(&resolve(address, &scope).text, 4));
            finish(out, &read);
            return;
        }
        let mut reduction_name = None;
        let mut expr = if let Some(&(a, b)) = ordered.get(&i) {
            let lhs = resolve(a, &scope).as_float();
            let rhs = resolve(b, &scope).as_float();
            Expr {
                text: format!("{lhs} <= {rhs}"),
                ty,
                atomic: false,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }
        } else if let Some(&handles::Action::Index {
            handle,
            mask,
            stride,
        }) = handle
        {
            reduction_name = Some("entry_offset");
            let input = resolve(handle, &scope);
            Expr {
                text: if mask.checked_mul(stride).is_some() {
                    format!("({} & {mask:#x}) * {stride}", input.atom())
                } else {
                    format!("({} & {mask:#x}).wrapping_mul({stride})", input.atom())
                },
                ty,
                atomic: mask.checked_mul(stride).is_none(),
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }
        } else if let Some(cleanup::Action::Reduce {
            name,
            method,
            left,
            right,
        }) = cleanup
        {
            reduction_name = Some(*name);
            let array = |lanes: &[Value]| {
                let lanes = lanes
                    .iter()
                    .map(|&v| resolve(v, &scope).text)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("[{lanes}]")
            };
            let mut args = array(left);
            if !right.is_empty() {
                write!(args, ", {}", array(right)).unwrap();
            }
            Expr {
                text: format!("Float32::{method}({args})"),
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }
        } else if let Some(getter) = getter {
            Expr {
                text: format!("{getter}?"),
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            }
        } else {
            expression(op, ty, access, |v| resolve(v, &scope))
        };
        if load
            && let Some(transfer) = &plan.transfer
            && plan.fields[&transfer.first].slot == i
            && let Some(owner) = plan.labels[&transfer.first].owner.as_deref()
        {
            let name = fresh_name("source", &scope);
            writeln!(out, "{indent}let {name} = {owner}({});", expr.text).unwrap();
            expr.text = format!("{name}.0");
            expr.view = Some(name);
            scope.push(Some(expr));
            continue;
        }
        let argument = parameter(op, ty).filter(|_| load);
        if matches!(op, Op::Load { ty: Type::U32, .. })
            && plan.uses[i] != 0
            && !records.contains_key(&i)
            && let Some((p, name)) = argument.and_then(|p| Some((p, p.shape.nominal()?)))
        {
            let binding = fresh_name(&p.name, &scope);
            writeln!(out, "{indent}let {binding} = {name}({});", expr.text).unwrap();
            expr.text = format!("{binding}.0");
            scope.push(Some(expr));
            continue;
        }
        if matches!(op, Op::Load { ty: Type::U32, .. })
            && let Some(view) = records.get(&i)
            && !compact.table_slots.contains_key(&i)
        {
            let prefix = if let Some(p) = argument {
                p.name.as_str()
            } else if plan.lookups.contains_key(&index) {
                "entry"
            } else {
                "record"
            };
            let name = fresh_name(prefix, &scope);
            writeln!(out, "{indent}let {name} = {view}({});", expr.text).unwrap();
            expr.text = format!("{name}.0");
            expr.view = Some(name);
            scope.push(Some(expr));
            continue;
        }
        if load && plan.uses[i] == 0 {
            writeln!(out, "{indent}let _ = {};", expr.text).unwrap();
            scope.push(None);
            continue;
        }
        let location = plan.frame.as_ref().and_then(|frame| match op {
            Op::Load { address, .. } => frame.name(address, ty.bits() / 8),
            _ => frame
                .name(Value::Slot(i), 1)
                .map(|name| format!("{name}_addr")),
        });
        // The entry stack pointer is immutable. A canonical displacement
        // can stay inline even across branches and call continuations.
        if plan.structure
            && !load
            && plan
                .frame
                .as_ref()
                .is_some_and(|f| f.canonical(i) == Some(op))
        {
            scope.push(Some(expr));
            continue;
        }
        if load
            || plan.uses[i] > 1
            || (!returned
                && (reduction_name.is_some()
                    || (!plan.structure && location.is_some())
                    || (expr.text.len() > 56 && !ordered.contains_key(&i))))
        {
            let prefix = argument
                .map(|p| p.name.as_str())
                .or_else(|| (load && compact.handles.contains(&i)).then_some("handle"))
                .or_else(|| compact.table_slots.contains_key(&i).then_some("table_slot"))
                .or_else(|| plan.argument_roles.get(&index).map(|role| role.name()))
                .or_else(|| plan.lookups.contains_key(&index).then_some("entry"))
                .or_else(|| {
                    if plan.structure && location.is_some() && load {
                        plan.locals.get(&index).copied()
                    } else {
                        None
                    }
                })
                .or(location.as_deref())
                .or_else(|| addresses.get(&i).map(String::as_str))
                .or_else(|| label.and_then(|l| l.field.as_deref()))
                .or(reduction_name)
                .or_else(|| plan.locals.get(&index).copied())
                .unwrap_or(match (load, ty) {
                    (true, Type::U64) => "quotient_remainder",
                    (true, Type::U8) => "byte",
                    (true, Type::U16) => "halfword",
                    (true, _) => "word",
                    (_, Type::Bool) => "condition",
                    _ => "value",
                });
            let name = fresh_name(prefix, &scope);
            writeln!(out, "{indent}let {name} = {};", expr.text).unwrap();
            expr = Expr {
                text: name,
                ty,
                atomic: true,
                float: None,
                signed: None,
                inverse: None,
                view: None,
            };
        }
        scope.push(Some(expr));
    }
    if let Some(summary) = summary {
        use interval::Operation::*;
        let argument = |slot| {
            let key = resolve(Value::Slot(slot), &scope);
            if summary.signed {
                format!("{} as i32", key.atom())
            } else {
                key.text
            }
        };
        let value = if summary.signed {
            format!("({})", argument(summary.slot))
        } else {
            resolve(Value::Slot(summary.slot), &scope).atom()
        };
        let result = match summary.op {
            Contains(low, high) => format!("u32::from(({low}..={high}).contains(&{value}))"),
            op => {
                let method = match op {
                    Min(n) => format!("min({n})"),
                    Max(n) => format!("max({n})"),
                    MinOf(i) => format!("min({})", argument(i)),
                    MaxOf(i) => format!("max({})", argument(i)),
                    Clamp(lo, hi) => format!("clamp({lo}, {hi})"),
                    Contains(..) => unreachable!(),
                };
                let cast = if summary.signed { " as u32" } else { "" };
                format!("{value}.{method}{cast}")
            }
        };
        if matches!(access, Access::Pure) {
            finish(out, &result);
        } else {
            finish(out, &format!("Ok({result})"));
        }
        return;
    }
    match &body.exit {
        Exit::Join { next, .. } => {
            let continuation = &plan.children[2];
            let forward = forwards_yields(next, continuation, scope.len(), end);
            join(&body.exit, plan, &mut scope, access, indent, out, forward);
            if !forward {
                block(next, continuation, &scope, access, indent, out, end);
            }
        }
        Exit::Yield(values) => {
            let End::Yield(uses) = end else {
                unreachable!()
            };
            let fields: Vec<_> = values
                .iter()
                .zip(uses)
                .filter(|&(_, &count)| count != 0)
                .map(|(&v, _)| resolve(v, &scope).text)
                .collect();
            match fields.as_slice() {
                [] => {}
                [field] => writeln!(out, "{indent}{field}").unwrap(),
                _ => writeln!(out, "{indent}({})", fields.join(", ")).unwrap(),
            }
        }
        Exit::Loop {
            initial,
            body: inner,
        } => {
            let start = scope.len();
            if plan.structure
                && let Access::Memory(memory) = access
                && let Some((after, continuation)) = structured::clear_loop(
                    inner,
                    &plan.children[0],
                    initial,
                    &mut scope,
                    memory,
                    indent,
                    out,
                )
            {
                if let Some(epilogue) = own_epilogue {
                    let (binding, names) = epilogue.binding(&scope);
                    let nested = format!("{indent}    ");
                    writeln!(out, "{indent}{binding}{{").unwrap();
                    block(
                        after,
                        continuation,
                        &scope,
                        access,
                        &nested,
                        out,
                        End::Decision(&epilogue),
                    );
                    writeln!(out, "{indent}}};").unwrap();
                    let result = epilogue.finish(&names, &scope[..start], access, indent, out);
                    finish(out, &result);
                } else {
                    block(after, continuation, &scope, access, indent, out, end);
                }
                return;
            }
            let mut bindings = vec![LoopBinding::default(); initial.len()];
            loop_bindings(inner, start, &mut bindings);
            for (i, &value) in initial.iter().enumerate() {
                if plan.children[0].uses[start + i] == 0 {
                    scope.push(None);
                    continue;
                }
                let expr = resolve(value, &scope);
                let binding = bindings[i];
                if !binding.changed && expr.atomic {
                    scope.push(Some(expr));
                    continue;
                }
                let role = binding.role.unwrap_or(if expr.ty == Type::Bool {
                    "restart"
                } else {
                    "state"
                });
                let mutable = if binding.changed { "mut " } else { "" };
                let name = fresh_name(role, &scope);
                writeln!(out, "{indent}let {mutable}{name} = {};", expr.text).unwrap();
                scope.push(Some(Expr {
                    text: name,
                    ty: expr.ty,
                    atomic: true,
                    float: None,
                    signed: None,
                    inverse: None,
                    view: None,
                }));
            }
            let header = &plan.children[0];
            let nested = format!("{indent}    ");
            if let Some(epilogue) = own_epilogue {
                let (binding, names) = epilogue.binding(&scope);
                let at = out.len();
                writeln!(out, "{indent}{binding}loop {{").unwrap();
                block(
                    inner,
                    header,
                    &scope,
                    access,
                    &nested,
                    out,
                    End::LoopExit {
                        epilogue: &epilogue,
                        guard: false,
                    },
                );
                writeln!(out, "{indent}}};").unwrap();
                if plan.structure {
                    nest_states(out, at, indent);
                }
                let result = epilogue.finish(&names, &scope[..start], access, indent, out);
                finish(out, &result);
                return;
            }
            if let Some(shape) = flow::while_loop(inner, header) {
                let test = inline_condition(
                    inner,
                    header,
                    shape.condition,
                    shape.inverted,
                    &mut scope,
                    access,
                );
                writeln!(out, "{indent}while {test} {{").unwrap();
                // Header expressions belong to the condition and are out
                // of scope after the test. The IR indices still include them.
                scope[start + initial.len()..].fill(None);
                let (body, p) = shape.body;
                block(
                    body,
                    p,
                    &scope,
                    access,
                    &nested,
                    out,
                    End::While {
                        after: shape.after.0,
                        start: scope.len(),
                    },
                );
                writeln!(out, "{indent}}}").unwrap();
                let (after, p) = shape.after;
                block(after, p, &scope, access, indent, out, end);
            } else {
                let at = out.len();
                writeln!(out, "{indent}loop {{").unwrap();
                block(inner, header, &scope, access, &nested, out, End::Iteration);
                writeln!(out, "{indent}}}").unwrap();
                if plan.structure {
                    nest_states(out, at, indent);
                }
            }
        }
        Exit::Continue(values) => {
            let (start, _) = plan.loop_slots.unwrap();
            let updates: Vec<_> = values
                .iter()
                .enumerate()
                .filter_map(|(i, &v)| {
                    let param = scope[start + i].as_ref()?;
                    (Value::Slot(start + i) != v)
                        .then(|| (param.text.clone(), resolve(v, &scope).text))
                })
                .collect();
            match updates.as_slice() {
                [] => {}
                [(name, value)] => writeln!(out, "{indent}{name} = {value};").unwrap(),
                _ => {
                    let (names, values): (Vec<_>, Vec<_>) = updates.into_iter().unzip();
                    writeln!(
                        out,
                        "{indent}({}) = ({});",
                        names.join(", "),
                        values.join(", ")
                    )
                    .unwrap();
                }
            }
            if !matches!(
                end,
                End::Iteration | End::While { .. } | End::LoopExit { guard: false, .. }
            ) {
                writeln!(out, "{indent}continue;").unwrap();
            }
        }
        Exit::Call {
            target, arguments, ..
        }
        | Exit::CallMany {
            target, arguments, ..
        }
        | Exit::TailCall {
            target, arguments, ..
        } => {
            if plan.restart {
                if !arguments.is_empty() {
                    let params = (0..arguments.len())
                        .map(|i| resolve(Value::Slot(i), &scope).text)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let values = arguments
                        .iter()
                        .map(|&v| resolve(v, &scope).text)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let comma = if arguments.len() == 1 { "," } else { "" };
                    writeln!(out, "{indent}({params}{comma}) = ({values}{comma});").unwrap();
                }
                writeln!(out, "{indent}continue 'restart;").unwrap();
                return;
            }
            let (call, fallible) = if let Some(link) = &plan.link {
                let mut args = link
                    .parameters
                    .iter()
                    .map(|&(i, ty)| {
                        let arg = resolve(arguments[i], &scope);
                        if ty == Type::Bool {
                            format!("{} != 0", arg.atom())
                        } else if let Some(name) = link.nominal.get(&i) {
                            format!("{name}({})", arg.text)
                        } else {
                            arg.text
                        }
                    })
                    .collect::<Vec<_>>();
                if link.writes || link.calls || link.wide {
                    let Access::Memory(name) = access else {
                        unreachable!()
                    };
                    args.push(name.clone());
                } else if link.reads {
                    args.push(match access {
                        Access::Reader => "&mut read".to_string(),
                        Access::Memory(name) if link.recursive => {
                            format!("&mut |a, w| {name}.read(a, w)")
                        }
                        Access::Memory(name) => format!("|a, w| {name}.read(a, w)"),
                        Access::Pure | Access::Arithmetic => unreachable!(),
                    });
                }
                (
                    format!(
                        "{}::{}({})",
                        if link.from_module { "super" } else { "self" },
                        link.name(),
                        args.join(", ")
                    ),
                    link.reads || link.writes || link.calls || link.divides,
                )
            } else {
                let Access::Memory(host) = access else {
                    unreachable!()
                };
                let target = resolve(*target, &scope).text;
                let args = arguments
                    .iter()
                    .map(|&v| resolve(v, &scope).text)
                    .collect::<Vec<_>>()
                    .join(", ");
                let call = match &body.exit {
                    Exit::CallMany { results, .. } => format!(
                        "{host}.dispatch_words::<{}>({target}, &[{args}])",
                        results.len()
                    ),
                    Exit::Call { .. } => {
                        format!("{host}.dispatch(Transfer::Call, {target}, &[{args}])")
                    }
                    _ => format!("{host}.dispatch(Transfer::Tail, {target}, &[{args}])"),
                };
                (call, true)
            };
            // Scalar calls to a tuple definition request the primary word.
            let results = body.exit.call_results();
            let (call, fallible) =
                if results.len() <= 1 && plan.link.as_ref().is_some_and(|s| s.outputs.len() > 1) {
                    let propagate = if fallible { "?" } else { "" };
                    (format!("{call}{propagate}.0"), false)
                } else {
                    (call, fallible)
                };
            // When the continuation only passes the call's result to the
            // epilogue, use the call as the value of the branch or break.
            if let Some(epilogue) = epilogue
                && let [ty] = results
                && let Exit::Call { next, .. } | Exit::CallMany { next, .. } = &body.exit
                && epilogue.forwards_call_result(next, &plan.children[0], scope.len(), *ty)
            {
                let propagate = if fallible { "?" } else { "" };
                end.decision_value(out, indent, &format!("{call}{propagate}"));
                return;
            }
            // A continuation that forwards the result needs no binding
            // unless it passes that value to a shared epilogue.
            if let Exit::Call { next, .. } | Exit::CallMany { next, .. } = &body.exit
                && (epilogue.is_some() || results.len() > 1 || !forwards_result(next, scope.len()))
            {
                let child = &plan.children[0];
                let mut names = Vec::new();
                for &ty in results {
                    let name = if child.uses[scope.len()] == 0 {
                        "_".to_owned()
                    } else {
                        fresh_name(if ty == Type::Bool { "flag" } else { "result" }, &scope)
                    };
                    scope.push(Some(Expr {
                        text: name.clone(),
                        ty,
                        atomic: true,
                        float: None,
                        signed: None,
                        inverse: None,
                        view: None,
                    }));
                    names.push(name);
                }
                let pattern = if names.len() == 1 {
                    names.pop().unwrap()
                } else if plan.link.is_none() {
                    format!("[{}]", names.join(", "))
                } else {
                    format!("({})", names.join(", "))
                };
                let propagate = if fallible { "?" } else { "" };
                writeln!(out, "{indent}let {pattern} = {call}{propagate};").unwrap();
                block(next, child, &scope, access, indent, out, end);
            } else if fallible
                && !matches!(access, Access::Arithmetic)
                && plan
                    .link
                    .as_ref()
                    .is_some_and(|link| link.divides && !link.reads && !link.writes && !link.calls)
            {
                finish(out, &format!("{call}.map_err(Into::into)"));
            } else if !fallible && !matches!(access, Access::Pure) {
                finish(out, &format!("Ok({call})"));
            } else {
                finish(out, &call);
            }
        }
        Exit::Return(_) | Exit::ReturnWithStack { .. } | Exit::ReturnMany { .. } => {
            if let Some(arm) = arm {
                let value = arm.value(&scope);
                end.decision_value(out, indent, &value);
                return;
            }
            let text = match &body.exit {
                Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
                    resolve(*value, &scope).text
                }
                Exit::ReturnMany { values, .. } => format!(
                    "({})",
                    values
                        .iter()
                        .map(|&v| resolve(v, &scope).text)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                _ => unreachable!(),
            };
            if !matches!(access, Access::Pure) {
                finish(out, &format!("Ok({text})"));
            } else {
                finish(out, &text);
            }
        }
        Exit::Branch { condition, yes, no } => {
            let [a, b] = plan.children.as_slice() else {
                unreachable!()
            };
            let inner = format!("{indent}    ");
            if let Some(cases) = cases {
                writeln!(out, "{indent}match {} {{", resolve(cases.key, &scope).text).unwrap();
                let arm_indent = format!("{inner}    ");
                let fallthrough = !matches!(end, End::Decision(_))
                    && cases.defaults.is_empty()
                    && flow::has_branch(cases.default.1)
                    && cases
                        .arms
                        .iter()
                        .all(|(_, _, _, p, _)| !flow::has_branch(p));
                let key_ty = cases.arms[0].0;
                let mut arms = Vec::<(Vec<u64>, String)>::new();
                for (_, n, b, p, len) in cases.arms {
                    // Skipped comparisons account for slots but have no
                    // surviving uses. Preserve every arm's original indices.
                    scope.resize(len, None);
                    let mut code = String::new();
                    block(
                        b,
                        p,
                        &scope,
                        access,
                        &arm_indent,
                        &mut code,
                        if fallthrough { end.guard() } else { end },
                    );
                    if p.link_depth() == 0
                        && let Some((labels, _)) = arms.iter_mut().find(|(_, body)| *body == code)
                    {
                        labels.push(n);
                    } else {
                        arms.push((vec![n], code));
                    }
                }
                for (numbers, code) in arms {
                    let labels = case_labels(key_ty, numbers);
                    if matches!(end, End::Value | End::Decision(_))
                        && !fallthrough
                        && code.lines().count() == 1
                    {
                        writeln!(out, "{inner}{labels} => {},", code.trim()).unwrap();
                    } else {
                        writeln!(out, "{inner}{labels} => {{\n{code}{inner}}}").unwrap();
                    }
                }
                for (lo, hi, (b, p, len)) in cases.defaults {
                    scope.resize(len, None);
                    writeln!(out, "{inner}{lo}..={hi} => {{").unwrap();
                    block(b, p, &scope, access, &arm_indent, out, end);
                    writeln!(out, "{inner}}}").unwrap();
                }
                let (b, p, len) = cases.default;
                scope.resize(len, None);
                if fallthrough {
                    writeln!(out, "{inner}_ => {{}}\n{indent}}}").unwrap();
                    block(b, p, &scope, access, indent, out, end);
                } else {
                    writeln!(out, "{inner}_ => {{").unwrap();
                    block(b, p, &scope, access, &arm_indent, out, end);
                    writeln!(out, "{inner}}}\n{indent}}}").unwrap();
                }
                return;
            }
            if let End::LoopExit { epilogue, .. } = end
                && let Some(prefix) = epilogue.breaks(body, plan, &scope, access, indent)
            {
                writeln!(out, "{indent}if {} {{", prefix.condition).unwrap();
                end.decision_value(out, &inner, &prefix.value);
                writeln!(out, "{indent}}}").unwrap();
                scope.resize(prefix.slots, None);
                block(prefix.next, prefix.plan, &scope, access, indent, out, end);
                return;
            }
            if let End::Decision(epilogue) = end
                && epilogue.predicate(body, plan, &scope, access, indent, None, out)
            {
                return;
            }
            let test = resolve(*condition, &scope);
            if let Some(epilogue) = own_epilogue {
                let (binding, names) = epilogue.binding(&scope);
                if names.len() != 1
                    || !epilogue.predicate(body, plan, &scope, access, indent, Some(&binding), out)
                {
                    let selected = End::Decision(&epilogue);
                    writeln!(out, "{indent}{binding}if {} {{", test.text).unwrap();
                    block(yes, a, &scope, access, &inner, out, selected);
                    writeln!(out, "{indent}}} else {{").unwrap();
                    block(no, b, &scope, access, &inner, out, selected);
                    writeln!(out, "{indent}}};").unwrap();
                }
                let result = epilogue.finish(&names, &scope, access, indent, out);
                finish(out, &result);
                return;
            }
            if epilogue.is_none()
                && let Some((binding, value)) =
                    structured::choice(body, plan, &scope, access, indent)
            {
                out.push_str(&binding);
                finish(out, &value);
                return;
            }
            if epilogue.is_none()
                && let Some(chain) = flow::guards(body, plan)
            {
                // A zero return in a predicate means every check must pass.
                // Otherwise stop at the first matching guard.
                let all = chain.predicate.is_some() && matches!(chain.value, Value::Literal(_, 0));
                let first = if chain.stop_on_true == all {
                    test.negated()
                } else {
                    test.text
                };
                let mut terms = vec![first];
                for (header, p, condition, hit) in chain.tests {
                    let start = scope.len();
                    terms.push(inline_condition(
                        header,
                        p,
                        condition,
                        hit == all,
                        &mut scope,
                        access,
                    ));
                    scope[start..].fill(None);
                }
                let join = if all { "&&" } else { "||" };
                let flat = terms.join(&format!(" {join} "));
                let check = if indent.len() + flat.len() > 84 {
                    terms.join(&format!("\n{inner}{join} "))
                } else {
                    flat
                };
                if let Some(ty) = chain.predicate {
                    let value = if ty == Type::Bool {
                        check
                    } else {
                        format!("{}::from({check})", ty.rust())
                    };
                    if matches!(access, Access::Pure) {
                        finish(out, &value);
                    } else {
                        finish(out, &format!("Ok({value})"));
                    }
                } else {
                    let value = resolve(chain.value, &scope).text;
                    let result = if matches!(access, Access::Pure) {
                        value
                    } else {
                        format!("Ok({value})")
                    };
                    writeln!(
                        out,
                        "{indent}if {check} {{\n{inner}return {result};\n{indent}}}"
                    )
                    .unwrap();
                    let (rest, p) = chain.rest;
                    block(rest, p, &scope, access, indent, out, end);
                }
                return;
            }
            let (left, right) = (flow::has_branch(a), flow::has_branch(b));
            let (next_left, next_right) = (
                matches!(yes.exit, Exit::Continue(_)),
                matches!(no.exit, Exit::Continue(_)),
            );
            let loop_guard = plan.structure
                && matches!(end, End::Iteration | End::LoopExit { .. })
                && !left
                && !right
                && next_left != next_right;
            if !matches!(end, End::Decision(_)) && (left != right || next_left || loop_guard) {
                let guard_is_right = if loop_guard { next_left } else { left };
                let (guard, g, rest, r, check) = if guard_is_right {
                    (no, b, yes, a, test.negated())
                } else {
                    (yes, a, no, b, test.text)
                };
                writeln!(out, "{indent}if {check} {{").unwrap();
                block(guard, g, &scope, access, &inner, out, end.guard());
                writeln!(out, "{indent}}}").unwrap();
                block(rest, r, &scope, access, indent, out, end);
                return;
            }
            writeln!(out, "{indent}if {} {{", test.text).unwrap();
            block(yes, a, &scope, access, &inner, out, end);
            writeln!(out, "{indent}}} else {{").unwrap();
            block(no, b, &scope, access, &inner, out, end);
            writeln!(out, "{indent}}}").unwrap();
        }
    }
}

pub(super) fn render(f: &Function, plan: &Plan, symbol: &str) -> RustFunction {
    let looping = flow::loops(plan);
    let mut used_inputs = Vec::new();
    let mut args = Vec::new();
    let mut scope = Vec::new();
    let mut handle = plan
        .lookups
        .values()
        .filter_map(|lookup| match lookup.handle {
            Value::Slot(i) if i < f.inputs.len() => Some(i),
            _ => None,
        });
    let handle = handle.next().filter(|first| {
        handle.all(|i| i == *first) && !f.inputs.iter().any(|(name, _)| name == "handle")
    });
    let mut bindings = std::collections::BTreeMap::new();
    for (i, (name, ty)) in f.inputs.iter().enumerate() {
        let symbol = plan
            .contract
            .as_ref()
            .filter(|_| plan.transform.is_none())
            .and_then(|c| c.register(i));
        let name = if let Some(p) = symbol {
            p.name.clone()
        } else if handle == Some(i)
            && matches!(
                name.as_str(),
                "eax" | "ecx" | "edx" | "ebx" | "ebp" | "esi" | "edi"
            )
        {
            "handle".to_string()
        } else {
            name.clone()
        };
        if plan.uses[i] > 0 {
            used_inputs.push(i);
            let mutable = if looping { "mut " } else { "" };
            let name = plan
                .transform
                .as_ref()
                .map_or(name.as_str(), |t| t.args[&i]);
            let shared = plan.nominal.get(&i);
            if let Some(shared) = shared {
                bindings.insert(name.to_owned(), shared.clone());
            }
            args.push(format!(
                "{mutable}{name}: {}",
                shared.map_or(ty.rust(), String::as_str)
            ));
        }
        let shared = plan.nominal.get(&i).filter(|_| plan.uses[i] > 0);
        scope.push(Some(Expr {
            text: if shared.is_some() {
                format!("{name}.0")
            } else {
                name.clone()
            },
            ty: *ty,
            atomic: true,
            float: None,
            signed: None,
            inverse: None,
            view: symbol
                .filter(|p| {
                    shared.is_some()
                        && matches!(p.shape, crate::signatures::Shape::Handle(_))
                        && !crate::signatures::PRIMITIVES
                            .iter()
                            .any(|(name, _)| Some(*name) == p.shape.nominal())
                })
                .map(|p| p.name.clone()),
        }));
    }
    let ret = match plan.outputs.as_slice() {
        [t] => t.rust().to_owned(),
        fields => format!(
            "({})",
            fields
                .iter()
                .map(|t| t.rust())
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    let access = if plan.calls || plan.writes || plan.wide {
        let (prefix, interface) = if plan.word_calls {
            ("host", "WordHost")
        } else if plan.calls {
            ("host", "Host")
        } else {
            ("memory", if plan.wide { "WideMemory" } else { "Memory" })
        };
        let mut name = prefix.to_owned();
        while plan.transform.is_none() && f.inputs.iter().any(|(param, _)| param == &name) {
            name.push('_');
        }
        let mut extra = String::new();
        if plan.calls && plan.wide {
            extra.push_str(" + WideMemory");
        }
        if plan.machine {
            extra.push_str(" + Machine");
        }
        if !extra.is_empty() {
            args.push(format!("{name}: &mut (impl {interface}<Error = E>{extra})"));
        } else {
            args.push(format!("{name}: &mut impl {interface}<Error = E>"));
        }
        Access::Memory(name)
    } else if plan.reads {
        // Recursion through an impl FnMut would instantiate another nested
        // &mut reference on every edge.
        let reader = if plan.recursive { "&mut dyn" } else { "impl" };
        args.push(format!(
            "mut read: {reader} FnMut(u32, u8) -> Result<u32, E>"
        ));
        Access::Reader
    } else if plan.divides {
        Access::Arithmetic
    } else {
        Access::Pure
    };
    let local = symbol.rsplit("::").next().unwrap();
    let mut source = if matches!(access, Access::Arithmetic) {
        format!(
            "pub fn {local}({}) -> Result<{ret}, DivideError> {{\n",
            args.join(", ")
        )
    } else if !matches!(access, Access::Pure) {
        let mut error = String::from("E");
        for (required, bound) in [
            (plan.divides, "From<DivideError>"),
            (plan.checks_frame, "From<FrameError>"),
            (plan.checks_target, "From<TargetError>"),
        ] {
            if required {
                error.push_str(if error.len() == 1 { ": " } else { " + " });
                error.push_str(bound);
            }
        }
        format!(
            "pub fn {local}<{error}>(\n    {},\n) -> Result<{ret}, E> {{\n",
            args.join(",\n    ")
        )
    } else {
        format!("pub fn {local}({}) -> {ret} {{\n", args.join(", "))
    };
    // For scalar-only maths, convert each input once at the ABI boundary.
    // Preserve the original expression tree and its intermediate rounding.
    if matches!(f.body.exit, Exit::Return(Value::Slot(i)) if i >= f.inputs.len())
        && f.body.ops.iter().all(|op| {
            matches!(
                op,
                Op::Unary(Unary::F32Sqrt, _)
                    | Op::Binary(
                        Binary::F32Add
                            | Binary::F32Sub
                            | Binary::F32Mul
                            | Binary::F32Div
                            | Binary::F32Eq
                            | Binary::F32Lt
                            | Binary::F32Unordered,
                        ..
                    )
            )
        })
    {
        for &i in &used_inputs {
            let arg = scope[i].as_mut().unwrap();
            let name = &arg.text;
            writeln!(source, "    let {name} = f32::from_bits({name});").unwrap();
            arg.float = Some(name.clone());
        }
    }
    if let Some(transform) = &plan.transform {
        source.push_str(&transform.body);
    } else if looping {
        source.push_str("    'restart: loop {\n");
        block(
            &f.body,
            plan,
            &scope,
            &access,
            "        ",
            &mut source,
            End::Guard,
        );
        source.push_str("    }\n");
    } else {
        block(
            &f.body,
            plan,
            &scope,
            &access,
            "    ",
            &mut source,
            End::Value,
        );
    }
    source.push('}');
    if let Some(contract) = &plan.contract {
        source = format!(
            "/// `{}`\n{}",
            contract.text,
            contracts::tidy(source, &bindings)
        );
    }
    let mut merged = None;
    if plan.early_exits
        && !plan.nested
        && let Some((text, _)) = ends::apply(&source)
    {
        merged = Some(std::mem::replace(&mut source, text));
    }
    // Only the calls that this step wrote once leave the list below.
    let written = merged.is_some().then(|| source.clone());
    if !plan.nested
        && let Some((text, _)) = flat::apply(&source, plan.early_exits)
    {
        source = text;
    }
    if plan.early_exits
        && !plan.nested
        && let Some((text, _)) = exits::apply(&source)
    {
        source = text;
    }
    fn collect(plan: &Plan, targets: &mut Vec<u32>, paths: &mut BTreeMap<u32, String>) {
        if let Some(link) = &plan.link {
            targets.push(link.target);
            let from = if link.from_module { "super" } else { "self" };
            (paths.entry(link.target)).or_insert_with(|| format!("{from}::{}(", link.name()));
        }
        for child in &plan.children {
            collect(child, targets, paths)
        }
    }
    let mut linked_targets = Vec::new();
    let mut paths = BTreeMap::new();
    collect(plan, &mut linked_targets, &mut paths);
    if let (Some(before), Some(written)) = (&merged, &written) {
        for (target, path) in paths {
            let count = |text: &str| text.matches(&path).count();
            for _ in count(written)..count(before) {
                let at = linked_targets.iter().rposition(|t| *t == target);
                linked_targets.remove(at.expect("a merged call is listed"));
            }
        }
    }
    fn collect_tables(plan: &Plan, source: &str, out: &mut BTreeMap<String, RecoveredTable>) {
        for (&i, l) in &plan.lookups {
            if plan.transfer.as_ref().is_some_and(|t| t.lookup == Some(i))
                || source.contains(&format!("{}.lookup", l.name))
                || (l.read_slot && source.contains(&format!("{}.slot_address", l.name)))
            {
                out.insert(l.name.clone(), l.table);
            }
        }
        for child in &plan.children {
            collect_tables(child, source, out);
        }
    }
    let mut tables = Default::default();
    collect_tables(plan, &source, &mut tables);
    RustFunction {
        tables,
        symbol: symbol.to_owned(),
        source,
        used_inputs,
        output: plan.outputs[0],
        additional_outputs: plan.outputs[1..].to_vec(),
        reads_memory: plan.reads,
        writes_memory: plan.writes,
        uses_wide_memory: plan.wide,
        uses_machine: plan.machine,
        divides: plan.divides,
        checks_frame: plan.checks_frame,
        checks_target: plan.checks_target,
        calls_host: plan.calls,
        calls_word_host: plan.word_calls,
        linked_targets,
        link_depth: plan.link_depth(),
    }
}
