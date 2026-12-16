use super::{validate::Plan, *};
use std::fmt::Write;

impl Type {
    pub(super) fn rust(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
        }
    }
    fn signed(self) -> &'static str {
        match self {
            Self::U8 => "i8",
            Self::U16 => "i16",
            Self::U32 => "i32",
            Self::U64 => "i64",
            Self::Bool => unreachable!(),
        }
    }
}

#[derive(Clone)]
struct Expr {
    text: String,
    ty: Type,
    atomic: bool,
}
impl Expr {
    fn atom(&self) -> String {
        if self.atomic {
            self.text.clone()
        } else {
            format!("({})", self.text)
        }
    }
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
    }
}

// The whole function shares one calling convention, including arms that
// contain no effects or only reads.
enum Access {
    Pure,
    Reader,
    Memory(String),
}

impl Access {
    fn read(&self, address: &str, width: u32) -> String {
        match self {
            Self::Memory(name) => format!("{name}.read({address}, {width})"),
            Self::Reader => format!("read({address}, {width})"),
            Self::Pure => unreachable!(),
        }
    }
}

fn expression(op: Op, ty: Type, access: &Access, get: impl Fn(Value) -> Expr) -> Expr {
    use Binary::*;
    let (text, atomic) = match op {
        Op::Store { .. } => unreachable!("a store has no result"),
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
                Unary::Not => (format!("!{x}"), false),
                Unary::Neg => (format!("{x}.wrapping_neg()"), true),
                Unary::SwapBytes => (format!("{x}.swap_bytes()"), true),
                Unary::CountOnes => count("count_ones"),
                Unary::TrailingZeros => count("trailing_zeros"),
                Unary::LeadingZeros => count("leading_zeros"),
                Unary::EvenParity8 => (format!("({x} as u8).count_ones() & 1 == 0"), false),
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
                Cast::Truncate => (format!("{x} as {target}"), false),
                Cast::ZeroExtend => (format!("{target}::from({})", v.text), true),
                Cast::SignExtend if v.ty == Type::Bool => {
                    (format!("{target}::from({}).wrapping_neg()", v.text), true)
                }
                Cast::SignExtend => (format!("{x} as {} as {target}", v.ty.signed()), false),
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
            let (left, right) = (get(a), get(b));
            let (x, y) = (left.atom(), right.atom());
            let method = |m: &str| (format!("{x}.{m}({})", right.text), true);
            match op {
                Add => method("wrapping_add"),
                Sub => method("wrapping_sub"),
                Mul => method("wrapping_mul"),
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
                                format!("(({x} as {}) >> {n}) as {}", ty.signed(), ty.rust()),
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
                    let s = left.ty.signed();
                    // Put a constant on the right, with its signed value.
                    let (lhs, rhs, cmp) = match (a, b, op) {
                        (Value::Literal(..), Value::Slot(_), Slt) => (y, a, ">"),
                        (Value::Literal(..), Value::Slot(_), Sle) => (y, a, ">="),
                        (_, _, Slt) => (x, b, "<"),
                        _ => (x, b, "<="),
                    };
                    let rhs = match rhs {
                        Value::Literal(_, n) => {
                            let shift = 64 - left.ty.bits();
                            (((n << shift) as i64) >> shift).to_string()
                        }
                        _ => format!("({} as {s})", right.atom()),
                    };
                    (format!("({lhs} as {s}) {cmp} {rhs}"), false)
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
                    (format!("{x} {symbol} {y}"), false)
                }
            }
        }
    };
    Expr { text, ty, atomic }
}

fn fresh_name(prefix: &str, scope: &[Option<Expr>]) -> String {
    let mut name = prefix.to_owned();
    let mut n = 2;
    while scope.iter().flatten().any(|e| e.text == name) {
        name = format!("{prefix}_{n}");
        n += 1;
    }
    name
}

fn forwards_result(next: &Block, result: usize) -> bool {
    let value = match next.exit {
        Exit::Return(value) | Exit::ReturnWithStack { value, .. } => value,
        _ => return false,
    };
    value == Value::Slot(result) && !next.ops.iter().any(|op| op.touches_memory())
}

fn block(
    body: &Block,
    plan: &Plan,
    outer: &[Option<Expr>],
    access: &Access,
    indent: &str,
    out: &mut String,
) {
    let mut scope = outer.to_vec();
    let resolve = |v: Value, scope: &[Option<Expr>]| match v {
        Value::Slot(i) => scope[i].as_ref().expect("live dependency").clone(),
        Value::Literal(t, n) => literal(t, n),
    };
    let last_access = body.ops.iter().rposition(|op| op.touches_memory());
    let mut views = std::collections::BTreeMap::new();
    for (index, &op) in body.ops.iter().enumerate() {
        let field = plan.fields.get(&index).map(|site| {
            let name = views.entry(site.slot).or_insert_with(|| {
                let base = resolve(Value::Slot(site.slot), &scope).text;
                let name = fresh_name(&format!("{base}_view"), &scope);
                writeln!(out, "{indent}let {name} = {}({base});", site.name()).unwrap();
                name
            });
            (name.as_str(), site.field_name())
        });
        if let Op::Store { address, value } = op {
            let Access::Memory(name) = access else {
                unreachable!()
            };
            let value = resolve(value, &scope);
            if let Some((view, field)) = field {
                writeln!(out, "{indent}{view}.set_{field}({name}, {})?;", value.text).unwrap();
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
        let ty = plan.types[i];
        let load = matches!(op, Op::Load { .. });
        if !load && plan.uses[i] == 0 {
            scope.push(None);
            continue;
        }
        let returned = matches!(body.exit, Exit::Return(Value::Slot(j)) | Exit::ReturnWithStack{value:Value::Slot(j),..} if j == i);
        let getter = field.map(|(view, field)| match access {
            Access::Reader => format!("{view}.read_{field}(&mut read)"),
            Access::Memory(name) => format!("{view}.{field}({name})"),
            Access::Pure => unreachable!(),
        });
        // All remaining operations are pure and unused if this load is
        // returned directly. Earlier reads must still run in order.
        if returned
            && last_access == Some(index)
            && let Op::Load {
                address,
                ty: Type::U32,
            } = op
        {
            let read = getter.unwrap_or_else(|| access.read(&resolve(address, &scope).text, 4));
            writeln!(out, "{indent}{read}").unwrap();
            return;
        }
        let mut expr = if let Some(getter) = getter {
            Expr {
                text: format!("{getter}?"),
                ty,
                atomic: true,
            }
        } else {
            expression(op, ty, access, |v| resolve(v, &scope))
        };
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
        if load || plan.uses[i] > 1 || (!returned && (location.is_some() || expr.text.len() > 56)) {
            let prefix = location
                .as_deref()
                .or_else(|| plan.locals.get(&index).copied())
                .unwrap_or(match (load, ty) {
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
            };
        }
        scope.push(Some(expr));
    }
    match &body.exit {
        Exit::Call {
            target, arguments, ..
        }
        | Exit::CallMany {
            target, arguments, ..
        }
        | Exit::TailCall {
            target, arguments, ..
        } => {
            let (call, fallible) = if let Some(link) = &plan.link {
                let mut args = link
                    .parameters
                    .iter()
                    .map(|&(i, ty)| {
                        let arg = resolve(arguments[i], &scope);
                        if ty == Type::Bool {
                            format!("{} != 0", arg.atom())
                        } else {
                            arg.text
                        }
                    })
                    .collect::<Vec<_>>();
                if link.writes || link.calls {
                    let Access::Memory(name) = access else {
                        unreachable!()
                    };
                    args.push(name.clone());
                } else if link.reads {
                    args.push(match access {
                        Access::Reader => "&mut read".to_string(),
                        Access::Memory(name) => format!("|a, w| {name}.read(a, w)"),
                        Access::Pure => unreachable!(),
                    });
                }
                (
                    format!("self::{}({})", link.name(), args.join(", ")),
                    link.reads || link.writes || link.calls,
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
                let kind = if matches!(body.exit, Exit::Call { .. }) {
                    "Call"
                } else {
                    "Tail"
                };
                (
                    format!("{host}.dispatch(Transfer::{kind}, {target}, &[{args}])"),
                    true,
                )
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
            // A continuation that only forwards the result needs no binding.
            // Keep the transfer kind and all observable operations intact.
            if let Exit::Call { next, .. } | Exit::CallMany { next, .. } = &body.exit
                && (results.len() > 1 || !forwards_result(next, scope.len()))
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
                    }));
                    names.push(name);
                }
                let pattern = if names.len() == 1 {
                    names.pop().unwrap()
                } else {
                    format!("({})", names.join(", "))
                };
                let propagate = if fallible { "?" } else { "" };
                writeln!(out, "{indent}let {pattern} = {call}{propagate};").unwrap();
                block(next, child, &scope, access, indent, out);
            } else if !fallible && !matches!(access, Access::Pure) {
                writeln!(out, "{indent}Ok({call})").unwrap();
            } else {
                writeln!(out, "{indent}{call}").unwrap();
            }
        }
        Exit::Return(_) | Exit::ReturnWithStack { .. } | Exit::ReturnMany { .. } => {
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
                writeln!(out, "{indent}Ok({text})").unwrap();
            } else {
                writeln!(out, "{indent}{text}").unwrap();
            }
        }
        Exit::Branch { condition, yes, no } => {
            let [a, b] = plan.children.as_slice() else {
                unreachable!()
            };
            let inner = format!("{indent}    ");
            writeln!(out, "{indent}if {} {{", resolve(*condition, &scope).text).unwrap();
            block(yes, a, &scope, access, &inner, out);
            writeln!(out, "{indent}}} else {{").unwrap();
            block(no, b, &scope, access, &inner, out);
            writeln!(out, "{indent}}}").unwrap();
        }
    }
}

pub(super) fn render(f: &Function, plan: &Plan, symbol: &str) -> RustFunction {
    let mut used_inputs = Vec::new();
    let mut args = Vec::new();
    let mut scope = Vec::new();
    for (i, (name, ty)) in f.inputs.iter().enumerate() {
        if plan.uses[i] > 0 {
            used_inputs.push(i);
            args.push(format!("{name}: {}", ty.rust()));
        }
        scope.push(Some(Expr {
            text: name.clone(),
            ty: *ty,
            atomic: true,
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
    let access = if plan.calls || plan.writes {
        let (prefix, interface) = if plan.calls {
            ("host", "Host")
        } else {
            ("memory", "Memory")
        };
        let mut name = prefix.to_owned();
        while f.inputs.iter().any(|(param, _)| param == &name) {
            name.push('_');
        }
        args.push(format!("{name}: &mut impl {interface}<Error = E>"));
        Access::Memory(name)
    } else if plan.reads {
        args.push("mut read: impl FnMut(u32, u8) -> Result<u32, E>".into());
        Access::Reader
    } else {
        Access::Pure
    };
    let mut source = if !matches!(access, Access::Pure) {
        format!(
            "pub fn {symbol}<E>(\n    {},\n) -> Result<{ret}, E> {{\n",
            args.join(",\n    ")
        )
    } else {
        format!("pub fn {symbol}({}) -> {ret} {{\n", args.join(", "))
    };
    block(&f.body, plan, &scope, &access, "    ", &mut source);
    source.push('}');
    fn collect(plan: &Plan, targets: &mut Vec<u32>) {
        if let Some(link) = &plan.link {
            targets.push(link.target)
        }
        for child in &plan.children {
            collect(child, targets)
        }
    }
    let mut linked_targets = Vec::new();
    collect(plan, &mut linked_targets);
    RustFunction {
        symbol: symbol.to_owned(),
        source,
        used_inputs,
        output: plan.outputs[0],
        additional_outputs: plan.outputs[1..].to_vec(),
        reads_memory: plan.reads,
        writes_memory: plan.writes,
        calls_host: plan.calls,
        linked_targets,
        link_depth: plan.link_depth(),
    }
}
