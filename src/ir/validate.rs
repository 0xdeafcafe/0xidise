use super::stack::Frame;
use super::*;
use std::collections::BTreeSet;

pub(super) struct Plan {
    pub frame: Option<Frame>,
    pub types: Vec<Type>,
    pub uses: Vec<usize>,
    pub output: Type,
    pub reads: bool,
    pub writes: bool,
    pub children: Option<Box<[Plan; 2]>>,
}

fn valid_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase())
        && s.bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
        && !matches!(
            s,
            "read"
                | "as"
                | "break"
                | "const"
                | "continue"
                | "crate"
                | "else"
                | "enum"
                | "extern"
                | "false"
                | "fn"
                | "for"
                | "if"
                | "impl"
                | "in"
                | "let"
                | "loop"
                | "match"
                | "mod"
                | "move"
                | "mut"
                | "pub"
                | "ref"
                | "return"
                | "self"
                | "static"
                | "struct"
                | "super"
                | "trait"
                | "true"
                | "type"
                | "unsafe"
                | "use"
                | "where"
                | "while"
                | "async"
                | "await"
                | "dyn"
                | "abstract"
                | "become"
                | "box"
                | "do"
                | "final"
                | "macro"
                | "override"
                | "priv"
                | "typeof"
                | "unsized"
                | "virtual"
                | "yield"
                | "try"
                | "gen"
        )
}

pub(super) fn analyse(f: &Function, layout: Option<StackLayout>) -> Result<Plan, Error> {
    let mut names = BTreeSet::new();
    if !f
        .inputs
        .iter()
        .all(|(s, _)| valid_name(s) && names.insert(s))
    {
        return Err(Error {
            path: vec![],
            operation: None,
            message: "invalid, reserved or duplicate input name",
        });
    }
    let inputs: Vec<_> = f.inputs.iter().map(|(_, ty)| *ty).collect();
    let frame = layout
        .map(|layout| Frame::new(layout, &inputs))
        .transpose()
        .map_err(|message| Error {
            path: vec![],
            operation: None,
            message,
        })?;
    block(&f.body, &inputs, &mut vec![], frame)
}

type Check = Result<Type, &'static str>;
fn ty(v: Value, scope: &[Type]) -> Check {
    match v {
        Value::Slot(i) => scope
            .get(i)
            .copied()
            .ok_or("slot is not defined on this path"),
        Value::Literal(t, n) if n <= t.mask() => Ok(t),
        _ => Err("literal exceeds its type"),
    }
}

fn infer(op: Op, scope: &[Type]) -> Check {
    use Binary::*;
    use Type::*;
    let get = |v| ty(v, scope);
    match op {
        Op::Store { address, value } => {
            let t = get(value)?;
            if get(address)? != U32 || !matches!(t, U8 | U16 | U32) {
                return Err("store requires a u32 address and a u8, u16 or u32 value");
            }
            Ok(t)
        }
        Op::Load { address, ty } => {
            if get(address)? != U32 || !matches!(ty, U8 | U16 | U32) {
                return Err("load requires a u32 address and a u8, u16 or u32 result");
            }
            Ok(ty)
        }
        Op::Cast(kind, a, to) => {
            let from = get(a)?;
            if match kind {
                Cast::Truncate => from.bits() < to.bits(),
                _ => from.bits() > to.bits(),
            } {
                return Err("cast goes in the wrong direction");
            }
            Ok(to)
        }
        Op::Unary(op, a) => {
            let t = get(a)?;
            if t == Bool && op != Unary::Not {
                return Err("invalid boolean unary operation");
            }
            Ok(if op == Unary::EvenParity8 { Bool } else { t })
        }
        Op::Binary(op, a, b) => {
            let (x, y) = (get(a)?, get(b)?);
            if matches!(op, Shl | Shr | Sar | RotateLeft | RotateRight) {
                if x == Bool || y == Bool {
                    return Err("shift operands must be integers");
                }
                return Ok(x);
            }
            if x != y {
                return Err("binary operands have different types");
            }
            if x == Bool && !matches!(op, And | Or | Xor | Eq | Ne) {
                return Err("invalid boolean binary operation");
            }
            Ok(if matches!(op, Eq | Ne | Ult | Ule | Slt | Sle) {
                Bool
            } else {
                x
            })
        }
        Op::Select { condition, yes, no } => {
            if get(condition)? != Bool {
                return Err("select needs a boolean");
            }
            let t = get(yes)?;
            if t != get(no)? {
                return Err("select alternatives have different types");
            }
            Ok(t)
        }
    }
}

fn used(uses: &mut [usize], v: Value) {
    if let Value::Slot(i) = v {
        uses[i] += 1;
    }
}

fn block(
    body: &Block,
    outer: &[Type],
    path: &mut Vec<bool>,
    mut frame: Option<Frame>,
) -> Result<Plan, Error> {
    let error = |operation, message| Error {
        path: path.clone(),
        operation,
        message,
    };
    if path.len() > 64 {
        return Err(error(None, "branch nesting exceeds 64"));
    }
    let mut types = outer.to_vec();
    for (i, &op) in body.ops.iter().enumerate() {
        let t = infer(op, &types).map_err(|why| error(Some(i), why))?;
        if op.produces_value() {
            types.push(t);
            if let Some(frame) = &mut frame {
                frame.push(op)
            }
        }
    }
    let mut uses = vec![0; types.len()];
    let mut reads = false;
    let mut writes = false;
    let (output, children) = match &body.exit {
        Exit::Return(value) | Exit::ReturnWithStack { value, .. } => {
            match (&frame, &body.exit) {
                (Some(frame), Exit::ReturnWithStack { pointer, .. }) => {
                    ty(*pointer, &types).map_err(|why| error(None, why))?;
                    if frame.offset(*pointer) != Some(0) {
                        return Err(error(
                            None,
                            "cannot establish entry stack pointer at return",
                        ));
                    }
                }
                (Some(_), _) => return Err(error(None, "return requires a stack pointer")),
                (None, Exit::ReturnWithStack { .. }) => {
                    return Err(error(None, "stack return requires a stack layout"));
                }
                _ => {}
            }
            let t = ty(*value, &types).map_err(|why| error(None, why))?;
            used(&mut uses, *value);
            (t, None)
        }
        Exit::Branch { condition, yes, no } => {
            if ty(*condition, &types).map_err(|why| error(None, why))? != Type::Bool {
                return Err(error(None, "branch needs a boolean"));
            }
            used(&mut uses, *condition);
            let mut visit = |side, child: &Block| {
                path.push(side);
                let result = block(child, &types, path, frame.clone());
                path.pop();
                result
            };
            let children = Box::new([visit(true, yes)?, visit(false, no)?]);
            if children[0].output != children[1].output {
                return Err(Error {
                    path: path.clone(),
                    operation: None,
                    message: "branch return types differ",
                });
            }
            for child in children.iter() {
                reads |= child.reads;
                writes |= child.writes;
                for (n, m) in uses.iter_mut().zip(&child.uses) {
                    *n += m;
                }
            }
            (children[0].output, Some(children))
        }
    };
    // Both kinds of access remain live. A store has no result slot.
    let mut slot = types.len();
    for &op in body.ops.iter().rev() {
        if op.produces_value() {
            slot -= 1;
        }
        if !op.touches_memory() && uses[slot] == 0 {
            continue;
        }
        let mut mark = |v| used(&mut uses, v);
        match op {
            Op::Store { address, value } => {
                writes = true;
                mark(address);
                mark(value);
            }
            Op::Load { address, .. } => {
                reads = true;
                mark(address);
            }
            Op::Unary(_, a) | Op::Cast(_, a, _) => mark(a),
            Op::Binary(_, a, b) => {
                mark(a);
                mark(b);
            }
            Op::Select { condition, yes, no } => {
                mark(condition);
                mark(yes);
                mark(no);
            }
        }
    }
    Ok(Plan {
        frame,
        types,
        uses,
        output,
        reads,
        writes,
        children,
    })
}
