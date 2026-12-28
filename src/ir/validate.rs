use super::stack::Frame;
use super::*;
use std::cell::RefCell;
use std::collections::BTreeSet;

#[derive(Clone)]
pub(super) struct Plan {
    pub learned_cleanup: bool,
    pub early_exits: bool,
    pub nested: bool,
    pub structure: bool,
    pub lookups: std::collections::BTreeMap<usize, tables::Lookup>,
    pub transfer: Option<Box<relations::Transfer>>,
    pub restart: bool,
    pub recursive: bool,
    pub transform: Option<Box<transforms::Recovery>>,
    pub loop_slots: Option<(usize, usize)>,
    pub steps: Vec<counter::Step>,
    pub argument_roles: std::collections::BTreeMap<usize, naming::ArgumentRole>,
    pub locals: std::collections::BTreeMap<usize, &'static str>,
    pub fields: std::collections::BTreeMap<usize, views::Site>,
    pub labels: std::collections::BTreeMap<usize, views::Label>,
    pub contract: Option<std::sync::Arc<crate::signatures::Contract>>,
    /// Stack parameters of a signature that the code otherwise contradicts.
    /// They give types to addresses and change nothing in the emitted code.
    pub stack_words: Option<std::sync::Arc<crate::signatures::Contract>>,
    /// Inputs emitted with a shared handle type. Set on the root plan only.
    pub nominal: std::collections::BTreeMap<usize, String>,
    pub frame: Option<Frame>,
    pub slots: usize,
    pub types: Vec<Type>,
    pub uses: Vec<usize>,
    pub outputs: Vec<Type>,
    pub reads: bool,
    pub writes: bool,
    pub calls: bool,
    pub word_calls: bool,
    pub wide: bool,
    pub machine: bool,
    pub divides: bool,
    pub checks_frame: bool,
    pub checks_target: bool,
    pub link: Option<link::Signature>,
    pub children: Vec<Plan>,
}

impl Plan {
    pub fn link_depth(&self) -> usize {
        self.children
            .iter()
            .map(Self::link_depth)
            .chain(self.link.iter().map(|callee| callee.depth + 1))
            .max()
            .unwrap_or(0)
    }
}

pub(super) fn valid_name(s: &str) -> bool {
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

#[derive(Clone, Copy)]
struct Links<'a> {
    calls: Calls<'a>,
    loop_slots: Option<(usize, usize)>,
    join_arm: bool,
}

#[derive(Clone, Copy)]
enum Calls<'a> {
    Linked(&'a Linker, bool),
    Deferred(&'a RefCell<Vec<DeferredCall>>),
}

pub(super) const MAX_DEPTH: usize = 64;

pub(super) fn analyse(
    f: &Function,
    layout: Option<StackLayout>,
    linker: &Linker,
    require_tuple_target: bool,
) -> Result<Plan, Error> {
    analyse_body(f, layout, Calls::Linked(linker, require_tuple_target))
}

fn analyse_body(
    f: &Function,
    layout: Option<StackLayout>,
    calls: Calls<'_>,
) -> Result<Plan, Error> {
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
    let mut plan = block(
        &f.body,
        &inputs,
        &mut vec![],
        frame,
        0,
        Links {
            calls,
            loop_slots: None,
            join_arm: false,
        },
    )?;
    if plan.outputs.is_empty() {
        // Every path diverges. Keep the ordinary signature for its callers.
        plan.outputs.push(Type::U32);
    }
    Ok(plan)
}

struct Call {
    target: Value,
    target_type: Check,
    words: Vec<Type>,
}

struct DeferredCall {
    path: Vec<bool>,
    call: Call,
    results: Option<Vec<Type>>,
}

type LinkedCall<'a> = (Option<&'a link::Signature>, bool);

impl Call {
    fn resolve<'a>(
        &self,
        linker: &'a Linker,
        results: Option<&[Type]>,
        require_tuple_target: bool,
        visible: impl Fn(u32) -> bool,
    ) -> Result<LinkedCall<'a>, &'static str> {
        let signature = linker.resolve(self.target, self.words.len(), visible)?;
        // Only a definition can declare an extended input.
        let extended = |i: usize| {
            signature.is_none() && linker.unresolved && self.words[i] == Type::F80
                || signature.is_some_and(|s| s.parameters.contains(&(i, Type::F80)))
                // Argument elimination drops an unused parameter's type.
                || signature.is_some_and(|s| !s.parameters.iter().any(|&(n, _)| n == i))
                    && self.words[i] == Type::F80
        };
        if self.target_type? != Type::U32
            || self
                .words
                .iter()
                .enumerate()
                .any(|(i, &t)| t != if extended(i) { Type::F80 } else { Type::U32 })
        {
            return Err("call target and arguments must be u32");
        }
        let mut word_calls = false;
        if let Some(results) = results {
            if results.len() < 2 {
                return Err("tuple call requires at least two results");
            }
            if let Some(sig) = signature {
                if sig.outputs.as_slice() != results {
                    return Err("linked result types differ from call");
                }
            } else if linker.word_calls && results.iter().all(|&t| t == Type::U32) {
                word_calls = true;
            } else if require_tuple_target {
                return Err("tuple call requires a linked target");
            }
        }
        Ok((signature, word_calls))
    }
}

/// Body checks shared by result tracking passes with different callees.
pub(super) struct BodyAnalysis {
    calls: Vec<DeferredCall>,
    plan: Result<Plan, Error>,
}

impl BodyAnalysis {
    pub fn new(f: &Function, layout: Option<StackLayout>) -> Self {
        let calls = RefCell::new(Vec::new());
        let plan = analyse_body(f, layout, Calls::Deferred(&calls));
        Self {
            calls: calls.into_inner(),
            plan,
        }
    }

    /// The standalone return shape is available before a cycle is linked.
    pub fn shape(&self) -> Option<&Plan> {
        self.plan.as_ref().ok()
    }

    pub fn link(
        &self,
        body: &Block,
        linker: &Linker,
        visible: impl Fn(u32) -> bool,
    ) -> Result<Plan, Error> {
        // Calls are recorded in validation order, up to the first body error.
        // An earlier link error must still win over that body error.
        let calls = self
            .calls
            .iter()
            .map(|site| {
                site.call
                    .resolve(linker, site.results.as_deref(), true, &visible)
                    .map_err(|message| Error {
                        path: site.path.clone(),
                        operation: None,
                        message,
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut plan = self.plan.as_ref().map_err(Clone::clone)?.clone();
        fn bind<'a>(
            body: &Block,
            plan: &mut Plan,
            calls: &mut impl Iterator<Item = LinkedCall<'a>>,
        ) {
            let call = match body.exit {
                Exit::Call { .. } | Exit::CallMany { .. } | Exit::TailCall { .. } => calls.next(),
                _ => None,
            };
            views::children(body, plan, |b, p| bind(b, p, calls));
            plan.count_linked(body, call);
        }
        bind(body, &mut plan, &mut calls.into_iter());
        Ok(plan)
    }
}

type Check = Result<Type, &'static str>;
fn ty(v: Value, scope: &[Type]) -> Check {
    match v {
        Value::Slot(i) => scope
            .get(i)
            .copied()
            .ok_or("slot is not defined on this path"),
        Value::Literal(Type::F80, _) => Err("use a conversion for extended literals"),
        Value::Literal(t, n) if n <= t.mask() => Ok(t),
        _ => Err("literal exceeds its type"),
    }
}

fn intrinsic(
    op: Intrinsic,
    operands: [Value; 3],
    scope: &[Type],
) -> Result<Option<Type>, &'static str> {
    use Type::*;
    let mut types = [U32; 3];
    for (t, v) in types.iter_mut().zip(operands) {
        *t = ty(v, scope)?;
    }
    let (used, unused) = types.split_at(op.operands());
    if unused.iter().any(|&t| t != U32) {
        return Err("unused intrinsic operand must be a u32");
    }
    let (valid, result) = match op {
        Intrinsic::Atomic(_, t) => (
            matches!(t, U8 | U16 | U32) && used[0] == U32 && used[1..].iter().all(|&u| u == t),
            Some(t),
        ),
        Intrinsic::Timestamp | Intrinsic::DescriptorTable => (true, Some(U64)),
        Intrinsic::ReadFlags => (used == [U32], Some(U32)),
        Intrinsic::Breakpoint
        | Intrinsic::WriteMxcsr
        | Intrinsic::WriteFlags
        | Intrinsic::SaveX87
        | Intrinsic::RestoreX87 => (used == [U32], None),
        Intrinsic::X87(_) => (used.iter().all(|&t| t == F80), Some(F80)),
        Intrinsic::X87Status => (used == [U16], Some(U16)),
        Intrinsic::Reciprocal { .. } => (used == [U32], Some(U32)),
        Intrinsic::ReadMxcsr => (true, Some(U32)),
        Intrinsic::ReadX87Control | Intrinsic::ReadX87Status => (true, Some(U16)),
        Intrinsic::WriteX87Control => (used == [U16], None),
        Intrinsic::ClearX87Exceptions | Intrinsic::SetInterrupts(_) | Intrinsic::FlushCaches => {
            (true, None)
        }
        Intrinsic::Cpuid(n) => (n < 4 && used == [U32; 2], Some(U32)),
        Intrinsic::Interrupt(_) => (used == [U32; 3], Some(U32)),
        Intrinsic::PortRead(t) => (used == [U16] && matches!(t, U8 | U16 | U32), Some(t)),
        Intrinsic::PortWrite => (used[0] == U16 && matches!(used[1], U8 | U16 | U32), None),
    };
    if !valid {
        return Err("incorrect intrinsic operand type");
    }
    Ok(result)
}

pub(crate) fn infer(op: Op, scope: &[Type]) -> Result<Option<Type>, &'static str> {
    use Binary::*;
    use Type::*;
    let get = |v| ty(v, scope);
    match op {
        Op::Wide { address, store, .. } => {
            if get(address)? != U32 || store.map(get).transpose()?.is_some_and(|t| t != U32) {
                return Err("wide access requires a u32 address and u32 words");
            }
            Ok(store.is_none().then_some(U32))
        }
        Op::Divide {
            high, low, divisor, ..
        } => {
            if get(high)? != U32 || get(low)? != U32 || get(divisor)? != U32 {
                return Err("divide requires three u32 operands");
            }
            Ok(Some(U64))
        }
        Op::CheckFrame { actual, expected } => {
            if get(actual)? != U32 || get(expected)? != U32 {
                return Err("frame check requires two u32 operands");
            }
            Ok(None)
        }
        Op::CheckTarget { actual, .. } => {
            if get(actual)? != U32 {
                return Err("target check requires a u32 address");
            }
            Ok(None)
        }
        Op::StoreFence => Ok(None),
        Op::FrameOffset { index, .. } => {
            if get(index)? != U32 {
                return Err("frame offset requires a u32 index");
            }
            Ok(Some(U32))
        }
        Op::Intrinsic(op, operands) => intrinsic(op, operands, scope),
        Op::Store { address, value } => {
            let t = get(value)?;
            if get(address)? != U32 || !matches!(t, U8 | U16 | U32) {
                return Err("store requires a u32 address and a u8, u16 or u32 value");
            }
            Ok(None)
        }
        Op::Load { address, ty } => {
            if get(address)? != U32 || !matches!(ty, U8 | U16 | U32) {
                return Err("load requires a u32 address and a u8, u16 or u32 result");
            }
            Ok(Some(ty))
        }
        Op::Cast(kind, a, to) => {
            let from = get(a)?;
            if from == F80 || to == F80 {
                return Err("integer cast involving extended value");
            }
            if match kind {
                Cast::Truncate => from.bits() < to.bits(),
                _ => from.bits() > to.bits(),
            } {
                return Err("cast goes in the wrong direction");
            }
            Ok(Some(to))
        }
        Op::Unary(op, a) => {
            let t = get(a)?;
            match op {
                Unary::F64ToF80 | Unary::I64ToF80 if t == U64 => return Ok(Some(F80)),
                Unary::F80ToF64 | Unary::F80RoundToI64 | Unary::F80TruncToI64 if t == F80 => {
                    return Ok(Some(U64));
                }
                Unary::F80Significand if t == F80 => return Ok(Some(U64)),
                Unary::F80SignExponent if t == F80 => return Ok(Some(U32)),
                Unary::F32ToF80 | Unary::I32ToF80 if t == U32 => return Ok(Some(F80)),
                Unary::F80ToF32 | Unary::F80RoundToI32 | Unary::F80TruncToI32 if t == F80 => {
                    return Ok(Some(U32));
                }
                Unary::F80Quiet | Unary::F80Abs | Unary::F80Neg | Unary::F80Sqrt if t == F80 => {
                    return Ok(Some(F80));
                }
                Unary::F32ToF80
                | Unary::I64ToF80
                | Unary::F80RoundToI64
                | Unary::F80TruncToI64
                | Unary::F64ToF80
                | Unary::F80ToF64
                | Unary::I32ToF80
                | Unary::F80ToF32
                | Unary::F80RoundToI32
                | Unary::F80TruncToI32
                | Unary::F80Quiet
                | Unary::F80Abs
                | Unary::F80Neg
                | Unary::F80Significand
                | Unary::F80SignExponent
                | Unary::F80Sqrt => return Err("incorrect extended operand type"),
                _ if t == F80 => return Err("invalid extended unary operation"),
                _ => {}
            }
            if op == Unary::I32ToF32 && t != U32 {
                return Err("i32 conversion expects u32 bits");
            }
            if matches!(op, Unary::F32TruncToI32 | Unary::F32RoundToI32) && t != U32 {
                return Err("f32 conversion expects u32 bits");
            }
            if matches!(op, Unary::F32Sqrt | Unary::F32QuietSqrt) && t != U32 {
                return Err("f32 square root expects u32 bits");
            }
            if t == Bool && op != Unary::Not {
                return Err("invalid boolean unary operation");
            }
            Ok(Some(if op == Unary::EvenParity8 { Bool } else { t }))
        }
        Op::Binary(op, a, b) => {
            let (x, y) = (get(a)?, get(b)?);
            if matches!(
                op,
                F80Add | F80Sub | F80ReverseSub | F80Mul | F80Div | F80ReverseDiv | F80Relation
            ) {
                if x != F80 || y != F80 {
                    return Err("extended operation needs two extended operands");
                }
                return Ok(Some(if op == F80Relation { U32 } else { F80 }));
            }
            if op == F80FromParts {
                if x != U64 || y != U32 {
                    return Err("extended parts need a u64 and a u32");
                }
                return Ok(Some(F80));
            }
            if x == F80 || y == F80 {
                return Err("invalid extended binary operation");
            }
            if matches!(op, F32Eq | F32Lt | F32Unordered) {
                if x != U32 || y != U32 {
                    return Err("f32 comparison expects u32 bits");
                }
                return Ok(Some(Bool));
            }
            if matches!(
                op,
                F32Add
                    | F32Sub
                    | F32Mul
                    | F32Div
                    | F32QuietAdd
                    | F32QuietSub
                    | F32QuietMul
                    | F32ProductToI32
                    | F32QuietDiv
            ) && (x != U32 || y != U32)
            {
                return Err("f32 arithmetic expects u32 bits");
            }
            if matches!(op, Shl | Shr | Sar | RotateLeft | RotateRight) {
                if x == Bool || y == Bool {
                    return Err("shift operands must be integers");
                }
                return Ok(Some(x));
            }
            if x != y {
                return Err("binary operands have different types");
            }
            if x == Bool && !matches!(op, And | Or | Xor | Eq | Ne) {
                return Err("invalid boolean binary operation");
            }
            Ok(Some(if matches!(op, Eq | Ne | Ult | Ule | Slt | Sle) {
                Bool
            } else {
                x
            }))
        }
        Op::Select { condition, yes, no } => {
            if get(condition)? != Bool {
                return Err("select needs a boolean");
            }
            let t = get(yes)?;
            if t != get(no)? {
                return Err("select alternatives have different types");
            }
            Ok(Some(t))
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
    depth: usize,
    links: Links<'_>,
) -> Result<Plan, Error> {
    let error = |operation, message| Error {
        path: path.clone(),
        operation,
        message,
    };
    if depth > MAX_DEPTH {
        return Err(error(None, "control flow nesting exceeds 64"));
    }
    match (&body.exit, links.join_arm) {
        (Exit::Yield(_), false) => return Err(error(None, "yield outside join arm")),
        (Exit::Yield(_) | Exit::Join { .. }, true) | (_, false) => {}
        (_, true) => return Err(error(None, "join arm must end in yield")),
    }
    let mut wide = false;
    let checks_frame = body
        .ops
        .iter()
        .any(|op| matches!(op, Op::CheckFrame { .. }));
    let checks_target = body
        .ops
        .iter()
        .any(|op| matches!(op, Op::CheckTarget { .. }));
    let divides = body.ops.iter().any(|op| matches!(op, Op::Divide { .. }));
    let mut next_group = 0;
    let mut types = outer.to_vec();
    for (i, &op) in body.ops.iter().enumerate() {
        if i >= next_group
            && let Op::Wide {
                address,
                width,
                store,
                ..
            } = op
        {
            wide = true;
            next_group = i + width.words();
            for lane in 0..width.words() {
                if !matches!(body.ops.get(i+lane), Some(Op::Wide { address:a, width:w, lane:n, store:s })
                    if *a==address && *w==width && usize::from(*n)==lane && s.is_some()==store.is_some())
                {
                    return Err(error(Some(i), "incomplete or inconsistent wide access"));
                }
            }
        }
        if let Some(t) = infer(op, &types).map_err(|why| error(Some(i), why))? {
            types.push(t);
            if let Some(frame) = &mut frame {
                frame.push(op)
            }
        }
    }
    let mut call = None;
    if let Exit::Call {
        target, arguments, ..
    }
    | Exit::CallMany {
        target, arguments, ..
    }
    | Exit::TailCall {
        target, arguments, ..
    } = &body.exit
    {
        let words = arguments
            .iter()
            .map(|&v| ty(v, &types))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|why| error(None, why))?;
        let site = Call {
            target: *target,
            target_type: ty(*target, &types),
            words,
        };
        let results = match &body.exit {
            Exit::CallMany { results, .. } => Some(results.as_slice()),
            _ => None,
        };
        match links.calls {
            Calls::Linked(linker, require_tuple_target) => {
                call = Some(
                    site.resolve(linker, results, require_tuple_target, |_| true)
                        .map_err(|why| error(None, why))?,
                );
            }
            Calls::Deferred(calls) => calls.borrow_mut().push(DeferredCall {
                path: path.clone(),
                call: site,
                results: results.map(<[Type]>::to_vec),
            }),
        }
    }
    let (outputs, children) = match &body.exit {
        Exit::Loop {
            initial,
            body: inner,
        } => {
            let mut scope = types.clone();
            let mut after = frame.clone();
            for &v in initial {
                scope.push(ty(v, &types).map_err(|why| error(None, why))?);
                if let Some(frame) = &mut after {
                    frame.push_unknown();
                }
            }
            let child = block(
                inner,
                &scope,
                path,
                after,
                depth + 1,
                Links {
                    loop_slots: Some((types.len(), initial.len())),
                    ..links
                },
            )?;
            (child.outputs.clone(), vec![child])
        }
        Exit::Continue(values) => {
            let (start, count) = links
                .loop_slots
                .ok_or_else(|| error(None, "continue outside loop"))?;
            if values.len() != count {
                return Err(error(None, "loop argument count differs"));
            }
            for (i, &v) in values.iter().enumerate() {
                if ty(v, &types).map_err(|why| error(None, why))? != types[start + i] {
                    return Err(error(None, "loop argument types differ"));
                }
            }
            (vec![], vec![])
        }
        Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
            let mut scope = types.clone();
            let results = body.exit.call_results();
            scope.extend_from_slice(results);
            let mut after = frame.clone();
            if let Some(frame) = &mut after {
                for _ in results {
                    frame.push_unknown();
                }
            }
            let child = block(next, &scope, path, after, depth + 1, links)?;
            (child.outputs.clone(), vec![child])
        }
        Exit::Return(_)
        | Exit::ReturnWithStack { .. }
        | Exit::ReturnMany { .. }
        | Exit::TailCall { .. } => {
            let pointer = match &body.exit {
                Exit::ReturnWithStack { pointer, .. } => Some(*pointer),
                Exit::TailCall { pointer, .. } | Exit::ReturnMany { pointer, .. } => *pointer,
                _ => None,
            };
            match (&frame, pointer) {
                (Some(frame), Some(pointer)) => {
                    ty(pointer, &types).map_err(|why| error(None, why))?;
                    let checked = matches!(body.ops.last(), Some(Op::CheckFrame {actual,expected})
                        if *actual==pointer && frame.offset(*expected)==Some(0));
                    if frame.offset(pointer) != Some(0) && !checked {
                        return Err(error(
                            None,
                            "cannot establish entry stack pointer at return",
                        ));
                    }
                }
                (Some(_), _) => return Err(error(None, "return requires a stack pointer")),
                (None, Some(_)) => {
                    return Err(error(None, "stack return requires a stack layout"));
                }
                _ => {}
            }
            let field = |&value: &Value| ty(value, &types).map_err(|why| error(None, why));
            let outputs = match &body.exit {
                Exit::Return(value) | Exit::ReturnWithStack { value, .. } => vec![field(value)?],
                Exit::ReturnMany { values, .. } => {
                    if values.len() < 2 {
                        return Err(error(None, "tuple return requires at least two values"));
                    }
                    values.iter().map(field).collect::<Result<_, _>>()?
                }
                _ => vec![Type::U32],
            };
            (outputs, vec![])
        }
        Exit::Yield(values) => {
            let outputs = values
                .iter()
                .map(|&v| ty(v, &types).map_err(|why| error(None, why)))
                .collect::<Result<_, _>>()?;
            (outputs, vec![])
        }
        Exit::Branch { condition, yes, no }
        | Exit::Join {
            condition, yes, no, ..
        } => {
            if ty(*condition, &types).map_err(|why| error(None, why))? != Type::Bool {
                return Err(error(None, "branch needs a boolean"));
            }
            let join_arm = matches!(body.exit, Exit::Join { .. });
            let mut visit = |side, child: &Block| {
                path.push(side);
                let result = block(
                    child,
                    &types,
                    path,
                    frame.clone(),
                    depth + 1,
                    Links { join_arm, ..links },
                );
                path.pop();
                result
            };
            let left = visit(true, yes)?;
            let right = visit(false, no)?;
            if left.outputs != right.outputs
                && (join_arm || (!left.outputs.is_empty() && !right.outputs.is_empty()))
            {
                return Err(Error {
                    path: path.clone(),
                    operation: None,
                    message: if join_arm {
                        "join yield types differ"
                    } else {
                        "branch return types differ"
                    },
                });
            }
            if let Exit::Join { next, .. } = &body.exit {
                // A branch-local slot cannot escape except through an explicit
                // yield. Equal slot numbers need not mean equal addresses.
                let mut scope = types.clone();
                scope.extend_from_slice(&left.outputs);
                let mut after = frame.clone();
                if let Some(frame) = &mut after {
                    for _ in &left.outputs {
                        frame.push_unknown();
                    }
                }
                let child = block(next, &scope, path, after, depth + 1, links)?;
                (child.outputs.clone(), vec![left, right, child])
            } else {
                let outputs = if left.outputs.is_empty() {
                    &right.outputs
                } else {
                    &left.outputs
                };
                (outputs.clone(), vec![left, right])
            }
        }
    };
    let linker = match links.calls {
        Calls::Linked(linker, _) => Some(linker),
        Calls::Deferred(_) => None,
    };
    let mut plan = Plan {
        learned_cleanup: linker.is_some_and(|l| l.learned_cleanup),
        early_exits: linker.is_some_and(|l| l.early_exits),
        nested: linker.is_some_and(|l| l.nested),
        structure: linker.is_some_and(|l| l.structure.is_some()),
        lookups: Default::default(),
        transfer: None,
        restart: false,
        recursive: false,
        transform: None,
        loop_slots: links.loop_slots,
        steps: Vec::new(),
        argument_roles: Default::default(),
        locals: Default::default(),
        fields: Default::default(),
        labels: Default::default(),
        contract: None,
        stack_words: None,
        nominal: Default::default(),
        frame: frame.filter(|_| linker.is_some()),
        slots: types.len(),
        // Result tracking only needs the slot count after body validation.
        types: if linker.is_some() { types } else { Vec::new() },
        uses: Vec::new(),
        outputs,
        reads: false,
        writes: false,
        calls: false,
        word_calls: false,
        wide,
        machine: false,
        divides,
        checks_frame,
        checks_target,
        link: None,
        children,
    };
    if linker.is_some() {
        plan.count_linked(body, call);
    }
    Ok(plan)
}

impl Plan {
    fn count_linked(&mut self, body: &Block, call: Option<LinkedCall<'_>>) {
        if let Some((signature, word_calls)) = call {
            self.word_calls = word_calls;
            if let Some(s) = signature {
                self.reads = s.reads;
                self.writes = s.writes;
                self.calls = s.calls;
                self.word_calls = s.word_calls;
                self.wide |= s.wide;
                self.machine = s.machine;
                self.divides |= s.divides;
                self.checks_frame |= s.checks_frame;
                self.checks_target |= s.checks_target;
                self.link = Some(s.clone());
            } else {
                self.calls = true;
            }
        }
        for child in &self.children {
            self.reads |= child.reads;
            self.writes |= child.writes;
            self.calls |= child.calls;
            self.word_calls |= child.word_calls;
            self.wide |= child.wide;
            self.machine |= child.machine;
            self.divides |= child.divides;
            self.checks_frame |= child.checks_frame;
            self.checks_target |= child.checks_target;
        }
        self.uses.resize(self.slots, 0);
        self.count_uses(body);
    }

    // Field accessors use the original base instead of an address temporary.
    // Recount from the leaves up after choosing views, keeping all effects.
    pub fn count_uses(&mut self, body: &Block) {
        self.count_live(body, &[]);
    }

    pub(super) fn count_live(&mut self, body: &Block, outputs: &[bool]) {
        if let Exit::Loop {
            initial,
            body: inner,
        } = &body.exit
        {
            // Start with just the observable effects and exits. A value used
            // this iteration makes its incoming updates live, which can in
            // turn make another parameter live on the preceding iteration.
            let start = self.slots;
            let child = &mut self.children[0];
            let mut live = vec![false; initial.len()];
            loop {
                child.count_iteration(inner, outputs, &live);
                let mut changed = false;
                for (n, used) in live.iter_mut().enumerate() {
                    if !*used && child.uses[start + n] != 0 {
                        *used = true;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        self.count_block(body, outputs, &[]);
    }

    fn count_iteration(&mut self, body: &Block, outputs: &[bool], live: &[bool]) {
        // The inner loop's continues refer to its own parameters. Its plan
        // has already been counted by the bottom-up traversal.
        if matches!(body.exit, Exit::Loop { .. }) {
            return;
        }
        if let Exit::Join { next, .. } = &body.exit {
            // Only the continuation can reach this loop's back edge.
            self.children[2].count_iteration(next, outputs, live);
        } else {
            views::children(body, self, |b, p| p.count_iteration(b, outputs, live));
        }
        self.count_block(body, outputs, live);
    }

    // Inside a join arm the enclosing yield mask belongs to the final
    // continuation. Each nested pair of arms has its own mask, derived
    // from that continuation's uses, not the enclosing result positions.
    fn count_arm(&mut self, body: &Block, outputs: &[bool]) {
        if let Exit::Join { next, .. } = &body.exit {
            self.children[2].count_arm(next, outputs);
        }
        self.count_block(body, outputs, &[]);
    }

    fn arm_has_effects(&self) -> bool {
        // These flags include every nested arm and its continuation.
        // Fences, frame checks and target checks use the write channel.
        self.reads
            || self.writes
            || self.divides
            || self.calls
            || self.link.is_some()
            || self.children.iter().any(Self::arm_has_effects)
    }

    fn count_block(&mut self, body: &Block, outputs: &[bool], live: &[bool]) {
        let mut test_needed = true;
        if let Exit::Join { yes, no, .. } = &body.exit {
            // Work backwards from the shared continuation. Its uses can
            // change on every iteration of the loop liveness calculation.
            let [left, right, next] = self.children.as_mut_slice() else {
                unreachable!()
            };
            let values: Vec<_> = next.uses[self.slots..][..left.outputs.len()]
                .iter()
                .map(|&count| count != 0)
                .collect();
            left.count_arm(yes, &values);
            right.count_arm(no, &values);
            test_needed =
                values.contains(&true) || left.arm_has_effects() || right.arm_has_effects();
        }
        let uses = &mut self.uses;
        uses.fill(0);
        let mut mark = |v| used(uses, v);
        match &body.exit {
            Exit::Loop { initial, .. } => {
                for (i, &v) in initial.iter().enumerate() {
                    if self.children[0].uses[self.slots + i] != 0 {
                        mark(v);
                    }
                }
            }
            Exit::Continue(values) => {
                for (i, &v) in values.iter().enumerate() {
                    if live.get(i).copied().unwrap_or(true) {
                        mark(v);
                    }
                }
            }
            Exit::Return(v) | Exit::ReturnWithStack { value: v, .. } => mark(*v),
            Exit::ReturnMany { values, .. } | Exit::Yield(values) => {
                for (i, &v) in values.iter().enumerate() {
                    if outputs.get(i).copied().unwrap_or(true) {
                        mark(v);
                    }
                }
            }
            Exit::Join { .. } if !test_needed => {}
            Exit::Branch { condition, .. } | Exit::Join { condition, .. } => mark(*condition),
            Exit::Call {
                target, arguments, ..
            }
            | Exit::CallMany {
                target, arguments, ..
            }
            | Exit::TailCall {
                target, arguments, ..
            } => {
                if let Some(sig) = &self.link {
                    for &(i, _) in &sig.parameters {
                        mark(arguments[i]);
                    }
                } else {
                    mark(*target);
                    arguments.iter().copied().for_each(mark);
                }
            }
        }
        for child in &self.children {
            for (n, m) in uses.iter_mut().zip(&child.uses) {
                *n += m;
            }
        }
        // A loop reassigns every formal, including overwritten arguments.
        if self.restart
            && let Exit::TailCall { arguments, .. } = &body.exit
        {
            for n in &mut uses[..arguments.len()] {
                *n += 1;
            }
        }
        // All memory effects remain live. Stores and fences have no result slot.
        let mut slot = self.slots;
        for (index, &op) in body.ops.iter().enumerate().rev() {
            if op.produces_value() {
                slot -= 1;
            }
            if !op.has_effect() && uses[slot] == 0 {
                continue;
            }
            let mut mark = |v| used(uses, v);
            let base = |address| {
                self.fields
                    .get(&index)
                    .map_or(address, |s| Value::Slot(s.slot))
            };
            match op {
                Op::Wide { address, store, .. } => {
                    mark(address);
                    if let Some(value) = store {
                        self.writes = true;
                        mark(value);
                    } else {
                        self.reads = true;
                    }
                }
                Op::Divide {
                    high, low, divisor, ..
                } => {
                    mark(high);
                    mark(low);
                    mark(divisor);
                }
                Op::CheckFrame { actual, expected } => {
                    // The ordered check reports failure via the memory error channel.
                    self.writes = true;
                    mark(actual);
                    mark(expected);
                }
                Op::CheckTarget { actual, .. } => {
                    // Like a frame check, this uses the memory error channel.
                    self.writes = true;
                    mark(actual);
                }
                Op::StoreFence => self.writes = true,
                Op::Intrinsic(op, operands) => {
                    self.writes = true;
                    self.machine |= op.uses_machine();
                    operands.into_iter().for_each(mark);
                }
                Op::Store { address, value } => {
                    self.writes = true;
                    mark(base(address));
                    mark(value);
                }
                Op::Load { address, .. } => {
                    self.reads = true;
                    mark(base(address));
                }
                Op::Unary(_, a) | Op::Cast(_, a, _) => mark(a),
                Op::FrameOffset { index, .. } => mark(index),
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Value::Slot;

    fn arm(values: Vec<Value>) -> Block {
        Block {
            ops: vec![],
            exit: Exit::Yield(values),
        }
    }

    fn joined(yes: Block, no: Block, next: Block) -> Function {
        Function {
            inputs: vec![("flag".into(), Type::Bool), ("word".into(), Type::U32)],
            body: Block {
                ops: vec![],
                exit: Exit::Join {
                    condition: Slot(0),
                    yes: Box::new(yes),
                    no: Box::new(no),
                    next: Box::new(next),
                },
            },
        }
    }

    #[test]
    fn yield_is_only_legal_at_the_end_of_each_join_arm() {
        let next = Block::returning(Slot(1));
        let mut f = joined(next.clone(), arm(vec![]), next.clone());
        let err = f.compile().unwrap_err();
        assert_eq!(err.path, [true]);
        assert_eq!(err.message, "join arm must end in yield");
        f.body = arm(vec![Slot(1)]);
        assert_eq!(f.compile().unwrap_err().message, "yield outside join arm");
        let mut f = joined(arm(vec![]), arm(vec![]), next);
        let Exit::Join { condition, .. } = &mut f.body.exit else {
            unreachable!()
        };
        *condition = Slot(1);
        assert_eq!(f.compile().unwrap_err().message, "branch needs a boolean");
    }

    #[test]
    fn joins_check_shape_and_hide_private_slots_even_on_dead_paths() {
        for values in [vec![], vec![Slot(0)], vec![Slot(1), Slot(1)]] {
            let f = joined(arm(vec![Slot(1)]), arm(values), Block::returning(Slot(1)));
            assert_eq!(f.compile().unwrap_err().message, "join yield types differ");
        }
        let mut left = arm(vec![Slot(2)]);
        left.ops.push(Op::Binary(Binary::Add, Slot(1), 1u32.into()));
        let mut f = joined(left.clone(), arm(vec![Slot(2)]), Block::returning(Slot(1)));
        let Exit::Join { condition, .. } = &mut f.body.exit else {
            unreachable!()
        };
        *condition = Value::Literal(Type::Bool, 1);
        let err = f.compile().unwrap_err();
        assert_eq!(err.path, [false]);
        assert_eq!(err.message, "slot is not defined on this path");

        left.exit = Exit::Yield(vec![]);
        let f = joined(left, arm(vec![]), Block::returning(Slot(2)));
        assert_eq!(
            f.compile().unwrap_err().message,
            "slot is not defined on this path"
        );
    }

    #[test]
    fn joined_liveness_follows_the_continuation_and_keeps_faults() {
        let mut left = arm(vec![Slot(2), Slot(3)]);
        left.ops = vec![
            Op::Binary(Binary::Add, Slot(1), 1u32.into()),
            Op::Load {
                address: 16u32.into(),
                ty: Type::U32,
            },
        ];
        let right = arm(vec![Slot(1), 0u32.into()]);
        let mut f = joined(left, right, Block::returning(3u32.into()));
        let plan = analyse(&f, None, &Linker::default(), false).unwrap();
        assert_eq!(plan.uses, [1, 0]);
        assert!(plan.reads);
        assert_eq!(plan.children[0].uses, [0, 0, 0, 0]);
        let Exit::Join { next, .. } = &mut f.body.exit else {
            unreachable!()
        };
        next.exit = Exit::Return(Slot(2));
        let plan = analyse(&f, None, &Linker::default(), false).unwrap();
        assert_eq!(plan.uses, [1, 2]);
        assert_eq!(plan.children[0].uses, [0, 1, 1, 0]);
        assert_eq!(plan.children[1].uses, [0, 1]);
        assert!(plan.reads);
    }

    #[test]
    fn nested_joins_recount_inner_values_in_outer_yield_order() {
        let mut inner = joined(
            arm(vec![Slot(1), Slot(3)]),
            arm(vec![Slot(1), 8u32.into()]),
            arm(vec![Slot(5), Slot(4)]),
        )
        .body;
        let Exit::Join { condition, .. } = &mut inner.exit else {
            unreachable!()
        };
        *condition = Slot(2);
        let mut f = joined(
            inner,
            arm(vec![0u32.into(), Slot(1)]),
            Block::returning(Slot(4)),
        );
        f.inputs
            .extend([("other".into(), Type::Bool), ("selected".into(), Type::U32)]);
        let analyse_join = |f: &Function| analyse(f, None, &Linker::default(), false).unwrap();
        let plan = analyse_join(&f);
        // The continuation uses only the first outer yield. That selects
        // the second inner yield, so the first input word is dead.
        assert_eq!(plan.uses, [1, 0, 1, 1]);
        assert_eq!(&plan.children[0].children[2].uses[4..], &[0, 1]);
        let Exit::Join { next, .. } = &mut f.body.exit else {
            unreachable!()
        };
        next.exit = Exit::Return(0u32.into());
        assert_eq!(analyse_join(&f).uses, [0; 4]);
        let Exit::Join { yes: inner, .. } = &mut f.body.exit else {
            unreachable!()
        };
        let Exit::Join { yes, .. } = &mut inner.exit else {
            unreachable!()
        };
        yes.ops.push(Op::CheckTarget {
            actual: Slot(3),
            expected: 8,
        });
        let plan = analyse_join(&f);
        assert!(plan.checks_target);
        assert_eq!(plan.uses, [1, 0, 1, 1]);
    }

    #[test]
    fn nested_continuations_must_yield_in_their_own_scope() {
        let inspect = |next: Block| {
            let inner = joined(arm(vec![Slot(1)]), arm(vec![Slot(1)]), next).body;
            joined(inner, arm(vec![Slot(1)]), Block::returning(Slot(2)))
                .compile()
                .unwrap_err()
        };
        let err = inspect(Block::returning(Slot(2)));
        assert_eq!(err.path, [true]);
        assert_eq!(err.message, "join arm must end in yield");
        assert_eq!(
            inspect(arm(vec![Slot(3)])).message,
            "slot is not defined on this path"
        );
        assert_eq!(
            inspect(arm(vec![Slot(0)])).message,
            "join yield types differ"
        );
    }

    #[test]
    fn join_results_do_not_inherit_the_stack_offset_of_an_arm() {
        let next = Block {
            ops: vec![],
            exit: Exit::ReturnWithStack {
                value: 0u32.into(),
                pointer: Slot(2),
            },
        };
        let f = joined(arm(vec![Slot(1)]), arm(vec![0u32.into()]), next);
        let layout = StackLayout {
            pointer: 1,
            first_argument: 4,
            argument_stride: 4,
        };
        assert_eq!(
            f.compile_with_stack(layout).unwrap_err().message,
            "cannot establish entry stack pointer at return"
        );
    }

    #[test]
    fn target_checks_validate_before_simplification_and_produce_no_slot() {
        let guard = Op::CheckTarget {
            actual: Slot(0),
            expected: 0x401000,
        };
        assert!(!guard.produces_value());
        let mut f = Function {
            inputs: vec![("address".into(), Type::U16)],
            body: Block {
                ops: vec![guard],
                exit: Exit::Return(1u32.into()),
            },
        };
        assert_eq!(
            f.compile().unwrap_err().message,
            "target check requires a u32 address"
        );
        f.inputs[0].1 = Type::U32;
        f.body.exit = Exit::Return(Slot(1));
        assert_eq!(
            f.compile().unwrap_err().message,
            "slot is not defined on this path"
        );
    }

    #[test]
    fn target_check_keeps_its_load_and_precedes_the_case_and_caller() {
        let callee = Function {
            inputs: vec![("address".into(), Type::U32)],
            body: Block {
                ops: vec![
                    Op::Load {
                        address: Slot(0),
                        ty: Type::U32,
                    },
                    Op::Binary(Binary::Add, Slot(1), 0u32.into()),
                    Op::CheckTarget {
                        actual: Slot(2),
                        expected: 0xffff1234,
                    },
                    Op::Store {
                        address: 16u32.into(),
                        value: 7u32.into(),
                    },
                ],
                exit: Exit::Return(1u32.into()),
            },
        };
        let mut links = Linker::default();
        let code = links.define(1, &callee, None).unwrap();
        assert_eq!(code.used_inputs, [0]);
        assert!(code.checks_target);
        assert!(!code.checks_frame);
        let source = &code.source;
        assert_eq!(source.matches(".read(").count(), 1);
        let guard = source.find("return Err(TargetError").unwrap();
        assert!(source.find(".read(").unwrap() < guard);
        assert!(guard < source.find(".write(").unwrap());

        let caller = Function {
            inputs: vec![("table".into(), Type::U32)],
            body: Block {
                ops: vec![],
                exit: Exit::Call {
                    target: 1u32.into(),
                    arguments: vec![Slot(0)],
                    next: Box::new(Block::returning(0u32.into())),
                },
            },
        };
        let caller = links.define(2, &caller, None).unwrap();
        assert!(caller.checks_target);
        assert!(caller.source.contains("E: From<TargetError>"));
        assert_eq!(caller.used_inputs, [0]);
    }
}
