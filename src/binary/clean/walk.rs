//! Two views of a lifted body for the passes that change single operations:
//! [rewrite] puts other operations in their place, and [Graph] shows where
//! each value comes from across joins, loops and calls. Both number the
//! operations in the same order.

use super::super::methods::CLOBBERED;
use super::machine::reads_only;
use super::singles::Single;
use crate::ir::{self, Block, Exit, Function, Op, Type, Unary, Value};

/// What is known of a new value.
#[derive(Clone, Copy)]
pub(super) enum Def {
    Unknown,
    Op(Op),
    /// The bits of an `f32` that is no signalling NaN.
    Quiet,
}

/// The operations of a new block, and every value that it can name.
pub(super) struct Out {
    ops: Vec<Op>,
    defs: Vec<Def>,
}

impl Out {
    fn push(&mut self, def: Def) -> Value {
        self.defs.push(def);
        Value::Slot(self.defs.len() - 1)
    }

    /// Append an operation. Gives its value, or zero if it has none.
    pub fn emit(&mut self, op: Op) -> Value {
        self.ops.push(op);
        if op.produces_value() {
            self.push(Def::Op(op))
        } else {
            0u32.into()
        }
    }

    pub fn def(&self, v: Value) -> Def {
        match v {
            Value::Slot(i) => self.defs[i],
            Value::Literal(..) => Def::Unknown,
        }
    }

    /// For an arm of the block that ends here.
    fn arm(&self) -> Self {
        Self {
            ops: Vec::new(),
            defs: self.defs.clone(),
        }
    }
}

pub(super) trait Rule {
    /// Write one operation, by its number in the function. Its operands are
    /// new values already. Gives what stands for its value.
    fn op(&mut self, site: usize, op: Op, out: &mut Out) -> Value;

    /// Change how a block ends. Only a return may become another kind of end.
    fn end(&mut self, _exit: &mut Exit, _out: &mut Out) {}

    /// Whether the callee now returns a float in place of its first result.
    fn callee(&self, _id: u32) -> Option<Single> {
        None
    }
}

pub(super) fn rewrite(f: &mut Function, rule: &mut dyn Rule) {
    let count = f.inputs.len();
    let env = (0..count).map(Value::Slot).collect();
    let out = Out {
        ops: Vec::new(),
        defs: vec![Def::Unknown; count],
    };
    walk(&mut f.body, env, out, &mut 0, rule);
}

fn look(env: &[Value], v: Value) -> Value {
    match v {
        Value::Slot(i) => env[i],
        v => v,
    }
}

/// Every value that the end of a block itself names.
fn values(exit: &mut Exit, map: &mut dyn FnMut(Value) -> Value) {
    let mut each = |v: &mut Value| *v = map(*v);
    match exit {
        Exit::Branch { condition, .. } | Exit::Join { condition, .. } => each(condition),
        Exit::Yield(all) | Exit::Continue(all) | Exit::Loop { initial: all, .. } => {
            all.iter_mut().for_each(each);
        }
        Exit::Return(v) => each(v),
        Exit::ReturnWithStack { value, pointer } => {
            each(value);
            each(pointer);
        }
        Exit::ReturnMany { values, pointer } => {
            values.iter_mut().for_each(&mut each);
            pointer.iter_mut().for_each(each);
        }
        Exit::Call {
            target, arguments, ..
        }
        | Exit::CallMany {
            target, arguments, ..
        } => {
            each(target);
            arguments.iter_mut().for_each(each);
        }
        Exit::TailCall {
            target,
            arguments,
            pointer,
        } => {
            each(target);
            arguments.iter_mut().for_each(&mut each);
            pointer.iter_mut().for_each(each);
        }
    }
}

/// The function that a call names, unless it goes through the host.
pub(super) fn direct(target: &Value, arguments: &[Value]) -> Option<u32> {
    match *target {
        Value::Literal(_, id) if !ir::reserved_arity(arguments.len()) => Some(id as u32),
        _ => None,
    }
}

/// Let a call return the float first, where it had EAX.
fn float_call(exit: &mut Exit, rule: &dyn Rule) -> Option<Single> {
    let Exit::CallMany {
        target, arguments, ..
    } = &*exit
    else {
        return None;
    };
    let single = rule.callee(direct(target, arguments)?)?;
    let old = std::mem::replace(exit, Exit::Return(0u32.into()));
    let Exit::CallMany {
        target,
        arguments,
        mut results,
        next,
    } = old
    else {
        unreachable!()
    };
    results.remove(single.at);
    *exit = if results.len() == 1 {
        Exit::Call {
            target,
            arguments,
            next,
        }
    } else {
        Exit::CallMany {
            target,
            arguments,
            results,
            next,
        }
    };
    Some(single)
}

/// What the old results of such a call are after it.
fn float_results(single: Single, count: usize, out: &mut Out) -> Vec<Value> {
    let word = out.push(if single.x87 { Def::Quiet } else { Def::Unknown });
    let mut all: Vec<Value> = (0..count)
        .map(|n| match n {
            // Nothing says what is in EAX after a function that returns a
            // float. The marker refuses a caller that reads it.
            0 => CLOBBERED.into(),
            n if n == single.at => word,
            _ => out.push(Def::Unknown),
        })
        .collect();
    if single.x87 {
        let wide = out.emit(Op::Unary(Unary::F32ToF80, word));
        all[single.at] = out.emit(Op::Unary(Unary::F80Quiet, wide));
    }
    all
}

fn walk(
    mut b: &mut Block,
    mut env: Vec<Value>,
    mut out: Out,
    sites: &mut usize,
    rule: &mut dyn Rule,
) {
    loop {
        for mut op in std::mem::take(&mut b.ops) {
            op.map_values(&mut |v| look(&env, v));
            let site = *sites;
            *sites += 1;
            let value = rule.op(site, op, &mut out);
            if op.produces_value() {
                env.push(value);
            }
        }
        let added = b.exit.child_slots();
        values(&mut b.exit, &mut |v| look(&env, v));
        rule.end(&mut b.exit, &mut out);
        b.ops = std::mem::take(&mut out.ops);
        let single = float_call(&mut b.exit, &*rule);
        match &mut b.exit {
            Exit::Branch { yes, no, .. } => {
                walk(yes, env.clone(), out.arm(), sites, rule);
                b = no;
            }
            Exit::Join { yes, no, next, .. } => {
                walk(yes, env.clone(), out.arm(), sites, rule);
                walk(no, env.clone(), out.arm(), sites, rule);
                env.extend((0..added).map(|_| out.push(Def::Unknown)));
                b = next;
            }
            Exit::Loop { body, .. } => {
                env.extend((0..added).map(|_| out.push(Def::Unknown)));
                b = body;
            }
            Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                match single {
                    Some(single) => env.extend(float_results(single, added, &mut out)),
                    None => env.extend((0..added).map(|_| out.push(Def::Unknown))),
                }
                b = next;
            }
            _ => return,
        }
    }
}

/// An operand: a node, or a number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Source {
    Node(usize),
    Literal(Type, u64),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum What {
    Input,
    Op(Op),
    /// One of several values: a result of a join, or what a loop keeps.
    Phi,
    /// This result of a call, of a known function or not.
    Result(Option<u32>, usize),
}

pub(super) struct Node {
    pub what: What,
    /// What the value depends on. The operands of an operation with an effect
    /// are in [Graph::roots] instead, as they matter whoever reads it.
    pub from: Vec<Source>,
}

/// Who needs a value for certain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Root {
    Effect,
    /// This argument of a call to a known function.
    Argument(u32, usize),
    /// This result of the function itself.
    Returned(usize),
}

/// Every value of a function. The inputs come first.
pub(super) struct Graph {
    pub nodes: Vec<Node>,
    /// The value of each operation, by its number.
    pub sites: Vec<Option<usize>>,
    pub roots: Vec<(Source, Root)>,
}

impl Graph {
    pub fn new(f: &Function) -> Self {
        let mut build = Build {
            graph: Self {
                nodes: Vec::new(),
                sites: Vec::new(),
                roots: Vec::new(),
            },
            joins: Vec::new(),
            loops: Vec::new(),
        };
        let env = f.inputs.iter().map(|_| build.node(What::Input, Vec::new()));
        let env = env.collect();
        build.block(&f.body, env);
        build.graph
    }
}

struct Build {
    graph: Graph,
    /// The results of each open join, and what each open loop keeps.
    joins: Vec<Vec<Source>>,
    loops: Vec<Vec<Source>>,
}

impl Build {
    fn node(&mut self, what: What, from: Vec<Source>) -> Source {
        self.graph.nodes.push(Node { what, from });
        Source::Node(self.graph.nodes.len() - 1)
    }

    fn root(&mut self, env: &[Source], v: Value, root: Root) {
        self.graph.roots.push((source(env, v), root));
    }

    fn reach(&mut self, to: Option<Vec<Source>>, env: &[Source], from: &[Value]) {
        for (to, &v) in to.into_iter().flatten().zip(from) {
            if let Source::Node(to) = to {
                self.graph.nodes[to].from.push(source(env, v));
            }
        }
    }

    fn arguments(&mut self, env: &[Source], target: &Value, arguments: &[Value]) -> Option<u32> {
        let id = direct(target, arguments);
        self.root(env, *target, Root::Effect);
        for (n, &v) in arguments.iter().enumerate() {
            let root = id.map_or(Root::Effect, |id| Root::Argument(id, n));
            self.root(env, v, root);
        }
        id
    }

    fn block(&mut self, mut b: &Block, mut env: Vec<Source>) {
        loop {
            for &op in &b.ops {
                let mut from = Vec::new();
                let mut each = op;
                each.map_values(&mut |v| {
                    from.push(source(&env, v));
                    v
                });
                let effect = match op {
                    Op::Intrinsic(kind, _) => !reads_only(kind),
                    op => op.has_effect(),
                };
                if effect {
                    let all = from.drain(..).map(|s| (s, Root::Effect));
                    self.graph.roots.extend(all);
                }
                let mut site = None;
                if op.produces_value() {
                    let node = self.node(What::Op(op), from);
                    env.push(node);
                    if let Source::Node(n) = node {
                        site = Some(n);
                    }
                }
                self.graph.sites.push(site);
            }
            let added = b.exit.child_slots();
            match &b.exit {
                Exit::Branch { condition, yes, no } => {
                    self.root(&env, *condition, Root::Effect);
                    self.block(yes, env.clone());
                    b = no;
                }
                Exit::Join {
                    condition,
                    yes,
                    no,
                    next,
                } => {
                    self.root(&env, *condition, Root::Effect);
                    let results: Vec<_> = (0..added)
                        .map(|_| self.node(What::Phi, Vec::new()))
                        .collect();
                    self.joins.push(results.clone());
                    self.block(yes, env.clone());
                    self.block(no, env.clone());
                    self.joins.pop();
                    env.extend(results);
                    b = next;
                }
                Exit::Loop { initial, body } => {
                    let kept: Vec<_> = initial
                        .iter()
                        .map(|&v| self.node(What::Phi, vec![source(&env, v)]))
                        .collect();
                    env.extend(kept.iter().copied());
                    self.loops.push(kept);
                    self.block(body, env);
                    self.loops.pop();
                    return;
                }
                Exit::Call {
                    target,
                    arguments,
                    next,
                }
                | Exit::CallMany {
                    target,
                    arguments,
                    next,
                    ..
                } => {
                    let id = self.arguments(&env, target, arguments);
                    for n in 0..added {
                        let result = self.node(What::Result(id, n), Vec::new());
                        env.push(result);
                    }
                    b = next;
                }
                Exit::TailCall {
                    target,
                    arguments,
                    pointer,
                } => {
                    self.arguments(&env, target, arguments);
                    for &v in pointer.iter() {
                        self.root(&env, v, Root::Effect);
                    }
                    return;
                }
                Exit::Yield(from) => {
                    return self.reach(self.joins.last().cloned(), &env, from);
                }
                Exit::Continue(from) => {
                    return self.reach(self.loops.last().cloned(), &env, from);
                }
                Exit::Return(v) => return self.root(&env, *v, Root::Returned(0)),
                Exit::ReturnWithStack { value, pointer } => {
                    self.root(&env, *value, Root::Returned(0));
                    return self.root(&env, *pointer, Root::Effect);
                }
                Exit::ReturnMany { values, pointer } => {
                    for (n, &v) in values.iter().enumerate() {
                        self.root(&env, v, Root::Returned(n));
                    }
                    for &v in pointer.iter() {
                        self.root(&env, v, Root::Effect);
                    }
                    return;
                }
            }
        }
    }
}

fn source(env: &[Source], v: Value) -> Source {
    match v {
        Value::Slot(i) => env[i],
        Value::Literal(ty, n) => Source::Literal(ty, n),
    }
}
