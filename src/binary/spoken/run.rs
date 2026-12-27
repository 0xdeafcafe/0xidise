//! Evaluate resolved export code against the replay machine.
use super::super::calls::replay::{Event, LINKS, Machine, Word};
use super::code::{Body, Closure, Code, Kind, Math, Node, Num, Pattern, Place, Program, To};
use crate::ir::{
    AtomicKind, DivideError, Extended, Float32, Intrinsic, LinkedGraph, Type, X87Function,
};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

/// Steps before a run counts as endless.
const FUEL: usize = 400_000;
const DEPTH: usize = 64;

#[derive(Debug)]
pub enum Stop {
    /// Outside what this interpreter knows.
    Unknown(String),
    /// The compiled code would panic.
    Panic(String),
    Endless,
    /// A failed check reached the top.
    Failed,
}

#[derive(Clone, Copy, Debug)]
pub enum Fail {
    Frame,
    Target(u32),
    Divide,
}

#[derive(Clone, Debug)]
pub enum Value {
    Unit,
    Int(Num, i128),
    Bool(bool),
    F32(f32),
    F64(f64),
    Wide(Extended),
    Host,
    List(Rc<Vec<Value>>),
    Object(Arc<str>, Rc<Vec<Value>>),
    Some(Rc<Value>),
    None,
    /// A checked operation without a result, of this type.
    Nothing(Num),
    Maker(Arc<str>),
    /// Success is the bare value, so `Ok` and `?` pass it through.
    Err(Fail),
    Failure(Fail),
    Atomic(AtomicKind, u32),
    Function(X87Function),
    Closure(Arc<Closure>, Rc<Vec<Value>>),
    Range(i128, i128, Num),
}

enum Flow {
    Break(usize, Value),
    Continue(usize),
    Return(Value),
    Stop(Stop),
}

type Eval<T = Value> = Result<T, Flow>;

fn unknown<T>(why: impl Into<String>) -> Eval<T> {
    Err(Flow::Stop(Stop::Unknown(why.into())))
}

fn panic<T>(why: impl Into<String>) -> Eval<T> {
    Err(Flow::Stop(Stop::Panic(why.into())))
}

pub struct Ran {
    pub end: Result<(), Stop>,
    pub entered: BTreeSet<usize>,
    /// Trace positions of calls to other functions of the export.
    pub linked: Vec<(usize, u32)>,
}

pub struct Run<'r, 'm> {
    program: &'r Program,
    graph: &'r LinkedGraph,
    machine: &'r mut Machine<'m>,
    fuel: usize,
    depth: usize,
    entered: BTreeSet<usize>,
    linked: Vec<(usize, u32)>,
    /// Trace position after which blocks no longer count.
    until: usize,
    /// Linked calls running now.
    links: usize,
}

fn word(n: u32) -> Value {
    Value::Int(Num::U32, n.into())
}

fn list(values: Vec<Value>) -> Value {
    Value::List(Rc::new(values))
}

impl<'r, 'm> Run<'r, 'm> {
    pub fn new(
        program: &'r Program,
        graph: &'r LinkedGraph,
        machine: &'r mut Machine<'m>,
        room: usize,
    ) -> Self {
        Self {
            program,
            graph,
            machine,
            fuel: FUEL * room,
            depth: 0,
            entered: BTreeSet::new(),
            linked: Vec::new(),
            until: usize::MAX,
            links: 0,
        }
    }

    pub fn until(mut self, until: usize) -> Self {
        self.until = until;
        self
    }

    pub fn start(mut self, code: &Code, inputs: &[Word]) -> Ran {
        let end = self.top(code, inputs);
        Ran {
            end,
            entered: self.entered,
            linked: self.linked,
        }
    }

    fn top(&mut self, code: &Code, inputs: &[Word]) -> Result<(), Stop> {
        let mut words = inputs.iter();
        let mut values = Vec::new();
        for (_, kind) in &code.parameters {
            if matches!(kind, Kind::Host | Kind::Reader) {
                values.push(Value::Host);
                continue;
            }
            let Some(&w) = words.next() else {
                return Err(Stop::Unknown("more parameters than inputs".into()));
            };
            values.push(self.given(w, kind)?);
        }
        if words.next().is_some() {
            return Err(Stop::Unknown("fewer parameters than inputs".into()));
        }
        let result = match self.enter(code, values) {
            Ok(v) => v,
            Err(Flow::Stop(stop)) => return Err(stop),
            Err(_) => return Err(Stop::Unknown("jump out of a function".into())),
        };
        if let Value::Err(fail) = result {
            self.machine.trace.push(match fail {
                Fail::Frame => Event::Frame,
                Fail::Target(to) => Event::Target(to),
                Fail::Divide => Event::Divide,
            });
            return Err(Stop::Failed);
        }
        let mut words = Vec::new();
        self.words(&result, &mut words)?;
        let bits = words.iter().map(|&w| self.machine.seen(w)).collect();
        self.machine.trace.push(Event::Return(bits));
        Ok(())
    }

    /// A lifted word as the type the text declares.
    fn given(&mut self, w: Word, kind: &Kind) -> Result<Value, Stop> {
        Ok(match (w.ty, kind) {
            (Type::F80, Kind::Other) => Value::Wide(self.machine.extended(w)),
            (_, Kind::Num(num)) => Value::Int(*num, num.wrap(w.bits.into())),
            (_, Kind::Bool) => Value::Bool(w.bits != 0),
            (_, Kind::Object(ty)) => Value::Object(ty.clone(), Rc::new(vec![word(w.bits as u32)])),
            _ => return Err(Stop::Unknown("parameter type".into())),
        })
    }

    fn words(&mut self, v: &Value, out: &mut Vec<Word>) -> Result<(), Stop> {
        out.push(match v {
            Value::Int(num, n) => {
                let ty = match num.bits() {
                    8 => Type::U8,
                    16 => Type::U16,
                    64 if *num != Num::Weak => Type::U64,
                    _ => Type::U32,
                };
                Word::new(ty, *n as u64)
            }
            Value::Bool(b) => Word::new(Type::Bool, u64::from(*b)),
            Value::Wide(x) => self.machine.wide(*x),
            Value::List(items) | Value::Object(_, items) => {
                for v in items.iter() {
                    self.words(v, out)?;
                }
                return Ok(());
            }
            Value::Unit | Value::Host => return Ok(()),
            Value::Closure(c, slots) if forwards(c, slots) => return Ok(()),
            v => return Err(Stop::Unknown(format!("{v:?} as a word"))),
        });
        Ok(())
    }

    fn enter(&mut self, code: &Code, values: Vec<Value>) -> Eval {
        if self.depth == DEPTH {
            return unknown("call depth");
        }
        if values.len() != code.parameters.len() {
            return unknown("argument count");
        }
        let mut slots = vec![Value::Unit; code.slots];
        for ((slot, kind), mut v) in code.parameters.iter().zip(values) {
            if let (Kind::Num(num), Value::Int(Num::Weak, n)) = (kind, &v) {
                v = Value::Int(*num, num.wrap(*n));
            }
            slots[*slot] = v;
        }
        self.depth += 1;
        // Only the function under test counts its blocks.
        let seen = (self.depth > 1).then(|| std::mem::take(&mut self.entered));
        let result = self.body(&code.body, &mut slots);
        if let Some(seen) = seen {
            self.entered = seen;
        }
        self.depth -= 1;
        match result {
            Err(Flow::Return(v)) => Ok(v),
            result => result,
        }
    }

    fn spend(&mut self) -> Eval<()> {
        if self.fuel == 0 {
            return Err(Flow::Stop(Stop::Endless));
        }
        self.fuel -= 1;
        self.machine.steps += 1;
        Ok(())
    }

    fn body(&mut self, body: &Body, slots: &mut Vec<Value>) -> Eval {
        if self.machine.trace.len() <= self.until {
            self.entered.insert(body.id);
        }
        let mut last = Value::Unit;
        for step in &body.steps {
            last = self.node(step, slots)?;
        }
        Ok(if body.value { last } else { Value::Unit })
    }

    fn all(&mut self, nodes: &[Node], slots: &mut Vec<Value>) -> Eval<Vec<Value>> {
        nodes.iter().map(|n| self.node(n, slots)).collect()
    }

    fn test(&mut self, node: &Node, slots: &mut Vec<Value>) -> Eval<bool> {
        match self.node(node, slots)? {
            Value::Bool(b) => Ok(b),
            v => unknown(format!("{v:?} as a condition")),
        }
    }

    fn node(&mut self, node: &Node, slots: &mut Vec<Value>) -> Eval {
        self.spend()?;
        Ok(match node {
            Node::Number(num, n) => Value::Int(*num, *n),
            Node::Bool(b) => Value::Bool(*b),
            Node::Text => Value::Unit,
            Node::Slot(n) => slots[*n].clone(),
            Node::Constant(name) => self.constant(name)?,
            Node::Let(pat, value, other) => {
                let Some(value) = value else {
                    return Ok(Value::Unit);
                };
                let value = self.node(value, slots)?;
                if !self.bind(pat, value, slots)? {
                    let Some(other) = other else {
                        return unknown("a binding that does not match");
                    };
                    self.body(other, slots)?;
                    return unknown("let-else that carries on");
                }
                Value::Unit
            }
            Node::Test(pat, value) => {
                let value = self.node(value, slots)?;
                Value::Bool(self.bind(pat, value, slots)?)
            }
            Node::Assign(place, value) => {
                let value = self.node(value, slots)?;
                self.assign(place, value, slots)?;
                Value::Unit
            }
            Node::Update(op, place, value) => {
                let value = self.node(value, slots)?;
                let old = self.load(place, slots)?;
                let new = math(*op, old, value)?;
                self.assign(place, new, slots)?;
                Value::Unit
            }
            Node::Math(op, a, b) => {
                let a = self.node(a, slots)?;
                let b = self.node(b, slots)?;
                math(*op, a, b)?
            }
            Node::Both(a, b) => Value::Bool(self.test(a, slots)? && self.test(b, slots)?),
            Node::Either(a, b) => Value::Bool(self.test(a, slots)? || self.test(b, slots)?),
            Node::Not(v) => match self.node(v, slots)? {
                Value::Bool(b) => Value::Bool(!b),
                Value::Int(num, n) => Value::Int(num, num.wrap(!n)),
                v => return unknown(format!("!{v:?}")),
            },
            Node::Negate(v) => match self.node(v, slots)? {
                Value::Int(num, n) if num.wrap(-n) == -n => Value::Int(num, -n),
                Value::F32(x) => Value::F32(-x),
                Value::Int(..) => return panic("negation overflows"),
                v => return unknown(format!("-{v:?}")),
            },
            Node::Cast(v, to) => cast(self.node(v, slots)?, *to)?,
            Node::If(test, yes, no) => {
                if self.test(test, slots)? {
                    self.body(yes, slots)?
                } else if let Some(no) = no {
                    self.node(no, slots)?
                } else {
                    Value::Unit
                }
            }
            Node::Match(value, arms) => {
                let value = self.node(value, slots)?;
                for (pat, guard, body) in arms {
                    if self.bind(pat, value.clone(), slots)?
                        && match guard {
                            Some(g) => self.test(g, slots)?,
                            None => true,
                        }
                    {
                        return self.body(body, slots);
                    }
                }
                return unknown("no arm matches");
            }
            Node::Loop(id, body) => loop {
                self.spend()?;
                if let Some(v) = around(*id, self.body(body, slots))? {
                    return Ok(v);
                }
            },
            Node::While(id, test, body) => {
                while self.test(test, slots)? {
                    if around(*id, self.body(body, slots))?.is_some() {
                        break;
                    }
                }
                Value::Unit
            }
            Node::For(id, pat, range, body) => {
                let values: Box<dyn Iterator<Item = Value>> = match self.node(range, slots)? {
                    Value::Range(a, b, num) => Box::new((a..b).map(move |n| Value::Int(num, n))),
                    Value::List(items) => {
                        let items = items.as_ref().clone();
                        Box::new(items.into_iter())
                    }
                    v => return unknown(format!("loop over {v:?}")),
                };
                for v in values {
                    self.spend()?;
                    self.bind(pat, v, slots)?;
                    if around(*id, self.body(body, slots))?.is_some() {
                        break;
                    }
                }
                Value::Unit
            }
            Node::Range(a, b, closed) => {
                let (a, b) = (self.node(a, slots)?, self.node(b, slots)?);
                let (Value::Int(x, a), Value::Int(y, b)) = (&a, &b) else {
                    return unknown("range of something else");
                };
                let num = if *x == Num::Weak { *y } else { *x };
                Value::Range(*a, *b + i128::from(*closed), num)
            }
            Node::Block(id, body) => match (id, self.body(body, slots)) {
                (Some(id), Err(Flow::Break(to, v))) if to == *id => v,
                (_, result) => result?,
            },
            Node::Break(to, value) => {
                let value = match value {
                    Some(v) => self.node(v, slots)?,
                    None => Value::Unit,
                };
                return Err(Flow::Break(*to, value));
            }
            Node::Continue(to) => return Err(Flow::Continue(*to)),
            Node::Return(value) => {
                let value = match value {
                    Some(v) => self.node(v, slots)?,
                    None => Value::Unit,
                };
                return Err(Flow::Return(value));
            }
            Node::List(items) if items.is_empty() => Value::Unit,
            Node::List(items) => list(self.all(items, slots)?),
            Node::Repeat(v, n) => list(vec![self.node(v, slots)?; *n]),
            Node::Item(base, at) => {
                let base = self.node(base, slots)?;
                let at = self.node(at, slots)?;
                item(&base, &at)?
            }
            Node::Field(base, name) => {
                let base = self.node(base, slots)?;
                self.field(&base, name)?
            }
            Node::New(ty, fields) => {
                let Some(names) = self.program.fields.get(ty) else {
                    return unknown(format!("fields of {ty}"));
                };
                let mut values = vec![None; names.len()];
                for (name, v) in fields {
                    let v = self.node(v, slots)?;
                    match names.iter().position(|n| n == name) {
                        Some(at) => values[at] = Some(v),
                        None => return unknown(format!("field {name} of {ty}")),
                    }
                }
                let Some(mut values) = values.into_iter().collect::<Option<Vec<_>>>() else {
                    return unknown(format!("missing field of {ty}"));
                };
                if let [Value::Int(num @ Num::Weak, _)] = values.as_mut_slice() {
                    *num = Num::U32;
                }
                Value::Object(ty.clone(), Rc::new(values))
            }
            Node::Known(name, fields) => {
                let mut found = Vec::new();
                for (field, v) in fields {
                    found.push((field.as_str(), self.node(v, slots)?));
                }
                let get = |name: &str| {
                    let v = found.iter().find(|(n, _)| *n == name);
                    v.map_or(unknown(format!("no {name}")), |(_, v)| number(v))
                };
                match name.as_str() {
                    "FrameError" => Value::Failure(Fail::Frame),
                    "TargetError" => Value::Failure(Fail::Target(get("actual")? as u32)),
                    "CompareExchange" => {
                        Value::Atomic(AtomicKind::CompareExchange, get("expected")? as u32)
                    }
                    name => return unknown(format!("structure {name}")),
                }
            }
            Node::Try(v) => match self.node(v, slots)? {
                Value::Err(fail) => return Err(Flow::Return(Value::Err(fail))),
                Value::Some(v) => v.as_ref().clone(),
                Value::None => return Err(Flow::Return(Value::None)),
                v => v,
            },
            Node::Linked(target, arguments) => {
                let arguments = self.all(arguments, slots)?;
                self.linked(*target, &arguments)?
            }
            Node::Runtime(name, arguments) => {
                let arguments = self.all(arguments, slots)?;
                runtime(name, &arguments)?
            }
            Node::Static(ty, name, arguments) => {
                let arguments = self.all(arguments, slots)?;
                self.user(ty, name, arguments)?
            }
            Node::Invoke(slot, arguments) => {
                let f = slots[*slot].clone();
                let arguments = self.all(arguments, slots)?;
                self.apply(&f, arguments)?
            }
            Node::Maker(ty) => Value::Maker(ty.clone()),
            Node::Closure(c) => Value::Closure(c.clone(), Rc::new(slots.clone())),
            Node::Method(receiver, name, length, arguments) => {
                let receiver = self.node(receiver, slots)?;
                let arguments = self.all(arguments, slots)?;
                self.method(receiver, name, *length, arguments)?
            }
        })
    }

    fn apply(&mut self, f: &Value, arguments: Vec<Value>) -> Eval {
        let (c, slots) = match f {
            Value::Closure(c, slots) => (c, slots),
            Value::Host => return self.host("read", None, arguments),
            Value::Maker(ty) => return Ok(Value::Object(ty.clone(), Rc::new(arguments))),
            f => return unknown(format!("call of {f:?}")),
        };
        let mut slots = slots.as_ref().clone();
        if c.parameters.len() != arguments.len() {
            return unknown("closure arguments");
        }
        for (p, v) in c.parameters.iter().zip(arguments) {
            self.bind(p, v, &mut slots)?;
        }
        match self.node(&c.body, &mut slots) {
            Err(Flow::Return(v)) => Ok(v),
            result => result,
        }
    }

    fn user(&mut self, ty: &str, name: &str, arguments: Vec<Value>) -> Eval {
        match self.program.method(ty, name) {
            Ok(code) => self.enter(code, arguments),
            Err(why) => unknown(why),
        }
    }

    fn constant(&mut self, name: &str) -> Eval {
        if let Some((ty, item)) = name.split_once("::") {
            let kind = match (ty, item) {
                ("Atomic", "Add") => AtomicKind::Add,
                ("Atomic", "And") => AtomicKind::And,
                ("Atomic", "Or") => AtomicKind::Or,
                ("Atomic", "Xor") => AtomicKind::Xor,
                ("Atomic", "Exchange") => AtomicKind::Exchange,
                ("X87Function", item) => {
                    use X87Function as F;
                    let all = [
                        F::Sine,
                        F::Cosine,
                        F::Tangent,
                        F::Arctangent,
                        F::ScaledLog2,
                        F::ScaledLog2Plus1,
                        F::Exp2Minus1,
                        F::Scale,
                        F::RoundToInteger,
                        F::Exponent,
                        F::Significand,
                        F::PartialRemainder,
                        F::Examine,
                    ];
                    let found = all.into_iter().find(|f| format!("{f:?}") == item);
                    return found.map_or(unknown(name), |f| Ok(Value::Function(f)));
                }
                ("Transfer", _) => return Ok(Value::Unit),
                ("Option", "None") => return Ok(Value::None),
                _ => return unknown(format!("constant {name}")),
            };
            return Ok(Value::Atomic(kind, 0));
        }
        if name == "None" {
            return Ok(Value::None);
        }
        match self.program.constants.get(name) {
            Some(Ok(node)) => self.node(node, &mut Vec::new()),
            Some(Err(why)) => unknown(why.clone()),
            None => unknown(format!("constant {name}")),
        }
    }

    fn linked(&mut self, target: u32, arguments: &[Value]) -> Eval {
        if self.machine.links.is_some() && self.links < LINKS {
            let code = match self.program.entry(target) {
                Ok(code) => code,
                Err(why) => return unknown(why),
            };
            self.links += 1;
            let result = self.enter(code, arguments.to_vec());
            self.links -= 1;
            return result;
        }
        let f = &self.graph.functions[&target];
        let mut words = Vec::new();
        for v in arguments {
            if let Err(stop) = self.words(v, &mut words) {
                return Err(Flow::Stop(stop));
            }
        }
        if words.len() != f.used_inputs.len() {
            return unknown(format!("arguments of {target:08x}"));
        }
        let mut results = vec![f.output];
        results.extend(&f.additional_outputs);
        self.linked.push((self.machine.trace.len(), target));
        let found = self.machine.outside(target.into(), &words, &results);
        let mut values: Vec<_> = found.into_iter().map(|w| self.value(w)).collect();
        Ok(if values.len() == 1 {
            values.pop().unwrap()
        } else {
            list(values)
        })
    }

    fn value(&self, w: Word) -> Value {
        match w.ty {
            Type::Bool => Value::Bool(w.bits != 0),
            Type::U8 => Value::Int(Num::U8, w.bits.into()),
            Type::U16 => Value::Int(Num::U16, w.bits.into()),
            Type::U32 => Value::Int(Num::U32, w.bits.into()),
            Type::U64 => Value::Int(Num::U64, w.bits.into()),
            Type::F80 => Value::Wide(self.machine.extended(w)),
        }
    }

    fn bind(&mut self, p: &Pattern, v: Value, slots: &mut Vec<Value>) -> Eval<bool> {
        Ok(match (p, v) {
            (Pattern::Slot(n), v) => {
                slots[*n] = v;
                true
            }
            (Pattern::Wild, _) => true,
            (Pattern::List(ps), Value::List(vs)) => {
                if ps.len() != vs.len() {
                    return unknown("pattern length");
                }
                for (p, v) in ps.iter().zip(vs.iter()) {
                    if !self.bind(p, v.clone(), slots)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Pattern::List(ps), Value::Unit) if ps.is_empty() => true,
            (Pattern::Literal(l), v) => {
                let l = self.node(l, slots)?;
                matches!(math(Math::Eq, v, l)?, Value::Bool(true))
            }
            (Pattern::Range(a, b), Value::Int(_, n)) => (*a..=*b).contains(&n),
            (Pattern::Or(ps), v) => {
                for p in ps {
                    if self.bind(p, v.clone(), slots)? {
                        return Ok(true);
                    }
                }
                false
            }
            (Pattern::Some(p), Value::Some(v)) => self.bind(p, v.as_ref().clone(), slots)?,
            (Pattern::Some(_), Value::None) => false,
            (Pattern::None, v) => matches!(v, Value::None),
            (Pattern::Err, v) => matches!(v, Value::Err(_)),
            (Pattern::Ok(_), Value::Err(_)) => false,
            (Pattern::Ok(p), v) => self.bind(p, v, slots)?,
            (p, v) => return unknown(format!("{v:?} against {p:?}")),
        })
    }

    fn load(&mut self, place: &Place, slots: &mut Vec<Value>) -> Eval {
        match place {
            Place::Slot(n) => Ok(slots[*n].clone()),
            Place::Item(base, at) => {
                let at = self.node(at, slots)?;
                item(&self.load(base, slots)?, &at)
            }
            Place::Field(base, name) => {
                let base = self.load(base, slots)?;
                self.field(&base, name)
            }
            _ => unknown("read of a pattern"),
        }
    }

    fn assign(&mut self, place: &Place, v: Value, slots: &mut Vec<Value>) -> Eval<()> {
        match (place, v) {
            (Place::Wild, _) => {}
            (Place::Slot(n), v) => {
                // Keep the variable's type when a bare literal is stored.
                slots[*n] = match (&slots[*n], v) {
                    (Value::Int(num, _), Value::Int(Num::Weak, n)) => Value::Int(*num, n),
                    (_, v) => v,
                };
            }
            (Place::List(ps), Value::List(vs)) if ps.len() == vs.len() => {
                for (p, v) in ps.iter().zip(vs.iter()) {
                    self.assign(p, v.clone(), slots)?;
                }
            }
            (Place::Item(base, at), v) => {
                let at = self.node(at, slots)?;
                let Value::List(mut items) = self.load(base, slots)? else {
                    return unknown("indexed assignment");
                };
                let n = number(&at)?;
                match usize::try_from(n) {
                    Ok(n) if n < items.len() => Rc::make_mut(&mut items)[n] = v,
                    _ => return panic(format!("index {n} of {}", items.len())),
                }
                self.assign(base, Value::List(items), slots)?;
            }
            (Place::Field(base, name), v) => {
                let old = self.load(base, slots)?;
                let new = match old {
                    Value::Object(ty, mut items) => {
                        let names = self.program.fields.get(&ty);
                        let at = names.and_then(|n| n.iter().position(|n| n == name));
                        let Some(at) = at else {
                            return unknown(format!("field {name}"));
                        };
                        Rc::make_mut(&mut items)[at] = v;
                        Value::Object(ty, items)
                    }
                    Value::List(mut items) => {
                        let at = name.parse::<usize>().ok().filter(|n| *n < items.len());
                        let Some(at) = at else {
                            return unknown(format!("field {name}"));
                        };
                        Rc::make_mut(&mut items)[at] = v;
                        Value::List(items)
                    }
                    _ => return unknown(format!("field {name}")),
                };
                self.assign(base, new, slots)?;
            }
            (_, v) => return unknown(format!("assignment of {v:?}")),
        }
        Ok(())
    }

    fn field(&self, base: &Value, name: &str) -> Eval {
        let found = match base {
            Value::Object(ty, items) => {
                let names = self.program.fields.get(ty);
                let at = names.and_then(|n| n.iter().position(|n| n == name));
                at.map(|at| items[at].clone())
            }
            Value::List(items) => name.parse().ok().and_then(|n: usize| items.get(n).cloned()),
            _ => None,
        };
        found.map_or(unknown(format!("field {name} of {base:?}")), Ok)
    }

    fn method(
        &mut self,
        receiver: Value,
        name: &str,
        length: Option<usize>,
        mut arguments: Vec<Value>,
    ) -> Eval {
        match (name, arguments.as_mut_slice()) {
            ("into" | "clone" | "by_ref" | "as_ref" | "iter" | "into_iter", []) => {
                return Ok(receiver);
            }
            ("map", [f]) => {
                return Ok(match receiver {
                    Value::Err(e) => Value::Err(e),
                    Value::None => Value::None,
                    Value::Some(v) => {
                        Value::Some(Rc::new(self.apply(f, vec![v.as_ref().clone()])?))
                    }
                    v => self.apply(f, vec![v])?,
                });
            }
            ("map_err", [_]) => return Ok(receiver),
            _ => {}
        }
        match receiver {
            Value::Host => self.host(name, length, arguments),
            Value::Object(ref ty, _) => {
                let ty = ty.clone();
                let mut all = vec![receiver];
                all.append(&mut arguments);
                self.user(&ty, name, all)
            }
            v => method(v, name, &arguments),
        }
    }

    fn effect(&mut self, kind: Intrinsic, words: &[Word]) -> Value {
        match self.machine.intrinsic(kind, words) {
            Some(w) => self.value(w),
            None => Value::Unit,
        }
    }

    fn read(&mut self, at: u32, width: u32) -> Eval<u32> {
        self.spend()?;
        if ![1, 2, 4].contains(&width) {
            return unknown(format!("read of {width} bytes"));
        }
        Ok(self.machine.read(at, width) as u32)
    }

    fn write(&mut self, at: u32, width: u32, value: u32) -> Eval<()> {
        self.spend()?;
        if ![1, 2, 4].contains(&width) {
            return unknown(format!("write of {width} bytes"));
        }
        self.machine.write(at, width, value.into());
        Ok(())
    }

    /// Default methods of the memory and host traits, in terms of single
    /// accesses.
    fn host(&mut self, name: &str, length: Option<usize>, arguments: Vec<Value>) -> Eval {
        let n = |i: usize| match arguments.get(i) {
            Some(Value::Int(num, n)) => Ok(num.wrap(*n) as u32),
            v => unknown(format!("{name} with {v:?}")),
        };
        let items = |i: usize| match arguments.get(i) {
            Some(Value::List(items)) => Ok(items.clone()),
            Some(Value::Unit) => Ok(Rc::new(Vec::new())),
            v => unknown(format!("{name} with {v:?}")),
        };
        Ok(match name {
            "read" => word(self.read(n(0)?, n(1)?)?),
            "write" => {
                self.write(n(0)?, n(1)?, n(2)?)?;
                Value::Unit
            }
            "read_arg" => word(self.read(n(0)?.wrapping_add(n(1)?.wrapping_mul(4)), 4)?),
            "read_local" => word(self.read(n(0)?.wrapping_sub(n(1)?), 4)?),
            "write_local" => {
                self.write(n(0)?.wrapping_sub(n(1)?), 4, n(2)?)?;
                Value::Unit
            }
            "write_locals" => {
                let mut at = n(0)?.wrapping_sub(n(1)?);
                for v in items(2)?.iter() {
                    self.write(at, 4, number(v)? as u32)?;
                    at = at.wrapping_sub(4);
                }
                Value::Unit
            }
            "write_words" => {
                let mut at = n(0)?;
                for v in items(2)?.iter() {
                    self.write(at, 4, number(v)? as u32)?;
                    at = at.wrapping_add(4);
                }
                Value::Unit
            }
            "read_locals" | "read_words" => {
                let Some(length) = length else {
                    return unknown(format!("length of {name}"));
                };
                let start = if name == "read_locals" {
                    n(0)?.wrapping_sub(n(1)?)
                } else {
                    n(0)?
                };
                let mut found = Vec::new();
                for i in 0..length as u32 {
                    found.push(word(self.read(start.wrapping_add(4 * i), 4)?));
                }
                list(found)
            }
            "clear_words" => {
                for i in 0..n(1)? {
                    self.write(n(0)?.wrapping_add(i.wrapping_mul(4)), 4, 0)?;
                }
                Value::Unit
            }
            "atomic" => {
                let Some(Value::Atomic(kind, expected)) = arguments.get(2) else {
                    return unknown("atomic operation");
                };
                let ty = match n(1)? {
                    1 => Type::U8,
                    2 => Type::U16,
                    4 => Type::U32,
                    _ => return unknown("atomic width"),
                };
                let words = [
                    Word::new(Type::U32, n(0)?.into()),
                    Word::new(ty, n(3)?.into()),
                    Word::new(ty, (*expected).into()),
                ];
                match self.effect(Intrinsic::Atomic(*kind, ty), &words) {
                    Value::Int(_, n) => Value::Int(Num::U32, n),
                    v => v,
                }
            }
            "store_fence" => {
                self.machine.trace.push(Event::Fence);
                Value::Unit
            }
            "timestamp" => self.effect(Intrinsic::Timestamp, &[]),
            "breakpoint" => {
                let at = Word::new(Type::U32, n(0)?.into());
                self.effect(Intrinsic::Breakpoint, &[at])
            }
            "x87" => {
                let Some(Value::Function(f)) = arguments.first() else {
                    return unknown("x87 function");
                };
                let mut words = Vec::new();
                for v in items(1)?.iter() {
                    let Value::Wide(x) = v else {
                        return unknown("x87 operand");
                    };
                    words.push(self.machine.wide(*x));
                }
                self.effect(Intrinsic::X87(*f), &words)
            }
            "x87_status" => {
                let bits = Word::new(Type::U16, n(0)?.into());
                self.effect(Intrinsic::X87Status, &[bits])
            }
            "reciprocal" => {
                let Some(Value::Bool(square_root)) = arguments.first() else {
                    return unknown("reciprocal");
                };
                let kind = Intrinsic::Reciprocal {
                    square_root: *square_root,
                };
                self.effect(kind, &[Word::new(Type::U32, n(1)?.into())])
            }
            "mxcsr" => self.effect(Intrinsic::ReadMxcsr, &[]),
            "set_mxcsr" => {
                let value = Word::new(Type::U32, n(0)?.into());
                self.effect(Intrinsic::WriteMxcsr, &[value])
            }
            "cpuid" => {
                let words = [n(0)?, n(1)?].map(|w| Word::new(Type::U32, w.into()));
                let answer = [0, 1, 2, 3].map(|r| self.effect(Intrinsic::Cpuid(r), &words));
                Value::List(answer.to_vec().into())
            }
            "interrupt" => {
                let Some(Value::Int(_, vector)) = arguments.first() else {
                    return unknown("interrupt");
                };
                let vector = *vector as u8;
                let mut words = Vec::new();
                for v in items(1)?.iter() {
                    let Value::Int(_, w) = v else {
                        return unknown("interrupt");
                    };
                    words.push(Word::new(Type::U32, *w as u64));
                }
                self.effect(Intrinsic::Interrupt(vector), &words)
            }
            "set_interrupts" => {
                let Some(Value::Bool(on)) = arguments.first() else {
                    return unknown("set_interrupts");
                };
                self.effect(Intrinsic::SetInterrupts(*on), &[])
            }
            "flags_word" | "set_flags_word" | "save_x87" | "restore_x87" => {
                let value = Word::new(Type::U32, n(0)?.into());
                let kind = match name {
                    "flags_word" => Intrinsic::ReadFlags,
                    "set_flags_word" => Intrinsic::WriteFlags,
                    "save_x87" => Intrinsic::SaveX87,
                    _ => Intrinsic::RestoreX87,
                };
                self.effect(kind, &[value])
            }
            "descriptor_table" => self.effect(Intrinsic::DescriptorTable, &[]),
            "flush_caches" => self.effect(Intrinsic::FlushCaches, &[]),
            "set_x87_control" => {
                let value = Word::new(Type::U16, n(0)?.into());
                self.effect(Intrinsic::WriteX87Control, &[value])
            }
            "clear_x87_exceptions" => self.effect(Intrinsic::ClearX87Exceptions, &[]),
            "x87_status_word" => self.effect(Intrinsic::ReadX87Status, &[]),
            "x87_control" => self.effect(Intrinsic::ReadX87Control, &[]),
            "port_read" | "port_write" => {
                let ty = match n(1)? {
                    1 => Type::U8,
                    2 => Type::U16,
                    _ => Type::U32,
                };
                let port = Word::new(Type::U16, n(0)?.into());
                if name == "port_read" {
                    match self.effect(Intrinsic::PortRead(ty), &[port]) {
                        Value::Int(_, n) => word(n as u32),
                        v => v,
                    }
                } else {
                    let value = Word::new(ty, n(2)?.into());
                    self.effect(Intrinsic::PortWrite, &[port, value])
                }
            }
            "dispatch_words" | "dispatch" => {
                let words = name == "dispatch_words";
                let first = usize::from(!words);
                let target = n(first)?;
                let mut given = Vec::new();
                for v in items(first + 1)?.iter() {
                    given.push(Word::new(Type::U32, number(v)? as u32 as u64));
                }
                let length = match length {
                    Some(n) => n,
                    None if !words => 1,
                    None => return unknown("results of a host call"),
                };
                let results = vec![Type::U32; length];
                let found = self.machine.outside(target.into(), &given, &results);
                let mut found: Vec<_> = found.into_iter().map(|w| self.value(w)).collect();
                if words { list(found) } else { found.remove(0) }
            }
            name => return unknown(format!("host method {name}")),
        })
    }
}

/// Whether a closure only passes its address and width on to memory.
fn forwards(c: &Closure, slots: &[Value]) -> bool {
    let [Pattern::Slot(a), Pattern::Slot(b)] = c.parameters.as_slice() else {
        return false;
    };
    let (Node::Method(base, name, _, given), true) = (&c.body, a != b) else {
        return false;
    };
    let host = matches!(&**base, Node::Slot(n) if matches!(slots[*n], Value::Host));
    let [Node::Slot(x), Node::Slot(y)] = given.as_slice() else {
        return false;
    };
    host && name == "read" && (x, y) == (a, b)
}

/// The value a loop ends with, or none to go round again.
fn around(id: usize, result: Eval) -> Eval<Option<Value>> {
    match result {
        Ok(_) => Ok(None),
        Err(Flow::Continue(to)) if to == id => Ok(None),
        Err(Flow::Break(to, v)) if to == id => Ok(Some(v)),
        Err(flow) => Err(flow),
    }
}

fn number(v: &Value) -> Eval<i128> {
    match v {
        Value::Int(_, n) => Ok(*n),
        v => unknown(format!("{v:?} as a number")),
    }
}

fn item(base: &Value, at: &Value) -> Eval {
    let Value::List(items) = base else {
        return unknown(format!("index of {base:?}"));
    };
    let n = number(at)?;
    match usize::try_from(n).ok().and_then(|n| items.get(n)) {
        Some(v) => Ok(v.clone()),
        None => panic(format!("index {n} of {}", items.len())),
    }
}

fn math(op: Math, a: Value, b: Value) -> Eval {
    let test = |order: std::cmp::Ordering| match op {
        Math::Eq => Some(order.is_eq()),
        Math::Ne => Some(order.is_ne()),
        Math::Lt => Some(order.is_lt()),
        Math::Le => Some(order.is_le()),
        Math::Gt => Some(order.is_gt()),
        Math::Ge => Some(order.is_ge()),
        _ => None,
    };
    Ok(match (a, b) {
        (Value::Int(x, a), Value::Int(y, b)) => {
            if matches!(op, Math::Shl | Math::Shr) {
                if !(0..i128::from(x.bits())).contains(&b) {
                    return panic(format!("shift by {b}"));
                }
                let n = if op == Math::Shl { a << b } else { a >> b };
                return Ok(Value::Int(x, x.wrap(n)));
            }
            let num = match (x, y) {
                (Num::Weak, num) | (num, Num::Weak) => num,
                (x, y) if x == y => x,
                _ => return unknown(format!("{x:?} and {y:?} together")),
            };
            let (a, b) = (num.wrap(a), num.wrap(b));
            if let Some(b) = test(a.cmp(&b)) {
                return Ok(Value::Bool(b));
            }
            if matches!(op, Math::Div | Math::Rem) && b == 0 {
                return panic("division by zero");
            }
            let n = match op {
                Math::Add => a + b,
                Math::Sub => a - b,
                Math::Mul => a.wrapping_mul(b),
                Math::Div => a / b,
                Math::Rem => a % b,
                Math::And => a & b,
                Math::Or => a | b,
                _ => a ^ b,
            };
            if num.wrap(n) != n {
                return panic(format!("{op:?} overflows {num:?}"));
            }
            Value::Int(num, n)
        }
        (Value::Bool(a), Value::Bool(b)) => Value::Bool(match op {
            Math::And => a & b,
            Math::Or => a | b,
            Math::Xor => a ^ b,
            _ => match test(a.cmp(&b)) {
                Some(b) => b,
                None => return unknown("arithmetic on conditions"),
            },
        }),
        (Value::F32(a), Value::F32(b)) => match op {
            Math::Add => Value::F32(a + b),
            Math::Sub => Value::F32(a - b),
            Math::Mul => Value::F32(a * b),
            Math::Div => Value::F32(a / b),
            Math::Eq => Value::Bool(a == b),
            Math::Ne => Value::Bool(a != b),
            Math::Lt => Value::Bool(a < b),
            Math::Le => Value::Bool(a <= b),
            Math::Gt => Value::Bool(a > b),
            Math::Ge => Value::Bool(a >= b),
            _ => return unknown(format!("{op:?} on floats")),
        },
        (Value::List(a), Value::List(b)) if a.len() == b.len() && op == Math::Eq => {
            for (a, b) in a.iter().zip(b.iter()) {
                if !matches!(math(op, a.clone(), b.clone())?, Value::Bool(true)) {
                    return Ok(Value::Bool(false));
                }
            }
            Value::Bool(true)
        }
        (a, b) => return unknown(format!("{a:?} {op:?} {b:?}")),
    })
}

fn cast(v: Value, to: To) -> Eval {
    Ok(match (v, to) {
        (Value::Int(_, n), To::Num(num)) => Value::Int(num, num.wrap(n)),
        (Value::Bool(b), To::Num(num)) => Value::Int(num, b.into()),
        (Value::Int(_, n), To::F32) => Value::F32(n as f32),
        (Value::Int(_, n), To::F64) => Value::F64(n as f64),
        (Value::F32(x), To::F32) => Value::F32(x),
        (Value::F32(x), To::F64) => Value::F64(x.into()),
        (Value::F64(x), To::F32) => Value::F32(x as f32),
        // These saturate, as the language does.
        (Value::F32(x), To::Num(Num::I32)) => Value::Int(Num::I32, (x as i32).into()),
        (Value::F32(x), To::Num(Num::U32)) => Value::Int(Num::U32, (x as u32).into()),
        (v, to) => return unknown(format!("{v:?} as {to:?}")),
    })
}

fn runtime(name: &str, arguments: &[Value]) -> Eval {
    let n = |i: usize| match arguments.get(i) {
        Some(Value::Int(num, n)) => Ok(num.wrap(*n) as u32),
        v => unknown(format!("{name} with {v:?}")),
    };
    let long = |i: usize| match arguments.get(i) {
        Some(Value::Int(_, n)) => Ok(*n as u64),
        v => unknown(format!("{name} with {v:?}")),
    };
    let lanes = |i: usize| match arguments.get(i) {
        Some(Value::List(items)) => {
            let lanes: Eval<Vec<_>> = items.iter().map(|v| Ok(number(v)? as u32)).collect();
            lanes
        }
        v => unknown(format!("{name} with {v:?}")),
    };
    let dot = |a: &[u32], b: &[u32]| {
        let products = a.iter().zip(b).map(|(&a, &b)| Float32::mul(a, b));
        products.reduce(Float32::add).unwrap_or(0)
    };
    let divided = |r: Result<u64, DivideError>| match r {
        Ok(n) => Value::Int(Num::U64, n.into()),
        Err(_) => Value::Err(Fail::Divide),
    };
    Ok(match name {
        "Ok" => arguments.first().cloned().unwrap_or(Value::Unit),
        "Some" => Value::Some(Rc::new(arguments[0].clone())),
        "Err" => match arguments.first() {
            Some(Value::Failure(fail) | Value::Err(fail)) => Value::Err(*fail),
            v => return unknown(format!("error {v:?}")),
        },
        "f32::from_bits" => Value::F32(f32::from_bits(n(0)?)),
        "f32::from" => match arguments {
            [Value::Int(_, n)] => Value::F32(*n as f32),
            [v] => v.clone(),
            _ => return unknown(name),
        },
        "bool::from" => arguments[0].clone(),
        "Float32::add" => word(Float32::add(n(0)?, n(1)?)),
        "Float32::sub" => word(Float32::sub(n(0)?, n(1)?)),
        "Float32::mul" => word(Float32::mul(n(0)?, n(1)?)),
        "Float32::div" => word(Float32::div(n(0)?, n(1)?)),
        "Float32::sqrt" => word(Float32::sqrt(n(0)?)),
        "Float32::trunc_i32" => word(Float32::trunc_i32(n(0)?)),
        "Float32::round_i32" => word(Float32::round_i32(n(0)?)),
        "Float32::round_product_i32" => word(Float32::round_product_i32(n(0)?, n(1)?)),
        "Float32::dot" => word(dot(&lanes(0)?, &lanes(1)?)),
        "Float32::length_squared" => {
            let v = lanes(0)?;
            word(dot(&v, &v))
        }
        "Float32::distance_squared" => {
            let (a, b) = (lanes(0)?, lanes(1)?);
            let v: Vec<_> = a
                .iter()
                .zip(&b)
                .map(|(&a, &b)| Float32::sub(a, b))
                .collect();
            word(dot(&v, &v))
        }
        "Extended::from_f32" => Value::Wide(Extended::from_f32(n(0)?)),
        "Extended::from_f64" => Value::Wide(Extended::from_f64(long(0)?)),
        "Extended::from_i32" => Value::Wide(Extended::from_i32(n(0)?)),
        "Extended::from_i64" => Value::Wide(Extended::from_i64(long(0)?)),
        "Extended::from_parts" => Value::Wide(Extended::from_parts(long(0)?, n(1)?)),
        // Ten bytes stay whole, since only x87 calls exchange them.
        "Extended::from_bytes" => match arguments {
            [Value::Wide(x)] => Value::Wide(*x),
            _ => return unknown("bytes of an extended value"),
        },
        "DivideError::signed" => divided(DivideError::signed(n(0)?, n(1)?, n(2)?)),
        "DivideError::unsigned" => divided(DivideError::unsigned(n(0)?, n(1)?, n(2)?)),
        name => {
            if let Some(num) = name.strip_suffix("::from").and_then(Num::new) {
                return Ok(match arguments {
                    [Value::Int(from, v)] => {
                        // The compiler only allows conversions that fit.
                        let v = if *from == Num::Weak { num.wrap(*v) } else { *v };
                        if num.wrap(v) != v {
                            return unknown(format!("{name} loses bits"));
                        }
                        Value::Int(num, v)
                    }
                    [Value::Bool(b)] => Value::Int(num, (*b).into()),
                    v => return unknown(format!("{name} with {v:?}")),
                });
            }
            return unknown(format!("function {name}"));
        }
    })
}

/// Methods of plain values.
fn method(receiver: Value, name: &str, arguments: &[Value]) -> Eval {
    let unknown_method = |v: &Value| unknown(format!("{v:?}.{name}"));
    Ok(match (&receiver, arguments) {
        (Value::Int(num, a), []) => {
            let bits = num.bits();
            let raw = *a as u64 & (u64::MAX >> (64 - bits.min(64)));
            match name {
                "count_ones" => word(raw.count_ones()),
                "trailing_zeros" => word(raw.trailing_zeros().min(bits)),
                "leading_zeros" => word(raw.leading_zeros() + bits - 64),
                "swap_bytes" => {
                    let swapped = raw.swap_bytes() >> (64 - bits);
                    Value::Int(*num, num.wrap(swapped.into()))
                }
                "wrapping_neg" => Value::Int(*num, num.wrap(-a)),
                "unsigned_abs" => Value::Int(
                    match num {
                        Num::I8 => Num::U8,
                        Num::I16 => Num::U16,
                        Num::I32 => Num::U32,
                        Num::I64 => Num::U64,
                        _ => return unknown_method(&receiver),
                    },
                    a.abs(),
                ),
                "wrapping_abs" => Value::Int(*num, num.wrap(a.abs())),
                _ => return unknown_method(&receiver),
            }
        }
        (Value::Int(num, a), [Value::Int(other, b)]) => {
            let amount = i128::from(num.bits());
            let same = if *num == Num::Weak { *other } else { *num };
            let (x, y) = (same.wrap(*a), same.wrap(*b));
            let int = |n| Value::Int(same, same.wrap(n));
            match name {
                "wrapping_add" => int(x + y),
                "wrapping_sub" => int(x - y),
                "wrapping_mul" => int(x.wrapping_mul(y)),
                "min" => int(x.min(y)),
                "max" => int(x.max(y)),
                "is_multiple_of" => Value::Bool(if y == 0 { x == 0 } else { x % y == 0 }),
                "abs_diff" => int((x - y).abs()),
                "wrapping_shl" => Value::Int(*num, num.wrap(a << (b % amount))),
                "wrapping_shr" => Value::Int(*num, num.wrap(a >> (b % amount))),
                "checked_shl" | "checked_shr" if *b >= amount => Value::Nothing(*num),
                "checked_shl" => Value::Some(Rc::new(Value::Int(*num, num.wrap(a << b)))),
                "checked_shr" => Value::Some(Rc::new(Value::Int(*num, num.wrap(a >> b)))),
                "rotate_left" | "rotate_right" => {
                    let bits = num.bits();
                    let raw = *a as u64 & (u64::MAX >> (64 - bits.min(64)));
                    let n = *b as u32 % bits;
                    let n = if name == "rotate_left" { n } else { bits - n } % bits;
                    let turned = u128::from(raw) << n | u128::from(raw) >> (bits - n);
                    Value::Int(*num, num.wrap(turned as i128))
                }
                _ => return unknown_method(&receiver),
            }
        }
        (Value::Range(a, b, _), [Value::Int(_, n)]) if name == "contains" => {
            Value::Bool((*a..*b).contains(n))
        }
        (Value::Int(num, a), [Value::Int(_, low), Value::Int(_, high)]) if name == "clamp" => {
            if low > high {
                return panic("clamp with its limits swapped");
            }
            Value::Int(*num, *a.clamp(low, high))
        }
        (Value::F32(x), []) => match name {
            "to_bits" => word(x.to_bits()),
            "sqrt" => Value::F32(x.sqrt()),
            "abs" => Value::F32(x.abs()),
            "is_nan" => Value::Bool(x.is_nan()),
            _ => return unknown_method(&receiver),
        },
        (Value::F32(x), [Value::F32(y)]) if name == "partial_cmp" => match x.partial_cmp(y) {
            Some(_) => Value::Some(Rc::new(Value::Unit)),
            None => Value::None,
        },
        (Value::Wide(x), []) => match name {
            "quiet" => Value::Wide(x.quiet()),
            "abs" => Value::Wide(x.abs()),
            "flipped" => Value::Wide(x.flipped()),
            "sqrt" => Value::Wide(x.sqrt()),
            "to_bytes" => receiver.clone(),
            "to_f32" => word(x.to_f32()),
            "to_f64" => Value::Int(Num::U64, x.to_f64().into()),
            "round_i32" => word(x.round_i32()),
            "trunc_i32" => word(x.trunc_i32()),
            "round_i64" => Value::Int(Num::U64, x.round_i64().into()),
            "trunc_i64" => Value::Int(Num::U64, x.trunc_i64().into()),
            "significand" => Value::Int(Num::U64, x.significand().into()),
            "sign_exponent" => word(x.sign_exponent()),
            _ => return unknown_method(&receiver),
        },
        (Value::Wide(x), [Value::Wide(y)]) => match name {
            "plus" => Value::Wide(x.plus(*y)),
            "minus" => Value::Wide(x.minus(*y)),
            "reverse_minus" => Value::Wide(x.reverse_minus(*y)),
            "times" => Value::Wide(x.times(*y)),
            "over" => Value::Wide(x.over(*y)),
            "reverse_over" => Value::Wide(x.reverse_over(*y)),
            "relation" => word(x.relation(*y)),
            _ => return unknown_method(&receiver),
        },
        (Value::Some(v), []) if name == "unwrap" => v.as_ref().clone(),
        (Value::Some(_), []) if name == "is_none" => Value::Bool(false),
        (Value::Some(_), []) if name == "is_some" => Value::Bool(true),
        (Value::None, []) if name == "is_none" => Value::Bool(true),
        (Value::None, []) if name == "is_some" => Value::Bool(false),
        (Value::Some(v), [_]) if name == "unwrap_or" => v.as_ref().clone(),
        (Value::None, [other]) if name == "unwrap_or" => other.clone(),
        (Value::Nothing(num), [Value::Int(_, n)]) if name == "unwrap_or" => {
            Value::Int(*num, num.wrap(*n))
        }
        _ => return unknown_method(&receiver),
    })
}
