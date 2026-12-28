//! Calls through a field that holds a function, and through a table of
//! functions in memory that the program can write.
//!
//! The tables of the program say where such a word is and what a call through
//! it takes. A call of a field becomes accesses at the address of the field
//! plus a mark: one write per argument, one that makes the call and a read of
//! the result. A call through a table becomes a method of one object, as an
//! import does, with the index in the table as its first argument.
use super::{BASE, CALL, STACK, pushed, root};
use crate::ir::{self, Binary, Block, Exit, Op, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Added to the address of a field: the next argument of a call through it.
pub const ARGUMENT: u32 = 0x8000_0000;
/// The write that makes the call.
pub const MAKE: u32 = 0xa000_0000;
/// The word that the call returned.
pub const ANSWER: u32 = 0xc000_0000;
/// Where the object for the tables of functions stands, above that for the
/// imports.
pub const TABLES: u32 = 0x0900_0000;
/// The owner whose methods are the tables of functions.
pub const TABLES_OWNER: &str = "Dispatch";
/// Target of a call that was found, until it is rewritten.
const HIT: u32 = 0xfff0_0000;

/// The mark in an address, and the address without it.
pub(in crate::binary) fn split(address: u32) -> Option<(u32, u32)> {
    let mark = address & 0xe000_0000;
    [ARGUMENT, MAKE, ANSWER]
        .contains(&mark)
        .then_some((mark, address & 0x1fff_ffff))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convention {
    /// The caller removes the arguments.
    Cdecl,
    Stdcall,
    /// As stdcall, with one word before the others in ECX.
    Thiscall,
    /// As stdcall, with two words before the others in ECX and EDX.
    Fastcall,
}

impl Convention {
    /// Places of the words that come in registers.
    fn registers(self) -> &'static [usize] {
        match self {
            Self::Cdecl | Self::Stdcall => &[],
            Self::Thiscall => &[1],
            Self::Fastcall => &[1, 2],
        }
    }
}

/// What a call takes and returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    /// Words on the stack.
    pub arguments: u32,
    pub convention: Convention,
    /// Whether a word comes back in EAX.
    pub result: bool,
}

impl Signature {
    /// From the last three columns of a row.
    pub(in crate::binary) fn new(
        arguments: &str,
        convention: &str,
        result: &str,
    ) -> Result<Self, String> {
        Ok(Self {
            arguments: (arguments.parse().ok())
                .filter(|n| *n <= 11)
                .ok_or_else(|| format!("{arguments:?} is no number of arguments up to 11"))?,
            convention: match convention {
                "cdecl" => Convention::Cdecl,
                "stdcall" => Convention::Stdcall,
                "thiscall" => Convention::Thiscall,
                "fastcall" => Convention::Fastcall,
                _ => return Err(format!("unknown convention {convention:?}")),
            },
            result: match result {
                "" => false,
                "u32" => true,
                _ => return Err(format!("the result is {result:?}, not u32 or nothing")),
            },
        })
    }

    /// All words it takes, those in registers first.
    pub fn words(&self) -> u32 {
        self.convention.registers().len() as u32 + self.arguments
    }

    /// Which of its words arrives in this input of a lifted function.
    pub(in crate::binary) fn position(&self, input: &str) -> Option<u32> {
        let registers = self.convention.registers();
        if let Some(n) = input.strip_prefix("arg_") {
            let n = n.parse::<u32>().ok()?;
            let on_stack = (1..=self.arguments).contains(&n);
            return on_stack.then(|| registers.len() as u32 + n - 1);
        }
        let at = super::INPUTS.iter().position(|name| *name == input)?;
        registers.iter().position(|r| *r == at).map(|n| n as u32)
    }

    fn cleanup(&self) -> u64 {
        match self.convention {
            Convention::Cdecl => 0,
            _ => u64::from(4 * self.arguments),
        }
    }
}

/// Rows of addresses of functions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub address: u32,
    pub rows: u32,
    /// Addresses in a row.
    pub columns: u32,
    pub name: String,
    pub signature: Signature,
}

impl Table {
    pub fn bytes(&self) -> u32 {
        4 * self.rows * self.columns
    }

    pub fn holds(&self, address: u32) -> bool {
        address.wrapping_sub(self.address) < self.bytes()
    }
}

/// The method for a table. A table of virtual methods never has one there, as
/// its places are multiples of four.
pub(in crate::binary) fn slot(table: usize) -> u32 {
    4 * table as u32 + 1
}

/// Columns `table rows columns name arguments convention result`. Without a
/// number of columns there is one.
pub fn tables(text: &str) -> Result<Vec<Table>, String> {
    let mut out: Vec<Table> = Vec::new();
    for (n, line) in text.lines().enumerate().skip(1) {
        let bad = |why: &str| format!("dispatch.tsv line {}: {why}", n + 1);
        let f: Vec<_> = line.split('\t').collect();
        let [
            address,
            rows,
            columns,
            name,
            arguments,
            convention,
            result,
            ..,
        ] = f[..]
        else {
            return Err(bad("too few columns"));
        };
        let count = |s: &str| {
            let n = s.parse::<u32>().ok();
            n.filter(|n| (1..=0x1_0000).contains(n))
        };
        let table = Table {
            address: u32::from_str_radix(address, 16).map_err(|_| bad("not an address"))?,
            rows: count(rows).ok_or_else(|| bad("not a number of rows"))?,
            columns: match columns {
                "" => 1,
                n => count(n).ok_or_else(|| bad("not a number of columns"))?,
            },
            name: name.into(),
            signature: Signature::new(arguments, convention, result).map_err(|e| bad(&e))?,
        };
        let size = u64::from(table.rows) * u64::from(table.columns) * 4;
        if size > 0x100_0000 || u64::from(table.address) + size > u64::from(super::IMPORTS) {
            return Err(bad("too large, or too high in memory"));
        }
        if !super::is_name(name) {
            return Err(bad("the name is no Rust name"));
        }
        if out.iter().any(|o| o.name == name) {
            return Err(bad("repeated name"));
        }
        if out
            .iter()
            .any(|o| o.holds(table.address) || table.holds(o.address))
        {
            return Err(bad("overlaps another table"));
        }
        out.push(table);
    }
    Ok(out)
}

/// Everything declared that holds functions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Held {
    /// What a field can take, by its distance from the start of any object
    /// around it, or by its address in a global.
    pub fields: BTreeMap<u32, Vec<Signature>>,
    pub tables: Vec<Table>,
}

/// `constant + Σ factor * value`, modulo 2^32.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Sum {
    constant: u32,
    terms: Vec<(u32, Value)>,
}

/// Longer sums keep a part whole.
const TERMS: usize = 16;

impl Sum {
    fn of(defs: &BTreeMap<usize, Op>, v: Value) -> Self {
        let mut out = Self::default();
        out.add(defs, v, 1);
        out.terms.retain(|t| t.0 != 0);
        out
    }

    fn add(&mut self, defs: &BTreeMap<usize, Op>, v: Value, by: u32) {
        let number = |v: Value| match v {
            Value::Literal(_, n) => Some(n as u32),
            Value::Slot(_) => None,
        };
        let i = match v {
            Value::Literal(_, n) => {
                self.constant = self.constant.wrapping_add((n as u32).wrapping_mul(by));
                return;
            }
            Value::Slot(i) => i,
        };
        if self.terms.len() < TERMS
            && let Some(&Op::Binary(op, x, y)) = defs.get(&i)
        {
            match (op, number(x), number(y)) {
                (Binary::Add, ..) => {
                    self.add(defs, x, by);
                    return self.add(defs, y, by);
                }
                (Binary::Sub, ..) => {
                    self.add(defs, x, by);
                    return self.add(defs, y, by.wrapping_neg());
                }
                (Binary::Shl, _, Some(n @ 0..32)) => return self.add(defs, x, by << n),
                (Binary::Mul, _, Some(n)) => return self.add(defs, x, by.wrapping_mul(n)),
                (Binary::Mul, Some(n), _) => return self.add(defs, y, by.wrapping_mul(n)),
                _ => {}
            }
        }
        match self.terms.iter_mut().find(|t| t.1 == v) {
            Some(t) => t.0 = t.0.wrapping_add(by),
            None => self.terms.push((by, v)),
        }
    }

    /// The number of the word at this address in a table.
    fn index(mut self, table: &Table) -> Option<Self> {
        if !table.holds(self.constant) {
            return None;
        }
        self.constant -= table.address;
        let whole = |n: u32| n % 4 == 0;
        if !whole(self.constant) || !self.terms.iter().all(|t| whole(t.0)) {
            return None;
        }
        self.constant /= 4;
        for t in &mut self.terms {
            t.0 = (t.0 as i32 / 4) as u32;
        }
        Some(self)
    }

    fn write(&self, map: &dyn Fn(Value) -> Value, emit: &mut dyn FnMut(Op) -> Value) -> Value {
        let mut all = None;
        for &(n, v) in &self.terms {
            let part = match n {
                1 => map(v),
                n => emit(Op::Binary(Binary::Mul, map(v), n.into())),
            };
            all = Some(match all {
                None => part,
                Some(sum) => emit(Op::Binary(Binary::Add, sum, part)),
            });
        }
        match all {
            None => self.constant.into(),
            Some(sum) if self.constant == 0 => sum,
            Some(sum) => emit(Op::Binary(Binary::Add, sum, self.constant.into())),
        }
    }
}

#[derive(Clone, Debug)]
enum Through {
    /// The address of the field.
    Field(Value),
    /// The method for the table, and the index.
    Table(u32, Sum),
}

/// A call that was found, with values as they are before the rewrite.
#[derive(Clone, Debug)]
pub(super) struct Hit {
    through: Through,
    words: Vec<Value>,
    result: bool,
}

/// The address of a field with a mark.
fn marked(field: Value, mark: u32, emit: &mut dyn FnMut(Op) -> Value) -> Value {
    match field {
        Value::Literal(_, n) => (n as u32).wrapping_add(mark).into(),
        slot => emit(Op::Binary(Binary::Add, slot, mark.into())),
    }
}

impl Hit {
    /// Write the call, and return its result if it has one.
    pub(super) fn write(
        &self,
        map: &dyn Fn(Value) -> Value,
        emit: &mut dyn FnMut(Op) -> Value,
    ) -> Option<Value> {
        let words: Vec<_> = self.words.iter().map(|&v| map(v)).collect();
        let answer = match &self.through {
            Through::Field(field) => {
                let field = map(*field);
                for value in words {
                    let address = marked(field, ARGUMENT, emit);
                    emit(Op::Store { address, value });
                }
                let address = marked(field, MAKE, emit);
                let value = Value::from(0u32);
                emit(Op::Store { address, value });
                if !self.result {
                    return None;
                }
                marked(field, ANSWER, emit)
            }
            Through::Table(slot, index) => {
                let at = |n: u32| Value::from(BASE + TABLES + slot * 16 + n);
                let index = index.write(map, emit);
                for (n, value) in std::iter::once(index).chain(words).enumerate() {
                    let address = at(n as u32);
                    emit(Op::Store { address, value });
                }
                let (address, value) = (at(CALL), Value::from(0u32));
                emit(Op::Store { address, value });
                if !self.result {
                    return None;
                }
                at(15)
            }
        };
        Some(emit(Op::Load {
            address: answer,
            ty: Type::U32,
        }))
    }
}

/// The call that a target stands for.
pub(super) fn hit(target: Value, hits: &[Hit]) -> Option<&Hit> {
    let Value::Literal(_, id) = target else {
        return None;
    };
    hits.get((id as u32).checked_sub(HIT)? as usize)
}

/// What is known on the way to a call.
#[derive(Clone, Default)]
struct Seen {
    defs: BTreeMap<usize, Op>,
    /// Stores so far, for the arguments.
    stores: Vec<Op>,
    /// Words read from memory that still holds the same.
    fresh: BTreeSet<usize>,
}

struct Find<'a> {
    held: &'a Held,
    hits: Vec<Hit>,
}

/// Mark every call of a field or table that is declared. The others stay.
pub(super) fn find(b: &mut Block, inputs: usize, held: &Held) -> Vec<Hit> {
    let mut find = Find {
        held,
        hits: Vec::new(),
    };
    if !held.fields.is_empty() || !held.tables.is_empty() {
        find.block(b, inputs, Seen::default());
    }
    find.hits
}

/// Whether a block neither stores nor calls anything.
fn quiet(b: &Block) -> bool {
    let changes = |op: &Op| {
        matches!(
            op,
            Op::Store { .. } | Op::Wide { .. } | Op::Intrinsic(..) | Op::StoreFence
        )
    };
    !b.ops.iter().any(changes)
        && match &b.exit {
            Exit::Join { yes, no, next, .. } => quiet(yes) && quiet(no) && quiet(next),
            Exit::Branch { yes, no, .. } => quiet(yes) && quiet(no),
            Exit::Loop { .. } | Exit::Call { .. } | Exit::CallMany { .. } => false,
            _ => true,
        }
}

/// What holds on both of two ways, where a way that ends elsewhere has no say.
fn both(a: Option<BTreeSet<usize>>, b: Option<BTreeSet<usize>>) -> Option<BTreeSet<usize>> {
    match (a, b) {
        (Some(a), Some(b)) => Some(&a & &b),
        (a, b) => a.or(b),
    }
}

impl Find<'_> {
    /// The words that are still fresh where the block yields, if it does.
    fn block(&mut self, b: &mut Block, first: usize, mut seen: Seen) -> Option<BTreeSet<usize>> {
        let mut next = first;
        for op in &b.ops {
            match op {
                Op::Store { address, .. } => {
                    self.stored(*address, &mut seen);
                    seen.stores.push(*op);
                }
                Op::Load { ty: Type::U32, .. } => _ = seen.fresh.insert(next),
                Op::Wide { .. } | Op::Intrinsic(..) => seen.fresh.clear(),
                _ => {}
            }
            if op.produces_value() {
                seen.defs.insert(next, *op);
                next += 1;
            }
        }
        if let Exit::CallMany {
            target, arguments, ..
        } = &mut b.exit
            && let Some(hit) = self.call(*target, arguments, &seen)
        {
            *target = (HIT + self.hits.len() as u32).into();
            self.hits.push(hit);
        }
        let extra = b.exit.child_slots();
        match &mut b.exit {
            Exit::Join {
                yes,
                no,
                next: after,
                ..
            } => {
                if !quiet(yes) || !quiet(no) {
                    seen.stores.clear();
                }
                let one = self.block(yes, next, seen.clone());
                let other = self.block(no, next, seen.clone());
                seen.fresh = both(one, other).unwrap_or_default();
                // The arms number their own values from here.
                seen.fresh.retain(|slot| *slot < next);
                self.block(after, next + extra, seen)
            }
            Exit::Branch { yes, no, .. } => {
                let one = self.block(yes, next, seen.clone());
                let other = self.block(no, next, seen);
                both(one, other)
            }
            Exit::Loop { body, .. } => {
                // A later round can store what this one reads.
                seen.fresh.clear();
                seen.stores.clear();
                self.block(body, next + extra, seen);
                Some(BTreeSet::new())
            }
            Exit::Call { next: after, .. } | Exit::CallMany { next: after, .. } => {
                seen.fresh.clear();
                self.block(after, next + extra, seen)
            }
            Exit::Yield(_) => Some(seen.fresh),
            _ => None,
        }
    }

    /// Forget the words that a store could change.
    fn stored(&self, address: Value, seen: &mut Seen) {
        let defs = &seen.defs;
        let place = |v: Value| match root(defs, v) {
            (Value::Literal(_, n), at) => (None, (n as u32).wrapping_add(at)),
            (Value::Slot(i), at) => (Some(i), at),
        };
        let (base, at) = place(address);
        // No object leads into the frame of this function.
        if base == Some(STACK) {
            return;
        }
        seen.fresh.retain(|slot| {
            let Some(Op::Load { address, .. }) = defs.get(slot) else {
                return false;
            };
            let (other, from) = place(*address);
            if base == other {
                return (at.wrapping_sub(from) as i32).unsigned_abs() >= 4;
            }
            // Through another pointer it only reaches a field that holds a
            // function where one of them can be.
            !self.held.fields.contains_key(&at)
        });
    }

    fn call(&self, target: Value, args: &[Value], seen: &Seen) -> Option<Hit> {
        let Value::Slot(target) = target else {
            return None;
        };
        if !ir::reserved_arity(args.len()) || !seen.fresh.contains(&target) {
            return None;
        }
        let Some(&Op::Load { address, .. }) = seen.defs.get(&target) else {
            return None;
        };
        let Some(&Value::Literal(_, cleanup)) = args.get(9) else {
            return None;
        };
        let sum = Sum::of(&seen.defs, address);
        let mut tables = self.held.tables.iter().enumerate();
        let (signature, through) = match tables.find(|(_, t)| t.holds(sum.constant)) {
            Some((n, table)) => {
                let index = sum.index(table)?;
                (table.signature, Through::Table(slot(n), index))
            }
            None => {
                let at = match root(&seen.defs, address) {
                    (Value::Literal(_, n), at) => (n as u32).wrapping_add(at),
                    (Value::Slot(_), at) => at,
                };
                let all = self.held.fields.get(&at)?.iter();
                let mut all = all.filter(|s| s.cleanup() == cleanup);
                let one = *all.next()?;
                // Two that differ and clean up alike leave it a guess.
                if all.any(|s| *s != one) {
                    return None;
                }
                (one, Through::Field(address))
            }
        };
        if signature.cleanup() != cleanup {
            return None;
        }
        // The return address is at the stack pointer, the arguments above it.
        let mut words = Vec::new();
        for &r in signature.convention.registers() {
            words.push(args[r]);
        }
        for n in 1..=signature.arguments {
            words.push(pushed(&seen.defs, &seen.stores, args[STACK], n * 4)?);
        }
        Some(Hit {
            through,
            words,
            result: signature.result,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Declared, Directs, INPUTS, Passed, rewrite};
    use super::*;
    use crate::ir::Function;

    fn slot(n: usize) -> Value {
        Value::Slot(n)
    }

    fn binary(op: Binary, x: Value, y: u32) -> Op {
        Op::Binary(op, x, y.into())
    }

    fn load(address: Value) -> Op {
        let ty = Type::U32;
        Op::Load { address, ty }
    }

    fn signature(arguments: &str, convention: &str) -> Signature {
        Signature::new(arguments, convention, "u32").unwrap()
    }

    fn field(at: u32, signature: Signature) -> Held {
        Held {
            fields: [(at, vec![signature])].into(),
            tables: Vec::new(),
        }
    }

    fn table() -> Held {
        let text = "table\trows\tcolumns\tname\targuments\tconvention\tresult\n00460000\t4\t12\tstep\t1\tstdcall\tu32\n";
        Held {
            fields: BTreeMap::new(),
            tables: tables(text).unwrap(),
        }
    }

    /// Reads the target with `ops`, pushes 5 and an address to return to, does
    /// `before`, and calls the target in slot `target`.
    fn caller(mut ops: Vec<Op>, target: usize, before: Vec<Op>, cleanup: u32) -> Function {
        let inputs: Vec<_> = INPUTS
            .iter()
            .map(|n| ((*n).to_owned(), Type::U32))
            .collect();
        let count = |ops: &[Op]| ops.iter().filter(|op| op.produces_value()).count();
        let top = inputs.len() + count(&ops);
        ops.push(binary(Binary::Sub, slot(STACK), 4));
        ops.push(Op::Store {
            address: slot(top),
            value: 5u32.into(),
        });
        ops.push(binary(Binary::Sub, slot(STACK), 8));
        ops.extend(before);
        let first = inputs.len() + count(&ops);
        let mut arguments: Vec<_> = (0..8).map(slot).collect();
        arguments[STACK] = slot(top + 1);
        let hidden: [crate::ir::Value; 4] = [0u32.into(), cleanup.into(), 0u32.into(), 0u32.into()];
        arguments.extend(hidden);
        let exit = Exit::CallMany {
            target: slot(target),
            arguments,
            results: vec![Type::U32; 7],
            next: Box::new(Block::returning(slot(first))),
        };
        Function {
            inputs,
            body: Block { ops, exit },
        }
    }

    fn rewritten(mut f: Function, held: &Held) -> (usize, Function) {
        let found = rewrite(
            &mut f,
            &Declared::new(),
            &BTreeMap::new(),
            held,
            &Passed::new(),
            &Directs::new(),
        );
        (found, f)
    }

    fn defs(f: &Function) -> BTreeMap<usize, Op> {
        let ops = f.body.ops.iter().filter(|op| op.produces_value());
        (f.inputs.len()..).zip(ops.copied()).collect()
    }

    /// Distance and value of each store behind ECX.
    fn marks(f: &Function) -> Vec<(u32, Value)> {
        let defs = defs(f);
        let store = |op: &Op| match *op {
            Op::Store { address, value } => match root(&defs, address) {
                (Value::Slot(1), at) => Some((at, value)),
                _ => None,
            },
            _ => None,
        };
        f.body.ops.iter().filter_map(store).collect()
    }

    fn through_field(before: Vec<Op>, cleanup: u32) -> Function {
        let ops = vec![binary(Binary::Add, slot(1), 8), load(slot(8))];
        caller(ops, 9, before, cleanup)
    }

    #[test]
    fn a_call_of_a_field_is_written_at_the_field() {
        let held = field(8, signature("1", "stdcall"));
        let (found, f) = rewritten(through_field(Vec::new(), 4), &held);
        assert_eq!(found, 1);
        let want = [(8 + ARGUMENT, 5u32.into()), (8 + MAKE, 0u32.into())];
        assert_eq!(marks(&f), want);
        let Exit::Return(Value::Slot(result)) = f.body.exit else {
            panic!("{:?}", f.body.exit);
        };
        let defs = defs(&f);
        let Op::Load { address, .. } = defs[&result] else {
            panic!("{:?}", defs[&result]);
        };
        assert_eq!(root(&defs, address), (slot(1), 8 + ANSWER));
    }

    #[test]
    fn registers_come_before_the_stack() {
        let s = signature("1", "fastcall");
        let (_, f) = rewritten(through_field(Vec::new(), 4), &field(8, s));
        let values: Vec<_> = marks(&f).into_iter().map(|m| m.1).collect();
        assert_eq!(values, [slot(1), slot(2), 5u32.into(), 0u32.into()]);
        assert_eq!(s.position("ecx"), Some(0));
        assert_eq!(s.position("edx"), Some(1));
        assert_eq!(s.position("arg_1"), Some(2));
        assert_eq!(s.position("eax"), None);
        assert_eq!(s.position("arg_2"), None);
    }

    #[test]
    fn a_field_that_is_not_declared_or_cleans_up_otherwise_stays() {
        for held in [
            field(12, signature("1", "stdcall")),
            field(8, signature("2", "stdcall")),
            field(8, signature("1", "cdecl")),
        ] {
            let (found, f) = rewritten(through_field(Vec::new(), 4), &held);
            assert_eq!(found, 0);
            assert!(matches!(
                f.body.exit,
                Exit::CallMany {
                    target: Value::Slot(9),
                    ..
                }
            ));
        }
    }

    #[test]
    fn a_word_that_could_have_changed_is_not_the_field_any_more() {
        let held = field(8, signature("1", "stdcall"));
        // Slots 10 and 11 are the two stack addresses.
        let store = |base: usize, at: u32| {
            vec![
                binary(Binary::Add, slot(base), at),
                Op::Store {
                    address: slot(12),
                    value: 0u32.into(),
                },
            ]
        };
        let found = |before| rewritten(through_field(before, 4), &held).0;
        // The field itself, or the same field of what may be the same object.
        assert_eq!(found(store(1, 8)), 0);
        assert_eq!(found(store(2, 8)), 0);
        // Another field.
        assert_eq!(found(store(1, 12)), 1);
        assert_eq!(found(store(2, 4)), 1);
    }

    fn through_table(row: u32, base: u32) -> Function {
        let ops = vec![
            binary(Binary::Mul, slot(0), row),
            binary(Binary::Shl, slot(2), 2),
            Op::Binary(Binary::Add, slot(8), slot(9)),
            binary(Binary::Add, slot(10), base),
            load(slot(11)),
        ];
        caller(ops, 12, Vec::new(), 4)
    }

    #[test]
    fn a_call_through_a_table_gets_the_index() {
        // Row 3, column 5.
        fn value(defs: &BTreeMap<usize, Op>, v: Value) -> u32 {
            match v {
                Value::Literal(_, n) => n as u32,
                Value::Slot(0) => 3,
                Value::Slot(2) => 5,
                Value::Slot(i) => match defs[&i] {
                    Op::Binary(Binary::Mul, x, y) => value(defs, x) * value(defs, y),
                    Op::Binary(Binary::Add, x, y) => value(defs, x) + value(defs, y),
                    op => panic!("{op:?}"),
                },
            }
        }
        let (found, f) = rewritten(through_table(48, 0x46_0008), &table());
        assert_eq!(found, 1);
        let base = BASE + TABLES + 16;
        let stores: BTreeMap<_, _> = (f.body.ops.iter())
            .filter_map(|op| match *op {
                Op::Store {
                    address: Value::Literal(_, at),
                    value,
                } => Some((at as u32 - base, value)),
                _ => None,
            })
            .collect();
        assert_eq!(stores[&1], 5u32.into());
        assert_eq!(stores[&CALL], 0u32.into());
        assert_eq!(value(&defs(&f), stores[&0]), 3 * 12 + 5 + 2);
    }

    #[test]
    fn a_call_between_the_words_of_a_table_or_beside_it_stays() {
        let found = |row, base| rewritten(through_table(row, base), &table()).0;
        assert_eq!(found(6, 0x46_0000), 0);
        assert_eq!(found(48, 0x46_0002), 0);
        assert_eq!(found(48, 0x46_0000 + 4 * 48), 0);
    }

    #[test]
    fn rows_of_the_table_file_are_checked() {
        let row = |text: &str| tables(&format!("header\n{text}\n"));
        let one = row("00460000\t4\t\tstep\t0\tcdecl\t").unwrap();
        assert_eq!(one[0].columns, 1);
        for bad in [
            "00460000\t4\t2\tstep\t0\tcdecl",
            "x\t4\t2\tstep\t0\tcdecl\t",
            "00460000\t0\t2\tstep\t0\tcdecl\t",
            "00460000\t4\t2\tno name\t0\tcdecl\t",
            "00460000\t4\t2\tstep\t12\tcdecl\t",
            "00460000\t4\t2\tstep\t0\tpascal\t",
            "00460000\t4\t2\tstep\t0\tcdecl\tf32",
            "00460000\t4\t2\tstep\t0\tcdecl\t\n00460010\t4\t2\tstop\t0\tcdecl\t",
        ] {
            assert!(row(bad).is_err(), "{bad:?}");
        }
    }
}
