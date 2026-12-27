//! Lower any reducible or irreducible CFG as one loop over its basic blocks.
//! A block starts only where paths meet, so straight code and private arms
//! stay nested. This runs after the structured lowering has refused a
//! function. Every instruction still goes through the ordinary lowering.
use super::super::calls::switch;
use super::*;
use crate::ir::Frame;
use iced_x86::FlowControl;

/// The second field marks a REP comparison resumed after its first element.
/// ECX is known to be nonzero there, unlike a jump to the instruction.
type Head = (u32, bool);
/// The parameters a block reads, then the sources of each value per edge.
type Usage = (u128, Vec<(Head, Vec<u128>)>);

/// Leave room for the block selector and one switch under the IR depth limit.
const MAX_LEVEL: usize = 24;
const MAX_HEADS: usize = 4096;
const CHAIN: usize = 16;
/// Words in the vector state.
const LANES: usize = 4 * VECTORS;
/// Registers, vector lanes, x87 registers and flags.
const ANALYSIS_SLOTS: usize = FLAGS + 5;
const FLOATS: usize = 8 + LANES;
const FLAGS: usize = FLOATS + 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fact {
    /// Still the function's own input.
    Entry,
    /// A fixed displacement from the entry stack pointer.
    Fixed(i32),
    Carried,
}

impl Fact {
    fn meet(self, other: Self) -> Self {
        if self == other { self } else { Self::Carried }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lane {
    Entry,
    Carried,
    Unknown,
}

impl Lane {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            _ => Self::Carried,
        }
    }
}

/// Unresolved indirect calls since entry that could explain a stack deficit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Cleanup {
    Known,
    Site(u32),
    Ambiguous,
}

/// What every known edge into a block agrees on.
#[derive(Clone, Copy, PartialEq)]
struct Facts {
    regs: [Fact; 8],
    lanes: [Lane; LANES],
    flags: [bool; 5],
    fp: x87::Stack,
    direction: Direction,
    volatile: u8,
    cleanup: Cleanup,
    /// Calls that may have discarded each XMM register, and the last call.
    lost: [Loss; 8],
    waiting: u16,
    saved: u8,
    fp_call: u32,
}

/// Slots of the loop parameters. Unused registers get no parameter.
#[derive(Clone)]
struct Layout {
    regs: [Option<usize>; 8],
    lanes: [Option<usize>; LANES],
    flags: [Option<usize>; 5],
    fp: usize,
    fp_count: usize,
    zero: Value,
    selector: usize,
    order: BTreeMap<Head, u32>,
    live: BTreeMap<Head, u128>,
}

pub(super) struct Machine {
    entry: u32,
    heads: BTreeSet<Head>,
    /// Destinations of switches without a range check.
    cases: BTreeSet<u32>,
    /// The block being lowered. Cleared once its first instruction is reached.
    entering: Option<Head>,
    level: usize,
    /// Analysis only. A Continue holds an index into this list.
    edges: Vec<(Head, State)>,
    /// Set while an arm starts inside a REP comparison.
    resumed: bool,
    /// Parameters each block reads, and where its edges forward them.
    reads: BTreeMap<Head, Usage>,
    facts: BTreeMap<Head, Facts>,
    layout: Option<Layout>,
}

fn reads_flags(cx: &Context<'_>, code: &BTreeMap<u32, Instruction>, mut pc: u32) -> bool {
    let mut open = Conditions::BOTH;
    for _ in 0..32 {
        let Some(i) = fetch(cx, code, pc) else {
            return false;
        };
        // With a zero count these leave the incoming flags in place.
        if i.has_rep_prefix() || i.has_repne_prefix() {
            pc = i.next_ip32();
            continue;
        }
        if open.read_by(&i) {
            return true;
        }
        open = open.after(&i);
        if open == Conditions::NONE
            || matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall | FlowControl::Return
            )
        {
            return false;
        }
        pc = if i.is_jmp_short_or_near() && direct_branch(&i) {
            i.near_branch32()
        } else if i.flow_control() == FlowControl::Next {
            i.next_ip32()
        } else {
            return false;
        };
    }
    false
}

fn fetch(cx: &Context<'_>, code: &BTreeMap<u32, Instruction>, pc: u32) -> Option<Instruction> {
    code.get(&pc)
        .copied()
        .or_else(|| switch::decode(cx.image?, pc))
}

/// Merge points that the entry and the cases found so far lead to. The
/// lowering finds the cases of a switch without a range check when it reaches
/// it, and scans again for the merge points behind them.
fn heads(
    entry: u32,
    cases: &BTreeSet<u32>,
    code: &BTreeMap<u32, Instruction>,
    cx: &Context<'_>,
) -> BTreeSet<Head> {
    let mut fuel = cx.profile.analysis.max_expanded_instructions;
    let mut incoming = BTreeMap::from([(entry, 1usize)]);
    let mut work = vec![entry];
    work.extend(cases);
    let mut seen = BTreeSet::new();
    let mut forced = cases.clone();
    for &case in cases {
        *incoming.entry(case).or_default() += 1;
    }
    while let Some(pc) = work.pop() {
        if !seen.insert(pc) || seen.len() > cx.profile.analysis.max_expanded_instructions {
            continue;
        }
        let Some(i) = fetch(cx, code, pc) else {
            continue;
        };
        let mut edge = |to: u32| {
            *incoming.entry(to).or_default() += 1;
            work.push(to);
        };
        if i.has_rep_prefix() && loops::string_op(&i).is_some() {
            forced.insert(pc);
        }
        if cx.profile.analysis.jump_tables
            && i.mnemonic() == M::Cmp
            && let Some(table) = cx.image.and_then(|im| switch::table(im, &i, &mut fuel))
        {
            // The lowering consumes the whole sequence as one dispatch.
            edge(table.guard.near_branch32());
            for case in table.cases {
                edge(case);
                forced.insert(case);
            }
        } else if direct_branch(&i) {
            edge(i.near_branch32());
            if !i.is_jmp_short_or_near() {
                edge(i.next_ip32());
            }
        } else if matches!(
            i.flow_control(),
            FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall
        ) {
            edge(i.next_ip32());
        }
    }
    incoming
        .into_iter()
        .filter(|&(pc, n)| {
            pc == entry
                || forced.contains(&pc)
                // A condition cannot cross a block boundary. Give each
                // predecessor its own copy of a short tail that tests it.
                || (n > 1 && !join::returns(code, pc) && !reads_flags(cx, code, pc))
        })
        .map(|(pc, _)| (pc, false))
        .collect()
}

impl Machine {
    fn arguments(&self, state: &State, head: Head) -> Result<Vec<Value>> {
        let layout = self.layout.as_ref().ok_or("cycle")?;
        let facts = self.facts.get(&head).ok_or("unknown block")?;
        let live = |n: usize| layout.live[&head] & (1 << n) != 0;
        let mut out = Vec::new();
        // A parameter the block ignores still needs a value of its type.
        for (r, slot) in layout.regs.iter().enumerate() {
            if slot.is_some() {
                out.push(match facts.regs[r] {
                    Fact::Carried if live(r) => state.regs[r],
                    _ => 0u32.into(),
                });
            }
        }
        for (n, slot) in layout.lanes.iter().enumerate() {
            if slot.is_some() {
                out.push(match facts.lanes[n] {
                    Lane::Carried if live(8 + n) => {
                        state.xmm[n / 4][n % 4].ok_or("unknown XMM input")?
                    }
                    _ => 0u32.into(),
                });
            }
        }
        let Some(Flags::Bits(bits)) = state.flags.or(Some(Flags::Bits([None; 5]))) else {
            return Err("unknown condition flags");
        };
        for (n, slot) in layout.flags.iter().enumerate() {
            if slot.is_some() {
                out.push(if facts.flags[n] && live(FLAGS + n) {
                    bits[n].ok_or("unknown condition flags")?
                } else {
                    Value::Literal(Type::Bool, 0)
                });
            }
        }
        let fp = state.fp.values();
        if fp.len() != facts.fp.values().len() {
            return Err("live x87 stack at boundary");
        }
        out.extend((0..layout.fp_count).map(|n| fp.get(n).copied().unwrap_or(layout.zero)));
        out.push(
            layout
                .order
                .get(&head)
                .copied()
                .ok_or("unknown block")?
                .into(),
        );
        Ok(out)
    }
}

impl Context<'_> {
    /// Make each switch case its own block, and the code that several of them
    /// lead to.
    pub(super) fn require_cases(&mut self, cases: &[u32], code: &BTreeMap<u32, Instruction>) {
        for &case in cases {
            self.require_block(case);
        }
        let Some(m) = &mut self.machine else {
            return;
        };
        let count = m.cases.len();
        m.cases.extend(cases);
        if m.layout.is_some() || m.cases.len() == count {
            return;
        }
        let (entry, all) = (m.entry, m.cases.clone());
        for (pc, _) in heads(entry, &all, code, self) {
            self.require_block(pc);
        }
    }

    /// Make a switch case, or the code after a deep nest, its own block.
    pub(super) fn require_block(&mut self, pc: u32) {
        if let Some(m) = &mut self.machine
            && m.layout.is_none()
            && m.heads.len() < MAX_HEADS
        {
            m.heads.insert((pc, false));
        }
    }

    /// Called before each instruction. Returns the transfer to another block.
    pub(super) fn block_boundary(
        &mut self,
        b: &mut Builder,
        code: &BTreeMap<u32, Instruction>,
        pc: u32,
        repeated: bool,
    ) -> Result<Option<Exit>> {
        let Some(m) = &mut self.machine else {
            return Ok(None);
        };
        if m.entering.is_some_and(|(at, _)| at == pc) {
            m.entering = None;
            return Ok(None);
        }
        let known = m.heads.contains(&(pc, false));
        if !known {
            let deep = m.level > MAX_LEVEL;
            if !(repeated || deep && !join::returns(code, pc) && !reads_flags(self, code, pc)) {
                return Ok(None);
            }
            self.require_block(pc);
        }
        self.enter_block(b, code, (pc, false)).map(Some)
    }

    pub(super) fn enter_block(
        &mut self,
        b: &mut Builder,
        code: &BTreeMap<u32, Instruction>,
        head: Head,
    ) -> Result<Exit> {
        // The compared values stay in this block. AX holds the whole word.
        b.state.status_ax = None;
        // Pass flags only to a block that tests them before setting them.
        b.state.flags = if !head.1 && reads_flags(self, code, head.0) {
            b.state
                .flags
                .map(|_| Flags::Bits([C::b, C::p, C::e, C::s, C::o].map(|cc| b.condition(cc).ok())))
        } else {
            None
        };
        let m = self.machine.as_mut().ok_or("cycle")?;
        if m.layout.is_some() {
            return m.arguments(&b.state, head).map(Exit::Continue);
        }
        if m.heads.len() >= MAX_HEADS {
            return Err("block limit");
        }
        m.heads.insert(head);
        m.edges.push((head, b.state));
        Ok(Exit::Continue(vec![((m.edges.len() - 1) as u32).into()]))
    }

    pub(super) fn enter_level(&mut self) {
        if let Some(m) = &mut self.machine {
            m.level += 1;
        }
    }

    pub(super) fn leave_level(&mut self) {
        if let Some(m) = &mut self.machine {
            m.level -= 1;
        }
    }

    /// True once per arm when it resumes a comparison instead of starting it.
    pub(super) fn resumes(&mut self) -> bool {
        self.machine
            .as_mut()
            .is_some_and(|m| std::mem::take(&mut m.resumed))
    }
}

/// The parameters one block reads, as a mask over the analysis slots.
struct Reads {
    first: usize,
    mask: u128,
}

impl Reads {
    fn value(&mut self, v: Value) {
        if let Value::Slot(n) = v
            && let Some(bit) = n.checked_sub(self.first)
            && bit < ANALYSIS_SLOTS
        {
            self.mask |= 1 << bit;
        }
    }

    // A dead result still counts. Extra demand only costs an argument.
    fn block(&mut self, block: &Block) {
        for &op in &block.ops {
            match op {
                Op::Unary(_, a) | Op::Cast(_, a, _) => self.value(a),
                Op::Load { address, .. } => self.value(address),
                Op::CheckTarget { actual, .. } => self.value(actual),
                Op::StoreFence => {}
                Op::Intrinsic(_, operands) => operands.into_iter().for_each(|v| self.value(v)),
                Op::Binary(_, a, b)
                | Op::Store {
                    address: a,
                    value: b,
                }
                | Op::CheckFrame {
                    actual: a,
                    expected: b,
                } => [a, b].into_iter().for_each(|v| self.value(v)),
                Op::Select {
                    condition: a,
                    yes: b,
                    no: c,
                }
                | Op::Divide {
                    high: a,
                    low: b,
                    divisor: c,
                    ..
                } => [a, b, c].into_iter().for_each(|v| self.value(v)),
                Op::Wide { address, store, .. } => {
                    self.value(address);
                    store.into_iter().for_each(|v| self.value(v));
                }
            }
        }
        match &block.exit {
            Exit::Branch { condition, yes, no } => {
                self.value(*condition);
                self.block(yes);
                self.block(no);
            }
            Exit::Join {
                condition,
                yes,
                no,
                next,
            } => {
                self.value(*condition);
                [yes, no, next].into_iter().for_each(|b| self.block(b));
            }
            Exit::Loop { initial, body } => {
                initial.iter().for_each(|&v| self.value(v));
                self.block(body);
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
                self.value(*target);
                arguments.iter().for_each(|&v| self.value(v));
                self.block(next);
            }
            Exit::TailCall {
                target,
                arguments,
                pointer,
            } => {
                self.value(*target);
                arguments.iter().chain(pointer).for_each(|&v| self.value(v));
            }
            Exit::Yield(values) | Exit::Continue(values) => {
                values.iter().for_each(|&v| self.value(v))
            }
            Exit::Return(value) => self.value(*value),
            Exit::ReturnWithStack { value, pointer } => {
                self.value(*value);
                self.value(*pointer);
            }
            Exit::ReturnMany { values, pointer } => {
                values.iter().chain(pointer).for_each(|&v| self.value(v))
            }
        }
    }
}

/// Values in analysis slot order, matching [ANALYSIS_SLOTS].
fn outgoing(state: &State) -> Vec<Option<Value>> {
    let fp = state.fp.values();
    let flags = match state.flags {
        Some(Flags::Bits(bits)) => bits,
        _ => [None; 5],
    };
    (state.regs.iter().map(|&v| Some(v)))
        .chain(state.xmm.iter().flatten().copied())
        .chain((0..8).map(|n| fp.get(n).copied()))
        .chain(flags)
        .collect()
}

/// Drop parameters that no path from a block reads.
fn live(reads: &BTreeMap<Head, Usage>) -> BTreeMap<Head, u128> {
    let mut live: BTreeMap<_, _> = reads.iter().map(|(&head, r)| (head, r.0)).collect();
    loop {
        let mut changed = false;
        for (head, (_, edges)) in reads.iter().rev() {
            let mut mask = live[head];
            for (to, sources) in edges {
                let wanted = live.get(to).copied().unwrap_or(u128::MAX);
                for (n, source) in sources.iter().enumerate() {
                    if wanted & (1 << n) != 0 {
                        mask |= source;
                    }
                }
            }
            changed |= live.insert(*head, mask) != Some(mask);
        }
        if !changed {
            return live;
        }
    }
}

/// Offsets and provenance of the slots visible at one point of an arm.
#[derive(Clone)]
struct Scope {
    frame: Frame,
    /// The slot each value was displaced from, or the slot itself.
    roots: Vec<usize>,
    cleanup: Cleanup,
}

impl Scope {
    fn push(&mut self, op: Op) {
        if !op.produces_value() {
            return;
        }
        let root = match op {
            Op::Binary(B::Add | B::Sub, Value::Slot(a), Value::Literal(..))
            | Op::Binary(B::Add, Value::Literal(..), Value::Slot(a)) => self.roots[a],
            _ => self.roots.len(),
        };
        self.frame.push(op);
        self.roots.push(root);
    }

    fn unknown(&mut self, count: usize) {
        for _ in 0..count {
            self.frame.push_unknown();
            self.roots.push(self.roots.len());
        }
    }
}

/// Raised when an arm proves the cleanup of an indirect call.
/// The caller records it and repeats the whole lift with that contract.
const RETRY: &str = "cannot establish entry stack pointer at return";

struct Analysis<'a> {
    base: State,
    code: &'a BTreeMap<u32, Instruction>,
    scope: Scope,
    inputs: usize,
    types_end: usize,
}

type Edge = (Head, Facts);

impl Analysis<'_> {
    /// Bind a block's incoming state to the parameters in `slots`.
    fn enter(&self, facts: &Facts, slots: &Layout, next: usize) -> Builder {
        // Without a slot no path reads the value.
        let bound = |slot: Option<usize>, ty| slot.map_or(Value::Literal(ty, 0), Value::Slot);
        let mut state = self.base;
        state.next = next;
        state.flags = facts.flags.contains(&true).then(|| {
            Flags::Bits(std::array::from_fn(|n| {
                facts.flags[n].then(|| bound(slots.flags[n], Type::Bool))
            }))
        });
        state.status_ax = None;
        state.direction = facts.direction;
        state.volatile = facts.volatile;
        state.lost = facts.lost;
        state.waiting = facts.waiting;
        state.saved = facts.saved;
        state.fp_call = facts.fp_call;
        state.fp = facts.fp.carried(slots.fp);
        let mut b = Builder { state, ops: vec![] };
        for (r, fact) in facts.regs.iter().enumerate() {
            b.state.regs[r] = match *fact {
                Fact::Entry => self.base.regs[r],
                Fact::Fixed(0) => Value::Slot(4),
                Fact::Fixed(n) if n < 0 => b.bin(B::Sub, Value::Slot(4), n.unsigned_abs().into()),
                Fact::Fixed(n) => b.bin(B::Add, Value::Slot(4), (n as u32).into()),
                Fact::Carried => bound(slots.regs[r], Type::U32),
            };
        }
        for (n, lane) in facts.lanes.iter().enumerate() {
            b.state.xmm[n / 4][n % 4] = match lane {
                Lane::Entry => self.base.xmm[n / 4][n % 4],
                Lane::Carried => Some(bound(slots.lanes[n], Type::U32)),
                Lane::Unknown => None,
            };
        }
        b
    }

    fn arm(
        &self,
        head: Head,
        facts: &Facts,
        slots: &Layout,
        next: usize,
        cx: &mut Context<'_>,
    ) -> Result<Block> {
        self.run(head, self.enter(facts, slots, next), cx)
    }

    fn run(&self, head: Head, b: Builder, cx: &mut Context<'_>) -> Result<Block> {
        let m = cx.machine.as_mut().unwrap();
        m.entering = Some(head);
        m.resumed = head.1;
        m.level = 0;
        cx.budget = cx.profile.analysis.max_expanded_instructions;
        cx.in_case = true;
        let mut body = b.state.block(self.code, head.0, BTreeSet::new(), 0, cx)?;
        body.ops.splice(0..0, b.ops);
        Ok(body)
    }

    /// Lower one block by itself and summarise the state on each edge out.
    fn edges(&self, head: Head, cx: &mut Context<'_>) -> Result<Vec<Edge>> {
        let first = self.types_end;
        let slots = Layout {
            regs: std::array::from_fn(|r| Some(first + r)),
            lanes: std::array::from_fn(|n| Some(first + 8 + n)),
            flags: std::array::from_fn(|n| Some(first + FLAGS + n)),
            fp: first + FLOATS,
            fp_count: 8,
            zero: 0u32.into(),
            selector: 0,
            order: BTreeMap::new(),
            live: BTreeMap::from([(head, u128::MAX)]),
        };
        let m = cx.machine.as_mut().unwrap();
        m.edges.clear();
        let facts = m.facts[&head];
        let body = self.arm(head, &facts, &slots, first + ANALYSIS_SLOTS, cx)?;
        let mut reads = Reads { first, mask: 0 };
        reads.block(&body);
        let mut scope = self.scope.clone();
        scope.unknown(ANALYSIS_SLOTS);
        scope.cleanup = facts.cleanup;
        let mut out = Vec::new();
        self.walk(&body, scope, cx, &mut out)?;
        let m = cx.machine.as_mut().unwrap();
        let mut forwards = Vec::new();
        for (to, state) in &m.edges {
            let sources = outgoing(state).into_iter().map(|v| {
                let mut source = Reads { first, mask: 0 };
                v.into_iter().for_each(|v| source.value(v));
                source.mask
            });
            forwards.push((*to, sources.collect()));
        }
        m.reads.insert(head, (reads.mask, forwards));
        Ok(out)
    }

    fn walk(
        &self,
        block: &Block,
        mut scope: Scope,
        cx: &mut Context<'_>,
        out: &mut Vec<Edge>,
    ) -> Result<()> {
        for &op in &block.ops {
            scope.push(op);
        }
        scope.unknown(block.exit.child_slots());
        match &block.exit {
            Exit::Continue(values) => {
                let [Value::Literal(_, id)] = values.as_slice() else {
                    return Err("cycle");
                };
                let (head, state) = cx.machine.as_ref().unwrap().edges[*id as usize];
                out.push((head, self.summary(&state, &scope)));
                Ok(())
            }
            Exit::Branch { yes, no, .. } => {
                self.walk(yes, scope.clone(), cx, out)?;
                self.walk(no, scope, cx, out)
            }
            Exit::CallMany {
                arguments, next, ..
            } => {
                if (arguments.len() == 12 || crate::ir::state_arity(arguments.len()))
                    && let Value::Literal(_, pc) = &arguments[11]
                    && unresolved(cx, *pc as u32)
                {
                    scope.cleanup = match scope.cleanup {
                        Cleanup::Known => Cleanup::Site(*pc as u32),
                        _ => Cleanup::Ambiguous,
                    };
                }
                self.walk(next, scope, cx, out)
            }
            Exit::Call { next, .. } | Exit::Join { next, .. } => self.walk(next, scope, cx, out),
            Exit::ReturnWithStack { pointer, .. }
            | Exit::ReturnMany {
                pointer: Some(pointer),
                ..
            } => self.returned(*pointer, &scope, cx),
            // Control stays here for ever.
            Exit::Loop { initial, .. } if initial.is_empty() => Ok(()),
            _ => Err("cycle"),
        }
    }

    /// A return must use the entry stack pointer, or a value whose equality
    /// with it can only be checked when it runs.
    fn returned(&self, pointer: Value, scope: &Scope, cx: &mut Context<'_>) -> Result<()> {
        if cx.explicit_stack {
            return Ok(());
        }
        match scope.frame.offset(pointer) {
            Some(0) => Ok(()),
            Some(n) => {
                propose(cx, scope.cleanup, n.checked_neg());
                Err(RETRY)
            }
            // ESP loaded from a caller's register belongs to another frame.
            // A check there would fail on every call.
            None => match pointer {
                Value::Slot(n) if scope.roots[n] >= self.inputs => Ok(()),
                _ => Err(RETRY),
            },
        }
    }

    fn summary(&self, state: &State, scope: &Scope) -> Facts {
        Facts {
            regs: std::array::from_fn(|r| {
                let value = state.regs[r];
                if let Some(n) = scope.frame.offset(value) {
                    Fact::Fixed(n)
                } else if value == self.base.regs[r] {
                    Fact::Entry
                } else {
                    Fact::Carried
                }
            }),
            lanes: std::array::from_fn(|n| match state.xmm[n / 4][n % 4] {
                None => Lane::Unknown,
                value if value == self.base.xmm[n / 4][n % 4] => Lane::Entry,
                Some(_) => Lane::Carried,
            }),
            flags: match state.flags {
                Some(Flags::Bits(bits)) => bits.map(|bit| bit.is_some()),
                _ => [false; 5],
            },
            fp: state.fp.carried(0),
            direction: state.direction,
            volatile: state.volatile,
            cleanup: scope.cleanup,
            lost: state.lost,
            waiting: state.waiting,
            saved: state.saved,
            fp_call: state.fp_call,
        }
    }
}

/// An indirect call whose zero cleanup is an assumption, not a contract.
fn unresolved(cx: &Context<'_>, pc: u32) -> bool {
    cx.indirect_sites.get(&pc) == Some(&0) && !cx.host_sites.is_some_and(|m| m.contains_key(&pc))
}

/// The next instruction discards the arguments, so the callee did not.
fn caller_cleans(cx: &Context<'_>, pc: u32) -> bool {
    let next = |pc| switch::decode(cx.image?, pc);
    next(pc)
        .and_then(|call| next(call.next_ip32()))
        .is_some_and(|i| i.mnemonic() == M::Add && i.op0_register() == Register::ESP)
}

/// A nonvolatile register pushed with its entry value is a save, not an
/// argument. The return equations still have to confirm the split.
pub(super) fn saves_register(i: &Instruction, state: &State) -> bool {
    i.code() == Code::Push_r32
        && index(i.op0_register())
            .is_ok_and(|r| matches!(r, 3 | 5 | 6 | 7) && state.regs[r] == Value::Slot(r))
}

/// Explain a stack deficit by one call, or failing that by the arguments
/// pushed for each. The next lift checks every edge and return again.
fn propose(cx: &mut Context<'_>, cleanup: Cleanup, deficit: Option<i32>) -> bool {
    if !cx.site_cleanups.is_empty() {
        return true;
    }
    if let Cleanup::Site(pc) = cleanup
        && let Some(bytes) = deficit.and_then(|n| u16::try_from(n).ok())
        && bytes != 0
    {
        cx.site_cleanups.insert(pc, bytes);
        return true;
    }
    if cleanup == Cleanup::Known {
        return false;
    }
    let groups: Vec<_> = (cx.indirect_sites.keys())
        .filter(|&&pc| unresolved(cx, pc) && !caller_cleans(cx, pc))
        .map(|&pc| (pc, grouped(cx, pc)))
        .collect();
    if cx.regroup && groups.iter().any(|(_, n)| n.is_none()) {
        // One unknown group leaves the others a guess.
        return false;
    }
    let sites = (groups.into_iter()).filter_map(|(pc, n)| Some((pc, n.filter(|&n| n != 0)?)));
    cx.site_cleanups.extend(sites);
    !cx.site_cleanups.is_empty()
}

/// Bytes of arguments at a call, if every path to it agrees.
fn grouped(cx: &Context<'_>, pc: u32) -> Option<u16> {
    if !cx.regroup {
        return cx.pushed.get(&pc).copied().filter(|&n| n != u16::MAX);
    }
    let n = cx.carried.get(&pc).copied().filter(|&n| n != u16::MAX)?;
    if n == 0 {
        // Arguments can also have been pushed long before. An empty group is
        // plausible for a method call, which passes its object in ECX, and
        // for a direct call, but not for a bare function pointer.
        let call = switch::decode(cx.image?, pc)?;
        let method = call.op0_kind() == OpKind::Memory && call.memory_base() != Register::None;
        return (method || call.code() == Code::Call_rel32_32).then_some(0);
    }
    if discards(cx, pc, n) {
        return Some(0);
    }
    n.checked_sub(cx.owed.get(&pc).copied().unwrap_or(0))
}

/// The caller removes exactly these arguments a few instructions after the
/// call, perhaps together
/// with those of the next direct calls. Directly before a return it would be
/// the end of the frame instead.
fn discards(cx: &Context<'_>, pc: u32, bytes: u16) -> bool {
    let next = |at| switch::decode(cx.image?, at);
    let Some(call) = next(pc) else { return false };
    let mut at = call.next_ip32();
    let mut waiting = u32::from(bytes);
    for _ in 0..12 {
        let Some(i) = next(at) else { return false };
        at = i.next_ip32();
        if i.mnemonic() == M::Add && i.op0_register() == Register::ESP {
            return i.op1_kind() != OpKind::Register
                && i.immediate(1) == u64::from(waiting)
                && next(at).is_some_and(|i| {
                    i.mnemonic() != M::Pop && i.flow_control() != FlowControl::Return
                });
        }
        if i.code() == Code::Call_rel32_32 {
            let left = (cx.known_cleanup(i.ip32(), i.near_branch32()))
                .and_then(|n| waiting.checked_sub(n.into()));
            let Some(left) = left else { return false };
            waiting = left;
        } else if i.flow_control() != FlowControl::Next {
            return false;
        } else if i.mnemonic() == M::Push && i.stack_pointer_increment() == -4 {
            waiting += 4;
        } else if i.stack_pointer_increment() != 0 {
            return false;
        }
    }
    false
}

impl Facts {
    /// Returns whether an edge weakened what was known about the block.
    fn meet(&mut self, other: &Self, cx: &mut Context<'_>) -> Result<bool> {
        let before = *self;
        if let (Fact::Fixed(a), Fact::Fixed(b)) = (self.regs[4], other.regs[4])
            && a != b
        {
            let (site, deficit) = match (self.cleanup, other.cleanup) {
                (Cleanup::Known, site) => (site, a.checked_sub(b)),
                (site, Cleanup::Known) => (site, b.checked_sub(a)),
                _ => (Cleanup::Ambiguous, None),
            };
            // Never hide a missing contract behind a runtime stack check.
            if propose(cx, site, deficit) || site != Cleanup::Known {
                return Err(RETRY);
            }
        }
        for (a, &b) in self.regs.iter_mut().zip(&other.regs) {
            *a = a.meet(b);
        }
        // Any one of the calls that lost a value will do. The next lift checks
        // every path.
        let gone = |f: &Self, r: usize| f.lanes[4 * r..][..4].contains(&Lane::Unknown);
        for r in 0..8 {
            self.lost[r] = match (gone(self, r), gone(other, r)) {
                (true, false) => self.lost[r],
                (false, true) => other.lost[r],
                _ => self.lost[r].max(other.lost[r]),
            };
        }
        for (a, &b) in self.lanes.iter_mut().zip(&other.lanes) {
            *a = a.meet(b);
        }
        for (a, b) in self.flags.iter_mut().zip(other.flags) {
            *a &= b;
        }
        self.fp = self.fp.meet(other.fp)?;
        if self.direction != other.direction {
            self.direction = Direction::Unknown;
        }
        self.volatile |= other.volatile;
        self.fp_call = self.fp_call.max(other.fp_call);
        if self.waiting != other.waiting {
            self.waiting = u16::MAX;
        }
        self.saved &= other.saved;
        if self.cleanup != other.cleanup {
            self.cleanup = Cleanup::Ambiguous;
        }
        Ok(*self != before)
    }
}

/// A balanced tree over equality chains. A chain becomes a Rust match.
fn select(
    state: State,
    selector: Value,
    range: std::ops::Range<usize>,
    lower: &mut impl FnMut(usize, usize) -> Result<Block>,
) -> Result<Block> {
    let mut b = Builder { state, ops: vec![] };
    if range.len() == 1 {
        return lower(range.start, state.next);
    }
    let chain = range.len() <= CHAIN;
    let mid = if chain {
        range.start + 1
    } else {
        range.start + range.len() / 2
    };
    let condition = if chain {
        b.bin(B::Eq, selector, (range.start as u32).into())
    } else {
        b.bin(B::Ult, selector, (mid as u32).into())
    };
    let yes = select(b.state, selector, range.start..mid, lower)?;
    let no = select(b.state, selector, mid..range.end, lower)?;
    Ok(Block {
        ops: b.ops,
        exit: Exit::Branch {
            condition,
            yes: Box::new(yes),
            no: Box::new(no),
        },
    })
}

/// Where the offset depends on a call or a reload, compare the actual stack
/// pointer with the entry pointer before returning.
fn check_returns(block: &mut Block, mut frame: Frame) {
    for &op in &block.ops {
        if op.produces_value() {
            frame.push(op);
        }
    }
    for _ in 0..block.exit.child_slots() {
        frame.push_unknown();
    }
    match &mut block.exit {
        Exit::Branch { yes, no, .. } => {
            check_returns(yes, frame.clone());
            check_returns(no, frame);
        }
        Exit::Loop { body: next, .. }
        | Exit::Call { next, .. }
        | Exit::CallMany { next, .. }
        | Exit::Join { next, .. } => check_returns(next, frame),
        Exit::ReturnWithStack { pointer, .. }
        | Exit::ReturnMany {
            pointer: Some(pointer),
            ..
        } if frame.offset(*pointer).is_none() => block.ops.push(Op::CheckFrame {
            actual: *pointer,
            expected: Value::Slot(4),
        }),
        _ => {}
    }
}

/// Append ESP after the RET to every result tuple.
fn return_stack(block: &mut Block, mut next: usize, pop: u32) {
    next += block.ops.iter().filter(|op| op.produces_value()).count();
    next += block.exit.child_slots();
    let (mut values, pointer) = match &mut block.exit {
        Exit::Branch { yes, no, .. } => {
            return_stack(yes, next, pop);
            return return_stack(no, next, pop);
        }
        Exit::Loop { body: child, .. }
        | Exit::Call { next: child, .. }
        | Exit::CallMany { next: child, .. }
        | Exit::Join { next: child, .. } => return return_stack(child, next, pop),
        Exit::ReturnWithStack { value, pointer } => (vec![*value], *pointer),
        Exit::ReturnMany {
            values,
            pointer: Some(pointer),
        } => (std::mem::take(values), *pointer),
        _ => return,
    };
    block.ops.push(Op::Binary(B::Add, pointer, pop.into()));
    values.push(Value::Slot(next));
    block.exit = Exit::ReturnMany {
        values,
        pointer: None,
    };
}

/// `ops` are already emitted before the first block, in `state`'s numbering.
pub(super) fn lower(
    state: State,
    ops: Vec<Op>,
    inputs: &[Type],
    entry: u32,
    code: &BTreeMap<u32, Instruction>,
    cx: &mut Context<'_>,
) -> Result<Block> {
    let mut pre = Builder { state, ops };
    if cx.explicit_stack {
        let word = Value::Slot(inputs.len() - 1);
        let bits = [0x1u32, 0x4, 0x40, 0x80, 0x800].map(|mask| {
            let bit = pre.bin(B::And, word, mask.into());
            Some(pre.bin(B::Ne, bit, 0u32.into()))
        });
        pre.state.flags = reads_flags(cx, code, entry).then_some(Flags::Bits(bits));
    }
    let zero = pre.emit(Op::Unary(Unary::F32ToF80, Value::Literal(Type::U32, 0)));
    let mut scope = Scope {
        frame: Frame::new(super::super::STACK, inputs)?,
        roots: (0..inputs.len()).collect(),
        cleanup: Cleanup::Known,
    };
    for &op in &pre.ops {
        scope.push(op);
    }
    let analysis = Analysis {
        base: pre.state,
        code,
        inputs: inputs.len(),
        types_end: pre.state.next,
        scope,
    };
    let start = (entry, false);
    let first = analysis.summary(&pre.state, &analysis.scope);
    let known = heads(entry, &BTreeSet::new(), code, cx);
    cx.machine = Some(Machine {
        entry,
        heads: known,
        cases: BTreeSet::new(),
        entering: None,
        level: 0,
        edges: Vec::new(),
        resumed: false,
        reads: BTreeMap::new(),
        facts: BTreeMap::from([(start, first)]),
        layout: None,
    });

    // Assume the strongest state and weaken it along each edge. A final
    // pass over every block must change nothing, including the block set.
    let mut queue = BTreeSet::from([start]);
    let mut confirming = false;
    let mut count = 0;
    let mut straight = true;
    let mut after = BTreeMap::<Head, Vec<Head>>::new();
    loop {
        let Some(head) = queue.pop_first() else {
            let m = cx.machine.as_mut().unwrap();
            if confirming && m.heads.len() == count {
                // Early assumptions can enter a block that no final edge does.
                let mut reached = BTreeSet::from([start]);
                let mut work = vec![start];
                while let Some(head) = work.pop() {
                    work.extend(after[&head].iter().filter(|&&to| reached.insert(to)));
                }
                if reached.len() == m.facts.len() {
                    break;
                }
                m.facts.retain(|head, _| reached.contains(head));
                m.reads.retain(|head, _| reached.contains(head));
            }
            confirming = true;
            count = m.heads.len();
            queue.extend(m.facts.keys());
            // Only the final block set decides how arguments were grouped.
            cx.pushed.clear();
            cx.push_starts.clear();
            cx.carried.clear();
            cx.owed.clear();
            continue;
        };
        let edges = analysis.edges(head, cx)?;
        after.insert(head, edges.iter().map(|edge| edge.0).collect());
        for (to, facts) in edges {
            straight = false;
            let mut old = cx.machine.as_ref().unwrap().facts.get(&to).copied();
            let changed = match &mut old {
                Some(old) => old.meet(&facts, cx)?,
                None => {
                    old = Some(facts);
                    true
                }
            };
            if changed {
                cx.machine.as_mut().unwrap().facts.insert(to, old.unwrap());
                queue.insert(to);
                confirming = false;
            }
        }
    }

    if cx.explicit_stack {
        // Nothing checks the final ESP here, so each contract needs its own
        // evidence. WordHost still rejects a call that breaks it.
        let mut found = Vec::new();
        for &pc in cx.indirect_sites.keys() {
            if !unresolved(cx, pc) || caller_cleans(cx, pc) {
                continue;
            }
            match grouped(cx, pc) {
                Some(0) => {}
                Some(n) => found.push((pc, n)),
                None => return Err("ambiguous indirect cleanup"),
            }
        }
        if !found.is_empty() {
            cx.site_cleanups.extend(found);
            return Err(RETRY);
        }
    }

    // Lower again with only the parameters some block needs.
    let m = cx.machine.as_mut().unwrap();
    let mut next = pre.state.next;
    let mut slot = |used: bool| {
        used.then(|| {
            next += 1;
            next - 1
        })
    };
    let facts = m.facts.clone();
    let live = live(&m.reads);
    let wanted = |n: usize, test: &dyn Fn(&Facts) -> bool| {
        (facts.iter()).any(|(head, f)| live[head] & (1 << n) != 0 && test(f))
    };
    let regs = std::array::from_fn(|r| slot(wanted(r, &|f| f.regs[r] == Fact::Carried)));
    let lanes = std::array::from_fn(|n| slot(wanted(8 + n, &|f| f.lanes[n] == Lane::Carried)));
    let flags = std::array::from_fn(|n| slot(wanted(FLAGS + n, &|f| f.flags[n])));
    let fp_count = facts
        .values()
        .map(|f| f.fp.values().len())
        .max()
        .unwrap_or(0);
    let layout = Layout {
        regs,
        lanes,
        flags,
        fp: next,
        fp_count,
        zero,
        selector: next + fp_count,
        order: facts.keys().copied().zip(0..).collect(),
        live: live.clone(),
    };
    m.layout = Some(layout.clone());
    let initial = m.arguments(&pre.state, start)?;
    cx.abi.changed = [false; 7];
    cx.abi.volatile = 0;
    cx.abi.cleanup = None;
    cx.saw_return = false;
    cx.indirect_sites.clear();
    cx.pushed.clear();
    cx.push_starts.clear();
    let mut state = pre.state;
    state.next = layout.selector + 1;
    let order: Vec<_> = facts.into_iter().collect();
    let mut out = if straight {
        // Nothing jumps back or joins. No loop is needed.
        let state = pre.state;
        let body = analysis.run(start, Builder { state, ops: vec![] }, cx)?;
        pre.ops.extend(body.ops);
        Block {
            ops: pre.ops,
            exit: body.exit,
        }
    } else {
        let body = select(
            state,
            Value::Slot(layout.selector),
            0..order.len(),
            &mut |n, next| {
                let (head, facts) = &order[n];
                analysis.arm(*head, facts, &layout, next, cx)
            },
        )?;
        Block {
            ops: pre.ops,
            exit: Exit::Loop {
                initial,
                body: Box::new(body),
            },
        }
    };
    cx.machine = None;
    if cx.explicit_stack {
        let bytes = cx
            .abi
            .cleanup
            .or((!cx.saw_return).then_some(0))
            .ok_or("inconsistent callee cleanup")?;
        return_stack(&mut out, inputs.len(), 4 + u32::from(bytes));
    } else {
        check_returns(&mut out, Frame::new(super::super::STACK, inputs)?);
    }
    Ok(out)
}

impl Builder {
    pub(super) fn bits_condition(&mut self, bits: [Option<Value>; 5], cc: C) -> Result<Value> {
        let [cf, pf, zf, sf, of] = bits.map(|bit| bit.ok_or("unknown condition flags"));
        let test = match cc {
            C::b | C::ae => cf?,
            C::p | C::np => pf?,
            C::e | C::ne => zf?,
            C::s | C::ns => sf?,
            C::o | C::no => of?,
            C::be | C::a => self.bin(B::Or, cf?, zf?),
            C::l | C::ge => self.bin(B::Xor, sf?, of?),
            C::le | C::g => {
                let less = self.bin(B::Xor, sf?, of?);
                self.bin(B::Or, less, zf?)
            }
            _ => return Err("unsupported condition"),
        };
        Ok(
            if matches!(
                cc,
                C::ae | C::np | C::ne | C::ns | C::no | C::a | C::ge | C::g
            ) {
                self.emit(Op::Unary(Unary::Not, test))
            } else {
                test
            },
        )
    }
}
