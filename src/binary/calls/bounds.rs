//! Prove the destinations of an indexed jump when the range check is not next
//! to it. Follow every path from the function entry and keep the finite set of
//! values each register can hold. Anything not modelled is unknown, and an
//! unknown index proves nothing.
use super::super::{image::Image, lift};
use super::switch::{decode, plain};
use iced_x86::{
    Code, ConditionCode, FlowControl, Instruction, InstructionInfoFactory, Mnemonic, OpAccess,
    OpKind, Register,
};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Most values one register can hold before it counts as unknown.
const VALUES: usize = 1024;
/// Most instructions one proof can visit, counting repeats.
const STEPS: usize = 1 << 16;
/// Changes at one address before its unstable registers become unknown.
const WIDEN: usize = 32;

fn mask(bits: u32) -> u32 {
    u32::MAX >> (32 - bits)
}

/// The low `bits` bits of a register are one of `values`. Higher bits are
/// unknown.
#[derive(Clone, PartialEq)]
struct Fact {
    bits: u32,
    values: Rc<[u32]>,
}

impl Fact {
    fn new(bits: u32, values: impl IntoIterator<Item = u32>) -> Option<Self> {
        let mut set = BTreeSet::new();
        for value in values {
            set.insert(value & mask(bits));
            if set.len() > VALUES {
                return None;
            }
        }
        Some(Self {
            bits,
            values: set.into_iter().collect(),
        })
    }

    fn any_byte() -> Option<Self> {
        Self::new(32, 0..=255)
    }

    fn map(&self, bits: u32, f: impl Fn(u32) -> u32) -> Option<Self> {
        Self::new(bits, self.values.iter().map(|&v| f(v)))
    }
}

/// The last comparison of the low `bits` bits of `reg` with a constant.
#[derive(Clone, Copy, PartialEq)]
struct Compared {
    reg: usize,
    bits: u32,
    with: u32,
}

impl Compared {
    /// Whether `x` takes a branch on this condition. None for conditions that
    /// say nothing useful about an unsigned range.
    fn holds(self, cc: ConditionCode, x: u32) -> Option<bool> {
        Some(match cc {
            ConditionCode::b => x < self.with,
            ConditionCode::ae => x >= self.with,
            ConditionCode::be => x <= self.with,
            ConditionCode::a => x > self.with,
            ConditionCode::e => x == self.with,
            ConditionCode::ne => x != self.with,
            _ => return None,
        })
    }

    /// Every value that satisfies the edge, if there are few enough.
    fn candidates(self, cc: ConditionCode, taken: bool) -> Option<Vec<u32>> {
        let (low, high) = match (cc, taken) {
            (ConditionCode::e, true) | (ConditionCode::ne, false) => (self.with, self.with),
            (ConditionCode::be, true) | (ConditionCode::a, false) => (0, self.with),
            (ConditionCode::b, true) | (ConditionCode::ae, false) => {
                let Some(high) = self.with.checked_sub(1) else {
                    return Some(vec![]);
                };
                (0, high)
            }
            _ if self.bits == 8 => (0, 255),
            _ => return None,
        };
        (((high - low) as usize) < VALUES).then(|| {
            (low..=high)
                .filter(|&x| self.holds(cc, x) == Some(taken))
                .collect()
        })
    }
}

#[derive(Clone, Default, PartialEq)]
struct State {
    regs: [Option<Fact>; 8],
    /// The register equals the zero-extended low bits of another one.
    copies: [Option<(usize, u32)>; 8],
    compared: Option<Compared>,
}

/// Register number and width. High-byte registers are not modelled.
fn register(r: Register) -> Option<(usize, u32)> {
    let bits = match r {
        Register::AL | Register::CL | Register::DL | Register::BL => 8,
        _ if r.is_gpr16() => 16,
        _ if r.is_gpr32() => 32,
        _ => return None,
    };
    Some((lift::index(r).ok()?, bits))
}

/// File bytes that the program cannot write.
fn constant(image: &Image<'_>, address: u32, size: u32) -> Option<u32> {
    let s = image.section(address)?;
    if s.writable {
        return None;
    }
    let start = (address - s.base) as usize;
    let bytes = s.bytes.get(start..start.checked_add(size as usize)?)?;
    Some(
        bytes
            .iter()
            .rev()
            .fold(0, |word, &b| word << 8 | u32::from(b)),
    )
}

impl State {
    /// The low bits of a register as a whole word.
    fn low(&self, reg: usize, bits: u32) -> Option<Fact> {
        match &self.regs[reg] {
            Some(f) if f.bits >= bits => f.map(32, |v| v & mask(bits)),
            _ if bits == 8 => Fact::any_byte(),
            _ => None,
        }
    }

    /// Every value of an address with one register in it.
    fn address(&self, i: &Instruction) -> Option<Fact> {
        let scale = i.memory_index_scale();
        let (reg, scale) = match (i.memory_base(), i.memory_index()) {
            (Register::None, index) => (index, scale),
            (base, Register::None) => (base, 1),
            (base, index) if base == index => (base, scale + 1),
            _ => return None,
        };
        let (reg, 32) = register(reg)? else {
            return None;
        };
        let f = self.regs[reg].as_ref().filter(|f| f.bits == 32)?;
        let offset = i.memory_displacement32();
        f.map(32, |v| v.wrapping_mul(scale).wrapping_add(offset))
    }

    /// Load a byte or word, zero extended.
    fn load(&self, image: &Image<'_>, i: &Instruction, bits: u32) -> Option<Fact> {
        let known = || {
            let at = self.address(i)?;
            let words: Option<Vec<_>> = (at.values.iter())
                .map(|&a| constant(image, a, bits / 8))
                .collect();
            Fact::new(32, words?)
        };
        known().or_else(|| if bits == 8 { Fact::any_byte() } else { None })
    }

    /// The narrow source of a MOV or MOVZX, zero extended.
    fn narrow(&self, image: &Image<'_>, i: &Instruction) -> Option<(Fact, u32)> {
        let (bits, fact) = match i.op1_kind() {
            OpKind::Memory => {
                let bits = i.memory_size().size() as u32 * 8;
                (bits, self.load(image, i, bits))
            }
            OpKind::Register => {
                let bits = i.op1_register().size() as u32 * 8;
                let fact = match register(i.op1_register()) {
                    Some((reg, bits)) => self.low(reg, bits),
                    None if bits == 8 => Fact::any_byte(),
                    None => None,
                };
                (bits, fact)
            }
            _ => {
                let value = i.try_immediate(1).ok()? as u32;
                (8, Fact::new(32, [value & 0xff]))
            }
        };
        Some((fact?, bits))
    }

    /// Replace the low byte of a register.
    fn insert(&self, reg: usize, byte: &Fact) -> Option<Fact> {
        let Some(old) = &self.regs[reg] else {
            return Some(Fact {
                bits: 8,
                values: byte.values.clone(),
            });
        };
        let high: BTreeSet<_> = old.values.iter().map(|v| v & !0xff).collect();
        Fact::new(
            old.bits,
            (high.iter()).flat_map(|h| byte.values.iter().map(move |b| h | b)),
        )
    }

    /// The new value of the register that this instruction writes.
    fn value(&self, image: &Image<'_>, i: &Instruction, (reg, bits): (usize, u32)) -> Option<Fact> {
        let immediate = || Some(i.try_immediate(1).ok()? as u32);
        let source = (i.op_count() > 1 && i.op1_kind() == OpKind::Register)
            .then(|| i.op1_register())
            .and_then(register);
        if bits == 8 {
            let byte = match i.mnemonic() {
                Mnemonic::Mov => self.narrow(image, i)?.0,
                Mnemonic::And => {
                    let n = immediate()?;
                    self.low(reg, 8)?.map(32, |v| v & n)?
                }
                _ => return None,
            };
            return self.insert(reg, &byte);
        }
        if bits != 32 {
            return None;
        }
        let old = self.regs[reg].as_ref();
        let add = |n: u32| old?.map(old?.bits, |v| v.wrapping_add(n));
        match i.mnemonic() {
            Mnemonic::Mov => match source {
                Some((from, 32)) => self.regs[from].clone(),
                Some(_) => None,
                None => Fact::new(32, [immediate()?]),
            },
            Mnemonic::Movzx => Some(self.narrow(image, i)?.0),
            Mnemonic::Movsx => {
                let (fact, bits) = self.narrow(image, i)?;
                let shift = 32 - bits;
                fact.map(32, |v| ((v << shift) as i32 >> shift) as u32)
            }
            Mnemonic::Lea => self.address(i),
            Mnemonic::Xor | Mnemonic::Sub if source == Some((reg, 32)) => Fact::new(32, [0]),
            Mnemonic::Inc => add(1),
            Mnemonic::Dec => add(u32::MAX),
            Mnemonic::Add => add(immediate()?),
            Mnemonic::Sub => add(immediate()?.wrapping_neg()),
            Mnemonic::And => {
                let n = immediate()?;
                match old {
                    // The mask can also clear every unknown bit.
                    Some(f) if f.bits == 32 || n <= mask(f.bits) => f.map(32, |v| v & n),
                    // Only a low mask keeps a contiguous range.
                    _ if n & n.wrapping_add(1) == 0 && (n as usize) < VALUES => {
                        Fact::new(32, 0..=n)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn comparison(i: &Instruction) -> Option<Compared> {
        if !plain(i) || i.op_count() < 2 || i.op0_kind() != OpKind::Register {
            return None;
        }
        let (reg, bits) = register(i.op0_register())?;
        let with = match i.mnemonic() {
            Mnemonic::Cmp => i.try_immediate(1).ok()? as u32 & mask(bits),
            // TEST clears CF, as a comparison with zero does.
            Mnemonic::Test
                if i.op1_kind() == OpKind::Register && i.op1_register() == i.op0_register() =>
            {
                0
            }
            _ => return None,
        };
        Some(Compared { reg, bits, with })
    }

    /// Drop everything that depends on a register the instruction writes.
    fn forget(&mut self, i: &Instruction, info: &mut InstructionInfoFactory) {
        for used in info.info(i).used_registers() {
            if matches!(
                used.access(),
                OpAccess::None | OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
            ) {
                continue;
            }
            let Ok(reg) = lift::index(used.register()) else {
                continue;
            };
            self.regs[reg] = None;
            self.copies[reg] = None;
            for copy in &mut self.copies {
                *copy = copy.filter(|&(from, _)| from != reg);
            }
            self.compared = self.compared.filter(|c| c.reg != reg);
        }
        if i.rflags_modified() != 0 {
            self.compared = None;
        }
    }

    fn step(&mut self, image: &Image<'_>, i: &Instruction, info: &mut InstructionInfoFactory) {
        let target = (plain(i) && i.op_count() > 0 && i.op0_kind() == OpKind::Register)
            .then(|| i.op0_register())
            .and_then(register);
        let value = target.and_then(|t| self.value(image, i, t));
        let copy = match (target, i.mnemonic()) {
            (Some((reg, 32)), Mnemonic::Mov | Mnemonic::Movzx)
                if i.op1_kind() == OpKind::Register =>
            {
                register(i.op1_register())
                    .filter(|&(from, _)| from != reg)
                    .map(|from| (reg, from))
            }
            _ => None,
        };
        let compared = Self::comparison(i);
        self.forget(i, info);
        if let (Some((reg, _)), Some(value)) = (target, value) {
            self.regs[reg] = Some(value);
        }
        if let Some((reg, from)) = copy {
            self.copies[reg] = Some(from);
        }
        if compared.is_some() {
            self.compared = compared;
        }
    }

    /// Follow one edge of a conditional branch. False if no known value of the
    /// compared register can take it.
    fn assume(&mut self, cc: ConditionCode, taken: bool) -> bool {
        let Some(c) = self.compared.filter(|c| c.holds(cc, 0).is_some()) else {
            return true;
        };
        let low = mask(c.bits);
        // The comparison also bounds every register that shares the compared
        // bits. A zero extension of exactly those bits has no unknown ones.
        let source = self.copies[c.reg].filter(|&(_, bits)| bits >= c.bits);
        let mut shares = vec![(c.reg, source.is_some_and(|(_, bits)| bits == c.bits))];
        shares.extend(source.map(|(from, _)| (from, false)));
        shares.extend((0..8).filter_map(|reg| {
            let (from, bits) = self.copies[reg]?;
            (from == c.reg && bits >= c.bits).then_some((reg, bits == c.bits))
        }));
        for (reg, whole) in shares {
            let fact = match &self.regs[reg] {
                Some(f) if f.bits >= c.bits => Fact::new(
                    f.bits,
                    (f.values.iter().copied()).filter(|v| c.holds(cc, v & low) == Some(taken)),
                ),
                old => match c.candidates(cc, taken) {
                    Some(values) => Fact::new(if whole { 32 } else { c.bits }, values),
                    None => old.clone(),
                },
            };
            if fact.as_ref().is_some_and(|f| f.values.is_empty()) {
                return false;
            }
            self.regs[reg] = fact;
        }
        true
    }

    /// Keep what both states agree on. True if this one changed.
    fn merge(&mut self, other: &Self, widen: bool) -> bool {
        let mut changed = false;
        for (a, b) in self.regs.iter_mut().zip(&other.regs) {
            let joined = match (&*a, b) {
                (Some(a), Some(b)) => {
                    let bits = a.bits.min(b.bits);
                    Fact::new(bits, a.values.iter().chain(b.values.iter()).copied())
                }
                _ => None,
            };
            if *a != joined {
                *a = joined.filter(|_| !widen);
                changed = true;
            }
        }
        for (a, b) in self.copies.iter_mut().zip(&other.copies) {
            if a.is_some() && *a != *b {
                *a = None;
                changed = true;
            }
        }
        if self.compared.is_some() && self.compared != other.compared {
            self.compared = None;
            changed = true;
        }
        changed
    }

    /// Destinations of an indexed jump and the number of slots it can read.
    /// Every slot has to be in constant memory and point into this function.
    fn destinations(
        &self,
        image: &Image<'_>,
        entry: u32,
        jump: &Instruction,
    ) -> Option<(BTreeSet<u32>, usize)> {
        if !indexed(jump) {
            return None;
        }
        let slots = self.address(jump)?;
        let code = image.section(jump.ip32())?.base;
        let mut cases = BTreeSet::new();
        for &slot in slots.values.iter() {
            let pc = constant(image, slot, 4)?;
            let s = image.section(pc)?;
            if !s.code || s.base != code || pc < entry || image.start_within(entry, pc) {
                return None;
            }
            cases.insert(pc);
        }
        Some((cases, slots.values.len()))
    }
}

pub(in crate::binary) fn indexed(jump: &Instruction) -> bool {
    jump.code() == Code::Jmp_rm32
        && jump.op0_kind() == OpKind::Memory
        && jump.memory_base() == Register::None
        && jump.memory_index().is_gpr32()
        && jump.memory_index_scale() == 4
        && plain(jump)
}

/// List the slots of a bounded dispatch even when some targets cannot be
/// used as control-flow edges. The lifter still requires a complete proof.
pub(in crate::binary) fn slots(
    image: &Image<'_>,
    entry: u32,
    jump: &Instruction,
    end: u64,
    budget: &mut usize,
) -> Option<Vec<Option<u32>>> {
    let read = |state: &State, instruction: &Instruction| {
        Some(
            state
                .address(instruction)?
                .values
                .iter()
                .map(|&address| constant(image, address, 4))
                .collect::<Vec<_>>(),
        )
    };
    let state = walk(
        image,
        entry,
        jump,
        |to| to >= entry && u64::from(to) < end,
        |state, i| Some(read(state, i)?.into_iter().flatten()),
    )?;
    let slots = read(&state, jump)?;
    *budget = budget.checked_sub(slots.len())?;
    Some(slots)
}

/// Every destination of an indexed jump in the function at `entry`. None
/// unless each path to the jump bounds the index, each slot it can read is
/// constant, and each destination lies before the next known function start.
pub(in crate::binary) fn proven(
    image: &Image<'_>,
    entry: u32,
    jump: &Instruction,
    budget: &mut usize,
) -> Option<Vec<u32>> {
    if !indexed(jump) {
        return None;
    }
    // The proof reads only the image, so one walk per jump serves every lift.
    // The known function starts are an input, so a new set is a new key.
    let key = (image.seeds.len(), image.calls_known(), entry, jump.ip32());
    let kept = image.proven.lock().unwrap().get(&key).cloned();
    let found = match kept {
        Some(found) => found,
        None => {
            let found = prove(image, entry, jump);
            image.proven.lock().unwrap().insert(key, found.clone());
            found
        }
    };
    let (cases, slots) = found?;
    *budget = budget.checked_sub(slots)?;
    Some(cases)
}

/// The destinations and the count of table slots behind them.
fn prove(image: &Image<'_>, entry: u32, jump: &Instruction) -> Option<(Vec<u32>, usize)> {
    let state = walk(
        image,
        entry,
        jump,
        |to| to == entry || !image.is_start(to),
        |state, i| Some(state.destinations(image, entry, i)?.0),
    )?;
    let (cases, slots) = state.destinations(image, entry, jump)?;
    // One slot is not a switch.
    if slots < 2 {
        return None;
    }
    Some((cases.into_iter().collect(), slots))
}

fn walk<T: IntoIterator<Item = u32>>(
    image: &Image<'_>,
    entry: u32,
    jump: &Instruction,
    follow: impl Fn(u32) -> bool,
    targets: impl Fn(&State, &Instruction) -> Option<T>,
) -> Option<State> {
    let mut info = InstructionInfoFactory::new();
    let mut states = BTreeMap::from([(entry, (State::default(), 0))]);
    let mut work = BTreeSet::from([entry]);
    let mut steps = STEPS;
    while let Some(pc) = work.pop_first() {
        steps = steps.checked_sub(1)?;
        // Nothing runs past bytes that do not decode.
        let Some(i) = decode(image, pc) else {
            continue;
        };
        let mut state = states[&pc].0.clone();
        let next = i.next_ip32();
        let mut edges = Vec::new();
        match i.flow_control() {
            FlowControl::Next => {
                state.step(image, &i, &mut info);
                edges.push((next, state));
            }
            // A callee can change any register.
            FlowControl::Call | FlowControl::IndirectCall | FlowControl::Interrupt => {
                edges.push((next, State::default()));
            }
            FlowControl::UnconditionalBranch if lift::direct_branch(&i) => {
                edges.push((i.near_branch32(), state));
            }
            FlowControl::ConditionalBranch if lift::direct_branch(&i) => {
                // LOOP writes its counter.
                state.forget(&i, &mut info);
                for (to, taken) in [(i.near_branch32(), true), (next, false)] {
                    let mut state = state.clone();
                    if !i.is_jcc_short_or_near() || state.assume(i.condition_code(), taken) {
                        edges.push((to, state));
                    }
                }
            }
            FlowControl::IndirectBranch if indexed(&i) => {
                edges.extend(
                    targets(&state, &i)?
                        .into_iter()
                        .map(|case| (case, state.clone())),
                );
            }
            // A jump through one fixed slot or field is a tail call.
            FlowControl::IndirectBranch
                if i.code() == Code::Jmp_rm32
                    && i.op0_kind() == OpKind::Memory
                    && i.memory_index() == Register::None => {}
            FlowControl::Return | FlowControl::Exception => {}
            // This could enter the function anywhere.
            _ => return None,
        }
        for (to, state) in edges {
            // Control has left for another function.
            if !follow(to) {
                continue;
            }
            match states.get_mut(&to) {
                None => {
                    states.insert(to, (state, 0));
                    work.insert(to);
                }
                Some((old, changes)) => {
                    if old.merge(&state, *changes >= WIDEN) {
                        *changes += 1;
                        work.insert(to);
                    }
                }
            }
        }
    }
    states.remove(&jump.ip32()).map(|(state, _)| state)
}
