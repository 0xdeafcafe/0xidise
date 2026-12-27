//! Check the clean-up of indirect calls against the frame around them.
//! A function that leaves by LEAVE returns to the right place whatever its
//! callees removed, so the lifted code alone cannot show a wrong clean-up.
//! The original code still can: a saved register comes back from the slot it
//! was pushed to, and RET finds the return address where the call left it.
use super::{Discovery, Follow, Profile, depths, equations, fetch, follow};
use crate::binary::{image::Image, lift};
use iced_x86::{Code, FlowControl, Instruction, InstructionInfoFactory, OpAccess, Register};
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

/// Different states kept for one instruction, and steps for one function.
const STATES: usize = 16;
const STEPS: usize = 65536;
/// Instructions between the first register restored and the return.
const EPILOGUE: usize = 16;
const SAVED: [Register; 4] = [Register::EBX, Register::EBP, Register::ESI, Register::EDI];

/// An address in the frame, short of what the listed calls removed.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    /// Counted from the stack pointer after it was aligned.
    aligned: bool,
    offset: i32,
    sites: Vec<u32>,
}

impl Place {
    fn moved(&self, by: i32) -> Self {
        let offset = self.offset.wrapping_add(by);
        Self {
            offset,
            ..self.clone()
        }
    }

    /// What the calls since `other` must have removed if both are one place.
    fn equation(&self, other: &Self) -> Option<(Vec<u32>, i32)> {
        let mut sites = self.sites.clone();
        for site in &other.sites {
            sites.swap_remove(sites.iter().position(|s| s == site)?);
        }
        sites.sort_unstable();
        let removed = other.offset.checked_sub(self.offset)?;
        (self.aligned == other.aligned && !sites.is_empty()).then_some((sites, removed))
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    esp: Place,
    ebp: Option<Place>,
    /// Slots of the entry values of [SAVED].
    slots: [Option<Place>; 4],
    /// Registers of [SAVED] that no longer hold their entry value.
    written: [bool; 4],
}

/// Whether nothing but register restores lies between `pc` and a return, and
/// `pc` is the last one for its register.
fn restores(d: &Discovery, image: &Image<'_>, mut pc: u32, register: Register) -> bool {
    let mut first = true;
    for _ in 0..EPILOGUE {
        let Some(i) = fetch(d, image, pc) else {
            return false;
        };
        match i.flow_control() {
            FlowControl::Return => return true,
            FlowControl::Next => {}
            _ => return false,
        }
        if i.code() == Code::Push_r32 || !first && i.op0_register() == register {
            return false;
        }
        first = false;
        pc = i.next_ip32();
    }
    false
}

/// Whether the code from `pc` goes on with the stack pointer it has. Before
/// LEAVE a compiler may let two paths arrive at different depths.
fn uses_stack(d: &Discovery, image: &Image<'_>, mut pc: u32) -> bool {
    let mut info = InstructionInfoFactory::new();
    for _ in 0..EPILOGUE {
        let Some(i) = fetch(d, image, pc) else {
            return false;
        };
        if i.code() == Code::Leaved || i.op0_register() == Register::ESP {
            return false;
        }
        let used = info.info(&i).used_registers();
        if (used.iter()).any(|r| r.register().full_register32() == Register::ESP) {
            return true;
        }
        if i.flow_control() != FlowControl::Next {
            return false;
        }
        pc = i.next_ip32();
    }
    false
}

struct Walk<'a> {
    d: &'a Discovery,
    image: &'a Image<'a>,
    cx: &'a lift::Context<'a>,
    rows: BTreeSet<(Vec<u32>, i32)>,
    /// The same for two paths that meet, which compilers keep level.
    joins: BTreeSet<(Vec<u32>, i32)>,
    info: InstructionInfoFactory,
}

impl Walk<'_> {
    /// Bytes that a call removes, or its own address if nobody knows yet.
    fn removed(&self, i: &Instruction) -> Option<Result<i32, u32>> {
        let pc = i.ip32();
        if i.code() == Code::Call_rel32_32 {
            let bytes = self.cx.known_cleanup(pc, i.near_branch32())?;
            return Some(Ok(bytes.into()));
        }
        if let Some(bytes) = self.cx.import_cleanup(&self.d.code, pc) {
            return Some(Ok(bytes.into()));
        }
        Some(match self.cx.host_sites.and_then(|sites| sites.get(&pc)) {
            Some(&bytes) => Ok(bytes.into()),
            None => Err(pc),
        })
    }

    /// The state after one instruction that is no return. `None` if the stack
    /// pointer moves in a way that this does not follow.
    fn step(&mut self, i: &Instruction, mut s: State) -> Option<State> {
        use Register::{EBP, ESP};
        if matches!(
            i.flow_control(),
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            match self.removed(i)? {
                Ok(bytes) => s.esp = s.esp.moved(bytes),
                Err(site) => {
                    s.esp.sites.push(site);
                    s.esp.sites.sort_unstable();
                }
            }
            return Some(s);
        }
        let register = i.op0_register();
        let index = SAVED.iter().position(|&r| r == register);
        match i.code() {
            Code::Push_r32 => {
                s.esp = s.esp.moved(-4);
                if let Some(n) = index
                    && !s.written[n]
                    && s.slots[n].is_none()
                {
                    s.slots[n] = Some(s.esp.clone());
                }
                return Some(s);
            }
            Code::Pop_r32 if register != ESP => {
                if let Some(n) = index
                    && restores(self.d, self.image, i.ip32(), register)
                    && let Some(slot) = s.slots[n].take()
                {
                    self.rows.extend(s.esp.equation(&slot));
                }
                s.esp = s.esp.moved(4);
            }
            Code::Leaved => {
                s.esp = s.ebp.take()?.moved(4);
                return Some(s);
            }
            Code::Mov_r32_rm32 | Code::Mov_rm32_r32
                if register == EBP && i.op1_register() == ESP =>
            {
                s.written[1] = true;
                s.ebp = Some(s.esp.clone());
                return Some(s);
            }
            Code::Mov_r32_rm32 | Code::Mov_rm32_r32
                if register == ESP && i.op1_register() == EBP =>
            {
                s.esp = s.ebp.clone()?;
                return Some(s);
            }
            Code::Lea_r32_m
                if register == ESP
                    && i.memory_base() == EBP
                    && i.memory_index() == Register::None =>
            {
                s.esp = s.ebp.as_ref()?.moved(i.memory_displacement32() as i32);
                return Some(s);
            }
            Code::And_rm32_imm8 | Code::And_rm32_imm32 if register == ESP && !s.esp.aligned => {
                s.esp = Place {
                    aligned: true,
                    offset: 0,
                    sites: Vec::new(),
                };
                return Some(s);
            }
            _ => s.esp = s.esp.moved(depths::adjustment(i, &mut self.info)?),
        }
        for used in self.info.info(i).used_registers() {
            let whole = used.register().full_register32();
            if matches!(used.access(), OpAccess::Read | OpAccess::CondRead) {
                continue;
            }
            if let Some(n) = SAVED.iter().position(|&r| r == whole) {
                s.written[n] = true;
            }
            if whole == EBP {
                s.ebp = None;
            }
        }
        Some(s)
    }
}

/// Clean-up of each indirect call that has none yet, where the frame proves
/// it. Zero is an answer as well.
pub(super) fn cleanups(
    d: &Discovery,
    entry: u32,
    cx: &lift::Context<'_>,
    profile: &Profile,
    image: &Image<'_>,
) -> BTreeMap<u32, u16> {
    let start = Place {
        aligned: false,
        offset: 0,
        sites: Vec::new(),
    };
    let mut walk = Walk {
        d,
        image,
        cx,
        rows: BTreeSet::new(),
        joins: BTreeSet::new(),
        info: InstructionInfoFactory::new(),
    };
    let mut seen = BTreeMap::<u32, BTreeSet<State>>::new();
    let first = State {
        esp: start.clone(),
        ebp: None,
        slots: [const { None }; 4],
        written: [false; 4],
    };
    let mut work = vec![(entry, first)];
    let mut budget = STEPS;
    while let Some((pc, state)) = work.pop() {
        let known = match seen.entry(pc) {
            Entry::Vacant(slot) => slot.insert(BTreeSet::new()),
            Entry::Occupied(slot) => slot.into_mut(),
        };
        if known.len() == STATES || known.contains(&state) {
            continue;
        }
        if !known.is_empty() && uses_stack(d, image, pc) {
            for other in known.iter() {
                let level =
                    (state.esp.equation(&other.esp)).or_else(|| other.esp.equation(&state.esp));
                walk.joins.extend(level);
            }
        }
        known.insert(state.clone());
        if budget == 0 {
            return BTreeMap::new();
        }
        budget -= 1;
        let Some(i) = fetch(d, image, pc) else {
            continue;
        };
        let mut cases = STEPS;
        match follow(d, entry, &i, profile, image, &mut cases) {
            Some(Follow::Return(_)) => walk.rows.extend(state.esp.equation(&start)),
            Some(Follow::To(next)) => {
                if let Some(after) = walk.step(&i, state) {
                    work.extend(next.into_iter().map(|pc| (pc, after.clone())));
                }
            }
            _ => {}
        }
    }
    let rows: Vec<_> = walk.rows.iter().cloned().collect();
    let all: Vec<_> = walk.rows.union(&walk.joins).cloned().collect();
    (equations::solve(&all))
        .or_else(|| equations::solve(&rows))
        .or_else(|| equations::grouped(&rows, cx))
        .unwrap_or_default()
}
