//! Explicit loop parameters avoid replaying the preheader or unrolling a
//! guessed trip count. String operations need a known direction.
use super::*;
use iced_x86::{FlowControl, InstructionInfoFactory, OpAccess};

pub(super) fn string_op(i: &Instruction) -> Option<(bool, Type)> {
    if i.op0_kind() != OpKind::MemoryESEDI {
        return None;
    }
    Some(match i.code() {
        Code::Movsb_m8_m8 => (true, Type::U8),
        Code::Movsw_m16_m16 => (true, Type::U16),
        Code::Movsd_m32_m32 => (true, Type::U32),
        Code::Stosb_m8_AL => (false, Type::U8),
        Code::Stosw_m16_AX => (false, Type::U16),
        Code::Stosd_m32_EAX => (false, Type::U32),
        _ => return None,
    })
}

impl Builder {
    pub(super) fn transfer(&mut self, copy: bool, ty: Type) {
        let bytes = ty.bits() / 8;
        let advance = match self.state.direction {
            Direction::Forward => B::Add,
            Direction::Backward => B::Sub,
            Direction::Unknown => unreachable!("checked before lowering"),
        };
        let source = if copy {
            Place::Mem {
                address: self.state.regs[6],
                ty,
            }
        } else {
            Place::Reg {
                index: 0,
                ty,
                shift: 0,
            }
        };
        let value = self.read(source);
        self.ops.push(Op::Store {
            address: self.state.regs[7],
            value,
        });
        if copy {
            self.state.regs[6] = self.bin(advance, self.state.regs[6], bytes.into());
        }
        self.state.regs[7] = self.bin(advance, self.state.regs[7], bytes.into());
    }
}

fn again(state: State, regs: &[usize]) -> Exit {
    Exit::Continue(regs.iter().map(|&r| state.regs[r]).collect())
}

impl State {
    fn parameters(&mut self, regs: &[usize]) -> Vec<Value> {
        regs.iter()
            .map(|&r| {
                let old = self.regs[r];
                self.regs[r] = Value::Slot(self.next);
                self.next += 1;
                old
            })
            .collect()
    }

    pub(super) fn repeat(
        mut self,
        op: (bool, Type),
        code: &BTreeMap<u32, Instruction>,
        next: u32,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        let (copy, ty) = op;
        let regs: &[usize] = if copy { &[1, 6, 7] } else { &[1, 7] };
        let initial = self.parameters(regs);
        let mut header = Builder {
            state: self,
            ops: vec![],
        };
        let condition = header.bin(B::Ne, self.regs[1], 0u32.into());
        let mut step = Builder {
            state: header.state,
            ops: vec![],
        };
        step.transfer(copy, ty);
        step.state.regs[1] = step.bin(B::Sub, self.regs[1], 1u32.into());
        let yes = Block {
            ops: step.ops,
            exit: again(step.state, regs),
        };
        // The zero path must not read or write even one element.
        header.state.regs[1] = 0u32.into();
        let no = header.state.block(code, next, path, depth + 1, cx)?;
        Ok(Exit::Loop {
            initial,
            body: Box::new(Block {
                ops: header.ops,
                exit: Exit::Branch {
                    condition,
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
            }),
        })
    }
}

// This is the innermost IR loop. Leaving its address range permanently
// disarms its continue, so an out-of-line path cannot bypass the analysis.
#[derive(Clone, Copy)]
pub(super) struct Region {
    pub start: u32,
    pub end: u32,
    carried: u8,
}

impl Region {
    fn registers(self) -> Vec<usize> {
        (0..8).filter(|r| self.carried & (1 << r) != 0).collect()
    }

    pub fn resume(self, state: State) -> Result<Exit> {
        state.fp.balanced()?;
        Ok(again(state, &self.registers()))
    }

    pub fn lower(
        self,
        mut state: State,
        code: &BTreeMap<u32, Instruction>,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        state.fp.balanced()?;
        let initial = state.parameters(&self.registers());
        state.region = Some(self);
        state.flags = None;
        path.remove(&self.start);
        // The recursive block charges the header instruction.
        cx.budget += 1;
        let body = state.block(code, self.start, path, depth + 1, cx)?;
        Ok(Exit::Loop {
            initial,
            body: Box::new(body),
        })
    }
}

/// Follow forward edges in address order. At a join, a register is defined
/// only if every predecessor wrote it. Exits can still use the old value.
pub(super) fn discover(
    code: &BTreeMap<u32, Instruction>,
    start: u32,
    limit: u32,
    budget: usize,
) -> Option<Region> {
    let mut info = InstructionInfoFactory::new();
    let mut pending = BTreeMap::from([(start, 0u8)]);
    let mut written = 0u8;
    let mut live = 0u8;
    let mut end = None;
    let mut remaining = budget + 1;
    while let Some((pc, mut defined)) = pending.pop_first() {
        remaining = remaining.checked_sub(1)?;
        let i = code.get(&pc)?;
        // DF isn't a loop parameter. A direction write could change the
        // next iteration even if the first iteration was well defined.
        if i.has_rep_prefix() || i.has_repne_prefix() || matches!(i.mnemonic(), M::Cld | M::Std) {
            return None;
        }
        // RET consumes ESP after leaving the loop. Its implicit stack
        // adjustment is not an update to the next iteration.
        if i.flow_control() == FlowControl::Return {
            live |= !defined;
            continue;
        }
        let regs = info.info(i).used_registers();
        let mut writes = 0u8;
        for reg in regs {
            let r = reg.register();
            if r.is_xmm() {
                return None;
            }
            if !r.is_gpr() {
                continue;
            }
            let bit = 1u8 << index(r).ok()?;
            if !r.is_gpr32() || reg.access() != OpAccess::Write {
                live |= bit & !defined;
            }
            if !matches!(
                reg.access(),
                OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
            ) {
                if r.full_register32() == Register::ESP {
                    return None;
                }
                writes |= bit;
            }
        }
        defined |= writes;
        written |= writes;
        let mut edge = |target: u32| -> Option<()> {
            if target == start {
                end = Some(pc);
            } else if target < start || target > limit {
                live |= !defined;
            } else if target <= pc {
                return None;
            } else {
                pending
                    .entry(target)
                    .and_modify(|mask| *mask &= defined)
                    .or_insert(defined);
            }
            Some(())
        };
        if direct_branch(i) {
            edge(i.near_branch32())?;
            if !i.is_jmp_short_or_near() {
                edge(i.next_ip32())?;
            }
        } else if i.flow_control() == FlowControl::Next {
            edge(i.next_ip32())?;
        } else {
            return None;
        }
    }
    Some(Region {
        start,
        end: end?,
        carried: written & live,
    })
}
