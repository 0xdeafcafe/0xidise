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
    // At discovery, XMM low lanes written on any path. On entry, narrow
    // this to lanes with a known initial value. Others still require a
    // dominating definition in the body before every use.
    xmm: u8,
    calls: bool,
    direction: Direction,
}

impl Region {
    fn registers(self) -> Vec<usize> {
        (0..8).filter(|r| self.carried & (1 << r) != 0).collect()
    }

    pub fn resume(self, state: State) -> Result<Exit> {
        state.fp.balanced()?;
        if state.direction != self.direction {
            return Err("loop changes string direction");
        }
        if state.status_ax.is_some() {
            return Err("unavailable x87 status at loop boundary");
        }
        let mut values: Vec<_> = self.registers().iter().map(|&r| state.regs[r]).collect();
        for (r, lane) in state.xmm.iter().enumerate() {
            if self.xmm & (1 << r) != 0 {
                values.push(lane.ok_or("unknown XMM value at loop boundary")?);
            }
        }
        Ok(Exit::Continue(values))
    }

    pub fn lower(
        mut self,
        mut state: State,
        code: &BTreeMap<u32, Instruction>,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        state.fp.balanced()?;
        if state.status_ax.is_some() {
            return Err("unavailable x87 status at loop boundary");
        }
        let mut initial = state.parameters(&self.registers());
        state.flags = None;
        state.fp.comparison = None;
        if self.calls {
            // A previous iteration could have clobbered every XMM lane.
            state.xmm = [None; 8];
        }
        for (r, lane) in state.xmm.iter_mut().enumerate() {
            if self.xmm & (1 << r) == 0 {
                continue;
            }
            if let Some(value) = lane {
                initial.push(*value);
                *value = Value::Slot(state.next);
                state.next += 1;
            } else {
                self.xmm &= !(1 << r);
            }
        }
        state.region = Some(self);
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
    cx: &Context<'_>,
    direction: Direction,
) -> Option<Region> {
    let mut info = InstructionInfoFactory::new();
    let mut pending = BTreeMap::from([(start, (0u8, 0i32))]);
    let mut written = 0u8;
    let mut xmm = 0u8;
    let mut live = 0u8;
    let mut end = None;
    let mut calls = false;
    let mut remaining = cx.budget + 1;
    while let Some((pc, (mut defined, mut stack))) = pending.pop_first() {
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
        // The loop does not carry ESP. Track exact displacements and
        // require the original value at every back edge. The regular lift
        // still emits all stack accesses, including continuation writes.
        let call = i.code() == Code::Call_rel32_32;
        let delta = match i.code() {
            Code::Push_r32 | Code::Push_rm32 | Code::Pushd_imm32 | Code::Pushd_imm8 => Some(-4),
            Code::Pop_r32 if i.op0_register() != Register::ESP => Some(4),
            Code::Add_rm32_imm8
            | Code::Add_rm32_imm32
            | Code::Sub_rm32_imm8
            | Code::Sub_rm32_imm32
                if i.op0_register() == Register::ESP =>
            {
                let n = i.immediate(1) as i32;
                Some(if i.mnemonic() == M::Add {
                    n
                } else {
                    n.wrapping_neg()
                })
            }
            Code::Call_rel32_32 => {
                if import_slot(i, code)
                    .is_some_and(|s| cx.slots.is_some_and(|slots| slots.contains_key(&s)))
                {
                    return None;
                }
                // An unresolved call falls back to the ordinary walk, which
                // requests the callee and retries discovery with its ABI.
                let abi = cx.callees.get(&i.near_branch32())?;
                if abi.volatile != 0 {
                    return None;
                }
                calls = true;
                live |= !defined;
                for (n, reg) in RESULTS.into_iter().enumerate() {
                    if abi.changed[n] {
                        written |= 1 << reg;
                    }
                }
                Some(i32::from(abi.cleanup?))
            }
            _ => None,
        };
        stack = stack.wrapping_add(delta.unwrap_or(0));
        let regs = info.info(i).used_registers();
        let mut writes = 0u8;
        for reg in regs {
            let r = reg.register();
            if r.is_xmm() {
                if r.number() >= 8 {
                    return None;
                }
                if !matches!(
                    reg.access(),
                    OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
                ) {
                    xmm |= 1 << r.number();
                }
                continue;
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
                    delta?;
                    continue;
                }
                writes |= bit;
            }
        }
        defined |= writes;
        written |= writes;
        let mut edge = |target: u32| -> Option<()> {
            if target == start {
                if stack != 0 {
                    return None;
                }
                end = Some(pc);
            } else if target < start || target > limit {
                live |= !defined;
            } else if target <= pc {
                return None;
            } else {
                let (mask, offset) = pending.entry(target).or_insert((defined, stack));
                if *offset != stack {
                    return None;
                }
                *mask &= defined;
            }
            Some(())
        };
        if direct_branch(i) {
            edge(i.near_branch32())?;
            if !i.is_jmp_short_or_near() {
                edge(i.next_ip32())?;
            }
        } else if i.flow_control() == FlowControl::Next || call {
            edge(i.next_ip32())?;
        } else {
            return None;
        }
    }
    Some(Region {
        start,
        end: end?,
        carried: written & live,
        xmm,
        calls,
        direction,
    })
}
