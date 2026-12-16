//! Explicit loop parameters avoid replaying the preheader or unrolling a
//! guessed trip count. The flat x86 ABI requires DF clear on entry.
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
            self.state.regs[6] = self.bin(B::Add, self.state.regs[6], bytes.into());
        }
        self.state.regs[7] = self.bin(B::Add, self.state.regs[7], bytes.into());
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

    pub(super) fn natural(
        mut self,
        code: &BTreeMap<u32, Instruction>,
        start: u32,
        back: &Instruction,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        let mut info = InstructionInfoFactory::new();
        let mut read = [false; 8];
        let mut written = [false; 8];
        let mut pc = start;
        // Only values read before the first full write need a loop slot.
        // Partial writes consume the rest of the original register.
        loop {
            let ins = &code[&pc];
            let registers = info.info(ins).used_registers();
            if registers.iter().any(|r| r.register().is_xmm()) {
                return Err("loop needs XMM state");
            }
            for reg in registers.iter().filter(|r| r.register().is_gpr()) {
                let r = index(reg.register())?;
                if !written[r] && (reg.access() != OpAccess::Write || !reg.register().is_gpr32()) {
                    read[r] = true;
                }
            }
            for reg in registers.iter().filter(|r| r.register().is_gpr()) {
                if !matches!(reg.access(), OpAccess::Read | OpAccess::CondRead) {
                    let r = index(reg.register())?;
                    if r == 4 {
                        return Err("loop changes stack pointer");
                    }
                    written[r] = true;
                }
            }
            if pc == back.ip32() {
                break;
            }
            pc = ins.next_ip32();
        }
        let regs: Vec<_> = (0..8).filter(|&i| read[i] && written[i]).collect();
        let initial = self.parameters(&regs);
        self.flags = None;
        let mut b = Builder {
            state: self,
            ops: vec![],
        };
        pc = start;
        loop {
            cx.pc = pc;
            if pc != start {
                if !path.insert(pc) {
                    return Err("cycle");
                }
                cx.budget = cx
                    .budget
                    .checked_sub(1)
                    .ok_or("expanded instruction limit")?;
            }
            if pc == back.ip32() {
                break;
            }
            let i = &code[&pc];
            b.instruction(i)?;
            pc = i.next_ip32();
        }
        let condition = if back.code() == Code::Loop_rel8_32_ECX {
            b.state.regs[1] = b.bin(B::Sub, b.state.regs[1], 1u32.into());
            b.bin(B::Ne, b.state.regs[1], 0u32.into())
        } else {
            b.condition(back.condition_code())?
        };
        let yes = Block {
            ops: vec![],
            exit: again(b.state, &regs),
        };
        let no = b.state.block(code, back.next_ip32(), path, depth + 1, cx)?;
        Ok(Exit::Loop {
            initial,
            body: Box::new(Block {
                ops: b.ops,
                exit: Exit::Branch {
                    condition,
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
            }),
        })
    }
}

// One straight-line body ending in a conditional edge back to its start.
// Other shapes follow normal lifting and still reject revisited addresses.
pub(super) fn backedge(
    code: &BTreeMap<u32, Instruction>,
    start: u32,
    budget: usize,
) -> Option<&Instruction> {
    let mut pc = start;
    for _ in 0..=budget {
        let i = code.get(&pc)?;
        if i.has_segment_prefix()
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
        {
            return None;
        }
        if i.flow_control() != FlowControl::Next {
            return ((i.is_jcc_short_or_near() || i.code() == Code::Loop_rel8_32_ECX)
                && i.op0_kind() == OpKind::NearBranch32
                && i.near_branch32() == start)
                .then_some(i);
        }
        pc = i.next_ip32();
    }
    None
}
