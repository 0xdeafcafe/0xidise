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
    pub(super) fn parameters(&mut self, regs: &[usize]) -> Vec<Value> {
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
    inner: Option<u32>,
    carried: u8,
    live_in: u8,
    // At discovery, all lanes of XMM registers written on any path. On entry, narrow
    // this to lanes with a known initial value. Others still require a
    // dominating definition in the body before every use.
    xmm: u32,
    calls: bool,
    direction: Direction,
}

impl Region {
    fn registers(self) -> Vec<usize> {
        (0..8).filter(|r| self.carried & (1 << r) != 0).collect()
    }

    pub fn is_header(self, pc: u32) -> bool {
        pc == self.start || self.inner == Some(pc)
    }

    pub fn resume(self, state: State, pc: u32) -> Result<Exit> {
        state.fp.balanced()?;
        if state.direction != self.direction {
            return Err("loop changes string direction");
        }
        if state.status_ax.is_some() {
            return Err("unavailable x87 status at loop boundary");
        }
        let mut values: Vec<_> = self.registers().iter().map(|&r| state.regs[r]).collect();
        for (r, lane) in state.xmm.iter().flatten().enumerate() {
            if self.xmm & (1 << r) != 0 {
                values.push(lane.ok_or("unknown XMM value at loop boundary")?);
            }
        }
        if self.inner.is_some() {
            values.push(Value::Literal(Type::Bool, u64::from(pc == self.start)));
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
        let regs = self.registers();
        let mut initial = state.parameters(&regs);
        // A counter set by the outer body is live on inner iterations but
        // cannot be read before its first definition. Don't turn its dead
        // initial slot into an extra function argument.
        for (&reg, value) in regs.iter().zip(&mut initial) {
            if self.live_in & (1 << reg) == 0 {
                *value = 0u32.into();
            }
        }
        state.flags = None;
        state.fp.comparison = None;
        if self.calls {
            // A previous iteration could have clobbered every XMM lane.
            state.xmm = [[None; 4]; 8];
        }
        for (r, lane) in state.xmm.iter_mut().flatten().enumerate() {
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
        // A preheader may jump straight to the test at the bottom of the
        // loop. Emit that test again after the first actual body, this time
        // with loop parameters. Keep the outer path and the header marker
        // so leaving the region cannot silently restart the enclosing loop.
        path.retain(|&pc| pc <= self.start || pc > self.end);
        // The recursive block charges the header instruction.
        cx.budget += 1;
        let body = if let Some(inner) = self.inner {
            // Continue targets the nearest IR loop. Put both headers in
            // that loop and carry one bit selecting the next block. Even
            // the first fallthrough into the inner header is a transition,
            // so neither the outer setup nor the inner body is duplicated.
            initial.push(Value::Literal(Type::Bool, 1));
            let condition = Value::Slot(state.next);
            state.next += 1;
            let mut outer_path = path.clone();
            outer_path.remove(&self.start);
            outer_path.insert(inner);
            path.remove(&inner);
            Block {
                ops: vec![],
                exit: Exit::Branch {
                    condition,
                    yes: Box::new(state.block(code, self.start, outer_path, depth + 2, cx)?),
                    no: Box::new(state.block(code, inner, path, depth + 2, cx)?),
                },
            }
        } else {
            path.remove(&self.start);
            state.block(code, self.start, path, depth + 1, cx)?
        };
        Ok(Exit::Loop {
            initial,
            body: Box::new(body),
        })
    }
}

// A backward branch to an earlier epilogue is an exit, not an iteration.
// Only follow fallthrough and stop at the branch itself. Charge this extra
// scan separately so repeated branches cannot cause quadratic discovery.
fn returns_before(
    code: &BTreeMap<u32, Instruction>,
    mut pc: u32,
    branch: u32,
    fuel: &mut usize,
) -> bool {
    while pc < branch && *fuel != 0 {
        *fuel -= 1;
        let Some(i) = code.get(&pc) else {
            return false;
        };
        match i.flow_control() {
            FlowControl::Return => return true,
            FlowControl::Next => pc = i.next_ip32(),
            _ => return false,
        }
    }
    false
}

/// Follow forward edges in address order. At a join, a register is defined
/// only if every predecessor wrote it. Exits can still use the old value.
pub(super) fn discover(
    code: &BTreeMap<u32, Instruction>,
    start: u32,
    limit: u32,
    cx: &mut Context<'_>,
    direction: Direction,
) -> Option<Region> {
    let mut info = InstructionInfoFactory::new();
    let mut pending = BTreeMap::from([(start, (0u8, 0i32))]);
    let mut written = 0u8;
    let mut xmm = 0u32;
    let mut live = 0u8;
    let mut end = None;
    let mut inner = None;
    let mut balanced_headers = BTreeSet::new();
    let mut calls = false;
    let mut remaining = cx.budget + 1;
    let mut exit_fuel = remaining;
    while let Some((pc, (mut defined, mut stack))) = pending.pop_first() {
        remaining = remaining.checked_sub(1)?;
        let i = code.get(&pc)?;
        if pc != start && stack == 0 && cx.headers?.contains_key(&pc) {
            balanced_headers.insert(pc);
        }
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
        let indirect = i.code() == Code::Call_rm32 && cx.indirect;
        let call = i.code() == Code::Call_rel32_32 || indirect;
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
            Code::Lea_r32_m
                if i.op0_register() == Register::ESP
                    && i.memory_base() == Register::ESP
                    && i.memory_index() == Register::None =>
            {
                Some(i.memory_displacement32() as i32)
            }
            Code::Call_rel32_32 | Code::Call_rm32 if call => {
                if import_slot(i, code)
                    .is_some_and(|s| cx.slots.is_some_and(|slots| slots.contains_key(&s)))
                {
                    return None;
                }
                let target = i.near_branch32();
                calls = true;
                live |= !defined;
                if let Some(cleanup) = if indirect {
                    Some(cx.indirect_cleanup(pc))
                } else {
                    cx.bridge(pc, target)
                } {
                    // A host call replaces every register except the checked ESP.
                    for reg in RESULTS {
                        if reg != 5 || !cx.profile.target.preserve_host_ebp {
                            written |= 1 << reg;
                        }
                    }
                    Some(i32::from(cleanup))
                } else {
                    // An earlier arm may reach the latch before the normal
                    // walk visits this call. Ask the linker for its cleanup
                    // here and retry the entire loop with a known ABI.
                    let Some(abi) = cx.callees.get(&target) else {
                        cx.missing = Some(target);
                        cx.pc = pc;
                        return None;
                    };
                    if abi.volatile != 0 {
                        return None;
                    }
                    for (n, reg) in RESULTS.into_iter().enumerate() {
                        if abi.changed[n] {
                            written |= 1 << reg;
                        }
                    }
                    Some(i32::from(abi.cleanup?))
                }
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
                    xmm |= 0xf << (4 * r.number());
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
            } else if target < start
                || target > limit
                || (target < pc && returns_before(code, target, pc, &mut exit_fuel))
            {
                live |= !defined;
            } else if target <= pc {
                // Only resume a second, already scanned header. Both its
                // forward predecessors and its latches must agree on ESP.
                if stack != 0
                    || !balanced_headers.contains(&target)
                    || *inner.get_or_insert(target) != target
                {
                    return None;
                }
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
    let end = end?;
    if inner.is_some() && end != limit {
        return None;
    }
    Some(Region {
        start,
        end,
        inner,
        // A write in the outer body can kill a register on entry while
        // the inner backedge still needs to carry it between iterations.
        carried: if inner.is_some() {
            written
        } else {
            written & live
        },
        live_in: live,
        xmm,
        calls,
        direction,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::StackLayout;
    use iced_x86::{Decoder, DecoderOptions};

    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/mod.rs"));

    fn lower(bytes: &[u8]) -> Result<Function> {
        let code: BTreeMap<_, _> = Decoder::with_ip(32, bytes, 0x1000, DecoderOptions::NONE)
            .into_iter()
            .map(|i| (i.ip32(), i))
            .collect();
        let headers = code
            .values()
            .filter(|i| direct_branch(i) && i.near_branch32() <= i.ip32())
            .map(|i| (i.near_branch32(), i.ip32()))
            .collect();
        let callees = BTreeMap::new();
        let profile = Profile::default();
        let mut cx = Context::new(&callees, PRIMARY, &profile);
        cx.headers = Some(&headers);
        lift(0x1000, &code, &mut cx)
    }

    #[test]
    fn bottom_entry_and_shared_earlier_return_keep_exact_trip_counts() {
        let mut src = String::new();
        for (name, code) in [
            (
                "bottom",
                &[
                    0x31, 0xc0, 0xeb, 3, // xor eax,eax; jmp test
                    0x01, 0xc8, 0x49, // body: add eax,ecx; dec ecx
                    0x85, 0xc9, 0x75, 0xf9, 0xc3, // test: test ecx,ecx; jnz body; ret
                ][..],
            ),
            (
                "nested",
                &[
                    0x31, 0xc0, // xor eax,eax
                    0x31, 0xd2, // xor edx,edx
                    0x85, 0xc9, 0x74, 8, // outer: test ecx,ecx; jz done
                    0x89, 0xca, // mov edx,ecx
                    0x40, 0x4a, 0x75, 0xfc, // inner: inc eax; dec edx; jnz inner
                    0xeb, 1, 0xc3, // jmp latch; done: ret
                    0x49, 0x74, 0xfc, 0xeb, 0xee, // latch: dec ecx; jz done; jmp outer
                ][..],
            ),
        ] {
            let rust = lower(code)
                .unwrap()
                .compile_with_stack(StackLayout {
                    pointer: 4,
                    first_argument: 4,
                    argument_stride: 4,
                })
                .unwrap();
            assert_eq!(rust.used_inputs, [1]);
            src += &rust.source.replacen("candidate", name, 1);
        }
        src += r#"
fn main() {
    for n in [0u32, 1, 2, 13, 50] {
        let sum = n * (n + 1) / 2;
        assert_eq!(bottom(n), sum);
        assert_eq!(nested(n), sum);
    }
}
"#;
        compile_and_run("rotated-and-shared-return", &src);
    }

    #[test]
    fn bottom_entry_still_rejects_stack_drift_and_stale_flags() {
        for code in [
            // Enter at DEC. Every iteration then pushes a word.
            &[0xeb, 1, 0x52, 0x49, 0x75, 0xfc, 0xc3][..],
            // STC; jump to DEC; ADC consumes carry at the body header.
            // DEC preserves carry, which ADC may change on the next pass.
            &[0xf9, 0xeb, 2, 0x11, 0xd0, 0x49, 0x75, 0xfb, 0xc3],
        ] {
            assert!(lower(code).is_err(), "{code:x?}");
        }
    }
}
