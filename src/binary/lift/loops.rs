//! Explicit loop parameters avoid replaying the preheader or unrolling a
//! guessed trip count. String operations need a known direction.
use super::super::calls::{bounds, switch};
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
    pub(super) fn repeat(
        &mut self,
        op: (bool, Type),
        code: &BTreeMap<u32, Instruction>,
        next: u32,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        if cx.blocks {
            return self.repeat_block(op, code, next, path, depth, cx);
        }
        let Some(region) = self.state.region else {
            return self.state.repeat(op, code, next, path, depth, cx);
        };
        // Continue always targets the nearest IR loop. In a surrounding
        // loop, make REP one more header of that loop so both the repeat
        // and the outer latch can still resume their own instruction.
        let pc = cx.pc;
        if !region.is_header(pc) {
            return Err("untracked repeat header");
        }
        let count = self.state.regs[1];
        let condition = self.bin(B::Ne, count, 0u32.into());
        let mut step = Builder {
            state: self.state,
            ops: vec![],
        };
        step.transfer(op.0, op.1);
        step.state.regs[1] = step.bin(B::Sub, count, 1u32.into());
        let yes = Block {
            ops: step.ops,
            exit: region.resume(step.state, pc)?,
        };
        self.state.regs[1] = 0u32.into();
        let no = self.state.block(code, next, path, depth + 1, cx)?;
        Ok(Exit::Branch {
            condition,
            yes: Box::new(yes),
            no: Box::new(no),
        })
    }

    fn repeat_block(
        &mut self,
        op: (bool, Type),
        code: &BTreeMap<u32, Instruction>,
        next: u32,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        let pc = cx.pc;
        let count = self.state.regs[1];
        let condition = self.bin(B::Ne, count, 0u32.into());
        let mut step = Builder {
            state: self.state,
            ops: vec![],
        };
        step.transfer(op.0, op.1);
        step.state.regs[1] = step.bin(B::Sub, count, 1u32.into());
        let yes = Block {
            exit: cx.enter_block(&mut step, code, (pc, false))?,
            ops: step.ops,
        };
        self.state.regs[1] = 0u32.into();
        let no = self.state.block(code, next, path, depth + 1, cx)?;
        Ok(Exit::Branch {
            condition,
            yes: Box::new(yes),
            no: Box::new(no),
        })
    }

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

// A selector is always an ordinal supplied by Region::selector. A balanced
// tree leaves room for the original branches inside each shared tail.
fn select_header(
    state: State,
    selector: Value,
    range: std::ops::Range<usize>,
    depth: usize,
    lower: &mut impl FnMut(State, usize, usize) -> Result<Block>,
) -> Result<Block> {
    if range.len() == 1 {
        return lower(state, range.start, depth);
    }
    let mid = range.start + range.len() / 2;
    let mut b = Builder { state, ops: vec![] };
    let condition = b.bin(B::Ult, selector, (mid as u32).into());
    let yes = select_header(b.state, selector, range.start..mid, depth + 1, lower)?;
    let no = select_header(b.state, selector, mid..range.end, depth + 1, lower)?;
    Ok(Block {
        ops: b.ops,
        exit: Exit::Branch {
            condition,
            yes: Box::new(yes),
            no: Box::new(no),
        },
    })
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

    fn repeat(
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

// This is the innermost IR loop. Leaving its body permanently
// disarms its continue, so an out-of-line path cannot bypass the analysis.
#[derive(Clone, Copy)]
pub(super) struct Region {
    pub start: u32,
    pub end: u32,
    // Each extra header costs one branch. The profile caps depth at 32.
    inner: [u32; 32],
    count: usize,
    carried: u8,
    live_in: u8,
    // At discovery, all lanes of XMM registers written on any path. On entry, narrow
    // this to lanes with a known initial value. Others still require a
    // dominating definition in the body before every use.
    xmm: u64,
    xmm_preserved: u32,
    // A call in the body that discards lanes of each register, or zero.
    clobber: [u32; 8],
    // x87 values live around the loop. Every edge needs the same depth.
    fp: u8,
    direction: Direction,
}

impl Region {
    pub(super) fn contains(&self, pc: u32, cx: &Context<'_>) -> bool {
        match &cx.loop_members {
            Some(body) => body.contains(&pc),
            None => (self.start..=self.end).contains(&pc),
        }
    }

    fn registers(self) -> Vec<usize> {
        (0..8).filter(|r| self.carried & (1 << r) != 0).collect()
    }

    fn headers(&self) -> impl Iterator<Item = u32> + '_ {
        std::iter::once(self.start).chain(self.inner[..self.count].iter().copied())
    }

    pub fn is_header(&self, pc: u32) -> bool {
        self.headers().any(|entry| entry == pc)
    }

    fn selector(&self, pc: u32) -> Result<Value> {
        if self.count == 1 {
            return Ok(Value::Literal(Type::Bool, u64::from(pc == self.start)));
        }
        let index = self
            .headers()
            .position(|entry| entry == pc)
            .ok_or("unknown loop header")?;
        Ok((index as u32).into())
    }

    pub fn resume(self, state: State, pc: u32) -> Result<Exit> {
        let live = state.fp.live()?;
        if live.len() != usize::from(self.fp) {
            return Err("x87 depth changes in loop");
        }
        if state.direction != self.direction {
            return Err("loop changes string direction");
        }
        let mut values: Vec<_> = self.registers().iter().map(|&r| state.regs[r]).collect();
        for (r, lane) in state.xmm.iter().flatten().enumerate() {
            if self.xmm & (1 << r) != 0 {
                values.push(lane.ok_or("unknown XMM value at loop boundary")?);
            }
        }
        values.extend(live);
        if self.count != 0 {
            values.push(self.selector(pc)?);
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
        let live = state.fp.live()?;
        self.fp = live.len() as u8;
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
        state.status_ax = None;
        state.fp.comparison = None;
        // Carry only lanes untouched by every call on a possible back edge.
        xmm_input::retain(&mut state, self.xmm_preserved, self.clobber);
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
        let mut held = Vec::new();
        for value in live {
            initial.push(value);
            held.push(Value::Slot(state.next));
            state.next += 1;
        }
        state.fp = x87::Stack::holding(&held)?;
        state.region = Some(self);
        // A preheader may jump straight to the test at the bottom of the
        // loop. Emit that test again after the first actual body, this time
        // with loop parameters. Keep the outer path and the header marker
        // so leaving the region cannot silently restart the enclosing loop.
        path.retain(|&pc| pc == self.start || !self.contains(pc, cx));
        // The recursive block charges the header instruction.
        cx.budget += 1;
        let body = if cx.share_tails && self.count > 1 {
            initial.push(self.selector(self.start)?);
            let selector = Value::Slot(state.next);
            state.next += 1;
            let headers = self.headers().collect::<Vec<_>>();
            path.extend(&headers);
            select_header(
                state,
                selector,
                0..headers.len(),
                depth + 1,
                &mut |state, index, level| {
                    let entry = headers[index];
                    let mut arm_path = path.clone();
                    arm_path.remove(&entry);
                    state.block(code, entry, arm_path, level, cx)
                },
            )?
        } else if self.count != 0 {
            // Continue targets the nearest IR loop. Keep the two-header
            // selector boolean, and use an ordinal for more destinations.
            // Mark all other headers visited, so even a fallthrough to a
            // new header passes the current state exactly once.
            initial.push(self.selector(self.start)?);
            let selector = Value::Slot(state.next);
            state.next += 1;
            path.extend(self.headers());
            let mut arms = Vec::with_capacity(self.count);
            for (index, entry) in self.headers().take(self.count).enumerate() {
                let mut b = Builder { state, ops: vec![] };
                let condition = if self.count == 1 {
                    selector
                } else {
                    b.bin(B::Eq, selector, (index as u32).into())
                };
                state = b.state;
                let mut arm_path = path.clone();
                arm_path.remove(&entry);
                let yes = state.block(code, entry, arm_path, depth + 2 + index, cx)?;
                arms.push((b.ops, condition, yes));
            }
            let last = self.inner[self.count - 1];
            path.remove(&last);
            let mut body = state.block(code, last, path, depth + 1 + self.count, cx)?;
            while let Some((ops, condition, yes)) = arms.pop() {
                body = Block {
                    ops,
                    exit: Exit::Branch {
                        condition,
                        yes: Box::new(yes),
                        no: Box::new(body),
                    },
                };
            }
            body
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

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Cleanup {
    #[default]
    Known,
    Site(u32),
    Ambiguous,
}

#[derive(Clone, Copy, Default)]
struct Stack {
    offset: i32,
    cleanup: Cleanup,
    // Used only to avoid splitting a shared tail across a live x87 value.
    // The actual loop boundary still checks the full floating-point state.
    fp_delta: i32,
    fp_conflict: bool,
    status_ax: bool,
}

impl Stack {
    // At a join, both paths must produce the same ESP. A backedge
    // must also match the loop entry. Only one unresolved site on
    // one side gives us a unique cleanup to try. Reject this pass
    // either way so every edge is checked again with the contract.
    fn merge(&mut self, other: Self, cx: &mut Context<'_>) -> Option<()> {
        if self.offset != other.offset {
            let (pc, deficit) = match (self.cleanup, other.cleanup) {
                (Cleanup::Known, Cleanup::Site(pc)) => (pc, self.offset.checked_sub(other.offset)?),
                (Cleanup::Site(pc), Cleanup::Known) => (pc, other.offset.checked_sub(self.offset)?),
                _ => return None,
            };
            let bytes = u16::try_from(deficit).ok()?;
            cx.loop_cleanup.get_or_insert((pc, bytes));
            return None;
        }
        if self.cleanup != other.cleanup {
            self.cleanup = Cleanup::Ambiguous;
        }
        self.fp_conflict |= other.fp_conflict || self.fp_delta != other.fp_delta;
        self.status_ax |= other.status_ax;
        Some(())
    }
}

pub(super) struct Plan {
    region: Region,
    members: Option<BTreeSet<u32>>,
}

impl Plan {
    pub(super) fn lower(
        self,
        state: State,
        code: &BTreeMap<u32, Instruction>,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        // An exit may start its own loop. Restore the caller's membership
        // before lowering the next arm, even if an input or callee is missing.
        let outer = std::mem::replace(&mut cx.loop_members, self.members);
        let result = self.region.lower(state, code, path, depth, cx);
        cx.loop_members = outer;
        result
    }
}

struct Order {
    ranks: BTreeMap<u32, usize>,
    // Keep privately decoded switch blocks out of function discovery.
    private: BTreeMap<u32, Instruction>,
    cases: BTreeMap<u32, Vec<u32>>,
}

// A loop can leave via several short paths, each adjusting a different
// register before jumping to the same exit. Include those paths in the
// dataflow scan, stopping just before the common continuation. Interior
// nodes have one predecessor and one successor, so walks cannot overlap.
fn include_exit_paths(
    code: &BTreeMap<u32, Instruction>,
    parents: &BTreeMap<u32, Vec<u32>>,
    members: &mut BTreeSet<u32>,
) {
    let mut extra = Vec::new();
    for (tail, edges) in parents {
        if edges.len() < 2 || members.contains(tail) {
            continue;
        }
        let start = extra.len();
        let mut paths = 0;
        for &edge in edges {
            let mut pc = edge;
            let before = extra.len();
            while !members.contains(&pc) && extra.len() - before < parents.len() {
                let Some([pred]) = parents.get(&pc).map(Vec::as_slice) else {
                    break;
                };
                let Some(i) = code.get(&pc) else { break };
                if i.has_rep_prefix()
                    || i.has_repne_prefix()
                    || !(i.flow_control() == FlowControl::Next
                        || (direct_branch(i) && i.is_jmp_short_or_near()))
                {
                    break;
                }
                extra.push(pc);
                pc = *pred;
            }
            if members.contains(&pc) {
                paths += 1;
            } else {
                extra.truncate(before);
            }
        }
        if paths < 2 {
            extra.truncate(start);
        }
    }
    members.extend(extra);
}

// On a cycle retry, separate blocks that can return to the header from
// shared exits, independent of where the compiler placed them. Reverse
// postorder makes every edge except DFS backedges a forward dataflow edge.
fn loop_order(code: &BTreeMap<u32, Instruction>, start: u32, cx: &Context<'_>) -> Option<Order> {
    let mut fuel = cx.budget + 1;
    let mut table_fuel = fuel;
    let mut private = BTreeMap::new();
    let mut cases = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut parents = BTreeMap::<u32, Vec<u32>>::new();
    let mut postorder = Vec::new();
    let mut work = vec![(start, cx.in_case, false)];
    while let Some((pc, in_case, finish)) = work.pop() {
        if finish {
            postorder.push(pc);
            continue;
        }
        if !seen.insert(pc) {
            continue;
        }
        fuel = fuel.checked_sub(1)?;
        let i = match code.get(&pc) {
            Some(i) => i,
            None if in_case => private.entry(pc).or_insert(switch::decode(cx.image?, pc)?),
            None => return None,
        };
        // Only the range-check recognizer and the proof over all paths can
        // supply edges for an indirect jump. Lowering still consumes its
        // original budget and checks the live target before entering any case.
        if i.mnemonic() == M::Cmp
            && cx.profile.analysis.jump_tables
            && let Some(image) = cx.image
            && let Some(table) = switch::table(image, i, &mut table_fuel)
            && cases.insert(table.jump.ip32(), table.cases).is_some()
        {
            return None;
        }
        if i.is_jmp_near_indirect()
            && cx.profile.analysis.jump_tables
            && !cases.contains_key(&pc)
            && let Some(image) = cx.image
            && let Some(targets) = bounds::proven(image, cx.entry, i, &mut table_fuel)
        {
            cases.insert(pc, targets);
        }
        work.push((pc, in_case, true));
        let mut edge = |child, private_arm| {
            parents.entry(child).or_default().push(pc);
            work.push((child, private_arm, false));
        };
        if direct_branch(i) {
            edge(i.near_branch32(), in_case);
            if !i.is_jmp_short_or_near() {
                edge(i.next_ip32(), in_case);
            }
        } else {
            match i.flow_control() {
                FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => {
                    edge(i.next_ip32(), in_case)
                }
                FlowControl::IndirectBranch => {
                    for &target in cases.get(&pc)? {
                        edge(target, true);
                    }
                }
                FlowControl::Return => {}
                _ => return None,
            }
        }
    }
    let mut members = BTreeSet::new();
    let mut todo = parents.get(&start)?.clone();
    while let Some(pc) = todo.pop() {
        if members.insert(pc) {
            todo.extend(parents.get(&pc).into_iter().flatten().copied());
        }
    }
    if cx.share_tails {
        include_exit_paths(code, &parents, &mut members);
    }
    Some(Order {
        ranks: postorder
            .into_iter()
            .rev()
            .filter(|pc| members.contains(pc))
            .enumerate()
            .map(|(index, pc)| (pc, index))
            .collect(),
        private,
        cases,
    })
}

/// Follow forward edges in scan order. At a join, a register is defined
/// only if every predecessor wrote it. Exits can still use the old value.
pub(super) fn discover(
    code: &BTreeMap<u32, Instruction>,
    start: u32,
    limit: u32,
    cx: &mut Context<'_>,
    direction: Direction,
) -> Option<Plan> {
    let mut info = InstructionInfoFactory::new();
    let order = if cx.loop_exits {
        loop_order(code, start, cx)
    } else {
        None
    };
    let first = if order.is_some() { 0 } else { start as usize };
    let mut pending = BTreeMap::from([((first, start), (0u8, Stack::default()))]);
    let mut written = 0u8;
    let mut xmm = 0u64;
    let mut live = 0u8;
    let mut end = None;
    let mut inner = [0; 32];
    let mut count = 0;
    let mut balanced_headers = BTreeMap::new();
    let mut incoming = BTreeMap::new();
    let mut xmm_preserved = u32::MAX;
    let mut clobber = [0; 8];
    let mut remaining = cx.budget + 1;
    let mut exit_fuel = remaining;
    let mut linear = true;
    while let Some(((position, pc), (mut defined, mut stack))) = pending.pop_first() {
        remaining = remaining.checked_sub(1)?;
        let i = code.get(&pc).or_else(|| order.as_ref()?.private.get(&pc))?;
        if pc != start && stack.offset == 0 && (order.is_some() || cx.headers?.contains_key(&pc)) {
            balanced_headers.insert(pc, defined);
        }
        // DF isn't a loop parameter. A direction write could change the
        // next iteration even if the first iteration was well defined.
        if i.has_repne_prefix() || matches!(i.mnemonic(), M::Cld | M::Std) {
            return None;
        }
        if i.has_rep_prefix() {
            // Only split a proven member of the loop, and only where
            // resuming it with the loop's original ESP is valid.
            let (copy, _) = string_op(i)?;
            if order.is_none() || stack.offset != 0 || direction == Direction::Unknown {
                return None;
            }
            if pc != start && !inner[..count].contains(&pc) {
                *inner.get_mut(count)? = pc;
                count += 1;
            }
            // With a zero count neither index changes. Carry both their
            // initial values and the count through the implicit backedge.
            let updates = (1 << 1) | (1 << 7) | if copy { 1 << 6 } else { 0 };
            written |= updates;
            live |= updates & !defined;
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
        linear &= call || i.flow_control() == FlowControl::Next;
        let delta = match i.code() {
            Code::Pushad => Some(-32),
            Code::Popad => Some(32),
            Code::Push_r32 | Code::Push_rm32 | Code::Pushd_imm32 | Code::Pushd_imm8 => Some(-4),
            Code::Pop_r32 | Code::Pop_rm32 if i.op0_register() != Register::ESP => Some(4),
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
                // A backward jump into a shared epilogue also seeds a
                // prospective header. If the call falls straight through
                // to RET before the branch, there is no path back here.
                // Let the regular lift handle the call in caller scope.
                if (pc == start || linear)
                    && returns_before(code, i.next_ip32(), limit, &mut exit_fuel)
                {
                    return None;
                }
                let target = i.near_branch32();
                live |= !defined;
                if indirect || cx.is_open(target) {
                    if cx.profile.target.abi == profile::Abi::Auto
                        && cx.host_sites.is_none_or(|sites| !sites.contains_key(&pc))
                    {
                        stack.cleanup = match stack.cleanup {
                            Cleanup::Known => Cleanup::Site(pc),
                            _ => Cleanup::Ambiguous,
                        };
                    }
                }
                if let Some(cleanup) = if indirect {
                    Some(cx.indirect_cleanup(pc))
                } else {
                    cx.bridge(pc, target)
                } {
                    let state = cx.exchange(pc, (!indirect).then_some(target));
                    if !indirect && !cx.settled {
                        cx.linked.insert(target);
                        cx.sites.insert(pc, state);
                    }
                    if state.xmm {
                        xmm |= u64::from(u32::MAX);
                    } else {
                        xmm_preserved = 0;
                        clobber = [pc; 8];
                    }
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
                    cx.linked.insert(target);
                    // Returned lanes are defined after the call like any write.
                    xmm |= u64::from(abi.xmm_outputs);
                    let known = abi.xmm_preserved | abi.xmm_outputs;
                    if known != u32::MAX {
                        xmm_preserved &= known;
                        for (reg, site) in clobber.iter_mut().enumerate() {
                            if (known >> (4 * reg)) & 0xf != 0xf {
                                *site = pc;
                            }
                        }
                    }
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
        stack.offset = stack.offset.wrapping_add(delta.unwrap_or(0));
        let regs = info.info(i).used_registers();
        if cx.share_tails {
            let change = i.fpu_stack_increment_info();
            stack.fp_delta += change.increment();
            stack.fp_conflict |= change.conditional();
            if i.code() == Code::Fnstsw_AX {
                stack.status_ax = true;
            } else if regs.iter().any(|r| {
                matches!(r.register(), Register::EAX | Register::AX)
                    && r.access() == OpAccess::Write
            }) {
                stack.status_ax = false;
            }
        }
        let mut writes = 0u8;
        for reg in regs {
            let r = reg.register();
            if r.is_mm() {
                if !matches!(
                    reg.access(),
                    OpAccess::Read | OpAccess::CondRead | OpAccess::NoMemAccess
                ) {
                    xmm |= 0b11 << (32 + 2 * r.number());
                }
                continue;
            }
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
                Stack::default().merge(stack, cx)?;
                end = Some(pc);
                return Some(());
            }
            if cx.share_tails && order.is_some() {
                let (first, shared, balanced) = incoming.entry(target).or_insert((pc, false, true));
                *shared |= *first != pc;
                *balanced &= stack.offset == 0
                    && stack.fp_delta == 0
                    && !stack.fp_conflict
                    && !stack.status_ax;
            }
            let next = match &order {
                Some(order) => order.ranks.get(&target).copied(),
                None if target < start
                    || target > limit
                    || (target < pc && returns_before(code, target, pc, &mut exit_fuel)) =>
                {
                    None
                }
                None => Some(target as usize),
            };
            let Some(next) = next else {
                live |= !defined;
                return Some(());
            };
            if next <= position {
                // Only resume an already scanned header. Both its
                // forward predecessors and its latches must agree on ESP.
                let forward = *balanced_headers.get(&target)?;
                Stack::default().merge(stack, cx)?;
                // A latch can bypass a definition on the forward path.
                live |= forward & !defined;
                if !inner[..count].contains(&target) {
                    *inner.get_mut(count)? = target;
                    count += 1;
                }
            } else {
                let (mask, prior) = pending.entry((next, target)).or_insert((defined, stack));
                prior.merge(stack, cx)?;
                *mask &= defined;
            }
            Some(())
        };
        if direct_branch(i) {
            edge(i.near_branch32())?;
            if !i.is_jmp_short_or_near() {
                edge(i.next_ip32())?;
            }
        } else if let Some(targets) = order.as_ref().and_then(|order| order.cases.get(&pc)) {
            for &target in targets {
                edge(target)?;
            }
        } else if i.flow_control() == FlowControl::Next || call {
            edge(i.next_ip32())?;
        } else {
            return None;
        }
    }
    let end = end?;
    if order.is_none() && count != 0 && end != limit {
        return None;
    }
    // On an expansion retry only, let repeated edges resume one copy of
    // their common suffix. This also covers a shared exit just outside the
    // loop. As at a real backedge, no pending stack adjustment may cross
    // the boundary. The fresh arm must define any flags it consumes.
    for (target, (_, shared, balanced)) in incoming {
        if shared
            && balanced
            && count < inner.len()
            && !inner[..count].contains(&target)
            && let Some(i) = code.get(&target)
            && i.rflags_read() == 0
            && i.flow_control() != FlowControl::Return
        {
            inner[count] = target;
            count += 1;
        }
    }
    Some(Plan {
        members: order.map(|order| order.ranks.into_keys().collect()),
        region: Region {
            start,
            end,
            inner,
            count,
            // A write in the outer body can kill a register on entry while
            // the inner backedge still needs to carry it between iterations.
            carried: if count != 0 { written } else { written & live },
            live_in: live,
            xmm,
            xmm_preserved,
            clobber,
            fp: 0,
            direction,
        },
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
