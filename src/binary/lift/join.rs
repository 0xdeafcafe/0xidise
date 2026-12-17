//! Recognise a local diamond before recursively copying its tail. No CFG
//! edits or global labels: a different incoming path keeps its own bindings.
use super::*;
use iced_x86::FlowControl;

type CodeMap = BTreeMap<u32, Instruction>;

pub(super) struct Join {
    pc: u32,
    state: State,
    yes: Block,
    no: Block,
    visited: Vec<u32>,
}

impl Join {
    pub(super) fn lower(
        self,
        condition: Value,
        code: &CodeMap,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        cx.budget -= self.visited.len();
        path.extend(self.visited);
        let next = self.state.continuation(code, self.pc, path, depth, cx)?;
        Ok(Exit::Join {
            condition,
            yes: Box::new(self.yes),
            no: Box::new(self.no),
            next: Box::new(next),
        })
    }
}

// Include the endpoint (even a call, loop header or another branch), but
// never walk through one. Missing case bytes take the regular lowering path.
fn trace(code: &CodeMap, mut pc: u32, path: &BTreeSet<u32>, cx: &Context<'_>) -> Vec<u32> {
    let mut trace = Vec::new();
    for _ in 0..=cx.budget.min(32) {
        if path.contains(&pc) || trace.contains(&pc) {
            break;
        }
        let Some(i) = code.get(&pc) else { break };
        trace.push(pc);
        if cx.headers.is_some_and(|headers| headers.contains_key(&pc)) {
            break;
        }
        if i.is_jmp_short_or_near() && i.op0_kind() == OpKind::NearBranch32 {
            pc = i.near_branch32();
        } else if i.flow_control() == FlowControl::Next {
            pc = i.next_ip32();
        } else {
            break;
        }
    }
    trace
}

// If either arm clobbers flags, discard them only where the next consumer
// cannot observe the old condition. Ordinary lowering still checks each use.
fn flags_dead(code: &CodeMap, mut pc: u32) -> bool {
    for _ in 0..16 {
        let Some(i) = code.get(&pc) else { return false };
        if i.rflags_read() != 0 {
            return false;
        }
        if i.rflags_modified() != 0
            || matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall | FlowControl::Return
            )
        {
            return true;
        }
        if i.flow_control() != FlowControl::Next {
            return false;
        }
        pc = i.next_ip32();
    }
    false
}

// A straight-line early return leaves the opposite arm at the current
// indentation level. Look ahead only to classify it; lower it normally.
pub(super) fn returns(code: &CodeMap, mut pc: u32) -> bool {
    for _ in 0..16 {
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

impl State {
    // Calls, joins and code after early returns stay at the same nesting
    // level in Rust. Limit these separately to keep the IR tree below 64.
    pub(super) fn continuation(
        self,
        code: &CodeMap,
        pc: u32,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Block> {
        if !cx.profile.analysis.branch_joins || cx.continuations >= 24 {
            return self.block(code, pc, path, depth + 1, cx);
        }
        cx.continuations += 1;
        let result = self.block(code, pc, path, depth, cx);
        cx.continuations -= 1;
        result
    }

    fn straight(self, code: &CodeMap, arm: &[u32], target: &Target) -> Option<Builder> {
        let mut b = Builder {
            state: self,
            ops: Vec::new(),
        };
        for pc in arm {
            let i = code.get(pc)?;
            if i.has_segment_prefix()
                || i.has_lock_prefix()
                || i.has_rep_prefix()
                || i.has_repne_prefix()
                || i.is_invalid()
                || i.code_size() != CodeSize::Code32
                || i.ip32() != *pc
                || compare::decode(i).is_some()
                || loops::string_op(i).is_some()
                || ControlChange::detect(i.mnemonic())
                    .and_then(ControlChange::blocker)
                    .is_some()
            {
                return None;
            }
            if i.is_jmp_short_or_near() {
                continue;
            }
            b.state.check_volatile(i).ok()?;
            b.instruction(i, target).ok()?;
        }
        // Never convert a stack adjustment or an FP stack value into an
        // opaque parameter. The validator needs their original provenance.
        (b.state.regs[4] == self.regs[4]
            && b.state.fp == self.fp
            && b.state.direction == self.direction
            && b.state.status_ax == self.status_ax
            && b.state.volatile == self.volatile)
            .then_some(b)
    }

    pub(super) fn join(
        mut self,
        code: &CodeMap,
        taken: u32,
        fallthrough: u32,
        path: &BTreeSet<u32>,
        cx: &Context<'_>,
    ) -> Option<Join> {
        let left = trace(code, taken, path, cx);
        let right = trace(code, fallthrough, path, cx);
        let (a, b) = left
            .iter()
            .enumerate()
            .find_map(|(a, pc)| right.iter().position(|other| other == pc).map(|b| (a, b)))?;
        let pc = left[a];
        // Don't obscure a plain conditional return or a range idiom.
        if a + b == 0 || a + b >= cx.budget || code[&pc].flow_control() == FlowControl::Return {
            return None;
        }
        let visited: Vec<_> = left[..a].iter().chain(&right[..b]).copied().collect();
        if let Some(region) = self.region
            && visited
                .iter()
                .any(|at| !(region.start..=region.end).contains(at))
        {
            return None;
        }
        let yes = self.straight(code, &left[..a], &cx.profile.target)?;
        let no = self.straight(code, &right[..b], &cx.profile.target)?;
        if visited.iter().any(|at| code[at].rflags_modified() != 0) {
            if !flags_dead(code, pc) {
                return None;
            }
            self.flags = None;
        }
        let outer = self.next;
        let mut y = Vec::new();
        let mut n = Vec::new();
        let mut merge = |left: Value, right: Value| {
            // Equal slot numbers in two private scopes do not alias.
            if left == right && !matches!(left, Value::Slot(i) if i >= outer) {
                return left;
            }
            let slot = Value::Slot(outer + y.len());
            y.push(left);
            n.push(right);
            slot
        };
        for (i, dst) in self.regs.iter_mut().enumerate() {
            *dst = merge(yes.state.regs[i], no.state.regs[i]);
        }
        for (i, dst) in self.xmm.iter_mut().flatten().enumerate() {
            let lane = |state: &State| state.xmm[i / 4][i % 4];
            *dst = match (lane(&yes.state), lane(&no.state)) {
                (Some(a), Some(b)) => Some(merge(a, b)),
                (None, None) => None,
                _ => return None,
            };
        }
        self.next += y.len();
        Some(Join {
            pc,
            state: self,
            visited,
            yes: Block {
                ops: yes.ops,
                exit: Exit::Yield(y),
            },
            no: Block {
                ops: no.ops,
                exit: Exit::Yield(n),
            },
        })
    }
}
