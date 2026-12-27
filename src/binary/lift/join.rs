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

// If either arm clobbers conditions, discard them only where the next consumer
// cannot observe the old condition. Ordinary lowering still checks each use.
fn conditions_dead(code: &CodeMap, mut pc: u32, mut open: Conditions) -> bool {
    for _ in 0..16 {
        let Some(i) = code.get(&pc) else { return false };
        if open.read_by(i) {
            return false;
        }
        open = open.after(i);
        if open == Conditions::NONE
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
            if !allowed(i, *pc) {
                return None;
            }
            if i.is_jmp_short_or_near() {
                continue;
            }
            b.state.check_volatile(i).ok()?;
            b.instruction(i, target).ok()?;
        }
        b.restore_stack_slot(self.regs[4]);
        Some(b)
    }

    pub(super) fn join(
        self,
        code: &CodeMap,
        taken: u32,
        fallthrough: u32,
        path: &BTreeSet<u32>,
        depth: usize,
        cx: &Context<'_>,
    ) -> Option<Join> {
        let left = trace(code, taken, path, cx);
        let right = trace(code, fallthrough, path, cx);
        let direct = left
            .iter()
            .enumerate()
            .find_map(|(a, pc)| right.iter().position(|other| other == pc).map(|b| (a, b)));
        let (pc, yes, no, visited) = if let Some((a, b)) = direct {
            let pc = left[a];
            if a + b == 0 || a + b >= cx.budget || code[&pc].flow_control() == FlowControl::Return {
                return None;
            }
            let visited: Vec<_> = left[..a].iter().chain(&right[..b]).copied().collect();
            if let Some(region) = self.region
                && visited.iter().any(|at| !region.contains(*at, cx))
            {
                return None;
            }
            let yes = self.straight(code, &left[..a], &cx.profile.target)?;
            let no = self.straight(code, &right[..b], &cx.profile.target)?;
            (pc, yes.into(), no.into(), visited)
        } else {
            if !cx.profile.analysis.nested_joins
                || ![left.last()?, right.last()?]
                    .iter()
                    .any(|at| code[*at].is_jcc_short_or_near())
            {
                return None;
            }
            let window = Window::build(code, [taken, fallthrough], path, cx);
            let pc = window.common(taken, fallthrough)?;
            if code[&pc].flow_control() == FlowControl::Return {
                return None;
            }
            let mut search = Search {
                code,
                cx,
                window,
                visited: Vec::new(),
            };
            // Leave room under the IR depth limit even at the maximum
            // configured nesting and flat-continuation budgets.
            let yes = search.arm(self, taken, pc, depth + 1, 6)?;
            let no = search.arm(self, fallthrough, pc, depth + 1, 6)?;
            (pc, yes, no, search.visited)
        };
        let (state, yes, no) = self.merge(code, pc, yes, no, &visited, cx.share_tails)?;
        Some(Join {
            pc,
            state,
            yes,
            no,
            visited,
        })
    }

    fn merge(
        mut self,
        code: &CodeMap,
        pc: u32,
        yes: Arm,
        no: Arm,
        visited: &[u32],
        share_tails: bool,
    ) -> Option<(State, Block, Block)> {
        // Preserve the provenance used for stack and FP validation.
        for arm in [&yes.state, &no.state] {
            if arm.regs[4] != self.regs[4]
                || arm.fp != self.fp
                || arm.direction != self.direction
                || arm.status_ax != self.status_ax
                || arm.volatile != self.volatile
            {
                return None;
            }
        }
        let changed = visited.iter().map(|at| Conditions::changed(&code[at]));
        let changed = changed.fold(Conditions::NONE, |a, b| Conditions {
            flags: a.flags || b.flags,
            status: a.status || b.status,
        });
        if changed != Conditions::NONE && !conditions_dead(code, pc, changed) {
            return None;
        }
        if changed.flags {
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
                // A missing lane cannot supply a value. On the retry let
                // the continuation prove it is dead or overwrite it before
                // use. A live read still requires the extended signature.
                _ if share_tails => None,
                _ => return None,
            };
        }
        self.next += y.len();
        Some((self, yes.finish(y), no.finish(n)))
    }
}

impl Builder {
    // A branch may push and pop a temporary. Follow only the arithmetic
    // that produced its final ESP, retaining every intervening guest access.
    // Never equate a popped word with the value at the earlier store.
    pub(super) fn restore_stack_slot(&mut self, incoming: Value) {
        let mut sp = self.state.regs[4];
        if sp == incoming {
            return;
        }
        let mut delta = 0u32;
        let mut next = self.state.next;
        for &op in self.ops.iter().rev() {
            if !op.produces_value() {
                continue;
            }
            next -= 1;
            if sp != Value::Slot(next) {
                continue;
            }
            let Op::Binary(kind, base, Value::Literal(Type::U32, n)) = op else {
                return;
            };
            delta = match kind {
                B::Add => delta.wrapping_add(n as u32),
                B::Sub => delta.wrapping_sub(n as u32),
                _ => return,
            };
            sp = base;
            if sp == incoming {
                if delta == 0 {
                    self.state.regs[4] = incoming;
                }
                return;
            }
        }
    }
}

fn allowed(i: &Instruction, pc: u32) -> bool {
    !((i.has_segment_prefix() && i.mnemonic() != M::Nop)
        || i.has_lock_prefix()
        || i.has_rep_prefix()
        || i.has_repne_prefix()
        || i.is_invalid()
        || i.code_size() != CodeSize::Code32
        || i.ip32() != pc
        || compare::decode(i).is_some()
        || loops::string_op(i).is_some()
        || !ControlChange::hosted(i.mnemonic())
            && ControlChange::detect(i.mnemonic())
                .and_then(ControlChange::blocker)
                .is_some())
}

// A bounded postdominator search. A frontier node contributes only itself:
// we cannot assume that code past a call, loop or missing instruction rejoins.
struct Window {
    pcs: Vec<u32>,
    ids: BTreeMap<u32, usize>,
    required: Vec<u128>,
}

impl Window {
    fn build(code: &CodeMap, starts: [u32; 2], path: &BTreeSet<u32>, cx: &Context<'_>) -> Self {
        let mut pcs = Vec::new();
        let mut ids = BTreeMap::new();
        let mut pending = std::collections::VecDeque::from(starts);
        let mut edges = Vec::new();
        while let Some(pc) = pending.pop_front() {
            if pcs.len() >= (cx.budget + 1).min(128) {
                break;
            }
            if ids.contains_key(&pc) || path.contains(&pc) {
                continue;
            }
            let Some(i) = code.get(&pc) else { continue };
            ids.insert(pc, pcs.len());
            pcs.push(pc);
            let successors = if cx.headers.is_some_and(|h| h.contains_key(&pc)) {
                None
            } else if direct_branch(i) && i.is_jcc_short_or_near() {
                Some([i.near_branch32(), i.next_ip32()])
            } else if direct_branch(i) && i.is_jmp_short_or_near() {
                Some([i.near_branch32(); 2])
            } else if i.flow_control() == FlowControl::Next {
                Some([i.next_ip32(); 2])
            } else {
                None
            };
            if let Some([a, b]) = successors {
                pending.push_back(a);
                if a != b {
                    pending.push_back(b);
                }
            }
            edges.push(successors);
        }
        let edges: Vec<_> = edges
            .into_iter()
            .map(|edge| {
                let [a, b] = edge?;
                Some((*ids.get(&a)?, *ids.get(&b)?))
            })
            .collect();
        // Grow from singleton sets. A cycle cannot make its exit mandatory
        // just because all terminating paths reach it.
        let mut required: Vec<_> = (0..pcs.len()).map(|i| 1u128 << i).collect();
        loop {
            let mut changed = false;
            for (i, edge) in edges.iter().enumerate().rev() {
                let Some((a, b)) = *edge else { continue };
                let shared = required[a] & required[b];
                changed |= shared & !required[i] != 0;
                required[i] |= shared;
            }
            if !changed {
                break;
            }
        }
        Self { pcs, ids, required }
    }

    fn common(&self, a: u32, b: u32) -> Option<u32> {
        let mut bits = self.required[*self.ids.get(&a)?] & self.required[*self.ids.get(&b)?];
        // The earliest common block must also reach all later common blocks.
        let common = bits;
        while bits != 0 {
            let id = bits.trailing_zeros() as usize;
            if self.required[id] & common == common {
                return Some(self.pcs[id]);
            }
            bits &= bits - 1;
        }
        None
    }
}

struct Search<'a, 'b> {
    code: &'a CodeMap,
    cx: &'a Context<'b>,
    window: Window,
    visited: Vec<u32>,
}

// Each arm owns its operations. Fill in the final yield only after comparing
// both end states, including when a nested conditional ends at the same pc.
struct Arm {
    state: State,
    block: Block,
}

impl Arm {
    fn finish(mut self, values: Vec<Value>) -> Block {
        let mut end = &mut self.block;
        loop {
            match &mut end.exit {
                Exit::Join { next, .. } => end = next,
                Exit::Yield(out) => {
                    *out = values;
                    break;
                }
                _ => unreachable!(),
            }
        }
        self.block
    }
}

impl From<Builder> for Arm {
    fn from(b: Builder) -> Self {
        Self {
            state: b.state,
            block: Block {
                ops: b.ops,
                exit: Exit::Yield(Vec::new()),
            },
        }
    }
}

impl Search<'_, '_> {
    fn arm(
        &mut self,
        state: State,
        mut pc: u32,
        end: u32,
        depth: usize,
        levels: usize,
    ) -> Option<Arm> {
        let mut b = Builder {
            state,
            ops: Vec::new(),
        };
        // A corrupt graph must not be able to loop inside speculative lifting.
        let mut seen = 0u128;
        while pc != end {
            let bit = 1u128 << *self.window.ids.get(&pc)?;
            if seen & bit != 0 || self.visited.len() + 1 >= self.cx.budget.min(256) {
                return None;
            }
            seen |= bit;
            if state
                .region
                .is_some_and(|region| !region.contains(pc, self.cx))
                || self.cx.headers.is_some_and(|h| h.contains_key(&pc))
            {
                return None;
            }
            self.visited.push(pc);
            let i = self.code.get(&pc)?;
            if !allowed(i, pc) {
                return None;
            }
            if i.is_jcc_short_or_near() && direct_branch(i) {
                if depth >= self.cx.profile.analysis.max_branch_depth || levels == 0 {
                    return None;
                }
                b.state.check_volatile(i).ok()?;
                let condition = b.condition(i.condition_code()).ok()?;
                b.restore_stack_slot(state.regs[4]);
                let target = i.near_branch32();
                let fallthrough = i.next_ip32();
                let meet = self.window.common(target, fallthrough)?;
                let start = self.visited.len();
                let yes = self.arm(b.state, target, meet, depth + 1, levels - 1)?;
                let no = self.arm(b.state, fallthrough, meet, depth + 1, levels - 1)?;
                let (merged, yes, no) = b.state.merge(
                    self.code,
                    meet,
                    yes,
                    no,
                    &self.visited[start..],
                    self.cx.share_tails,
                )?;
                let next = self.arm(merged, meet, end, depth, levels - 1)?;
                return Some(Arm {
                    state: next.state,
                    block: Block {
                        ops: b.ops,
                        exit: Exit::Join {
                            condition,
                            yes: Box::new(yes),
                            no: Box::new(no),
                            next: Box::new(next.block),
                        },
                    },
                });
            }
            if i.is_jmp_short_or_near() && direct_branch(i) {
                pc = i.near_branch32();
            } else if i.flow_control() == FlowControl::Next {
                b.state.check_volatile(i).ok()?;
                b.instruction(i, &self.cx.profile.target).ok()?;
                pc = i.next_ip32();
            } else {
                return None;
            }
        }
        b.restore_stack_slot(state.regs[4]);
        Some(b.into())
    }
}
