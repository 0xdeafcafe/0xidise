//! Keep the input range check, then branch on the destination read from
//! guest memory. Image bytes bound the case set, never replace a guest load.
use super::super::calls::switch::Table;
use super::*;

impl Builder {
    fn setup(
        &mut self,
        ops: &[Instruction],
        path: &mut BTreeSet<u32>,
        cx: &mut Context<'_>,
    ) -> Result<()> {
        for i in ops {
            cx.pc = i.ip32();
            if !path.insert(cx.pc) {
                return Err("cycle");
            }
            self.state.check_volatile(i)?;
            self.instruction(i, &cx.profile.target)?;
        }
        Ok(())
    }

    pub(super) fn dispatch(
        &mut self,
        table: Table,
        code: &BTreeMap<u32, Instruction>,
        mut path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        for i in table
            .before_guard
            .iter()
            .chain([&table.guard])
            .chain(&table.setup)
            .chain([&table.jump])
        {
            if !code.contains_key(&i.ip32()) {
                cx.private_code.insert(i.ip32(), i.next_ip32());
            }
        }
        self.setup(&table.before_guard, &mut path, cx)?;
        if !path.insert(table.guard.ip32()) {
            return Err("cycle");
        }
        let condition = self.condition(table.guard.condition_code())?;
        let yes = self.state.block(
            code,
            table.guard.near_branch32(),
            path.clone(),
            depth + 1,
            cx,
        )?;
        // Only the in-range edge executes the setup and table read.
        let mut arm = Builder {
            state: self.state,
            ops: vec![],
        };
        arm.setup(&table.setup, &mut path, cx)?;
        cx.pc = table.jump.ip32();
        if !path.insert(cx.pc) {
            return Err("cycle");
        }
        arm.state.check_volatile(&table.jump)?;
        let target = arm.operand(&table.jump, 0)?;
        let outer = std::mem::replace(&mut cx.in_case, true);
        let no = arm.cases(target, &table.cases, code, path, depth + 1, cx);
        cx.in_case = outer;
        Ok(Exit::Branch {
            condition,
            yes: Box::new(yes),
            no: Box::new(no?),
        })
    }

    fn cases(
        mut self,
        target: Value,
        cases: &[u32],
        code: &BTreeMap<u32, Instruction>,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Block> {
        cx.require_cases(cases, code);
        if depth > cx.profile.analysis.max_branch_depth && !cx.blocks {
            return Err("branch nesting limit");
        }
        if let [expected] = cases {
            // Previous tests excluded other cases, but memory may have changed.
            self.ops.push(Op::CheckTarget {
                actual: target,
                expected: *expected,
            });
            let body = self.state.block(code, *expected, path, depth, cx)?;
            self.ops.extend(body.ops);
            return Ok(Block {
                ops: self.ops,
                exit: body.exit,
            });
        }
        // Short equality chains become a Rust match. Split large tables into
        // balanced groups so a wide switch cannot exhaust the compiler stack.
        let split = if cases.len() > 8 { cases.len() / 2 } else { 1 };
        let (left, right) = cases.split_at(split);
        let condition = if split == 1 {
            self.bin(B::Eq, target, left[0].into())
        } else {
            self.bin(B::Ult, target, right[0].into())
        };
        let child = || Builder {
            state: self.state,
            ops: vec![],
        };
        let yes = if split == 1 {
            self.state
                .block(code, left[0], path.clone(), depth + 1, cx)?
        } else {
            child().cases(target, left, code, path.clone(), depth + 1, cx)?
        };
        let no = child().cases(target, right, code, path, depth + 1, cx)?;
        Ok(Block {
            ops: self.ops,
            exit: Exit::Branch {
                condition,
                yes: Box::new(yes),
                no: Box::new(no),
            },
        })
    }
}

impl Builder {
    // Limit the proof to definitions in this block. Reaching the jump
    // directly, or writing even part of the index, invalidates the proof.
    fn local_definition(&self, value: Value) -> Option<Op> {
        let Value::Slot(slot) = value else {
            return None;
        };
        let distance = self.state.next.checked_sub(slot)?.checked_sub(1)?;
        self.ops
            .iter()
            .rev()
            .copied()
            .filter(|op| op.produces_value())
            .nth(distance)
    }

    /// Destinations of a switch whose selector and table are both evident.
    /// None leaves the jump to the host.
    pub(super) fn indexed_targets(
        &self,
        jump: &Instruction,
        path: &BTreeSet<u32>,
        cx: &mut Context<'_>,
    ) -> Option<Vec<u32>> {
        let reg = jump.memory_index();
        if jump.op0_kind() != OpKind::Memory
            || jump.memory_base() != Register::None
            || !reg.is_gpr32()
            || jump.memory_index_scale() != 4
        {
            return None;
        }
        // A bound on every path from the entry gives the exact set.
        if let Some(cases) = cx.image.and_then(|image| {
            super::super::calls::bounds::proven(image, cx.entry, jump, &mut cx.budget)
        }) {
            return Some(cases);
        }
        let input = self.state.regs[index(reg).ok()?];
        let mask = match self.local_definition(input) {
            Some(Op::Binary(B::And, _, Value::Literal(Type::U32, mask))) => Some(mask as u32),
            // A narrow switch selector may be signed and may come from
            // a register. This identifies a dispatch, not a range proof.
            // Negative indices still use the original wrapping address.
            Some(Op::Cast(Cast::ZeroExtend | Cast::SignExtend, src, Type::U32))
                if matches!(
                    self.local_definition(src),
                    Some(
                        Op::Load {
                            ty: Type::U8 | Type::U16,
                            ..
                        } | Op::Cast(Cast::Truncate, _, Type::U8 | Type::U16)
                    )
                ) =>
            {
                None
            }
            // A dispatcher can itself be the entry point. LEA, SUB or
            // DEC can rebase a nonzero first case. These forms have no local
            // range guard. Only the checked destination is authoritative.
            _ if path.len() == 1 => None,
            Some(Op::Binary(B::Add, _, Value::Literal(Type::U32, offset)))
                if (offset as i32) < 0 =>
            {
                None
            }
            Some(Op::Binary(B::Sub, _, Value::Literal(Type::U32, offset)))
                if (offset as i32) > 0 =>
            {
                None
            }
            _ => return None,
        };
        super::super::calls::switch::indexed_cases(
            cx.image?,
            jump.memory_displacement32(),
            mask,
            &mut cx.budget,
        )
    }

    pub(super) fn indexed_dispatch(
        &mut self,
        jump: &Instruction,
        cases: &[u32],
        code: &BTreeMap<u32, Instruction>,
        path: BTreeSet<u32>,
        depth: usize,
        cx: &mut Context<'_>,
    ) -> Result<Exit> {
        let target = self.operand(jump, 0)?;
        let arm = Builder {
            state: self.state,
            ops: vec![],
        };
        let outer = std::mem::replace(&mut cx.in_case, true);
        let body = arm.cases(target, cases, code, path, depth, cx);
        cx.in_case = outer;
        let body = body?;
        self.ops.extend(body.ops);
        Ok(body.exit)
    }
}
