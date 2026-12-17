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
        if depth > cx.profile.analysis.max_branch_depth {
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
