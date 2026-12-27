//! A loop over basic blocks chooses its code by a number in its last slot.
//! Its other slots hold unrelated values in different blocks.
use super::{Binary, Block, Exit, Op, Value};

/// A comparison of a block's number with a literal.
pub(super) struct Test {
    less: bool,
    than: u32,
}

impl Test {
    pub fn holds(&self, block: u32) -> bool {
        if self.less {
            block < self.than
        } else {
            block == self.than
        }
    }
}

/// The test of a branch, if it only looks at the number of the block. `end`
/// is the count of slots after the operations of the body.
pub(super) fn chosen(body: &Block, end: usize, selector: usize) -> Option<Test> {
    let Exit::Branch {
        condition: Value::Slot(condition),
        ..
    } = body.exit
    else {
        return None;
    };
    let made = body.ops.iter().rev().filter(|op| op.produces_value());
    let op = made.clone().nth(end.checked_sub(condition + 1)?)?;
    match *op {
        Op::Binary(
            kind @ (Binary::Eq | Binary::Ult),
            Value::Slot(slot),
            Value::Literal(_, than),
        ) if slot == selector => Some(Test {
            less: kind == Binary::Ult,
            than: than as u32,
        }),
        _ => None,
    }
}

/// Whether a loop starts by choosing its code from its last slot, and every
/// way back gives that slot a literal. A counter would get a state for each
/// value it takes.
pub(super) fn numbered(body: &Block, outer: usize, slots: usize) -> bool {
    let Some(selector) = (outer + slots).checked_sub(1).filter(|_| slots > 0) else {
        return false;
    };
    let own = body.ops.iter().filter(|op| op.produces_value()).count();
    if chosen(body, outer + slots + own, selector).is_none() {
        return false;
    }
    let mut work = vec![body];
    while let Some(block) = work.pop() {
        match &block.exit {
            Exit::Continue(values) => {
                if !matches!(values.last(), Some(Value::Literal(..))) {
                    return false;
                }
            }
            Exit::Branch { yes, no, .. } => work.extend([&**yes, &**no]),
            Exit::Join { next, .. } | Exit::Call { next, .. } | Exit::CallMany { next, .. } => {
                work.push(next);
            }
            // The ways back in there belong to that loop.
            _ => {}
        }
    }
    true
}
