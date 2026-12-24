//! A return path constrains the sum of cleanup bytes at its indirect calls.
//! The same call site must have the same contract on every path.
use std::collections::BTreeMap;

const MAX_PATHS: usize = 256;
const MAX_SITES: usize = 32;
const MAX_OCCURRENCES: usize = 4096;

/// Argument grouping is secondary evidence. Keep the return equations in
/// the system so a caller-side adjustment cannot silently change the split.
pub(super) fn grouped(
    rows: &[(Vec<u32>, i32)],
    cx: &super::Context<'_>,
) -> Option<BTreeMap<u32, u16>> {
    if rows.len() > MAX_PATHS {
        return None;
    }
    let mut budget = MAX_OCCURRENCES;
    let mut groups = BTreeMap::new();
    for (sites, total) in rows {
        budget = budget.checked_sub(sites.len())?;
        let pushed = sites.iter().try_fold(0i32, |sum, pc| {
            let n = *cx.pushed.get(pc)?;
            (n != u16::MAX).then_some(sum + i32::from(n))
        })?;
        let excess = pushed.checked_sub(*total)?;
        if excess != 0 {
            saved_prefix(cx, sites, excess)?;
        }
        for (index, &pc) in sites.iter().enumerate() {
            let mut bytes = cx.pushed[&pc];
            if index == 0 {
                bytes = bytes.checked_sub(u16::try_from(excess).ok()?)?;
            }
            // An empty group must have receiver evidence from the lifter
            // and another group accounting for positive cleanup on this path.
            if bytes == 0 && (*total <= 0 || cx.pushed[&pc] != 0) {
                return None;
            }
            if groups.insert(pc, bytes).is_some_and(|old| old != bytes) || groups.len() > MAX_SITES
            {
                return None;
            }
        }
    }
    let mut augmented = rows.to_vec();
    augmented.extend(groups.into_iter().map(|(pc, n)| (vec![pc], i32::from(n))));
    solve(&augmented)
}

// For a single straight-line frame, match the leading saved registers to
// trailing POPs in reverse order. Refuse other ESP adjustments or hidden calls.
fn saved_prefix(cx: &super::Context<'_>, sites: &[u32], excess: i32) -> Option<()> {
    use Register::{EBP, EBX, EDI, ESI, ESP};
    use iced_x86::{Code, FlowControl, InstructionInfoFactory, Mnemonic, OpAccess, Register};
    if !(4..=16).contains(&excess) || excess % 4 != 0 {
        return None;
    }
    let mut pc = (*cx.push_starts.get(sites.first()?)?)?;
    let image = cx.image?;
    let mut calls = sites.iter();
    let mut saved = Vec::new();
    let mut pushes = 0;
    let mut info = InstructionInfoFactory::new();
    for _ in 0..256 {
        let i = super::switch::decode(image, pc)?;
        match i.code() {
            Code::Pop_r32 => {
                if calls.len() != 0 || pushes != 0 || saved.pop()? != i.op0_register() {
                    return None;
                }
                if saved.is_empty() {
                    return Some(());
                }
            }
            _ if i.mnemonic() == Mnemonic::Push => {
                if calls.len() == sites.len() && pushes < excess {
                    let r = i.op0_register();
                    if !matches!(r, EBX | EBP | ESI | EDI) || saved.contains(&r) {
                        return None;
                    }
                    saved.push(r);
                }
                pushes += 4;
            }
            _ if i.mnemonic() == Mnemonic::Call => {
                if pc != *calls.next()? || pushes != i32::from(*cx.pushed.get(&pc)?) {
                    return None;
                }
                pushes = 0;
            }
            _ if i.flow_control() == FlowControl::Next
                && !info.info(&i).used_registers().iter().any(|r| {
                    r.register().full_register32() == ESP
                        && !matches!(r.access(), OpAccess::Read | OpAccess::CondRead)
                }) => {}
            _ => return None,
        }
        pc = i.next_ip32();
    }
    None
}

fn exact(n: i128, d: i128) -> Option<i128> {
    if n.checked_rem(d)? != 0 {
        return None;
    }
    n.checked_div(d)
}

/// Solve for a single nonnegative u16 cleanup per site. The caller must
/// still relift with these contracts and check actual guest returns.
pub(super) fn solve(rows: &[(Vec<u32>, i32)]) -> Option<BTreeMap<u32, u16>> {
    if rows.len() > MAX_PATHS {
        return None;
    }
    let mut budget = MAX_OCCURRENCES;
    let mut columns = BTreeMap::new();
    let mut pinned = BTreeMap::new();
    for (sites, total) in rows {
        budget = budget.checked_sub(sites.len())?;
        let max = sites.len() as i32 * i32::from(u16::MAX);
        if !(0..=max).contains(total) {
            return None;
        }
        for &pc in sites {
            let next = columns.len();
            columns.entry(pc).or_insert(next);
            if columns.len() > MAX_SITES {
                return None;
            }
            // At either extreme every term is forced, even if the
            // equations alone would leave a free variable.
            if *total == 0 || *total == max {
                pinned.insert(pc, if *total == 0 { 0 } else { u16::MAX });
            }
        }
    }
    let n = columns.len();
    if n == 0 || rows.len() + pinned.len() < n {
        return None;
    }
    let mut matrix = Vec::with_capacity(rows.len() + pinned.len());
    for (pc, bytes) in pinned {
        let mut row = vec![0i128; n + 1];
        row[columns[&pc]] = 1;
        row[n] = bytes.into();
        matrix.push(row);
    }
    for (sites, total) in rows {
        let mut row = vec![0i128; n + 1];
        for pc in sites {
            row[columns[pc]] += 1;
        }
        row[n] = (*total).into();
        matrix.push(row);
    }

    // Fraction-free Gaussian elimination (Bareiss). A missing pivot leaves
    // a site undetermined. Never choose a split by call order or rounding.
    let mut previous = 1;
    for col in 0..n {
        let pivot = (col..matrix.len()).find(|&r| matrix[r][col] != 0)?;
        matrix.swap(col, pivot);
        let (head, tail) = matrix.split_at_mut(col + 1);
        let pivot = &head[col];
        for row in tail {
            let factor = row[col];
            for (x, y) in row[col..].iter_mut().zip(&pivot[col..]) {
                let v = x
                    .checked_mul(pivot[col])?
                    .checked_sub(y.checked_mul(factor)?)?;
                *x = exact(v, previous)?;
            }
        }
        previous = pivot[col];
    }

    let mut bytes = vec![0u16; n];
    for col in (0..n).rev() {
        let row = &matrix[col];
        let mut rhs = row[n];
        for j in col + 1..n {
            rhs = rhs.checked_sub(row[j].checked_mul(bytes[j].into())?)?;
        }
        bytes[col] = u16::try_from(exact(rhs, row[col])?).ok()?;
    }
    // Include every redundant path and any conflicting pinned sites.
    // MAX_OCCURRENCES * u16::MAX fits in i32.
    for (sites, total) in rows {
        if sites
            .iter()
            .map(|pc| i32::from(bytes[columns[pc]]))
            .sum::<i32>()
            != *total
        {
            return None;
        }
    }
    Some(columns.into_iter().map(|(pc, i)| (pc, bytes[i])).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solves_shared_paths_without_a_single_call_witness() {
        let mut rows = [
            (vec![12, 4], 10),
            (vec![4, 8], 6),
            (vec![8, 12], 12),
            (vec![8, 8, 12], 16),
        ];
        let expected = Some(BTreeMap::from([(4, 2), (8, 4), (12, 8)]));
        assert_eq!(solve(&rows), expected);
        rows.reverse();
        assert_eq!(solve(&rows), expected);
        rows[0].1 += 1;
        assert_eq!(solve(&rows), None);
    }

    #[test]
    fn pins_zero_totals_and_counts_repeated_sites() {
        let rows = [(vec![], 0), (vec![1, 2], 0), (vec![1, 3, 3], 12)];
        assert_eq!(solve(&rows), Some(BTreeMap::from([(1, 0), (2, 0), (3, 6)])));
        assert_eq!(
            solve(&[(vec![5, 6], 131070)]),
            Some(BTreeMap::from([(5, u16::MAX), (6, u16::MAX)]))
        );
        assert_eq!(solve(&[(vec![1], 0), (vec![1], 65535)]), None);
    }

    #[test]
    fn rejects_missing_or_inconsistent_contracts() {
        for rows in [
            vec![],
            vec![(vec![], 0)],
            vec![(vec![], 2), (vec![1], 4)],
            vec![(vec![1, 2], 8)],
            vec![(vec![1, 2], 8), (vec![2, 1], 8)],
            vec![(vec![1, 2], 8), (vec![1], 10)],
            vec![(vec![1, 2], 65537), (vec![1], 1)],
            vec![(vec![1, 1], 3)],
            vec![(vec![1], -4)],
            vec![(vec![1], 4), (vec![1], 8)],
        ] {
            assert_eq!(solve(&rows), None, "{rows:?}");
        }
    }

    #[test]
    fn rejects_oversized_systems_and_intermediate_overflow() {
        assert_eq!(solve(&vec![(vec![1], 4); MAX_PATHS + 1]), None);
        assert_eq!(solve(&[((0..=MAX_SITES as u32).collect(), 0)]), None);
        assert_eq!(solve(&[(vec![0; MAX_OCCURRENCES + 1], 0)]), None);
        let rows: Vec<_> = (0..MAX_SITES as u32)
            .map(|id| (vec![id; 128], 128))
            .collect();
        assert_eq!(solve(&rows), None);
    }
}
