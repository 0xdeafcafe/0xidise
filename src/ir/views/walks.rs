//! Find pointers that a loop moves on. Such a pointer comes from its first
//! value or from itself, some bytes on, so its places never have one type.
//! They are all some number of steps away from the first value.

/// Nodes that move on into each other.
pub(super) struct Walk {
    /// Every way around is a multiple of this.
    pub step: u32,
    /// Each node, with its distance from the start.
    pub nodes: Vec<(u32, u32)>,
}

/// Read moves as from, to and the bytes between them.
pub(super) fn walks(count: usize, moves: &[(u32, u32, u32)]) -> Vec<Walk> {
    let mut next = vec![Vec::new(); count];
    for &(from, to, by) in moves {
        next[from as usize].push((to, by));
    }
    let group = groups(&next);
    let mut at = vec![None; count];
    let mut out = Vec::new();
    for start in 0..count as u32 {
        if at[start as usize].is_some() || next[start as usize].is_empty() {
            continue;
        }
        at[start as usize] = Some(0u32);
        let (mut step, mut nodes) = (0, vec![(start, 0u32)]);
        let mut n = 0;
        while let Some(&(node, here)) = nodes.get(n) {
            n += 1;
            for &(to, by) in &next[node as usize] {
                if group[to as usize] != group[start as usize] {
                    continue;
                }
                let there = here.wrapping_add(by);
                match at[to as usize] {
                    Some(old) => {
                        let apart = there.wrapping_sub(old) as i32;
                        step = gcd(step, apart.unsigned_abs());
                    }
                    None => {
                        at[to as usize] = Some(there);
                        nodes.push((to, there));
                    }
                }
            }
        }
        if step != 0 {
            out.push(Walk { step, nodes });
        }
    }
    out
}

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// Number the nodes so that two share a number if each leads to the other.
fn groups(next: &[Vec<(u32, u32)>]) -> Vec<u32> {
    const NONE: u32 = u32::MAX;
    let mut group = vec![NONE; next.len()];
    // Tarjan's algorithm, with a stack of its own for long chains.
    let (mut order, mut low) = (vec![NONE; next.len()], vec![NONE; next.len()]);
    let (mut open, mut work) = (Vec::new(), Vec::new());
    let mut seen = 0;
    for root in 0..next.len() {
        if order[root] != NONE {
            continue;
        }
        work.push((root, 0));
        while let Some((node, edge)) = work.pop() {
            if edge == 0 {
                (order[node], low[node]) = (seen, seen);
                seen += 1;
                open.push(node);
            }
            if let Some(&(to, _)) = next[node].get(edge) {
                work.push((node, edge + 1));
                let to = to as usize;
                if order[to] == NONE {
                    work.push((to, 0));
                } else if group[to] == NONE {
                    low[node] = low[node].min(order[to]);
                }
                continue;
            }
            if low[node] == order[node] {
                while let Some(member) = open.pop() {
                    group[member] = node as u32;
                    if member == node {
                        break;
                    }
                }
            }
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[node]);
            }
        }
    }
    group
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(count: usize, moves: &[(u32, u32, u32)]) -> Vec<(u32, Vec<(u32, u32)>)> {
        let walks = walks(count, moves);
        walks.into_iter().map(|w| (w.step, w.nodes)).collect()
    }

    #[test]
    fn a_way_back_with_a_distance_is_a_walk() {
        assert_eq!(found(2, &[(0, 1, 8), (1, 1, 4)]), [(4, vec![(1, 0)])]);
        // Through two blocks, with two ways around.
        let moves = [(0, 1, 0), (1, 2, 4), (2, 1, 20), (2, 1, 32)];
        assert_eq!(found(3, &moves), [(12, vec![(1, 0), (2, 4)])]);
        // Down is a step too.
        assert_eq!(found(1, &[(0, 0, 8u32.wrapping_neg())])[0].0, 8);
    }

    #[test]
    fn a_way_back_to_the_same_place_is_not_a_walk() {
        assert!(found(3, &[(0, 1, 4), (1, 2, 4), (2, 1, 4u32.wrapping_neg())]).is_empty());
        assert!(found(3, &[(0, 1, 4), (0, 2, 8), (1, 2, 0)]).is_empty());
    }
}
