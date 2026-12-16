//! Infer a wrapping base + index * stride + displacement from observations.
//! Arithmetic is modulo 2^32, including addresses near the end of memory.
use super::{Names, Rows, Trace, Values};

#[derive(Clone, Copy, Debug)]
pub(super) struct Indexed {
    pub(super) base: Option<usize>,
    pub(super) index: usize,
    signed_word: bool,
    stride: u32,
    displacement: u32,
}

fn index(x: u32, signed_word: bool) -> u32 {
    if signed_word {
        x as i16 as i32 as u32
    } else {
        x
    }
}

impl Indexed {
    pub(super) fn eval(self, v: Values) -> u32 {
        self.base
            .map_or(0, |i| v[i])
            .wrapping_add(index(v[self.index], self.signed_word).wrapping_mul(self.stride))
            .wrapping_add(self.displacement)
    }

    pub(super) fn rust(self, vars: &Names) -> String {
        let mut s = vars[self.index].to_owned();
        if self.signed_word {
            s = format!("({s} as i16 as i32 as u32)");
        }
        if self.stride != 1 {
            s = format!("{s}.wrapping_mul({})", self.stride);
        }
        if let Some(i) = self.base {
            s = format!("{}.wrapping_add({s})", vars[i]);
        }
        if self.displacement != 0 {
            s = format!("{s}.wrapping_add({:#x})", self.displacement);
        }
        s
    }
}

// Solve dx * stride == dy. Divide both sides by the greatest common
// power of two, then invert the odd factor. Choose the smallest solution.
pub(super) fn slope(dx: u32, dy: u32) -> Option<u32> {
    let n = dx.trailing_zeros();
    if n == 32 || dy.trailing_zeros() < n {
        return None;
    }
    let odd = dx >> n;
    let mut inv = 1u32;
    for _ in 0..5 {
        inv = inv.wrapping_mul(2u32.wrapping_sub(odd.wrapping_mul(inv)))
    }
    Some((dy >> n).wrapping_mul(inv) & (u32::MAX >> n))
}

pub(super) fn infer(rows: &Rows<'_>, count: usize, out: impl Fn(&Trace) -> u32) -> Option<Indexed> {
    let first = rows[0].values();
    let mut simplest: Option<Indexed> = None;
    for signed_word in [false, true] {
        for (i, &x) in first.iter().take(count).enumerate() {
            let start = index(x, signed_word);
            // The difference with the fewest trailing zero bits constrains
            // the largest number of stride bits. Stop at an odd difference.
            let mut best = None;
            let mut zeros = 32;
            for t in &rows[1..] {
                let dx = index(t.values()[i], signed_word).wrapping_sub(start);
                if dx.trailing_zeros() < zeros {
                    zeros = dx.trailing_zeros();
                    best = Some((t, dx));
                    if zeros == 0 {
                        break;
                    }
                }
            }
            let Some((other, dx)) = best else { continue };
            for base in std::iter::once(None).chain((0..count).filter(|&j| j != i).map(Some)) {
                let residual = |t: &Trace| out(t).wrapping_sub(base.map_or(0, |j| t.values()[j]));
                let y = residual(rows[0]);
                let Some(stride) = slope(dx, residual(other).wrapping_sub(y)) else {
                    continue;
                };
                if stride == 0 {
                    continue;
                }
                let candidate = Indexed {
                    base,
                    index: i,
                    signed_word,
                    stride,
                    displacement: y.wrapping_sub(start.wrapping_mul(stride)),
                };
                // Correlated inputs can give the same observations for a short
                // signed index and a full-width index with a huge multiplier.
                // Prefer fewer stride bits, keeping the full-width form on ties.
                if simplest.is_none_or(|old| stride.ilog2() < old.stride.ilog2())
                    && rows.iter().all(|t| candidate.eval(t.values()) == out(t))
                {
                    simplest = Some(candidate);
                }
            }
        }
    }
    simplest
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn solves_even_differences_and_rejects_impossible_slopes() {
        assert_eq!(slope(12, 120), Some(10));
        assert_eq!(slope(4, 3), None);
        assert_eq!(slope(0, 0), None);
        assert_eq!(slope(u32::MAX, 0u32.wrapping_sub(24)), Some(24));
    }
}
