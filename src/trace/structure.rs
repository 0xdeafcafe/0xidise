//! Infer when the next read is allowed before choosing the return expression.
use super::{Engine, Names, Node, Rows, Test, Value, Values, layout, offset};

impl Engine {
    pub(super) fn structured(
        &self,
        rows: &Rows<'_>,
        at: usize,
        guided: bool,
        hints: &[u32],
    ) -> Option<Node> {
        let count = at + 2;
        let (stop, more): (Vec<_>, Vec<_>) =
            rows.iter().copied().partition(|t| t.reads.len() == at);
        if more.is_empty() {
            if let Some(node) = self.fit(rows, at, false, guided, Some(hints), true) {
                return Some(node);
            }
            // Some guards use a truncated word or an inclusive bound.
            let split = |test: Test| {
                let (yes, no): (Vec<_>, Vec<_>) =
                    rows.iter().copied().partition(|t| test.eval(t.values()));
                if yes.is_empty() || no.is_empty() {
                    return None;
                }
                let leaf = |part: &Rows<'_>| {
                    self.fit(part, at, false, guided, Some(hints), true)
                        .map(Box::new)
                };
                Some(Node::If(test, leaf(&yes)?, leaf(&no)?))
            };
            // Prefer a boundary supplied by the reference over one inferred
            // from sparse examples. Try paired interval endpoints last.
            return basic(count, hints)
                .find_map(split)
                .or_else(|| self.fit(rows, at, true, guided, Some(hints), true))
                .or_else(|| intervals(count, hints).find_map(split));
        }
        let width = more[0].reads[at].width;
        if more.iter().any(|t| t.reads[at].width != width) {
            return None;
        }
        let address = |t: &super::Trace| t.reads[at].address;
        let addr = offset(&more, count, address)
            .or_else(|| layout::infer(&more, count, address).map(Value::Indexed))?;
        let read = || {
            Some(Node::Read(
                addr,
                width,
                Box::new(self.structured(&more, at + 1, guided, hints)?),
            ))
        };
        if stop.is_empty() {
            return read();
        }
        // Both children have a fixed job. Only test conditions that predict
        // the complete split using inputs and reads already observed.
        let guard = basic(count, hints)
            .chain(intervals(count, hints))
            .find(|test| {
                let first = test.eval(stop[0].values());
                stop.iter().all(|t| test.eval(t.values()) == first)
                    && more.iter().all(|t| test.eval(t.values()) != first)
            })?;
        let done = Box::new(self.structured(&stop, at, guided, hints)?);
        let continued = Box::new(read()?);
        Some(if guard.eval(stop[0].values()) {
            Node::If(guard, done, continued)
        } else {
            Node::If(guard, continued, done)
        })
    }
}

fn basic(count: usize, hints: &[u32]) -> impl Iterator<Item = Test> + '_ {
    let source = move || (0..count).rev();
    let exact = source().flat_map(move |i| {
        [0, 1, u32::MAX, 255, 65535]
            .into_iter()
            .chain(hints.iter().copied())
            .map(move |k| Test::Equal(i, Value::Constant(k)))
    });
    let basic = source().flat_map(move |i| {
        let bits = [1, 2, 3, 255, 65535]
            .into_iter()
            .chain(hints.iter().copied())
            .filter(|&k| k != 0)
            .flat_map(move |k| [Test::Masked(i, k), Test::AllBits(i, k)]);
        let pairs = source().filter(move |&j| j != i).flat_map(move |j| {
            [
                Test::Less(i, j, true),
                Test::Less(i, j, false),
                Test::NextBefore(i, j),
            ]
        });
        [
            Test::Negative(i),
            Test::Bound(i, 1, true),
            Test::Narrow(i, u32::MAX, 1, 127),
            Test::Narrow(i, u32::MAX, 1, 32767),
        ]
        .into_iter()
        .chain(bits)
        .chain(pairs)
    });
    let bounds = source().flat_map(move |i| {
        hints.iter().copied().flat_map(move |k| {
            [
                Test::Bound(i, k, false),
                Test::Bound(i, k, true),
                Test::Narrow(i, u32::MAX, 0, k),
                Test::Bound(i, k.wrapping_add(1), true),
            ]
        })
    });
    exact.chain(bounds).chain(basic)
}

// Bound the number of literal pairs even if an adapter supplies a long list.
fn intervals(count: usize, hints: &[u32]) -> impl Iterator<Item = Test> + '_ {
    let source = move || (0..count).rev();
    [u32::MAX, 65535, 255].into_iter().flat_map(move |mask| {
        source().flat_map(move |i| {
            let limits = move || {
                [0, 1, 127, 32767, mask]
                    .into_iter()
                    .chain(hints.iter().copied().take(32))
                    .filter(move |&k| k <= mask)
            };
            limits().flat_map(move |lo| {
                limits().filter(move |&hi| hi >= lo).flat_map(move |hi| {
                    [
                        Test::Narrow(i, mask, lo, hi),
                        Test::Narrow(i, mask, lo, hi.saturating_sub(1).max(lo)),
                    ]
                })
            })
        })
    })
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Word {
    Ones(usize),
    Trailing(usize),
    Swap(usize),
    SwapLow(usize, usize),
    Align(usize, u32),
    MaskAdd(usize, u32, u32),
    Difference(usize, usize, u32, u32),
    SameBits(usize, usize, u32),
    AtMostOneBit(usize),
    SignedHigh(usize, u8),
}
impl Word {
    pub(super) fn eval(self, v: Values) -> u32 {
        match self {
            Self::Ones(i) => v[i].count_ones(),
            Self::Trailing(i) => v[i].trailing_zeros(),
            Self::Swap(i) => v[i].swap_bytes(),
            Self::SwapLow(i, j) => (v[i] & !65535) | u32::from((v[j] as u16).swap_bytes()),
            Self::Align(i, k) => v[i].wrapping_add(k) & !k,
            Self::MaskAdd(i, m, k) => (v[i] & m).wrapping_add(k),
            Self::Difference(i, j, k, b) => v[i].wrapping_sub(v[j]).wrapping_mul(k).wrapping_add(b),
            Self::SameBits(i, j, m) => u32::from((v[i] ^ v[j]) & m == 0),
            Self::AtMostOneBit(i) => (v[i] & !255) | u32::from(v[i].count_ones() <= 1),
            Self::SignedHigh(i, byte) => (v[i] as i16 as i32 as u32 & !255) | u32::from(byte),
        }
    }
    pub(super) fn rust(self, vars: &Names) -> String {
        match self {
            Self::Ones(i) => format!("{}.count_ones()", vars[i]),
            Self::Trailing(i) => format!("{}.trailing_zeros()", vars[i]),
            Self::Swap(i) => format!("{}.swap_bytes()", vars[i]),
            Self::AtMostOneBit(i) => {
                format!("({0} & !0xff) | u32::from({0}.count_ones() <= 1)", vars[i])
            }
            Self::SignedHigh(i, byte) => {
                format!("({} as i16 as i32 as u32 & !0xff) | {byte}", vars[i])
            }
            Self::SwapLow(i, j) => format!(
                "({} & !0xffff) | u32::from(({} as u16).swap_bytes())",
                vars[i], vars[j]
            ),
            Self::Align(i, k) => format!("{}.wrapping_add({k:#x}) & !{k:#x}", vars[i]),
            Self::MaskAdd(i, m, k) => format!("({} & {m:#x}).wrapping_add({k:#x})", vars[i]),
            Self::Difference(i, j, k, b) => format!(
                "{}.wrapping_sub({}).wrapping_mul({k}).wrapping_add({b:#x})",
                vars[i], vars[j]
            ),
            Self::SameBits(i, j, m) => {
                format!("u32::from(({} ^ {}) & {m:#x} == 0)", vars[i], vars[j])
            }
        }
    }
}

pub(super) fn word(rows: &Rows<'_>, count: usize, hints: &[u32]) -> Option<Word> {
    let fits = |w: &Word| rows.iter().all(|t| w.eval(t.values()) == t.output);
    let first = rows[0].values();
    let out = rows[0].output;
    for i in 0..count {
        if let Some(w) = [
            Word::Ones(i),
            Word::Trailing(i),
            Word::Swap(i),
            Word::AtMostOneBit(i),
            Word::SignedHigh(i, out as u8),
        ]
        .into_iter()
        .find(fits)
        {
            return Some(w);
        }
        for mask in (1..32)
            .map(|k| (1u32 << k) - 1)
            .chain(hints.iter().copied())
        {
            if mask != 0 && mask.wrapping_add(1).is_power_of_two() && fits(&Word::Align(i, mask)) {
                return Some(Word::Align(i, mask));
            }
            let w = Word::MaskAdd(i, mask, out.wrapping_sub(first[i] & mask));
            if fits(&w) {
                return Some(w);
            }
        }
        for j in 0..count {
            if i == j {
                continue;
            }
            if fits(&Word::SwapLow(i, j)) {
                return Some(Word::SwapLow(i, j));
            }
            if let Some(w) = hints.iter().map(|&m| Word::SameBits(i, j, m)).find(fits) {
                return Some(w);
            }
            let start = first[i].wrapping_sub(first[j]);
            let delta = |t: &&super::Trace| {
                let v = t.values();
                v[i].wrapping_sub(v[j]).wrapping_sub(start)
            };
            if let Some(t) = rows
                .iter()
                .skip(1)
                .min_by_key(|t| delta(t).trailing_zeros())
                && let Some(k) = layout::slope(delta(t), t.output.wrapping_sub(out))
                && k != 0
            {
                let w = Word::Difference(i, j, k, out.wrapping_sub(start.wrapping_mul(k)));
                if fits(&w) {
                    return Some(w);
                }
            }
        }
    }
    None
}
