//! Compare one fixture, then fail each observed access in turn.
use std::fmt::Debug;
use std::num::NonZeroUsize;

/// Clones must be independent. Record each attempted access, including the
/// faulting event, before applying its effects. Start with an empty trace.
pub trait Machine: Clone {
    type Event: Debug + Eq;
    type Visible: Eq + ?Sized;
    fn events(&self) -> &[Self::Event];
    fn visible(&self) -> &Self::Visible;
    /// Fail the nth access (one-based), leaving prior effects intact.
    fn fail_at(&mut self, n: NonZeroUsize);
}

#[derive(Debug)]
pub struct Report<M, V, F> {
    pub baseline: M,
    pub outcome: Result<V, F>,
    pub fault_replays: usize,
    pub changed_before_fault: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Difference {
    DirtyFixture,
    InjectionMissed,
    Trace {
        event: usize,
        expected: String,
        actual: String,
    },
    Outcome {
        expected: String,
        actual: String,
    },
    State,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Failure {
    /// None means the unmodified baseline run.
    pub fail_at: Option<NonZeroUsize>,
    pub difference: Difference,
}

/// Rerun both closures from independent clones. The caller must reset any
/// external state. A match only covers the fixture and observables supplied.
pub fn check<M: Machine, V: Eq + Debug, F: Eq + Debug>(
    initial: &M,
    mut reference: impl FnMut(&mut M) -> Result<V, F>,
    mut candidate: impl FnMut(&mut M) -> Result<V, F>,
) -> Result<Report<M, V, F>, Failure> {
    if !initial.events().is_empty() {
        return Err(Failure {
            fail_at: None,
            difference: Difference::DirtyFixture,
        });
    }
    let mut run = |fail_at: Option<NonZeroUsize>| {
        let fail = |difference| Failure {
            fail_at,
            difference,
        };
        let mut left = initial.clone();
        let mut right = initial.clone();
        if let Some(n) = fail_at {
            left.fail_at(n);
            right.fail_at(n);
        }
        let expected = reference(&mut left);
        if let Some(n) = fail_at
            && (expected.is_ok() || left.events().len() != n.get())
        {
            return Err(fail(Difference::InjectionMissed));
        }
        let actual = candidate(&mut right);
        let (a, b) = (left.events(), right.events());
        if a != b {
            let i = a.iter().zip(b).take_while(|(x, y)| x == y).count();
            return Err(fail(Difference::Trace {
                event: i + 1,
                expected: format!("{:?}", a.get(i)),
                actual: format!("{:?}", b.get(i)),
            }));
        }
        if expected != actual {
            return Err(fail(Difference::Outcome {
                expected: format!("{expected:?}"),
                actual: format!("{actual:?}"),
            }));
        }
        if left.visible() != right.visible() {
            return Err(fail(Difference::State));
        }
        Ok((left, expected))
    };
    let (baseline, outcome) = run(None)?;
    let fault_replays = baseline.events().len();
    let mut changed_before_fault = 0;
    for n in 1..=fault_replays {
        let (state, _) = run(NonZeroUsize::new(n))?;
        changed_before_fault += usize::from(state.visible() != initial.visible());
    }
    Ok(Report {
        baseline,
        outcome,
        fault_replays,
        changed_before_fault,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[derive(Debug, Clone, Default)]
    struct Fixture {
        stop: usize,
        log: Vec<char>,
        word: u32,
    }
    impl Machine for Fixture {
        type Event = char;
        type Visible = u32;
        fn events(&self) -> &[char] {
            &self.log
        }
        fn visible(&self) -> &u32 {
            &self.word
        }
        fn fail_at(&mut self, n: NonZeroUsize) {
            self.stop = n.get();
        }
    }
    fn copy(m: &mut Fixture) -> Result<u32, char> {
        for event in ['w', 'r'] {
            m.log.push(event);
            if m.log.len() == m.stop {
                return Err(event);
            }
            m.word = 7;
        }
        Ok(m.word)
    }
    #[test]
    fn compares_partial_writes() {
        let m = Fixture::default();
        let report = check(&m, copy, copy).unwrap();
        assert_eq!((report.fault_replays, report.changed_before_fault), (2, 1));
        let err = check(&m, copy, |m| {
            let result = copy(m);
            if result.is_err() {
                m.word = 0;
            }
            result
        })
        .unwrap_err();
        assert_eq!(
            err,
            Failure {
                fail_at: NonZeroUsize::new(2),
                difference: Difference::State
            }
        );
    }
    #[test]
    fn rejects_eager_read_even_with_equal_value() {
        let err = check(&Fixture::default(), copy, |m| {
            let result = copy(m);
            m.log.push('r');
            result
        })
        .unwrap_err();
        assert!(matches!(err.difference, Difference::Trace { event: 3, .. }));
    }
    #[test]
    fn rejects_wrong_return_and_ineffective_injection() {
        let m = Fixture::default();
        let err = check(&m, copy, |m| copy(m).map(|x| x + 1)).unwrap_err();
        assert!(matches!(err.difference, Difference::Outcome { .. }));
        let broken = |m: &mut Fixture| {
            m.stop = 0;
            copy(m)
        };
        let err = check(&m, broken, broken).unwrap_err();
        assert_eq!(err.difference, Difference::InjectionMissed);
    }
}
