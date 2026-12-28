// Both copies of an exported function use these counters during replay.
pub mod replay_limit {
    use std::{any::Any, cell::Cell, panic};

    const MAX_DEPTH: u32 = 32;
    const MAX_CALLS: u32 = 20_000;

    #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
    pub enum Limit {
        Depth,
        Calls,
        Reads,
    }

    thread_local! {
        static DEPTH: Cell<u32> = const { Cell::new(0) };
        static CALLS: Cell<u32> = const { Cell::new(0) };
    }

    pub struct Call;

    impl Drop for Call {
        fn drop(&mut self) {
            DEPTH.with(|depth| depth.set(depth.get() - 1));
        }
    }

    fn stop(limit: Limit) -> ! {
        // This is an expected end to a case, so bypass the panic hook.
        panic::resume_unwind(Box::new(limit))
    }

    pub fn enter() -> Call {
        DEPTH.with(|depth| {
            if depth.get() >= MAX_DEPTH {
                stop(Limit::Depth);
            }
            CALLS.with(|calls| {
                if calls.get() >= MAX_CALLS {
                    stop(Limit::Calls);
                }
                calls.set(calls.get() + 1);
            });
            depth.set(depth.get() + 1);
        });
        Call
    }

    /// One side of a case starts with a fresh budget.
    pub fn run<T>(f: impl FnOnce() -> T) -> Result<T, Box<dyn Any + Send>> {
        CALLS.with(|calls| calls.set(0));
        panic::catch_unwind(panic::AssertUnwindSafe(f))
    }
}
