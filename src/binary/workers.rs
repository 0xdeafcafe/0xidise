use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

pub(super) fn count() -> usize {
    std::env::var("OXIDISE_THREADS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .filter(|&workers| workers != 0)
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from))
}

/// Claim chunks as workers become free and return their results in slice order.
pub(super) fn chunks<T: Sync, R: Send>(
    items: &[T],
    workers: usize,
    work: impl Fn(&[T]) -> R + Sync,
) -> Vec<R> {
    let workers = workers.min(items.len());
    if workers <= 1 {
        return vec![work(items)];
    }
    // Leave enough chunks to keep workers busy when a function takes longer.
    let size = items.len().div_ceil(workers.saturating_mul(8));
    let chunks: Vec<_> = items.chunks(size).collect();
    let next = AtomicUsize::new(0);
    let mut parts: Vec<_> = thread::scope(|scope| {
        let run = || {
            let mut part = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(chunk) = chunks.get(i) else {
                    return part;
                };
                part.push((i, work(chunk)));
            }
        };
        let running: Vec<_> = (0..workers)
            .map(|_| {
                // Match the stack used for deeply nested clean exports.
                thread::Builder::new()
                    .stack_size(512 << 20)
                    .spawn_scoped(scope, run)
                    .expect("conversion worker")
            })
            .collect();
        running
            .into_iter()
            .flat_map(|worker| worker.join().expect("conversion worker"))
            .collect()
    });
    parts.sort_unstable_by_key(|(i, _)| *i);
    parts.into_iter().map(|(_, part)| part).collect()
}
