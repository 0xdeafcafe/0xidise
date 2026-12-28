//! Translate file images or typed IR and check candidate behaviour.
pub mod binary; // before-save module
pub mod facts; // before-save module
pub mod hybrid;
pub mod ir; // before-save module
mod mlp; // before-save module
pub mod native;
pub mod owners; // before-save module
pub mod retrieval;
pub mod signatures; // before-save module
pub mod synth;
pub mod trace;
pub mod verify;

/// Prints the time since the last call when OXIDISE_TIMES is set.
pub(crate) fn tick(stage: &str) {
    use std::sync::Mutex;
    use std::time::Instant;
    static LAST: Mutex<Option<Instant>> = Mutex::new(None);
    if std::env::var_os("OXIDISE_TIMES").is_none() {
        return;
    }
    let mut last = LAST.lock().unwrap();
    let now = Instant::now();
    let since = last.map_or(0.0, |t| now.duration_since(t).as_secs_f64());
    eprintln!("{since:8.2}s  before {stage}");
    *last = Some(now);
}
