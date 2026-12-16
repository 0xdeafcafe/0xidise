//! Local candidate generation and differential testing. Adapters own the ABI,
//! reference interpreter, memory model, and choice of observable effects.
pub mod hybrid;
pub mod ir;
mod mlp;
pub mod synth;
pub mod trace;
pub mod verify;
