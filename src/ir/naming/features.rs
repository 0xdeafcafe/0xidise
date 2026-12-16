use crate::mlp::Mlp;
// Binary observations about uses of a loaded value. The same observations
// can be pooled across all loads from a shared field.
#[derive(Clone, Copy)]
pub enum Feature {
    Deref,
    Displaced,
    Scaled,
    Indexed,
    BitTest,
    BitChange,
    Compared,
    Alternatives,
    Increment,
    Decrement,
    StoredBack,
    ShiftAmount,
    UpperBound,
    IndirectCall,
    ZeroTest,
    Narrow,
    Passed,
    Stored,
    Forwarded,
    Aligned,
    SparseMask,
    MaskTest,
    MaskAddress,
}
use Feature::*;
pub const INPUTS: usize = MaskAddress as usize + 1;
pub const LABELS: [&str; 9] = [
    "", "pointer", "index", "flags", "tag", "counter", "shift", "limit", "callback",
];
pub type Model = Mlp<INPUTS, { LABELS.len() }, 32>;
