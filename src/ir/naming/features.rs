use crate::mlp::Mlp;
// Binary observations about uses of a loaded value. The same observations
// can be pooled across all loads from a shared field.
macro_rules! features {
    ($($name:ident,)*) => {
        #[derive(Clone, Copy)]
        pub enum Feature { $($name,)* }
        #[allow(dead_code)]
        pub const NAMES: [&str; WIDTH] = [$(stringify!($name),)*];
    };
}
features! {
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
    FloatArithmetic,
    FloatCompare,
    FloatConvert,
    Square,
    DivideBy,
    LowMask,
    CopyFrom,
    CopyTo,
}
use Feature::*;
pub const INPUTS: usize = MaskAddress as usize + 1;
pub const LABELS: [&str; 9] = [
    "", "pointer", "index", "flags", "tag", "counter", "shift", "limit", "callback",
];
pub type Model = Mlp<INPUTS, { LABELS.len() }, 32>;

pub const WIDTH: usize = CopyTo as usize + 1;
pub const ROLES: [&str; 14] = [
    "",
    "pointer",
    "index",
    "flags",
    "tag",
    "counter",
    "shift",
    "limit",
    "callback",
    "float_bits",
    "divisor",
    "handle",
    "source",
    "destination",
];
pub type Structural = Mlp<WIDTH, { ROLES.len() }, 32>;

pub fn classify(model: &Structural, input: &[f32; WIDTH]) -> usize {
    let (_, logits) = model.forward(input);
    let best = (0..ROLES.len())
        .max_by(|&a, &b| logits[a].total_cmp(&logits[b]))
        .unwrap();
    let has = |f: Feature| input[f as usize] != 0.;
    let supported = match ROLES[best] {
        "float_bits" => has(FloatArithmetic) || has(FloatCompare) || has(FloatConvert),
        "divisor" => has(DivideBy),
        "handle" => has(LowMask) && has(Scaled) && has(Indexed),
        "source" => has(CopyFrom) && !has(CopyTo),
        "destination" => has(CopyTo) && !has(CopyFrom),
        _ => true,
    };
    let score = 1. / logits.iter().map(|x| (x - logits[best]).exp()).sum::<f32>();
    if supported && score >= 0.85 { best } else { 0 }
}
