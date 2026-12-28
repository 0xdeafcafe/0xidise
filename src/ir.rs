//! Portable input for adapters that can supply operations directly.
//!
//! Slots start with function parameters. Stores and fences produce no slot.
//! Branches inherit the enclosing slots and have separate local scopes.
//! Loads, stores, fences and calls execute in order, even when their results are dead.
mod accesses;
pub(crate) use accesses::AccessView;
mod cleanup;
mod components;
mod concepts;
mod contracts;
mod homes;
pub use contracts::{Conflict, Nominal};
pub(crate) use contracts::observed_inputs;
mod counter;
mod division;
mod emit;
pub use division::DivideError;
/// Include once for standalone functions with checked integer division.
pub const DIVISION_SOURCE: &str = include_str!("ir/division.rs");
mod extended;
pub use extended::Extended;
/// Include once for standalone functions using extended binary arithmetic.
pub const EXTENDED_SOURCE: &str = include_str!("ir/extended.rs");
mod float32;
pub use float32::Float32;
mod flow;
mod guest_handle;
mod handles;
mod tables;
pub use tables::RecoveredTable;
mod zero_runs;
pub use guest_handle::GuestHandle;
pub const HANDLE_SOURCE: &str = include_str!("ir/guest_handle.rs");
mod relations;
pub use relations::Relation;
mod interval;
mod islands;
mod layouts;
mod link;
pub use layouts::{LayoutIndex, LayoutInference};
include!("ir/machine.rs");
/// Include after [MEMORY_SOURCE] for functions that use [Machine].
pub const MACHINE_SOURCE: &str = include_str!("ir/machine.rs");
mod memory;
mod memory_errors;
mod naming;
mod project;
pub(crate) use project::World;
pub use project::{Names, Project, RULES, Wiring, check_lengths, check_project};
mod simplify;
mod stack;
mod suffix;
mod symbols;
mod topics;
mod transforms;
pub(crate) use symbols::accessor_name;
pub use symbols::{Record, Symbols};
pub use topics::{Calibration, HitRate, ModuleHint, ModuleScore, StringIndex};
mod validate;
mod views;
mod widen;
pub use concepts::Concept;
pub(crate) use widen::{Route, Widened};
/// Validate the frame and report which incoming slots can affect any
/// projected result or effect, before link-time argument elimination.
pub(crate) fn checked_inputs(
    f: &Function,
    stack: impl Into<Option<StackLayout>>,
) -> Result<Vec<usize>, Error> {
    let mut uses = validate::analyse(f, stack.into(), &Linker::unresolved(), false)?.uses;
    uses.truncate(f.inputs.len());
    Ok(uses)
}
pub(crate) use components::components;
pub use islands::Island;
pub use link::{HostBoundary, HostTarget, LinkedGraph, Linker};
pub(crate) use link::{ResultBodies, ResultGroup, reserved_arity, state_arity};
pub use memory::{Atomic, Memory, WideMemory};
pub use memory_errors::{FrameError, TargetError};
pub use stack::StackLayout;
pub(crate) use stack::{Frame, guard_returns, return_paths};
pub(crate) use validate::infer;

/// Follow a failed validation path to recover its concrete frame imbalance.
/// A frontend may propose a different call contract, then validate again.
pub(crate) fn return_displacement(
    f: &Function,
    layout: StackLayout,
    failure: &Error,
    mut visit_word_call: impl FnMut(&[Value]),
) -> Option<i32> {
    if failure.message != "cannot establish entry stack pointer at return" {
        return None;
    }
    let inputs = f.inputs.iter().map(|(_, t)| *t).collect::<Vec<_>>();
    let mut frame = stack::Frame::new(layout, &inputs).ok()?;
    let mut block = &f.body;
    let mut path = failure.path.iter();
    loop {
        for &op in &block.ops {
            if op.produces_value() {
                frame.push(op);
            }
        }
        for _ in 0..block.exit.child_slots() {
            frame.push_unknown();
        }
        block = match &block.exit {
            Exit::Branch { yes, no, .. } => {
                if *path.next()? {
                    yes
                } else {
                    no
                }
            }
            Exit::Call { next, .. } | Exit::Join { next, .. } => next,
            Exit::CallMany {
                arguments, next, ..
            } => {
                visit_word_call(arguments);
                next
            }
            Exit::ReturnWithStack { pointer, .. }
            | Exit::ReturnMany {
                pointer: Some(pointer),
                ..
            } => return frame.offset(*pointer),
            _ => return None,
        };
    }
}
pub use views::{RecoveredField, RecoveredStruct};
include!("ir/host.rs");

/// Append once after [MEMORY_SOURCE] for standalone functions with calls.
pub(crate) const FRAME_SOURCE: &str = include_str!("ir/frame.rs");
pub const HOST_SOURCE: &str = include_str!("ir/host.rs");

/// Include this once in a standalone module containing writers or calls.
/// A caller linked to Oxidise can instead import [Memory].
pub const MEMORY_SOURCE: &str = concat!(
    include_str!("ir/memory_errors.rs"),
    "\n",
    include_str!("ir/memory.rs"),
);

/// Include once for standalone [RustFunction]s that use [Float32].
/// Linked graphs and workspaces include the helper automatically.
pub const FLOAT32_SOURCE: &str = include_str!("ir/float32.rs");

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Type {
    Bool,
    U8,
    U16,
    U32,
    U64,
    /// Extended binary floating point. Construct from bits via a typed conversion.
    F80,
}

impl Type {
    pub fn bits(self) -> u32 {
        match self {
            Self::Bool => 1,
            Self::U8 => 8,
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
            Self::F80 => 80,
        }
    }
    fn mask(self) -> u64 {
        u64::MAX >> 64u32.saturating_sub(self.bits())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Value {
    Slot(usize),
    Literal(Type, u64),
}
impl From<u32> for Value {
    fn from(x: u32) -> Self {
        Self::Literal(Type::U32, x.into())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Unary {
    Not,
    Neg,
    SwapBytes,
    CountOnes,
    TrailingZeros,
    LeadingZeros,
    EvenParity8,
    /// Rust f32 square root, with input and result passed as u32 bits.
    /// The adapter must not require FP status flags or a specific NaN payload.
    F32Sqrt,
    /// Like F32Sqrt with the explicit NaN rules of [Float32].
    F32QuietSqrt,
    /// Signed i32 to nearest-even binary32, with both passed as u32 bits.
    I32ToF32,
    /// Truncate binary32 bits toward zero, returning i32 bits. Non-finite
    /// and out-of-range values produce the integer indefinite (i32::MIN).
    F32TruncToI32,
    /// Round binary32 bits to the nearest signed dword, ties to even.
    /// Invalid conversions produce the integer indefinite (i32::MIN).
    F32RoundToI32,
    F32ToF80,
    F64ToF80,
    I32ToF80,
    I64ToF80,
    F80RoundToI64,
    F80TruncToI64,
    F80ToF32,
    F80ToF64,
    F80RoundToI32,
    F80TruncToI32,
    F80Quiet,
    F80Abs,
    F80Neg,
    F80Sqrt,
    /// The 64-bit significand, including its explicit leading bit.
    F80Significand,
    /// Sign and exponent in the low 16 bits of a u32.
    F80SignExponent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    RotateLeft,
    RotateRight,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
    /// Scalar Rust f32 arithmetic over u32 bit patterns. Each operation
    /// rounds separately, including multiply followed by add.
    F32Add,
    F32Sub,
    F32Mul,
    F32Div,
    /// Binary32 with the explicit NaN rules of [Float32].
    F32QuietAdd,
    F32QuietSub,
    F32QuietMul,
    F32QuietDiv,
    /// Round the exact product of two binary32 words to a signed dword,
    /// ties to even. Invalid conversions produce i32::MIN.
    F32ProductToI32,
    /// Ordered comparisons on binary32 bits. Either NaN makes both false.
    F32Eq,
    F32Lt,
    /// True if either binary32 operand is NaN, including signalling NaNs.
    F32Unordered,
    F80Add,
    F80Sub,
    F80ReverseSub,
    F80Mul,
    F80Div,
    F80ReverseDiv,
    /// Return the binary32 encoding of -1, 0, +1 or NaN for comparison with zero.
    F80Relation,
    /// Assemble the exact encoding from a u64 significand and a u32 holding
    /// the sign and exponent.
    F80FromParts,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Cast {
    Truncate,
    ZeroExtend,
    SignExtend,
}

/// Width and alignment of a single multi-word guest access.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Wide {
    Pair,
    Quad,
    AlignedQuad,
}

impl Wide {
    pub fn words(self) -> usize {
        if self == Self::Pair { 2 } else { 4 }
    }
    pub fn alignment(self) -> u8 {
        if self == Self::AlignedQuad { 16 } else { 1 }
    }
}

// Keep the generated machine interface free of serialization dependencies.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(remote = "X87Function")]
enum X87FunctionWire {
    Sine,
    Cosine,
    Tangent,
    Arctangent,
    ScaledLog2,
    ScaledLog2Plus1,
    Exp2Minus1,
    Scale,
    RoundToInteger,
    Exponent,
    Significand,
    PartialRemainder,
    Examine,
}

/// Effects supplied by [Memory::atomic] or [Machine]. The comment on each
/// gives its operands. Unused operands are zero words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Intrinsic {
    /// Address, operand, then the expected value for a compare exchange.
    /// Returns the previous value.
    Atomic(AtomicKind, Type),
    /// Returns a u64.
    Timestamp,
    /// Guest address of the instruction. Produces no slot.
    Breakpoint,
    /// One or two F80 operands. Returns an F80.
    X87(#[serde(with = "X87FunctionWire")] X87Function),
    /// Known condition bits in status word position, as u16. Returns the
    /// complete u16. Reading it has no effect, so a dead result disappears.
    X87Status,
    /// Binary32 bits. The flag selects the reciprocal square root.
    Reciprocal {
        square_root: bool,
    },
    ReadMxcsr,
    /// The x87 control word as u16.
    ReadX87Control,
    /// The new word. Produces no slot.
    WriteMxcsr,
    /// The new x87 control word as u16. Produces no slot.
    WriteX87Control,
    /// FNCLEX. Produces no slot.
    ClearX87Exceptions,
    /// FNSAVE and FRSTOR at this address. Produce no slot.
    SaveX87,
    RestoreX87,
    /// The complete status word as u16, where no known comparison set it.
    ReadX87Status,
    /// EAX and ECX. Returns EAX, EBX, ECX or EDX by this number. The answer
    /// never changes, so a dead one disappears.
    Cpuid(u8),
    /// INT with this vector. EAX, ECX and EDX go in and EAX comes back.
    Interrupt(u8),
    /// STI or CLI. Produces no slot.
    SetInterrupts(bool),
    /// WBINVD. Produces no slot.
    FlushCaches,
    /// PUSHFD, from the arithmetic flags in their usual bits. Returns u32.
    ReadFlags,
    /// POPFD. Produces no slot.
    WriteFlags,
    /// SGDT. The limit in the low sixteen bits, then the base, as u64.
    DescriptorTable,
    /// The port as u16. Returns this width.
    PortRead(Type),
    /// The port as u16, then the value. Produces no slot.
    PortWrite,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum AtomicKind {
    Add,
    And,
    Or,
    Xor,
    Exchange,
    CompareExchange,
}

impl Intrinsic {
    pub(crate) fn operands(self) -> usize {
        match self {
            Self::Atomic(AtomicKind::CompareExchange, _) | Self::Interrupt(_) => 3,
            Self::Cpuid(_) => 2,
            Self::Atomic(..) | Self::PortWrite => 2,
            Self::X87(
                X87Function::Arctangent
                | X87Function::ScaledLog2
                | X87Function::ScaledLog2Plus1
                | X87Function::Scale
                | X87Function::PartialRemainder,
            ) => 2,
            Self::Timestamp
            | Self::ReadMxcsr
            | Self::ReadX87Control
            | Self::ReadX87Status
            | Self::ClearX87Exceptions
            | Self::SetInterrupts(_)
            | Self::DescriptorTable
            | Self::FlushCaches => 0,
            _ => 1,
        }
    }

    pub(crate) fn produces_value(self) -> bool {
        !matches!(
            self,
            Self::Breakpoint
                | Self::WriteMxcsr
                | Self::PortWrite
                | Self::WriteX87Control
                | Self::ClearX87Exceptions
                | Self::SaveX87
                | Self::RestoreX87
                | Self::SetInterrupts(_)
                | Self::WriteFlags
                | Self::FlushCaches
        )
    }

    pub(crate) fn uses_machine(self) -> bool {
        !matches!(self, Self::Atomic(..))
    }
}

/// Arithmetic wraps at the operand width. Logical overshifts yield zero,
/// arithmetic overshifts replicate the sign and rotations reduce modulo width.
/// A select chooses between already-computed values. Use a branch for lazy reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Op {
    Unary(Unary, Value),
    Binary(Binary, Value, Value),
    Cast(Cast, Value, Type),
    /// An offset from a relocated frame region, with its identity intact.
    FrameOffset { base: u32, bias: u32, index: Value },
    Select {
        condition: Value,
        yes: Value,
        no: Value,
    },
    Load {
        address: Value,
        ty: Type,
    },
    /// Write 1, 2 or 4 bytes according to the value type. Produces no slot.
    Store {
        address: Value,
        value: Value,
    },
    /// One lane of an indivisible IR group. All lanes must be consecutive
    /// in ascending order, with the same address, width and direction.
    /// A read defines one u32 per lane. A write consumes one per lane.
    Wide {
        address: Value,
        width: Wide,
        lane: u8,
        store: Option<Value>,
    },
    /// Divide a double-word numerator by a word, all inputs u32. The u64
    /// result packs the quotient in the low word and remainder in the high.
    /// A zero divisor or out-of-range quotient stops execution immediately.
    Divide {
        high: Value,
        low: Value,
        divisor: Value,
        signed: bool,
    },
    /// Fail if the computed return stack pointer differs from the entry
    /// pointer. A frame check is ordered with all guest memory effects.
    CheckFrame {
        actual: Value,
        expected: Value,
    },
    /// Check a selected jump destination or a relocated return address
    /// before entering the continuation. Produces no slot.
    CheckTarget {
        actual: Value,
        expected: u32,
    },
    /// Order prior guest stores before subsequent stores. Produces no slot.
    StoreFence,
    /// Ordered with every other effect. See [Intrinsic].
    Intrinsic(Intrinsic, [Value; 3]),
}

impl Op {
    /// Change every operand in place.
    pub(crate) fn map_values(&mut self, map: &mut impl FnMut(Value) -> Value) {
        let mut replace = |v: &mut Value| *v = map(*v);
        match self {
            Op::Wide { address, store, .. } => {
                replace(address);
                if let Some(v) = store {
                    replace(v);
                }
            }
            Op::Divide {
                high, low, divisor, ..
            } => {
                replace(high);
                replace(low);
                replace(divisor);
            }
            Op::StoreFence => {}
            Op::Intrinsic(_, operands) => operands.iter_mut().for_each(&mut replace),
            Op::Unary(_, x)
            | Op::Cast(_, x, _)
            | Op::FrameOffset { index: x, .. }
            | Op::Load { address: x, .. }
            | Op::CheckTarget { actual: x, .. } => replace(x),
            Op::Binary(_, x, y)
            | Op::CheckFrame {
                actual: x,
                expected: y,
            }
            | Op::Store {
                address: x,
                value: y,
            } => {
                replace(x);
                replace(y);
            }
            Op::Select { condition, yes, no } => {
                replace(condition);
                replace(yes);
                replace(no);
            }
        }
    }

    pub fn produces_value(self) -> bool {
        if let Self::Intrinsic(op, _) = self {
            return op.produces_value();
        }
        !matches!(
            self,
            Self::Store { .. }
                | Self::Wide { store: Some(_), .. }
                | Self::CheckFrame { .. }
                | Self::CheckTarget { .. }
                | Self::StoreFence
        )
    }

    pub(crate) fn has_effect(self) -> bool {
        if let Self::Intrinsic(op, _) = self {
            return !matches!(op, Intrinsic::X87Status | Intrinsic::Cpuid(_));
        }
        matches!(
            self,
            Self::Divide { .. }
                | Self::CheckFrame { .. }
                | Self::CheckTarget { .. }
                | Self::Load { .. }
                | Self::Wide { .. }
                | Self::Store { .. }
                | Self::StoreFence
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Exit {
    /// Evaluate just the selected arm. Both arms must end in Yield (possibly after nested joins),
    /// with the same result types. The continuation sees the enclosing slots
    /// followed by those results, never either arm's private temporaries.
    Join {
        condition: Value,
        yes: Box<Block>,
        no: Box<Block>,
        next: Box<Block>,
    },
    /// Values passed from a Join arm to its continuation.
    Yield(Vec<Value>),
    /// Enter a loop. The body inherits the outer slots followed by one
    /// mutable slot per initial value. Returns leave the function.
    Loop {
        initial: Vec<Value>,
        body: Box<Block>,
    },
    /// Simultaneously replace the innermost loop parameters and repeat.
    Continue(Vec<Value>),
    Return(Value),
    /// Return a Rust tuple of at least two values. All paths must agree on
    /// field order and types. Supply the pre-return pointer in stack mode.
    ReturnMany {
        values: Vec<Value>,
        pointer: Option<Value>,
    },
    /// Dispatch a direct (literal) or indirect (slot) guest target. The
    /// continuation inherits all enclosing slots followed by one u32 result.
    Call {
        target: Value,
        arguments: Vec<Value>,
        next: Box<Block>,
    },
    /// A linked tuple call appends one slot per result, in declaration order.
    /// Match a definition, or opt into [Linker::with_word_calls] for missing word tuples.
    CallMany {
        target: Value,
        arguments: Vec<Value>,
        results: Vec<Type>,
        next: Box<Block>,
    },
    /// Return the host result without a continuation. Supply the pre-transfer
    /// pointer when using [Function::compile_with_stack].
    TailCall {
        target: Value,
        arguments: Vec<Value>,
        pointer: Option<Value>,
    },
    /// Return value and stack pointer immediately before ABI return cleanup.
    /// Use for ordinary returns with [Function::compile_with_stack].
    ReturnWithStack {
        value: Value,
        pointer: Value,
    },
    Branch {
        condition: Value,
        yes: Box<Block>,
        no: Box<Block>,
    },
}

impl Block {
    /// Operations and exits in this block and everything nested in it.
    pub(crate) fn size(&self) -> usize {
        let (mut total, mut pending) = (0, vec![self]);
        while let Some(block) = pending.pop() {
            total += block.ops.len() + 1;
            match &block.exit {
                Exit::Join { yes, no, next, .. } => pending.extend([&**yes, &**no, &**next]),
                Exit::Branch { yes, no, .. } => pending.extend([&**yes, &**no]),
                Exit::Loop { body, .. } => pending.push(body),
                Exit::Call { next, .. } | Exit::CallMany { next, .. } => pending.push(next),
                Exit::Yield(_)
                | Exit::Continue(_)
                | Exit::Return(_)
                | Exit::ReturnMany { .. }
                | Exit::TailCall { .. }
                | Exit::ReturnWithStack { .. } => {}
            }
        }
        total
    }
}

impl Exit {
    pub(crate) fn child_slots(&self) -> usize {
        match self {
            Self::Loop { initial, .. } => initial.len(),
            Self::Join { yes, .. } => {
                let mut arm = yes;
                while let Self::Join { next, .. } = &arm.exit {
                    arm = next;
                }
                match &arm.exit {
                    Self::Yield(values) => values.len(),
                    _ => 0,
                }
            }
            _ => self.call_results().len(),
        }
    }

    /// Slots appended on entry to a call continuation.
    fn call_results(&self) -> &[Type] {
        match self {
            Self::Call { .. } => &[Type::U32],
            Self::CallMany { results, .. } => results,
            _ => &[],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Block {
    pub ops: Vec<Op>,
    pub exit: Exit,
}

impl Block {
    pub fn returning(value: Value) -> Self {
        Self {
            ops: vec![],
            exit: Exit::Return(value),
        }
    }

    /// Never go on. It follows a call that is known not to return.
    pub(crate) fn stop() -> Self {
        Self {
            ops: vec![],
            exit: Exit::Loop {
                initial: vec![],
                body: Box::new(Self {
                    ops: vec![],
                    exit: Exit::Continue(vec![]),
                }),
            },
        }
    }
}

/// The adapter supplies the input names and the projection to return.
/// Names are checked before emission and never treated as expressions.
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Function {
    pub inputs: Vec<(String, Type)>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// Path from the root, with true for the yes child and false for the no child.
    pub path: Vec<bool>,
    /// Operation within that block, or None for a signature or terminator.
    pub operation: Option<usize>,
    pub message: &'static str,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("entry")?;
        for yes in &self.path {
            f.write_str(if *yes { ".yes" } else { ".no" })?;
        }
        if let Some(i) = self.operation {
            write!(f, " op {i}")?;
        }
        write!(f, ": {}", self.message)
    }
}
impl std::error::Error for Error {}

#[derive(Debug)]
pub struct RustFunction {
    /// Global table descriptors required by the emitted function.
    pub tables: std::collections::BTreeMap<String, RecoveredTable>,
    /// Path from the generated root module. See [LinkedGraph::source].
    pub symbol: String,
    pub source: String,
    /// Original parameter indices retained in the emitted signature.
    pub used_inputs: Vec<usize>,
    /// Scalar result, or the first field of a tuple.
    pub output: Type,
    /// Remaining tuple fields in slot order. Empty for scalar functions.
    pub additional_outputs: Vec<Type>,
    /// Includes reads performed by linked callees.
    pub reads_memory: bool,
    /// Includes writes performed by linked callees.
    pub writes_memory: bool,
    /// Includes wide accesses through linked functions.
    pub uses_wide_memory: bool,
    /// Includes [Machine] operations in linked functions.
    pub uses_machine: bool,
    /// A division in this function or a callee can raise [DivideError].
    pub divides: bool,
    /// A return in the call tree can raise [FrameError].
    pub checks_frame: bool,
    /// A jump or relocated return in the call tree can raise [TargetError].
    pub checks_target: bool,
    /// If true the final argument is a mutable [Host], including for memory.
    pub calls_host: bool,
    /// This function or a transitive dependency uses [WordHost].
    pub calls_word_host: bool,
    /// Directly linked targets, in source order, including repeated calls.
    pub linked_targets: Vec<u32>,
    /// Longest chain of direct Rust calls below this function, in edges.
    /// Zero for a leaf or a function that only dispatches through the host.
    pub link_depth: usize,
}

impl RustFunction {
    /// Whether this function uses a typed guest index.
    pub fn uses_handle(&self) -> bool {
        self.source.contains("GuestHandle::<")
    }

    /// Enums named in calls to [Memory::atomic] and [Machine::x87].
    pub(crate) fn support_types(&self) -> impl Iterator<Item = &'static str> + '_ {
        ["Atomic", "X87Function"].into_iter().filter(|name| {
            self.source.contains(&format!(" {name}::"))
                || self.source.contains(&format!("({name}::"))
        })
    }

    /// Whether this function needs [Extended] in scope.
    pub fn uses_extended(&self) -> bool {
        self.source.contains("Extended")
    }

    /// Whether this function needs [Float32] in scope.
    pub fn uses_float32(&self) -> bool {
        self.source.contains("Float32::")
    }
}

impl Function {
    /// Validate every operation and both sides of each branch before emitting.
    pub fn compile(&self) -> Result<RustFunction, Error> {
        Linker::default().compile(self, None)
    }

    /// Recover fixed stack addresses and require a balanced frame on every
    /// return path. All accesses remain observable through the memory adapter.
    pub fn compile_with_stack(&self, layout: StackLayout) -> Result<RustFunction, Error> {
        Linker::default().compile(self, Some(layout))
    }
}
