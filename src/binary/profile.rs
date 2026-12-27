//! Entry assumptions and translation budgets. These are never inferred from
//! the build host. Each decoded instruction still has its architectural meaning.
use iced_x86::Mnemonic;
use serde::Deserialize;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Profile {
    pub target: Target,
    pub analysis: Analysis,
}

impl Profile {
    pub fn from_toml(input: &str) -> Result<Self, String> {
        let profile: Self = toml::from_str(input).map_err(|e| e.to_string())?;
        profile.validate()?;
        Ok(profile)
    }

    pub(super) fn validate(&self) -> Result<(), String> {
        if self.target.bits != 32 {
            return Err("only 32-bit x86 images are supported".into());
        }
        let limits = self.analysis;
        // Nested blocks use the compiler stack and the IR validates to depth 64.
        // A REP can add two blocks for a single source nesting level.
        if limits.max_branch_depth > 32 {
            return Err("max_branch_depth must be between 0 and 32".into());
        }
        if !(1..=65536).contains(&limits.max_expanded_instructions) {
            return Err("max_expanded_instructions must be between 1 and 65536".into());
        }
        if limits.max_function_lines == 0 {
            return Err("max_function_lines must be at least 1".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Analysis {
    /// Allow checked host calls to rejected callees and indirect targets.
    pub bridge_calls: bool,
    /// Export control-flow blocks with a known incoming frame separately.
    pub frame_blocks: bool,
    /// Try a single learned floating-point boundary after ordinary lifting fails.
    pub learned_reconstruction: bool,
    /// Suggest checked vector idioms when rendering Rust.
    pub learned_cleanup: bool,
    /// Infer shared layouts and typed indices after linking.
    pub structural_recovery: bool,
    /// Seed unique .text ranges from a stripped i386 ELF unwind index.
    pub unwind_entries: bool,
    /// Seed speculative callback addresses passed at decoded calls.
    pub callback_immediates: bool,
    /// Seed isolated data pointers with independent code boundary evidence.
    pub isolated_pointers: bool,
    /// Keep data-only pointers inside anchored instructions out of Rust output.
    pub exclude_instruction_interiors: bool,
    /// How to propose checked guest cleanup when several sites share a deficit.
    pub multi_call_cleanup: MultiCallCleanup,
    /// Pass changed values to a shared continuation after straight-line branches.
    pub branch_joins: bool,
    /// Follow nested conditional paths to a common continuation.
    pub nested_joins: bool,
    /// Retry cycles with control-flow based loop exit discovery.
    pub shared_loop_exits: bool,
    /// Emit a loop over basic blocks when no structured form is found.
    pub block_loops: bool,
    /// Export code entered inside a frame with ESP as an explicit result.
    pub stack_results: bool,
    /// Bridge a callee using its known returns when another exit is unknown.
    pub partial_cleanup: bool,
    /// Write one row per guest memory access with its instruction and view.
    pub access_sites: bool,
    /// Keep the lifted functions, so [replay_text](super::Translation::replay_text)
    /// can compare the written Rust with them.
    pub replay_text: bool,
    /// Turn private stack slots, saved registers and stack arguments into values.
    pub recover_frames: bool,
    /// Drop registers and vector lanes that a function returns but no caller reads.
    pub drop_results: bool,
    /// Break out of nested values and loops early.
    pub early_exits: bool,
    /// Name locals after fields, globals, saved registers and counters as well.
    pub name_by_rule: bool,
    /// Pass and take back only the XMM lanes that a directly called function
    /// can read and write, if everything it reaches is known.
    pub narrow_lanes: bool,
    /// Return the saved registers of functions that unknown code can call, read
    /// from their stack slots, instead of proving that they come back unchanged.
    pub return_saved: bool,
    /// Group related functions using the bundled island classifier.
    pub learned_islands: bool,
    /// Recover bounded indirect branches with a runtime destination check.
    pub jump_tables: bool,
    /// Inline frame setup, teardown and stack probes that move the return address.
    pub stack_helpers: bool,
    /// Allow a checked return when calls obscure an established frame.
    pub runtime_stack_checks: bool,
    /// Expose live incoming XMM lanes as explicit binary32 word arguments.
    pub xmm_inputs: bool,
    /// Retry missing register results by replaying straight-line guest helpers.
    pub max_leaf_instructions: usize,
    /// Accept FS and GS bases as explicit arguments for segmented memory operands.
    pub segment_inputs: bool,
    pub max_call_depth: usize,
    pub max_branch_depth: usize,
    pub max_expanded_instructions: usize,
    /// Lines above which `oxidise check` refuses an exported function.
    pub max_function_lines: usize,
}

impl Default for Analysis {
    fn default() -> Self {
        Self {
            bridge_calls: false,
            frame_blocks: false,
            learned_reconstruction: false,
            learned_cleanup: false,
            structural_recovery: false,
            unwind_entries: false,
            callback_immediates: false,
            isolated_pointers: false,
            exclude_instruction_interiors: false,
            multi_call_cleanup: MultiCallCleanup::Pushes,
            branch_joins: true,
            nested_joins: true,
            shared_loop_exits: true,
            block_loops: false,
            stack_results: false,
            partial_cleanup: false,
            access_sites: false,
            replay_text: false,
            recover_frames: false,
            drop_results: false,
            early_exits: false,
            name_by_rule: false,
            narrow_lanes: false,
            return_saved: false,
            learned_islands: true,
            jump_tables: true,
            stack_helpers: true,
            runtime_stack_checks: true,
            xmm_inputs: true,
            max_leaf_instructions: 64,
            segment_inputs: true,
            max_call_depth: 24,
            max_branch_depth: 32,
            max_expanded_instructions: 8192,
            max_function_lines: 30_000,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Target {
    pub architecture: Architecture,
    pub bits: u8,
    pub abi: Abi,
    pub result: ResultRegisters,
    pub direction: Direction,
    /// Require WordHost to reject any guest call that changes EBP.
    pub preserve_host_ebp: bool,
    pub x87: X87,
    pub sse: Sse,
}

impl Default for Target {
    fn default() -> Self {
        Self {
            architecture: Architecture::X86,
            bits: 32,
            abi: Abi::Auto,
            result: ResultRegisters::Eax,
            direction: Direction::Forward,
            preserve_host_ebp: false,
            x87: X87::default(),
            sse: Sse::default(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Architecture {
    X86,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum MultiCallCleanup {
    Off,
    Paths,
    Pushes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Abi {
    /// Follow the cleanup immediate on each RET.
    Auto,
    /// Only accept caller cleanup.
    Cdecl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ResultRegisters {
    Eax,
    EaxEdx,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Direction {
    Forward,
    Backward,
    #[default]
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Precision {
    #[default]
    Extended,
    Double,
    Single,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Rounding {
    #[default]
    NearestEven,
    Down,
    Up,
    TowardZero,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Exceptions {
    #[default]
    Masked,
    Unmasked,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct X87 {
    pub precision: Precision,
    pub rounding: Rounding,
    pub exceptions: Exceptions,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Sse {
    pub rounding: Rounding,
    pub exceptions: Exceptions,
    pub flush_to_zero: bool,
    pub denormals_are_zero: bool,
}

/// Decoded writes, including those past an earlier translation blocker.
/// A load from memory doesn't establish the value that will be read at runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlChange {
    Direction(Direction),
    X87,
    Mxcsr,
    Restore,
}

impl ControlChange {
    pub(super) fn detect(m: Mnemonic) -> Option<Self> {
        use Mnemonic::*;
        Some(match m {
            Cld => Self::Direction(Direction::Forward),
            Std => Self::Direction(Direction::Backward),
            Fldcw | Fldenv | Frstor | Finit | Fninit | Fnsave | Fsave | Fnstenv | Fstenv => {
                Self::X87
            }
            Ldmxcsr | Vldmxcsr => Self::Mxcsr,
            Fxrstor | Fxrstor64 | Xrstor | Xrstor64 | Xrstors | Xrstors64 => Self::Restore,
            _ => return None,
        })
    }

    /// Whether the instruction became an ordered operation on the host,
    /// which refuses a mode that differs from the profile.
    pub(super) fn hosted(m: Mnemonic) -> bool {
        matches!(
            m,
            Mnemonic::Ldmxcsr | Mnemonic::Fldcw | Mnemonic::Fnsave | Mnemonic::Frstor
        )
    }

    pub(super) fn blocker(self) -> Option<&'static str> {
        match self {
            Self::Direction(_) => None,
            Self::X87 => Some("runtime x87 control change"),
            Self::Mxcsr => Some("runtime MXCSR change"),
            Self::Restore => Some("runtime floating-point state restore"),
        }
    }
}
