/// x87 functions whose last bits depend on the processor's own approximation.
/// Operands are ST(0), then ST(1) for the two-operand forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum X87Function {
    /// FSIN and FCOS. Outside +-2^63 the operand returns unchanged.
    Sine,
    Cosine,
    /// FPTAN, without the 1.0 it pushes. Outside +-2^63 the processor pushes
    /// nothing, which the generated stack cannot represent. Return an error.
    Tangent,
    /// FPATAN, the arctangent of ST(1) / ST(0) in the quadrant of both signs.
    Arctangent,
    /// FYL2X, ST(1) * log2(ST(0)).
    ScaledLog2,
    /// FYL2XP1, ST(1) * log2(ST(0) + 1).
    ScaledLog2Plus1,
    /// F2XM1, 2^ST(0) - 1.
    Exp2Minus1,
    /// FSCALE, ST(0) * 2^trunc(ST(1)).
    Scale,
    /// FRNDINT, using the current rounding control.
    RoundToInteger,
    /// The two results of FXTRACT: the unbiased exponent as a number, and the
    /// operand scaled into [1, 2). Zero gives minus infinity and zero.
    Exponent,
    Significand,
    /// One FPREM step on ST(0) and ST(1). The next status word reports the
    /// condition bits it sets.
    PartialRemainder,
    /// FXAM. Returns the operand. The next status word reports its class.
    Examine,
}

/// Processor operations that guest memory and registers don't determine.
/// Only functions that execute one require this interface. Calls happen in
/// guest order with every memory access, and an error stops the function.
pub trait Machine: Memory {
    /// RDTSC.
    fn timestamp(&mut self) -> Result<u64, Self::Error>;

    /// INT3 at this guest address. Return Ok to continue after it.
    fn breakpoint(&mut self, address: u32) -> Result<(), Self::Error>;

    /// Operands and result are 80-bit values in the FLD m80 byte order.
    fn x87(
        &mut self,
        function: X87Function,
        operands: &[[u8; 10]],
    ) -> Result<[u8; 10], Self::Error>;

    /// The word FNSTSW would store. `conditions` has the known C0, C2 and C3
    /// at bits 8, 10 and 14. Keep them and supply TOP, C1 and the sticky
    /// exception bits, which generated code doesn't track.
    fn x87_status(&mut self, conditions: u16) -> Result<u16, Self::Error>;

    /// RCPSS or RSQRTSS on binary32 bits. The approximation is specific to
    /// the processor.
    fn reciprocal(&mut self, square_root: bool, bits: u32) -> Result<u32, Self::Error>;

    /// FNSTCW.
    fn x87_control(&mut self) -> Result<u16, Self::Error>;

    /// FLDCW. Generated arithmetic assumes the exported x87 profile, so return
    /// an error if this value selects another precision, rounding or mask.
    fn set_x87_control(&mut self, value: u16) -> Result<(), Self::Error>;

    /// FNCLEX.
    fn clear_x87_exceptions(&mut self) -> Result<(), Self::Error>;

    /// FNSAVE. Write the 108-byte state at this address, then initialise the
    /// x87 state. Generated code keeps the register stack itself and only asks
    /// while the function has nothing on it.
    fn save_x87(&mut self, address: u32) -> Result<(), Self::Error>;

    /// FRSTOR. Read the 108-byte state at this address. Return an error if it
    /// selects a different mode or fills the register stack.
    fn restore_x87(&mut self, address: u32) -> Result<(), Self::Error>;

    /// The word FNSTSW would store when no comparison in this function set
    /// C0, C2 and C3. Generated code doesn't report its own comparisons. Right
    /// after [X87Function::PartialRemainder] or [X87Function::Examine] they are the
    /// ones that operation set.
    fn x87_status_word(&mut self) -> Result<u16, Self::Error>;

    /// STMXCSR.
    fn mxcsr(&mut self) -> Result<u32, Self::Error>;

    /// LDMXCSR. Generated arithmetic assumes the exported SSE profile.
    /// Return an error if this value selects a different mode.
    fn set_mxcsr(&mut self, value: u32) -> Result<(), Self::Error>;

    /// CPUID with EAX and ECX. Returns EAX, EBX, ECX and EDX. Generated code
    /// asks once for each register, so the answer must not change.
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Result<[u32; 4], Self::Error>;

    /// INT with this vector. Takes EAX, ECX and EDX and returns EAX. The
    /// service must keep the other registers. Execution resumes after the
    /// instruction, or for 2Dh after the INT3 that follows it.
    fn interrupt(&mut self, vector: u8, registers: [u32; 3]) -> Result<u32, Self::Error>;

    /// STI and CLI.
    fn set_interrupts(&mut self, enabled: bool) -> Result<(), Self::Error>;

    /// WBINVD.
    fn flush_caches(&mut self) -> Result<(), Self::Error>;

    /// The word PUSHFD stores. `arithmetic` holds CF, PF, AF, ZF, SF and OF in
    /// their usual bits. Every other bit belongs to the processor.
    fn flags_word(&mut self, arithmetic: u32) -> Result<u32, Self::Error>;

    /// POPFD. The caller tracks the arithmetic flags itself. Return an error
    /// if this value sets the direction flag, or a mode it cannot run in.
    fn set_flags_word(&mut self, value: u32) -> Result<(), Self::Error>;

    /// SGDT. The limit is in the low sixteen bits and the base above it.
    fn descriptor_table(&mut self) -> Result<u64, Self::Error>;

    /// IN and OUT. Width is 1, 2 or 4 bytes.
    fn port_read(&mut self, port: u16, width: u8) -> Result<u32, Self::Error>;
    fn port_write(&mut self, port: u16, width: u8, value: u32) -> Result<(), Self::Error>;
}
