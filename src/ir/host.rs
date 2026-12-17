/// A returning call resumes its caller. A tail transfer returns the
/// dispatcher's result directly to the caller's caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transfer {
    Call,
    Tail,
}

/// Adapter-defined, fallible dispatch using the same state as memory accesses.
/// Resolve the guest target explicitly and return an error for unknown targets.
pub trait Host: Memory {
    fn dispatch(
        &mut self,
        kind: Transfer,
        target: u32,
        arguments: &[u32],
    ) -> Result<u32, Self::Error>;
}

/// A missing implementation with several word results. The host must
/// execute the call or fail before the caller can resume.
///
/// For x86 guest bridges, arguments are EAX ECX EDX EBX ESP EBP ESI EDI
/// after CALL, then the expected continuation and RET cleanup in bytes.
/// Return the registers in that order except ESP. Reject a different
/// continuation, ESP != input ESP + 4 + cleanup (wrapping), non-forward
/// direction, unbalanced x87 stack or incompatible floating-point mode.
/// If argument 10 exists, it is a register preservation mask (bit 5 for
/// EBP). Reject any change to a masked register. Argument 11, if present,
/// identifies the indirect call site. Resolve the runtime target or fail.
pub trait WordHost: Host {
    fn dispatch_words<const N: usize>(
        &mut self,
        target: u32,
        arguments: &[u32],
    ) -> Result<[u32; N], Self::Error>;
}
