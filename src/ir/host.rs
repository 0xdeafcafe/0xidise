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
///
/// More than twelve arguments carry floating-point state explicitly. Then
/// argument 10 is zero without a mask and argument 11 is zero for a direct
/// call. Argument 12 holds the number of live x87 values on entry in bits
/// 0-7 and on return in bits 8-15. Bit 16 announces XMM words and bit 17 a
/// tail transfer. Argument 13 is the address of the return address that ends
/// the transfer. Three words follow for each x87 value from ST(0) down:
/// significand low and high, then sign and exponent. The XMM words come last.
/// First a mask with bit `4 * register + lane` set for each word the caller
/// passes, then XMM0 to XMM7 with the low word first. Fail if the target would
/// read a word outside the mask. The seven results are followed by the x87
/// values left on the stack, then all 32 XMM words, in the same layout.
///
/// The 32 answers replace every XMM word of the caller. If the target leaves
/// a word alone, answer with the word that came in. The caller passes each
/// word whose value it holds, its own incoming ones included, or else never
/// uses the answer for it. So a word outside the mask is unknown to the
/// callee, and its answer counts only if the target wrote it.
///
/// A tail transfer is a jump. ESP is the current stack pointer, no
/// continuation was pushed, argument 8 is zero and the cleanup is 0xffff,
/// meaning unknown. Run until the function returns through argument 13.
pub trait WordHost: Host {
    fn dispatch_words<const N: usize>(
        &mut self,
        target: u32,
        arguments: &[u32],
    ) -> Result<[u32; N], Self::Error>;
}
