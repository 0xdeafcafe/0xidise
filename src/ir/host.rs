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
