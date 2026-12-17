/// The function cannot resume its caller with this stack pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameError {
    pub expected: u32,
    pub actual: u32,
}

impl From<FrameError> for () {
    fn from(_: FrameError) {}
}

/// A guest jump selected a target other than the one in the translated case.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetError {
    pub expected: u32,
    pub actual: u32,
}

impl From<TargetError> for () {
    fn from(_: TargetError) {}
}

/// Shared memory for generated functions that may write.
///
/// Width is 1, 2 or 4 bytes. The adapter defines byte order, address mapping
/// and faults. Reads return a zero-extended word. Writes receive a word with
/// unused high bits cleared. An error stops the function immediately.
/// The adapter owns any side effects of a failed access.
pub trait Memory {
    type Error;
    fn read(&mut self, address: u32, width: u8) -> Result<u32, Self::Error>;
    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), Self::Error>;

    /// Order guest stores. Ordinary RAM uses a conservative host fence.
    /// Adapters with buffered or device writes must implement their own ordering.
    fn store_fence(&mut self) -> Result<(), Self::Error> {
        std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
        Ok(())
    }
}

/// A single guest access to two or four words in increasing address order.
/// Enforce the requested byte alignment (1 or 16) before accessing memory.
/// Report a fault as one failed operation. Avoid partially writing the block.
pub trait WideMemory: Memory {
    fn read_words<const N: usize>(
        &mut self,
        address: u32,
        alignment: u8,
    ) -> Result<[u32; N], Self::Error>;
    fn write_words<const N: usize>(
        &mut self,
        address: u32,
        alignment: u8,
        words: [u32; N],
    ) -> Result<(), Self::Error>;
}
