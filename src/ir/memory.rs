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
}
