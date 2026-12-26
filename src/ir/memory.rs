/// The function cannot resume its caller with this stack pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameError {
    pub expected: u32,
    pub actual: u32,
}

impl From<FrameError> for () {
    fn from(_: FrameError) {}
}

/// A guest jump or relocated return selected an unexpected destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetError {
    pub expected: u32,
    pub actual: u32,
}

impl From<TargetError> for () {
    fn from(_: TargetError) {}
}

/// Locked read-modify-write operations. `operand` is the other input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Atomic {
    Add,
    And,
    Or,
    Xor,
    Exchange,
    CompareExchange { expected: u32 },
}

impl Atomic {
    /// The word to store, before truncating it to the operand width.
    pub fn apply(self, old: u32, operand: u32) -> u32 {
        match self {
            Self::Add => old.wrapping_add(operand),
            Self::And => old & operand,
            Self::Or => old | operand,
            Self::Xor => old ^ operand,
            Self::Exchange => operand,
            Self::CompareExchange { expected } if old == expected => operand,
            Self::CompareExchange { .. } => old,
        }
    }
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

    /// Read one stack word, counting arguments from one after the return address.
    /// Overrides must preserve the single read and its side effects and faults.
    fn read_arg(&mut self, stack: u32, position: u32) -> Result<u32, Self::Error> {
        self.read(stack.wrapping_add(position.wrapping_mul(4)), 4)
    }

    /// Read one word at a byte depth below the entry stack pointer.
    /// A local can alias other guest memory. Always perform the read.
    fn read_local(&mut self, stack: u32, depth: u32) -> Result<u32, Self::Error> {
        self.read(stack.wrapping_sub(depth), 4)
    }

    /// Write one word below the entry stack pointer, preserving the guest fault.
    fn write_local(&mut self, stack: u32, depth: u32, value: u32) -> Result<(), Self::Error> {
        self.write(stack.wrapping_sub(depth), 4, value)
    }

    /// Store words toward lower addresses, in the guest's push order.
    fn write_locals<const N: usize>(
        &mut self,
        stack: u32,
        depth: u32,
        words: [u32; N],
    ) -> Result<(), Self::Error>
    where
        Self: Sized,
    {
        let mut address = stack.wrapping_sub(depth);
        for word in words {
            self.write(address, 4, word)?;
            address = address.wrapping_sub(4);
        }
        Ok(())
    }

    /// Reload words toward higher addresses. A fault stops at that word.
    fn read_locals<const N: usize>(
        &mut self,
        stack: u32,
        depth: u32,
    ) -> Result<[u32; N], Self::Error>
    where
        Self: Sized,
    {
        let mut address = stack.wrapping_sub(depth);
        let mut words = [0; N];
        for word in &mut words {
            *word = self.read(address, 4)?;
            address = address.wrapping_add(4);
        }
        Ok(words)
    }

    /// Clear consecutive words in order, preserving each write and the first fault.
    fn clear_words(&mut self, start: u32, count: u32) -> Result<(), Self::Error> {
        for i in 0..count {
            self.write(start.wrapping_add(i.wrapping_mul(4)), 4, 0)?;
        }
        Ok(())
    }

    /// Apply one locked read-modify-write and return the previous word.
    /// Store the result even if a comparison fails, as the processor does.
    /// The default is indivisible only while `&mut self` is the sole access
    /// to guest memory. Override it if other threads can reach that memory.
    fn atomic(
        &mut self,
        address: u32,
        width: u8,
        operation: Atomic,
        operand: u32,
    ) -> Result<u32, Self::Error> {
        let old = self.read(address, width)?;
        let mask = u32::MAX >> (32 - 8 * u32::from(width));
        self.write(address, width, operation.apply(old, operand) & mask)?;
        Ok(old)
    }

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
