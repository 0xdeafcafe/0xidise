/// A guest word with a recovered index calculation. The high bits survive
/// round trips. Only the guest can decide whether the slot is live.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GuestHandle<const MASK: u32, const STRIDE: u32>(u32);

impl<const MASK: u32, const STRIDE: u32> GuestHandle<MASK, STRIDE> {
    pub fn from_raw(word: u32) -> Self {
        Self(word)
    }

    pub fn raw(self) -> u32 {
        self.0
    }

    pub fn byte_offset(self) -> u32 {
        (self.0 & MASK).wrapping_mul(STRIDE)
    }
}
