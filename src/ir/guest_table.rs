/// Guest table layout. The root and entries may change between calls.
#[derive(Clone, Copy)]
pub struct GuestTable {
    root: u32,
    indirect: ::core::option::Option<u32>,
    mask: u32,
    stride: u32,
    offset: u32,
}

impl GuestTable {
    pub fn lookup_with<E>(
        self,
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
        handle: u32,
    ) -> Result<u32, E> {
        let root = read(self.root, 4)?;
        let entries = match self.indirect {
            ::core::option::Option::Some(offset) => read(root.wrapping_add(offset), 4)?,
            ::core::option::Option::None => root,
        };
        let index = handle & self.mask;
        let entry = entries.wrapping_add(index.wrapping_mul(self.stride));
        read(entry.wrapping_add(self.offset), 4)
    }
}
