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
        self.read_entry(read, entries, handle)
    }

    /// Address holding the pointer to the entries, before any later reload.
    pub fn slot_address_with<E>(
        self,
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
    ) -> Result<u32, E> {
        match self.indirect {
            ::core::option::Option::Some(offset) => Ok(read(self.root, 4)?.wrapping_add(offset)),
            ::core::option::Option::None => Ok(self.root),
        }
    }

    /// The caller retained the address of the table pointer, not the pointer.
    pub fn lookup_from_slot_with<E>(
        self,
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
        slot: u32,
        handle: u32,
    ) -> Result<u32, E> {
        let entries = read(slot, 4)?;
        self.read_entry(read, entries, handle)
    }

    fn read_entry<E>(
        self,
        mut read: impl FnMut(u32, u8) -> Result<u32, E>,
        entries: u32,
        handle: u32,
    ) -> Result<u32, E> {
        let index = handle & self.mask;
        let entry = entries.wrapping_add(index.wrapping_mul(self.stride));
        read(entry.wrapping_add(self.offset), 4)
    }
}
