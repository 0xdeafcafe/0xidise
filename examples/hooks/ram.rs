#[derive(Default)]
struct Ram(std::collections::BTreeMap<u32, u32>);

impl Memory for Ram {
    type Error = u32;
    fn read(&mut self, address: u32, width: u8) -> Result<u32, u32> {
        if width != 4 {
            return Err(address);
        }
        self.0.get(&address).copied().ok_or(address)
    }
    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), u32> {
        if width != 4 {
            return Err(address);
        }
        self.0.insert(address, value);
        Ok(())
    }
}
