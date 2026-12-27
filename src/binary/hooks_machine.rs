
impl<M: Machine, L: std::io::Write> Machine for Hooks<M, L> {
    fn timestamp(&mut self) -> Result<u64, Self::Error> {
        self.memory.timestamp().map_err(HookError::Host)
    }
    fn breakpoint(&mut self, address: u32) -> Result<(), Self::Error> {
        self.memory.breakpoint(address).map_err(HookError::Host)
    }
    fn x87(
        &mut self,
        function: X87Function,
        operands: &[[u8; 10]],
    ) -> Result<[u8; 10], Self::Error> {
        self.memory.x87(function, operands).map_err(HookError::Host)
    }
    fn x87_status(&mut self, conditions: u16) -> Result<u16, Self::Error> {
        self.memory.x87_status(conditions).map_err(HookError::Host)
    }
    fn reciprocal(&mut self, square_root: bool, bits: u32) -> Result<u32, Self::Error> {
        self.memory.reciprocal(square_root, bits).map_err(HookError::Host)
    }
    fn x87_control(&mut self) -> Result<u16, Self::Error> {
        self.memory.x87_control().map_err(HookError::Host)
    }
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Result<[u32; 4], Self::Error> {
        self.memory.cpuid(leaf, subleaf).map_err(HookError::Host)
    }
    fn interrupt(&mut self, vector: u8, registers: [u32; 3]) -> Result<u32, Self::Error> {
        self.memory.interrupt(vector, registers).map_err(HookError::Host)
    }
    fn set_interrupts(&mut self, enabled: bool) -> Result<(), Self::Error> {
        self.memory.set_interrupts(enabled).map_err(HookError::Host)
    }
    fn save_x87(&mut self, address: u32) -> Result<(), Self::Error> {
        self.memory.save_x87(address).map_err(HookError::Host)
    }
    fn restore_x87(&mut self, address: u32) -> Result<(), Self::Error> {
        self.memory.restore_x87(address).map_err(HookError::Host)
    }
    fn flags_word(&mut self, arithmetic: u32) -> Result<u32, Self::Error> {
        self.memory.flags_word(arithmetic).map_err(HookError::Host)
    }
    fn set_flags_word(&mut self, value: u32) -> Result<(), Self::Error> {
        self.memory.set_flags_word(value).map_err(HookError::Host)
    }
    fn descriptor_table(&mut self) -> Result<u64, Self::Error> {
        self.memory.descriptor_table().map_err(HookError::Host)
    }
    fn flush_caches(&mut self) -> Result<(), Self::Error> {
        self.memory.flush_caches().map_err(HookError::Host)
    }
    fn set_x87_control(&mut self, value: u16) -> Result<(), Self::Error> {
        self.memory.set_x87_control(value).map_err(HookError::Host)
    }
    fn clear_x87_exceptions(&mut self) -> Result<(), Self::Error> {
        self.memory.clear_x87_exceptions().map_err(HookError::Host)
    }
    fn x87_status_word(&mut self) -> Result<u16, Self::Error> {
        self.memory.x87_status_word().map_err(HookError::Host)
    }
    fn mxcsr(&mut self) -> Result<u32, Self::Error> {
        self.memory.mxcsr().map_err(HookError::Host)
    }
    fn set_mxcsr(&mut self, value: u32) -> Result<(), Self::Error> {
        self.memory.set_mxcsr(value).map_err(HookError::Host)
    }
    fn port_read(&mut self, port: u16, width: u8) -> Result<u32, Self::Error> {
        self.memory.port_read(port, width).map_err(HookError::Host)
    }
    fn port_write(&mut self, port: u16, width: u8, value: u32) -> Result<(), Self::Error> {
        self.memory.port_write(port, width, value).map_err(HookError::Host)
    }
}
