// One processor per replay side. Nested calls share it, including calls
// through another memory wrapper. replay_limit::run resets it on entry.
thread_local! {
    static CPU: std::cell::RefCell<model::Processor> = Default::default();
    static STATUS: std::cell::Cell<u16> = const { std::cell::Cell::new(0) };
}

fn reset_processor() {
    CPU.set(Default::default());
    STATUS.set(0);
}

pub fn read_ticks() -> u64 {
    CPU.with_borrow_mut(|cpu| {
        let time = model::timestamp(cpu.clock);
        cpu.clock += 1;
        time
    })
}

impl dyn Memory<Error = ()> + '_ {
    // Machine services outside the numerical model are observable calls.
    // Use a reserved target for each service, with the full request as words.
    pub fn interrupt(&mut self, vector: u8, registers: [u32; 3]) -> Result<u32, ()> {
        let [a, b, c] = registers;
        let mut reply = [0];
        unfinished(0xffff_ff01, &[vector.into(), a, b, c], &mut reply);
        Ok(reply[0])
    }

    pub fn port_read(&mut self, port: u16, width: u8) -> Result<u32, ()> {
        let mut reply = [0];
        unfinished(0xffff_ff02, &[port.into(), width.into()], &mut reply);
        Ok(reply[0])
    }

    pub fn port_write(&mut self, port: u16, width: u8, value: u32) -> Result<(), ()> {
        unfinished(0xffff_ff03, &[port.into(), width.into(), value], &mut []);
        Ok(())
    }

    pub fn flush_caches(&mut self) -> Result<(), ()> {
        self.store_fence()
    }

    pub fn timestamp(&mut self) -> Result<u64, ()> {
        Ok(read_ticks())
    }

    pub fn breakpoint(&mut self, _address: u32) -> Result<(), ()> {
        // As in calls::replay, continue after INT3.
        Ok(())
    }

    pub fn reciprocal(&mut self, square_root: bool, bits: u32) -> Result<u32, ()> {
        Ok(model::reciprocal(bits, square_root))
    }

    pub fn x87(&mut self, f: X87Function, operands: &[[u8; 10]]) -> Result<[u8; 10], ()> {
        let a = Extended::from_bytes(*operands.first().ok_or(())?);
        let b = operands.get(1).copied().map(Extended::from_bytes).unwrap_or(a);
        model::function(f, a, b).map(Extended::to_bytes).ok_or(())
    }

    pub fn x87_control(&mut self) -> Result<u16, ()> {
        Ok(CPU.with_borrow(|cpu| cpu.control))
    }

    pub fn set_x87_control(&mut self, value: u16) -> Result<(), ()> {
        CPU.with_borrow_mut(|cpu| cpu.control = value);
        Ok(())
    }

    pub fn x87_status(&mut self, conditions: u16) -> Result<u16, ()> {
        STATUS.set((STATUS.get() & !0x4500) | (conditions & 0x4500));
        self.x87_status_word()
    }

    pub fn x87_status_word(&mut self) -> Result<u16, ()> {
        Ok(STATUS.get())
    }

    pub fn clear_x87_exceptions(&mut self) -> Result<(), ()> {
        STATUS.set(STATUS.get() & !0x80ff);
        Ok(())
    }

    pub fn mxcsr(&mut self) -> Result<u32, ()> {
        Ok(CPU.with_borrow(|cpu| cpu.mxcsr))
    }

    pub fn set_mxcsr(&mut self, value: u32) -> Result<(), ()> {
        CPU.with_borrow_mut(|cpu| cpu.mxcsr = value);
        Ok(())
    }
}
