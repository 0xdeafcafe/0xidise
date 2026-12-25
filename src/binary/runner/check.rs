//! Replay a finished leaf call against the exported library. No guest writes
//! are repeated. The library must consume the same ordered access transcript.
use super::cpu::Fault;
use oxidised::Memory;
use std::cell::RefCell;
use std::collections::VecDeque;

#[derive(Debug, PartialEq)]
pub enum Event {
    Read(u32, u32, u32),
    Write(u32, u32, u32),
}

pub struct Call {
    pc: u32,
    regs: [u32; 9],
    gs: u32,
    events: RefCell<VecDeque<Event>>,
}

impl Call {
    pub fn start(pc: u32, regs: [u32; 9], gs: u32) -> Option<Self> {
        ELIGIBLE.binary_search(&pc).ok()?;
        Some(Self {
            pc,
            regs,
            gs,
            events: RefCell::default(),
        })
    }

    pub fn record(&self, event: Event) -> Result<(), Fault> {
        let mut events = self.events.borrow_mut();
        if events.len() >= 65536 {
            return Err(Fault::Limit);
        }
        events.push_back(event);
        Ok(())
    }

    pub fn check(mut self, after: &[u32; 9]) -> Result<(), Fault> {
        let pc = self.pc;
        if after[4] != self.regs[4] {
            return Err(Fault::Mismatch(pc, "stack"));
        }
        compare(&mut self, after)?;
        if !self.events.get_mut().is_empty() {
            return Err(Fault::Mismatch(pc, "missing access"));
        }
        Ok(())
    }
}

impl Memory for Call {
    type Error = Fault;

    fn read(&mut self, address: u32, width: u8) -> Result<u32, Fault> {
        match self.events.get_mut().pop_front() {
            Some(Event::Read(p, w, value)) if p == address && w == u32::from(width) => Ok(value),
            _ => Err(Fault::Mismatch(self.pc, "read")),
        }
    }

    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), Fault> {
        if self.events.get_mut().pop_front() == Some(Event::Write(address, width.into(), value)) {
            Ok(())
        } else {
            Err(Fault::Mismatch(self.pc, "write"))
        }
    }
}
