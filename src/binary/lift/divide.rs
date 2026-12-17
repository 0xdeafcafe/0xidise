use super::*;

impl Builder {
    pub(super) fn divide(&mut self, i: &Instruction) -> Result<()> {
        if !matches!(i.code(), Code::Div_rm32 | Code::Idiv_rm32) {
            return Err("unsupported divide width");
        }
        // Read a memory operand first. A load fault precedes any divide error.
        let divisor = self.operand(i, 0)?;
        let pair = self.emit(Op::Divide {
            high: self.state.regs[2],
            low: self.state.regs[0],
            divisor,
            signed: i.mnemonic() == M::Idiv,
        });
        self.state.regs[0] = self.emit(Op::Cast(Cast::Truncate, pair, Type::U32));
        let high = self.bin(B::Shr, pair, 32u32.into());
        self.state.regs[2] = self.emit(Op::Cast(Cast::Truncate, high, Type::U32));
        self.state.flags = None;
        Ok(())
    }
}
