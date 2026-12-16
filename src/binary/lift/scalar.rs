//! Scalar SSE with a known low lane. The ABI does not import XMM values
//! or track FP exception state. Never narrow a packed memory access.
use super::*;

fn lane(reg: Register) -> Result<usize> {
    if !reg.is_xmm() || reg.number() >= 8 {
        return Err("unsupported XMM register");
    }
    Ok(reg.number())
}

impl Builder {
    fn xmm(&self, reg: Register) -> Result<Value> {
        self.state.xmm[lane(reg)?].ok_or("unknown XMM input")
    }

    pub(super) fn scalar(&mut self, i: &Instruction, mode: profile::Sse) -> Result<()> {
        let m = i.mnemonic();
        if matches!(m, M::Addss | M::Subss | M::Mulss | M::Divss | M::Sqrtss)
            && mode != profile::Sse::default()
        {
            return Err("unsupported SSE arithmetic mode");
        }
        if i.op0_kind() == OpKind::Memory {
            if m != M::Movss {
                return Err("packed memory access");
            }
            let dst = self.place(i, 0)?;
            let source = self.xmm(i.op1_register())?;
            self.write(dst, source);
            return Ok(());
        }
        let dst = lane(i.op0_register())?;
        if m == M::Xorps && i.op0_register() == i.op1_register() {
            self.state.xmm[dst] = Some(0u32.into());
            return Ok(());
        }
        let right = if i.op1_kind() == OpKind::Register {
            self.xmm(i.op1_register())?
        } else {
            if i.memory_size().size() != 4 {
                return Err("packed memory access");
            }
            self.operand(i, 1)?
        };
        let result = match m {
            M::Movss | M::Movaps | M::Movups => right,
            M::Sqrtss => self.emit(Op::Unary(Unary::F32Sqrt, right)),
            _ => {
                let left = self.xmm(i.op0_register())?;
                let op = match m {
                    M::Xorps => B::Xor,
                    M::Addss => B::F32Add,
                    M::Subss => B::F32Sub,
                    M::Mulss => B::F32Mul,
                    M::Divss => B::F32Div,
                    _ => return Err("unsupported scalar arithmetic"),
                };
                self.bin(op, left, right)
            }
        };
        self.state.xmm[dst] = Some(result);
        Ok(())
    }
}
