//! Legacy packed SSE. Preserve unknown lanes across partial moves and
//! lane permutations. A store can only consume fully defined words.
use super::{scalar::lane, *};
use crate::ir::Wide;

impl Builder {
    pub(super) fn movmskps(&mut self, i: &Instruction) -> Result<()> {
        let dst = self.place(i, 0)?;
        let words = self.state.xmm[lane(i.op1_register())?];
        let mut mask = 0u32.into();
        for (n, word) in words.into_iter().enumerate() {
            let sign = self.bin(B::Shr, word.ok_or("unknown XMM input")?, 31u32.into());
            let bit = self.bin(B::Shl, sign, (n as u32).into());
            mask = self.bin(B::Or, mask, bit);
        }
        self.write(dst, mask);
        Ok(())
    }

    pub(super) fn packed(&mut self, i: &Instruction, mode: profile::Sse) -> Result<()> {
        use M::*;
        let m = i.mnemonic();
        let width = match m {
            Movhps | Movlps => Wide::Pair,
            Movups => Wide::Quad,
            _ => Wide::AlignedQuad,
        };
        let start = if m == Movhps { 2 } else { 0 };
        if i.op0_kind() == OpKind::Memory {
            let address = self.address(i)?;
            let src = self.state.xmm[lane(i.op1_register())?];
            for n in 0..width.words() {
                let value = src[start + n].ok_or("unknown XMM input")?;
                self.ops.push(Op::Wide {
                    address,
                    width,
                    lane: n as u8,
                    store: Some(value),
                });
            }
            return Ok(());
        }
        let dst = lane(i.op0_register())?;
        let left = self.state.xmm[dst];
        let right = if i.op1_kind() == OpKind::Memory {
            let address = self.address(i)?;
            let mut words = left;
            for n in 0..width.words() {
                words[start + n] = Some(self.emit(Op::Wide {
                    address,
                    width,
                    lane: n as u8,
                    store: None,
                }));
            }
            words
        } else {
            self.state.xmm[lane(i.op1_register())?]
        };
        let out = match m {
            Movaps | Movups | Movhps | Movlps => right,
            Movhlps => [right[2], right[3], left[2], left[3]],
            Movlhps => [left[0], left[1], right[0], right[1]],
            Unpcklps => [left[0], right[0], left[1], right[1]],
            Unpckhps => [left[2], right[2], left[3], right[3]],
            Shufps => std::array::from_fn(|n| {
                let src = if n < 2 { left } else { right };
                src[usize::from((i.immediate8() >> (n * 2)) & 3)]
            }),
            Xorps | Andnps if i.op0_register() == i.op1_register() => [Some(0u32.into()); 4],
            _ => {
                if matches!(m, Addps | Subps | Mulps | Divps | Sqrtps)
                    && mode != profile::Sse::default()
                {
                    return Err("unsupported SSE arithmetic mode");
                }
                if matches!(m, Cmpps | Minps | Maxps)
                    && (mode.exceptions != profile::Exceptions::Masked || mode.denormals_are_zero)
                {
                    return Err("unsupported SSE comparison mode");
                }
                let mut out = [None; 4];
                for n in 0..4 {
                    // Nothing survives a zero, not even an undefined value.
                    let zero = Some(Value::from(0u32));
                    if right[n] == zero && matches!(m, Andps | Andnps)
                        || left[n] == zero && m == Andps
                    {
                        out[n] = zero;
                        continue;
                    }
                    let Some(b) = right[n] else { continue };
                    if m == Sqrtps {
                        out[n] = Some(self.emit(Op::Unary(Unary::F32QuietSqrt, b)));
                        continue;
                    }
                    if matches!(m, Rcpps | Rsqrtps) {
                        let op = crate::ir::Intrinsic::Reciprocal {
                            square_root: m == Rsqrtps,
                        };
                        out[n] = Some(self.intrinsic(op, &[b]));
                        continue;
                    }
                    let Some(a) = left[n] else { continue };
                    out[n] = Some(match m {
                        Cmpps => self.comparison_mask(a, b, i.immediate8()),
                        Minps | Maxps => {
                            let condition = if m == Minps {
                                self.bin(B::F32Lt, a, b)
                            } else {
                                self.bin(B::F32Lt, b, a)
                            };
                            self.emit(Op::Select {
                                condition,
                                yes: a,
                                no: b,
                            })
                        }
                        Andnps => {
                            let inverted = self.emit(Op::Unary(Unary::Not, a));
                            self.bin(B::And, inverted, b)
                        }
                        _ => {
                            let op = match m {
                                Xorps => B::Xor,
                                Orps => B::Or,
                                Andps => B::And,
                                Addps => B::F32QuietAdd,
                                Subps => B::F32QuietSub,
                                Mulps => B::F32QuietMul,
                                Divps => B::F32QuietDiv,
                                _ => return Err("unsupported packed arithmetic"),
                            };
                            self.bin(op, a, b)
                        }
                    });
                }
                out
            }
        };
        self.state.xmm[dst] = out;
        Ok(())
    }
}
