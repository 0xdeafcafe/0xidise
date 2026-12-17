//! Arithmetic with an incoming carry and shifts bridging register pairs.
//! Keep flag provenance explicit. A rotate doesn't define ZF, and an
//! unknown count can preserve the previous flags when it masks to zero.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Computed {
    result: Option<(Value, Type)>,
    carry: Option<Value>,
    overflow: Option<Value>,
}

impl Computed {
    pub(super) fn condition(self, b: &mut Builder, cc: C) -> Result<Value> {
        let missing = "unsupported shift flags";
        let result = || self.result.ok_or(missing);
        let zero = |b: &mut Builder| -> Result<Value> {
            let (value, ty) = result()?;
            Ok(b.bin(B::Eq, value, Value::Literal(ty, 0)))
        };
        let sign = |b: &mut Builder| -> Result<Value> {
            let (value, ty) = result()?;
            Ok(b.bin(B::Slt, value, Value::Literal(ty, 0)))
        };
        let test = match cc {
            C::e | C::ne => zero(b)?,
            C::s | C::ns => sign(b)?,
            C::p | C::np => b.emit(Op::Unary(Unary::EvenParity8, result()?.0)),
            C::o | C::no => self.overflow.ok_or(missing)?,
            C::b | C::ae => self.carry.ok_or(missing)?,
            C::be | C::a => {
                let z = zero(b)?;
                b.bin(B::Or, self.carry.ok_or(missing)?, z)
            }
            C::l | C::ge | C::le | C::g => {
                let negative = sign(b)?;
                let less = b.bin(B::Xor, negative, self.overflow.ok_or(missing)?);
                if matches!(cc, C::le | C::g) {
                    let z = zero(b)?;
                    b.bin(B::Or, less, z)
                } else {
                    less
                }
            }
            _ => return Err("unsupported condition"),
        };
        Ok(
            if matches!(
                cc,
                C::ne | C::ns | C::np | C::no | C::ae | C::a | C::ge | C::g
            ) {
                b.emit(Op::Unary(Unary::Not, test))
            } else {
                test
            },
        )
    }
}

impl Builder {
    pub(super) fn with_carry(&mut self, i: &Instruction) -> Result<()> {
        let dst = self.place(i, 0)?;
        let ty = dst.ty();
        let left = self.read(dst);
        let right = self.operand(i, 1)?;
        let cf = self.condition(C::b)?;
        let input = self.emit(Op::Cast(Cast::ZeroExtend, cf, ty));
        let op = if i.mnemonic() == M::Adc {
            B::Add
        } else {
            B::Sub
        };
        let pair = self.bin(op, left, right);
        let result = self.bin(op, pair, input);
        self.write(dst, result);
        // Either step can wrap. Comparing only the final value with the
        // left input misses MAX + 1 and its subtraction counterpart.
        let (first, second) = if op == B::Add {
            (self.bin(B::Ult, pair, left), self.bin(B::Ult, result, pair))
        } else {
            (self.bin(B::Ult, left, right), self.bin(B::Ult, pair, input))
        };
        let carry = self.bin(B::Or, first, second);
        let overflow = self.overflow(IntegerFlags {
            op,
            left,
            right,
            result,
            ty,
            preserves_carry: false,
        });
        self.state.flags = Some(Flags::Computed(Computed {
            result: Some((result, ty)),
            carry: Some(carry),
            overflow: Some(overflow),
        }));
        Ok(())
    }

    pub(super) fn shift(&mut self, i: &Instruction) -> Result<()> {
        let dst = self.place(i, 0)?;
        // Even a zero-count shift on memory may check write access.
        if matches!(dst, Place::Mem { .. }) {
            return Err("memory shift");
        }
        let ty = dst.ty();
        let width = ty.bits();
        let left = self.read(dst);
        let m = i.mnemonic();
        let raw = self.operand(i, i.op_count() - 1)?;
        let amount = match raw {
            Value::Literal(_, n) => Some(n as u32 & 31),
            _ => None,
        };
        if amount == Some(0) {
            return Ok(());
        }
        let count = self.bin(B::And, raw, Value::Literal(Type::U8, 31));
        let op = match m {
            M::Rol => B::RotateLeft,
            M::Ror => B::RotateRight,
            M::Shr | M::Shrd | M::Rcr => B::Shr,
            M::Sar => B::Sar,
            _ => B::Shl,
        };
        let shifted = self.bin(op, left, count);
        let result = match m {
            M::Shld | M::Shrd => {
                if width == 16 && amount.is_none_or(|n| n > width) {
                    return Err("unproven double shift count");
                }
                let other = self.operand(i, 1)?;
                // IR shifts by the full width produce zero. In particular
                // CL & 31 == 0 never brings bits from the other register.
                let remaining = self.bin(B::Sub, Value::Literal(Type::U8, width.into()), count);
                let opposite = if m == M::Shld { B::Shr } else { B::Shl };
                let insert = self.bin(opposite, other, remaining);
                self.bin(B::Or, shifted, insert)
            }
            M::Rcl | M::Rcr => {
                if amount != Some(1) {
                    return Err("unsupported carry rotate count");
                }
                let cf = self.condition(C::b)?;
                let mut insert = self.emit(Op::Cast(Cast::ZeroExtend, cf, ty));
                if m == M::Rcr {
                    insert = self.bin(B::Shl, insert, (width - 1).into());
                }
                self.bin(B::Or, shifted, insert)
            }
            _ => shifted,
        };
        self.write(dst, result);
        let Some(n) = amount else {
            self.state.flags = None;
            return Ok(());
        };
        let rotate = matches!(m, M::Rol | M::Ror | M::Rcl | M::Rcr);
        let zero = Value::Literal(ty, 0);
        let carry = if n < width {
            let bit = if matches!(op, B::Shl | B::RotateLeft) {
                width - n
            } else {
                n - 1
            };
            let last = self.bin(B::And, left, Value::Literal(ty, 1 << bit));
            Some(self.bin(B::Ne, last, zero))
        } else {
            None
        };
        let overflow = if n == 1 {
            let changed = self.bin(B::Xor, left, result);
            Some(self.bin(B::Slt, changed, zero))
        } else {
            None
        };
        self.state.flags = Some(Flags::Computed(Computed {
            result: (!rotate).then_some((result, ty)),
            carry,
            overflow,
        }));
        Ok(())
    }
}
