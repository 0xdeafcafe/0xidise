/// A checked guest divide fails before either result register is updated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivideError {
    ZeroDivisor,
    QuotientOverflow,
}

// Hosts using a unit error deliberately discard the specific reason.
impl From<DivideError> for () {
    fn from(_: DivideError) {}
}

impl DivideError {
    /// Pack quotient below remainder. Compute both at full dividend width.
    pub fn unsigned(high: u32, low: u32, divisor: u32) -> Result<u64, Self> {
        if divisor == 0 {
            return Err(Self::ZeroDivisor);
        }
        let dividend = (u64::from(high) << 32) | u64::from(low);
        let divisor = u64::from(divisor);
        let quotient = dividend / divisor;
        if quotient > u64::from(u32::MAX) {
            return Err(Self::QuotientOverflow);
        }
        Ok(((dividend % divisor) << 32) | quotient)
    }

    /// Signed division truncates toward zero. The remainder follows the dividend.
    pub fn signed(high: u32, low: u32, divisor: u32) -> Result<u64, Self> {
        if divisor == 0 {
            return Err(Self::ZeroDivisor);
        }
        let dividend = (i64::from(high as i32) << 32) | i64::from(low);
        let divisor = i64::from(divisor as i32);
        let quotient = dividend
            .checked_div(divisor)
            .and_then(|q| i32::try_from(q).ok())
            .ok_or(Self::QuotientOverflow)?;
        Ok((((dividend % divisor) as u64) << 32) | u64::from(quotient as u32))
    }
}
