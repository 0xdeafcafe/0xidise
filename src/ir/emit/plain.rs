//! Say a word operation the short way when its operands allow it.
//!
//! The lifter keeps the processor's own masks and range checks. A shift whose
//! count is masked can never be out of range, a double negation says nothing,
//! and a comparison of two constants has one answer.
use super::{Binary, Expr, Op, Type, Unary, Value};

pub(super) fn simpler(op: Op, ty: Type, get: impl Fn(Value) -> Expr) -> Option<Expr> {
    let written = |text: String, inverse| Expr {
        text,
        ty,
        atomic: false,
        float: None,
        signed: None,
        inverse,
        view: None,
    };
    match op {
        Op::Unary(Unary::Not, a) if ty == Type::Bool => {
            let v = get(a);
            Some(written(v.negated(), Some(v.text)))
        }
        Op::Binary(op @ (Binary::Shl | Binary::Shr), a, Value::Slot(b)) => {
            let left = get(a);
            let count = masked(&get(Value::Slot(b)).text, left.ty.bits())?;
            let symbol = if op == Binary::Shl { "<<" } else { ">>" };
            Some(written(format!("{} {symbol} ({count})", left.atom()), None))
        }
        Op::Binary(op @ (Binary::And | Binary::Or), a, b) if ty == Type::Bool => {
            let neutral = if op == Binary::And { "true" } else { "false" };
            let (left, right) = (get(a), get(b));
            if left.text == neutral {
                Some(right)
            } else {
                (right.text == neutral).then_some(left)
            }
        }
        Op::Binary(op, a, b) => {
            let (x, y) = (constant(&get(a).text), constant(&get(b).text));
            let test: fn(&u64, &u64) -> bool = match op {
                Binary::Eq => u64::eq,
                Binary::Ne => u64::ne,
                Binary::Ult => u64::lt,
                Binary::Ule => u64::le,
                _ => return None,
            };
            Some(super::literal(ty, test(&x?, &y?).into()))
        }
        _ => None,
    }
}

/// The value of a literal that names its type.
fn constant(text: &str) -> Option<u64> {
    let (digits, kind) = text.rsplit_once('u')?;
    if !matches!(kind, "8" | "16" | "32" | "64") {
        return None;
    }
    match digits.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex.strip_suffix('_')?, 16).ok(),
        None => digits.parse().ok(),
    }
}

/// The text inside parentheses that enclose all of it.
pub(super) fn enclosed(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0i32;
    let closed = inner.chars().all(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth >= 0
    });
    (closed && depth == 0).then_some(inner)
}

/// A count that ends in a mask below `width`, without the masks and casts
/// that this mask covers.
fn masked(text: &str, width: u32) -> Option<String> {
    let split = |text: &str| -> Option<(String, u64)> {
        let (value, mask) = text.rsplit_once(" & ")?;
        // A looser operator to the left would have needed parentheses.
        let whole = enclosed(&format!("({value})")).is_some() && !value.contains([' ', '|', '^']);
        let grouped = enclosed(value).is_some();
        (whole || grouped).then_some((value.to_owned(), constant(mask)?))
    };
    let (mut value, mut mask) = split(text)?;
    if mask >= u64::from(width) || !(mask + 1).is_power_of_two() {
        return None;
    }
    // A byte keeps every bit that a count can have.
    if let Some(inner) = enclosed(&value).and_then(|v| v.strip_suffix(" as u8")) {
        let alone = !inner.contains(' ') || enclosed(inner).is_some();
        if alone {
            value = inner.to_owned();
        }
    }
    if let Some((inner, other)) = enclosed(&value).and_then(split)
        && (other + 1).is_power_of_two()
    {
        (value, mask) = (inner, mask.min(other));
    }
    Some(format!("{value} & {mask}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_masked_count_loses_what_its_mask_covers() {
        for (count, width, plain) in [
            ("((index & 31u32) as u8) & 31u8", 32, Some("index & 31")),
            ("((index & 7u32) as u8) & 31u8", 32, Some("index & 7")),
            ("(index as u8) & 31u8", 32, Some("index & 31")),
            ("byte & 31u8", 32, Some("byte & 31")),
            (
                "(a.wrapping_sub(b) as u8) & 31u8",
                32,
                Some("a.wrapping_sub(b) & 31"),
            ),
            ("((a | b) as u8) & 31u8", 32, Some("(a | b) & 31")),
            (
                "((index & 5u32) as u8) & 31u8",
                32,
                Some("(index & 5u32) & 31"),
            ),
            // The processor masks a narrow shift by 31 as well, so its count
            // can still pass the width.
            ("(index as u8) & 31u8", 16, None),
            ("index & 5u32", 32, None),
            ("a | b & 31u32", 32, None),
            ("index", 32, None),
        ] {
            assert_eq!(masked(count, width).as_deref(), plain, "{count}");
        }
    }

    #[test]
    fn constants_carry_their_type() {
        assert_eq!(constant("2u32"), Some(2));
        assert_eq!(constant("0xfff_u32"), Some(0xfff));
        assert_eq!(constant("menu32"), None);
        assert_eq!(constant("u32::MAX"), None);
    }
}
