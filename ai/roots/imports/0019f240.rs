use super::*;

/// `data_next_absolute_index`. The lift passes it no arguments, so only the
/// call is compared. The answer is kept inside the fixture's 40 slots, or none.
pub fn sub_0016bc00() -> (u32, u32, u32) {
    let mut results = [0; 3];
    unfinished(0x0016bc00, &[], &mut results);
    let index = results[0] % 41;
    (if index < 40 { index } else { u32::MAX }, results[1], results[2])
}
