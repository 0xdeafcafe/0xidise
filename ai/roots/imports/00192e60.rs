use super::*;

/// `is_valid` of a hopper configuration: AL is the answer.
pub fn sub_001934f0(arg_1: u32) -> (u32, u32, u32) {
    let mut results = [0; 3];
    unfinished(0x001934f0, &[arg_1], &mut results);
    (results[0], results[1], results[2])
}
