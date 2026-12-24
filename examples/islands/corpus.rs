use super::features::{Kind, Pairs};
use std::collections::BTreeMap;
// The high word identifies the stream, the low word its draw number.
// Mix the full counter with the SplitMix64 finalizer. Reusing the state
// of one xorshift as the seed of another gives shifted copies.
pub fn stream(key: u32) -> impl FnMut() -> u32 {
    let mut draw = 0u32;
    move || {
        draw = draw.checked_add(1).expect("exhausted training stream");
        let mut x = ((key as u64) << 32) | u64::from(draw);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        (x ^ (x >> 31)) as u32
    }
}
// Vary module sizes and generate both private resources and shared
// services. A service can expose several correlated pieces of evidence
// to the same clients, even when those clients belong to different modules.
pub fn graph(random: &mut impl FnMut() -> u32, hard: bool) -> (u32, u32, Pairs) {
    let modules = 6 + random() % 9;
    let size = 5 + random() % 12;
    let mut pairs = Pairs::default();
    for _ in 0..modules * size * 2 {
        let home = random() % modules;
        let shared = random() % 100 < if hard { 42 } else { 30 };
        let count = 2 + random() % if shared { 18 } else { size.min(8) };
        let kind = match random() % 10 {
            0..=2 => Kind::Caller,
            3..=4 => Kind::Callee,
            5 => Kind::Table,
            6 => Kind::Text,
            _ => Kind::Global,
        };
        let mut users = BTreeMap::new();
        for _ in 0..count {
            let owner = if shared || random() % 100 < if hard { 12 } else { 6 } {
                random() % modules
            } else {
                home
            };
            let id = owner * size + random() % size;
            let writes =
                matches!(kind, Kind::Global) && random() % 100 < if shared { 12 } else { 40 };
            *users.entry(id).or_insert(false) |= writes;
        }
        pairs.witness(kind, &users, |_| true);
        if shared && random() % 100 < if hard { 25 } else { 12 } {
            pairs.witness(Kind::Callee, &users, |_| true);
        }
    }
    assert!(!pairs.overflow);
    (modules, size, pairs)
}
