fn case_00192e60(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_objects::*;
    let hopper = if r.below(8) == 0 {
        r.word() as i32
    } else {
        r.below(20) as i32 - 2
    };
    let hoppers = MultiplayerGameHoppers {
        flags: r.below(4) as u16,
        status: r.below(3) as u16,
        configurations: std::array::from_fn(|i| 0x551ae8 + 0x614 * i as u32),
    };
    for m in [&mut *a, &mut *b] {
        hoppers.flags.store(m, 0x47d8f8);
        hoppers.status.store(m, 0x47d8fc);
    }
    a.local_seed = u64::from(r.word());
    a.arm(true);
    lifted::unfinished_start(a.local_seed);
    let raw = match lifted::sub_00192e60(hopper as u32, a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    let calls = lifted::unfinished_start(a.local_seed);
    let own = hoppers.configuration(hopper, |_| {
        let mut results = [0; 3];
        lifted::unfinished(0x001934f0, &[0], &mut results);
        results[0] as u8 != 0
    });
    if raw != own.copied().unwrap_or(0) {
        return Verdict::Result;
    }
    if lifted::unfinished_start(0) != calls {
        return Verdict::Calls;
    }
    a.compare(b)
}
