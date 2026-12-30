fn case_0023625d(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_widgets::*;
    let [ecx, edx, ebp]: [u32; 3] = std::array::from_fn(|_| r.word());
    let x: [u32; 32] = std::array::from_fn(|_| r.word());
    let tag = if r.below(8) == 0 {
        u32::MAX
    } else {
        (r.word() & 0xffff_0000) | r.below(4)
    };
    let counts: [i32; 4] = std::array::from_fn(|_| r.below(6) as i32 - 1);
    let addresses: [u32; 4] = std::array::from_fn(|_| r.word());
    let entries = a.take(64);
    let data: [u32; 4] = std::array::from_fn(|_| a.take(80));
    for m in [&mut *a, &mut *b] {
        m.link(0x4e3b44, entries);
        for n in 0..4 {
            m.link(entries + 16 * n as u32 + 8, data[n]);
            counts[n].store(m, data[n] + 0x44);
            addresses[n].store(m, data[n] + 0x48);
        }
    }
    a.local_seed = u64::from(r.word());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[]);
    a.arm(true);
    if lifted::sub_0023625d(
        tag, ecx, edx, stack, ebp, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8], x[9],
        x[10], x[11], x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19], x[20], x[21], x[22],
        x[23], x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31], a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    let bitmaps = [BitmapData, BitmapData, BitmapData, BitmapData];
    let groups: [BitmapGroup; 4] = std::array::from_fn(|n| BitmapGroup {
        bitmaps: &bitmaps[..counts[n].max(0) as usize],
    });
    let index = (tag & 3) as usize;
    let mut low: [u32; 8] = std::array::from_fn(|n| x[n]);
    let mut high: [u32; 20] = std::array::from_fn(|n| x[12 + n]);
    let mut done = 0u32;
    let id = (tag != u32::MAX).then_some(BitmapTagId(tag));
    BitmapTags { groups: &groups }.precache_bitmaps(id, |_, priority| {
        let offset = done * 116;
        let remaining = counts[index] as u32 - done;
        let mut args = vec![
            addresses[index].wrapping_add(offset),
            0,
            0,
            remaining,
            stack - 16,
            ebp,
            0,
            offset,
        ];
        args.extend(low);
        args.extend([priority.to_bits(), 0, 0, 0]);
        args.extend(high);
        args.extend([0, 0]);
        let out = recorded::<35>(0x12360, &args);
        low.copy_from_slice(&out[3..11]);
        high.copy_from_slice(&out[15..35]);
        done += 1;
    });
    a.compare(b)
}
