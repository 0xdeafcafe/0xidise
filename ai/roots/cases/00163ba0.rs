fn case_00163ba0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_math::*;
    let ready = if r.below(2) == 0 {
        0u8
    } else {
        1 + r.below(255) as u8
    };
    let mut table = CrcTable {
        ready: ready != 0,
        entries: std::array::from_fn(|_| r.below(u32::MAX)),
    };
    let count = r.below(40) as i32 - 4;
    let bytes: [u8; 36] = std::array::from_fn(|_| r.below(256) as u8);
    let mut crc = r.below(u32::MAX);
    let data_at = a.take(36);
    let crc_at = a.take(4);
    for m in [&mut *a, &mut *b] {
        for (i, entry) in table.entries.iter().enumerate() {
            entry.store(m, 0x55e788 + 4 * i as u32);
        }
        for (i, byte) in bytes.iter().enumerate() {
            byte.store(m, data_at + i as u32);
        }
    }
    ready.store(a, 0x55e755);
    crc.store(a, crc_at);
    a.arm(true);
    if lifted::sub_00163ba0(data_at, 0, 0, 0, 0, count as u32, crc_at, a).is_err() {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    table.checksum_buffer(&mut crc, &bytes[..count.max(0) as usize], |_| {
        recorded::<3>(0x163c00, &[0, 0, 0x55e788, 0, 0, 0, 0, 0]);
    });
    let flag = if ready != 0 {
        ready
    } else {
        u8::from(table.ready)
    };
    flag.store(b, 0x55e755);
    crc.store(b, crc_at);
    a.compare(b)
}
