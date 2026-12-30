fn case_000baeb0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_objects::*;
    let high_water = r.below(9) as usize;
    let type_mask = r.word();
    let required_flags = r.below(4) as u8;
    let start = r.below(10) as i16;
    let old = r.word();
    let pool = a.take(72);
    let data = a.take(12 * 16);
    let iterator = a.take(12);
    let headers: Vec<ObjectHeader<u32>> = (0..high_water)
        .map(|_| ObjectHeader {
            identifier: if r.below(3) == 0 { 0 } else { r.word() as u16 },
            flags: r.below(8) as u8,
            object_type: r.below(40) as u8,
            datum: r.word(),
        })
        .collect();
    let mut own_iterator = ObjectIterator {
        type_mask,
        required_flags,
        next_index: start,
        handle: DatumHandle(old),
    };
    for m in [&mut *a, &mut *b] {
        m.link(0x4e0300, pool);
        m.link(pool + 68, data);
        (high_water as u32).store(m, pool + 56);
        for (i, header) in headers.iter().enumerate() {
            let at = data + 12 * i as u32;
            header.identifier.store(m, at);
            header.flags.store(m, at + 2);
            header.object_type.store(m, at + 3);
            header.datum.store(m, at + 8);
        }
        type_mask.store(m, iterator);
        required_flags.store(m, iterator + 4);
        (start as u16).store(m, iterator + 6);
        old.store(m, iterator + 8);
    }
    a.arm(true);
    let raw = match lifted::sub_000baeb0(iterator, a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    let own = own_iterator.next(&headers);
    if raw != own.unwrap_or(0) {
        return Verdict::Result;
    }
    (own_iterator.next_index as u16).store(b, iterator + 6);
    own_iterator.handle.0.store(b, iterator + 8);
    a.compare(b)
}
