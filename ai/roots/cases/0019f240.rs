fn case_0019f240(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_objects::*;
    let maximum_count = r.below(65) as i32;
    let high_water = r.below(41) as i32;
    let occupied = [r.word(), r.word()];
    let players: [PlayerDatum; 40] = std::array::from_fn(|_| PlayerDatum {
        identifier: r.word() as u16,
        flags: r.below(4) as u16,
    });
    let data = PlayerData {
        maximum_count,
        high_water,
        occupied: &occupied,
        players: &players,
    };
    let start = r.below(44) as i32 - 3;
    let old = r.word();
    let array = a.take(76);
    let elements = a.take(40 * 8);
    let bits = a.take(8);
    let iterator = a.take(16);
    for m in [&mut *a, &mut *b] {
        (maximum_count as u32).store(m, array + 32);
        8u32.store(m, array + 36);
        (high_water as u32).store(m, array + 56);
        m.link(array + 68, elements);
        m.link(array + 72, bits);
        occupied[0].store(m, bits);
        occupied[1].store(m, bits + 4);
        for (i, player) in players.iter().enumerate() {
            player.identifier.store(m, elements + 8 * i as u32);
            player.flags.store(m, elements + 8 * i as u32 + 2);
        }
        m.link(iterator + 4, array);
    }
    old.store(a, iterator + 8);
    (start as u32).store(a, iterator + 12);
    a.local_seed = u64::from(r.word());
    a.arm(true);
    lifted::unfinished_start(a.local_seed);
    let raw = match lifted::sub_0019f240(0, iterator, a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    let calls = lifted::unfinished_start(a.local_seed);
    let mut own_iterator = PlayerInGameIterator {
        data: &data,
        player: None,
        handle: DatumHandle(old),
        absolute_index: start,
    };
    let own = own_iterator.next(|_| {
        let mut results = [0; 3];
        lifted::unfinished(0x0016bc00, &[], &mut results);
        let index = results[0] % 41;
        (index < 40).then_some(index as usize)
    });
    if raw != u32::from(own) {
        return Verdict::Result;
    }
    if lifted::unfinished_start(0) != calls {
        return Verdict::Calls;
    }
    let player = own_iterator.player.map_or(0, |player| {
        let index = players
            .iter()
            .position(|p| std::ptr::eq(p, player))
            .unwrap();
        elements + 8 * index as u32
    });
    player.store(b, iterator);
    own_iterator.handle.0.store(b, iterator + 8);
    (own_iterator.absolute_index as u32).store(b, iterator + 12);
    a.compare(b)
}
