fn case_000a7c50(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_simulation::*;
    let mode = if r.below(2) == 0 { 5 } else { r.below(256) as u8 };
    let words: [u32; 9] = std::array::from_fn(|_| if r.below(4) == 0 { u32::MAX } else { r.word() });
    let flags = r.word();
    let (ebx, ebp, esi, edi) = (r.word(), r.word(), r.word(), r.word());
    let globals = a.take(16);
    let event_at = a.take(36);
    for m in [&mut *a, &mut *b] {
        m.link(0x4e6948, globals);
        mode.store(m, globals + 12);
        flags.store(m, 0x4cedf0);
        for (i, word) in words.iter().enumerate() {
            word.store(m, event_at + 4 * i as u32);
        }
    }
    let stack = a.stack(&[]);
    a.arm(true);
    if lifted::sub_000a7c50(
        event_at, ebx, stack, ebp, esi, edi,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    let [kind, index, audience_player, cause_player, cause_team, effect_player, effect_team, value, detail] = words;
    let event = GameEngineEventData { kind, index, audience_player, cause_player, cause_team, effect_player, effect_team, value, detail };
    let mut sent = None;
    event.send_to_simulation(SimulationMode(mode as i8), flags, |kind, data, flags| {
        sent = Some((kind, *data));
        let mut args = [0; 48];
        args[..8].copy_from_slice(&[u32::MAX, flags, stack - 36, ebx, stack - 64, ebp, esi, edi]);
        recorded::<39>(0xb5a70, &args);
    });
    if let Some((kind, d)) = sent {
        let ours = [d.kind, d.index, d.audience_player, d.cause_player, d.cause_team, d.effect_player, d.effect_team, d.value, d.detail];
        if kind != 7 || (0..9).any(|i| a.read(stack - 36 + 4 * i as u32, 4) != Ok(ours[i])) {
            return Verdict::Result;
        }
    }
    a.compare(b)
}
