fn case_000abac0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_simulation::*;
    struct Host {
        entity_at: u32,
        telemetry: u32,
        stack: u32,
        time: Option<i32>,
        drivers: [u32; 4],
    }
    impl PriorityHost for Host {
        fn relevance(&mut self, _: &SimulationEntity, reach: f32) -> Relevance {
            let mut args = [0; 48];
            args[2] = self.telemetry;
            args[4] = self.stack - 48;
            args[42..47].copy_from_slice(&[1, self.entity_at, reach.to_bits(), self.telemetry, self.stack + 8]);
            let value = f32::from_bits(recorded::<36>(0xaa4d0, &args)[0]);
            // The stand-in does not write the flag, which was cleared.
            Relevance { value, followed: false }
        }
        fn network_time(&mut self) -> i32 {
            self.time.unwrap_or_else(|| recorded::<1>(0x3314b0, &[0; 8])[0] as i32)
        }
        fn has_driver(&mut self, object: ObjectHandle) -> bool {
            self.drivers[(object.0 & 3) as usize] != u32::MAX
        }
    }

    let kind = [0i16, 1, 9, 9, 9, 12, 12, 12][r.below(8) as usize];
    let fixed = if r.below(5) == 0 { r.float() } else { -1.0 };
    let p = EntityPriorityParameters {
        fixed_priority: fixed,
        reach: r.float(),
        low_relevance: r.float() / 4.0,
        high_relevance: r.float() / 4.0,
        high_relevance_period: r.below(2000) as i32,
        low_relevance_period: r.below(2000) as i32,
        recent_minimum: r.float(),
        recent_maximum: r.float(),
        stale_age: r.below(3000) as i32,
        overdue_minimum: r.float(),
        overdue_maximum: r.float(),
        stale_priority: r.float(),
        followed_priority: r.float(),
        flagged_priority: r.float(),
        driven_bonus: r.float(),
    };
    let entity = SimulationEntity {
        entity_index: r.word(),
        entity_type: kind,
        object: ObjectHandle(if r.below(4) == 0 { u32::MAX } else { r.below(4) | r.below(2) << 16 }),
    };
    let context = EntityUpdateContext { flags: r.below(4), last_sent_milliseconds: r.below(2000) as i32 };
    let overridden = r.below(2) != 0;
    let override_time = r.below(5000);
    let drivers: [u32; 4] = std::array::from_fn(|_| if r.below(2) == 0 { u32::MAX } else { r.word() });
    let mut relevance_out = r.float();
    let mut period_out = r.below(100) as i32;
    let telemetry = a.take(16);
    let entity_at = a.take(16);
    let context_at = a.take(16);
    let relevance_at = if r.below(4) == 0 { 0 } else { a.take(4) };
    let period_at = if r.below(4) == 0 { 0 } else { a.take(4) };
    let objects = a.take(80);
    let headers = a.take(48);
    let bodies: [u32; 4] = std::array::from_fn(|_| a.take(0x250));
    for m in [&mut *a, &mut *b] {
        let row = 0x4cef78 + 76 * kind as u32;
        for (n, v) in [p.fixed_priority, p.reach, p.low_relevance, p.high_relevance].iter().enumerate() {
            v.store(m, row + 4 * n as u32);
        }
        (p.high_relevance_period as u32).store(m, row + 16);
        (p.low_relevance_period as u32).store(m, row + 20);
        p.recent_minimum.store(m, row + 24);
        p.recent_maximum.store(m, row + 28);
        (p.stale_age as u32).store(m, row + 32);
        for (n, v) in [p.overdue_minimum, p.overdue_maximum, p.stale_priority, p.followed_priority, p.flagged_priority, p.driven_bonus].iter().enumerate() {
            v.store(m, row + 36 + 4 * n as u32);
        }
        entity.entity_index.store(m, entity_at);
        entity.entity_type.store(m, entity_at + 4);
        entity.object.0.store(m, entity_at + 8);
        context.flags.store(m, context_at);
        (context.last_sent_milliseconds as u32).store(m, context_at + 4);
        m.link(context_at + 8, telemetry);
        u8::from(overridden).store(m, 0x510548);
        override_time.store(m, 0x51054c);
        m.link(0x4e0300, objects);
        m.link(objects + 68, headers);
        for (i, body) in bodies.iter().enumerate() {
            m.link(headers + 12 * i as u32 + 8, *body);
            drivers[i].store(m, body + 0x248);
        }
    }
    if relevance_at != 0 { relevance_out.store(a, relevance_at); }
    if period_at != 0 { (period_out as u32).store(a, period_at); }
    let stack = a.stack(&[entity_at, context_at, period_at]);
    a.arm(true);
    if lifted::sub_000abac0(
        relevance_at, stack,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        entity_at, a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    let mut host = Host { entity_at, telemetry, stack, time: overridden.then_some(override_time as i32), drivers };
    // The lift drops the returned float, so only stores and calls are compared.
    entity.update_priority(
        &p,
        &context,
        (relevance_at != 0).then_some(&mut relevance_out),
        (period_at != 0).then_some(&mut period_out),
        &mut host,
    );
    if relevance_at != 0 {
        relevance_out.store(b, relevance_at);
    }
    if period_at != 0 {
        (period_out as u32).store(b, period_at);
    }
    a.compare(b)
}
