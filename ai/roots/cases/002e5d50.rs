fn case_002e5d50(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_actors::*;
    const SLOTS: usize = 8;

    fn store(entry: &AgentRegistration, m: &mut Mem, at: u32) {
        entry.type_a.store(m, at);
        entry.type_b.store(m, at + 4);
        entry.secondary.store(m, at + 8);
        for (i, byte) in entry.padding.iter().enumerate() {
            byte.store(m, at + 9 + i as u32);
        }
        let f = entry.functions;
        for (i, word) in [f.create, f.penetrations, f.closest_points, f.linear_cast].iter().enumerate() {
            word.store(m, at + 12 + 4 * i as u32);
        }
    }

    fn functions(r: &mut Rng) -> AgentFunctions {
        AgentFunctions {
            create: r.word(),
            penetrations: r.word(),
            closest_points: r.word(),
            linear_cast: r.word(),
        }
    }

    let mut entries: [AgentRegistration; SLOTS] = std::array::from_fn(|_| AgentRegistration {
        type_a: r.below(2),
        type_b: r.below(2),
        secondary: r.word() as u8,
        padding: [r.word() as u8, r.word() as u8, r.word() as u8],
        functions: functions(r),
    });
    let count = r.below(SLOTS as u32 - 1) as i32;
    let spare = if r.below(3) == 0 { 0 } else { 1 + r.below(4) };
    let capacity = (count as u32 + spare) | (r.below(2) << 31);
    let secondary = r.word() as u8;
    let added = functions(r);
    let (type_a, type_b) = (r.below(2), r.below(2));

    let this = a.take(0x4da8);
    let list = a.take(28 * SLOTS as u32);
    let source = a.take(16);
    for m in [&mut *a, &mut *b] {
        m.link(this + 0x4d9c, list);
        capacity.store(m, this + 0x4da4);
        secondary.store(m, this + 0x4d8d);
        added.create.store(m, source);
        added.penetrations.store(m, source + 4);
        added.closest_points.store(m, source + 8);
        added.linear_cast.store(m, source + 12);
    }
    count.store(a, this + 0x4da0);
    for (i, entry) in entries.iter().enumerate() {
        store(entry, a, list + 28 * i as u32);
    }

    let (edi, fs_base) = (r.word(), r.word());
    r.value();
    a.local_seed = u64::from(r.next());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[source, type_a, type_b]);
    a.arm(true);
    if lifted::sub_002e5d50(
        this,
        stack,
        edi,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fs_base,
        source,
        type_a,
        type_b,
        a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());

    let registers = std::cell::Cell::new([0u32; 32]);
    let mut dispatcher = CollisionDispatcher {
        registrations: &mut entries,
        count,
        capacity_and_flags: capacity,
        registering_secondary: secondary,
    };
    dispatcher.register_collision_agent(
        &added,
        type_a,
        type_b,
        || {
            let mut args = [0; 44];
            args[42] = this + 0x4d9c;
            args[43] = 28;
            let out = recorded::<39>(0x2d91d0, &args);
            registers.set(std::array::from_fn(|i| out[7 + i]));
        },
        |functions, type_a, type_b| {
            let mut args = [0; 48];
            args[..8].copy_from_slice(&[
                0, this, 0, this, stack - 48, functions.closest_points, type_b, source,
            ]);
            args[8..40].copy_from_slice(&registers.get());
            args[40..48].copy_from_slice(&[
                fs_base, 0, source, type_a, type_b, type_a, type_b, 0,
            ]);
            recorded::<33>(0x2e5a90, &args);
        },
    );
    dispatcher.count.store(b, this + 0x4da0);
    for (i, entry) in entries.iter().enumerate() {
        store(entry, b, list + 28 * i as u32);
    }
    a.compare(b)
}
