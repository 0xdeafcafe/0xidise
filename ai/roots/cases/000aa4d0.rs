fn case_000aa4d0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_simulation::*;
    struct World {
        base: u32,
        stack: u32,
        entries: [SimulationEntity; 8],
        definitions: [u32; 4],
        kinds: [u8; 4],
        origin: Point3d,
    }
    impl EntityWorld for World {
        fn entity(&mut self, index: u32) -> Option<SimulationEntity> {
            let entry = self.entries[(index & 0x3ff) as usize];
            (entry.entity_index == index).then_some(entry)
        }
        fn is_relevant(&mut self, entity: &SimulationEntity) -> bool {
            // A virtual call: the argument, then the answer.
            let key = self.definitions[entity.entity_type as usize] + 0x1c0;
            let at = self.base + 32 * (entity.entity_index & 0x3ff);
            CALLS.with(|c| c.borrow_mut().push((key, at)));
            made(key) as u8 != 0
        }
        fn object_origin(&mut self, object: ObjectHandle) -> Point3d {
            let mut args = [0; 42];
            args[0] = object.0;
            args[6] = self.stack - 12;
            args[8..28].fill(0xc10bbe5d);
            recorded::<24>(0xb9dd0, &args);
            self.origin
        }
        fn object_kind(&mut self, object: ObjectHandle) -> ObjectKind {
            ObjectKind(self.kinds[(object.0 & 3) as usize])
        }
    }
    /// An index in one of eight slots, with one of two salts.
    fn index(r: &mut Rng) -> u32 {
        if r.below(8) == 0 { u32::MAX } else { r.below(8) | r.below(2) << 16 }
    }

    let count = r.below(5) as i32 - 1;
    let ids: [u32; 4] = std::array::from_fn(|_| index(r));
    let sample_count = r.below(5) as usize;
    let samples: [TelemetrySample; 4] = std::array::from_fn(|_| TelemetrySample {
        unit: index(r),
        position: Point3d { x: r.float(), y: r.float(), z: r.float() },
        forward: Point3d { x: r.float(), y: r.float(), z: r.float() },
        zoom_level: r.below(4) as i8 - 1,
    });
    let entries: [SimulationEntity; 8] = std::array::from_fn(|slot| SimulationEntity {
        entity_index: slot as u32 | r.below(2) << 16,
        entity_type: r.below(4) as i16,
        object: ObjectHandle(if r.below(6) == 0 { u32::MAX } else { r.below(4) | r.below(2) << 16 }),
    });
    let kinds: [u8; 4] = std::array::from_fn(|_| r.below(4) as u8);
    let origin = Point3d { x: r.float(), y: r.float(), z: r.float() };
    let reach = if r.below(8) == 0 { r.float() } else { r.float().abs() * 8.0 };
    let aim = AimCones {
        cones: [r.float() / 4.0, r.float() / 4.0],
        floors: [r.float() / 4.0, r.float() / 4.0],
    };
    let (ebx, ebp, esi, edi) = (r.word(), r.word(), r.word(), r.word());

    let sim_globals = a.take(16);
    let world_at = a.take(0x20ac + 32 * 8 + 16);
    let registry = a.take(32);
    let definitions: [u32; 4] = std::array::from_fn(|_| a.take(16));
    let vtables: [u32; 4] = std::array::from_fn(|_| a.take(32));
    let objects = a.take(80);
    let headers = a.take(48);
    let view_at = a.take(16 + 36 * 4);
    let ids_at = a.take(16);
    let flag_at = if r.below(4) == 0 { 0 } else { a.take(4) };
    let base = world_at + 0x20ac;
    for m in [&mut *a, &mut *b] {
        m.link(0x4cf77c, sim_globals);
        m.link(sim_globals + 4, world_at);
        m.link(0x4cf784, registry);
        for t in 0..4 {
            m.link(registry + 4 + 4 * t as u32, definitions[t]);
            m.link(definitions[t], vtables[t]);
        }
        m.link(0x4e0300, objects);
        m.link(objects + 68, headers);
        for (i, kind) in kinds.iter().enumerate() {
            kind.store(m, headers + 12 * i as u32 + 3);
        }
        for (slot, e) in entries.iter().enumerate() {
            let at = base + 32 * slot as u32;
            e.entity_index.store(m, at);
            e.entity_type.store(m, at + 4);
            e.object.0.store(m, at + 8);
        }
        (sample_count as u32).store(m, view_at + 12);
        for (i, s) in samples.iter().enumerate() {
            let at = view_at + 16 + 36 * i as u32;
            s.unit.store(m, at + 4);
            for (n, v) in [s.position.x, s.position.y, s.position.z, s.forward.x, s.forward.y, s.forward.z].iter().enumerate() {
                v.store(m, at + 8 + 4 * n as u32);
            }
            (s.zoom_level as u8).store(m, at + 32);
        }
        for (i, id) in ids.iter().enumerate() {
            id.store(m, ids_at + 4 * i as u32);
        }
        for (i, cone) in aim.cones.iter().enumerate() {
            cone.store(m, 0x4cece8 + 4 * i as u32);
            aim.floors[i].store(m, 0x4cecf0 + 4 * i as u32);
        }
        1.0f32.store(m, 0x45dbc0);
    }
    if flag_at != 0 { 0xaau8.store(a, flag_at); }
    for definition in definitions {
        a.methods.push((definition + 0x1c0, 0, 2, 0, 0, 1));
    }
    let stack = a.stack(&[]);
    // The origin that the stand-in for object_get_origin leaves.
    for (n, v) in [origin.x, origin.y, origin.z].iter().enumerate() {
        if a.write(stack - 12 + 4 * n as u32, 4, v.to_bits()).is_err() {
            return Verdict::Error;
        }
    }
    a.arm(true);
    let raw = match lifted::sub_000aa4d0(
        ebx, stack, ebp, esi, edi,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        count as u32, ids_at, reach.to_bits(), view_at, flag_at, a,
    ) {
        Ok(x) => x.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let view = SimulationViewTelemetry { samples: &samples[..sample_count] };
    let mut world = World { base, stack, entries, definitions, kinds, origin };
    let relevance = view.entity_relevance(&ids[..count.max(0) as usize], reach, &aim, &mut world);
    if raw != relevance.value.to_bits() && !(f32::from_bits(raw).is_nan() && relevance.value.is_nan()) {
        return Verdict::Result;
    }
    if flag_at != 0 {
        u8::from(relevance.followed).store(b, flag_at);
    }
    a.compare(b)
}
