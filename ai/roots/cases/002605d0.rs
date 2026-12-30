fn case_002605d0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_actors::*;

    struct Services {
        stack: u32,
        edx: u32,
        ebx: u32,
        ebp: u32,
        edi: u32,
        record: u32,
        fs_base: u32,
        context: [u32; 38],
        positions: [u32; 38],
    }

    impl FiringPositionServices for Services {
        fn set_up_evaluation_context(&mut self, _: DatumIndex) {
            let mut args = [0; 44];
            args[2..8].copy_from_slice(&[
                self.edx, self.ebx, self.stack - 0xf010, self.ebp, self.record, self.edi,
            ]);
            args[40] = self.fs_base;
            args[42] = self.edi;
            args[43] = self.ebx;
            self.context = recorded::<38>(0x261510, &args);
        }

        fn available_firing_positions(&mut self, capacity: u32) {
            let c = self.context;
            let mut args = [0; 46];
            args[3] = c[2];
            args[4] = self.stack - 0xf018;
            args[5..8].copy_from_slice(&c[3..6]);
            args[8..40].copy_from_slice(&c[6..38]);
            args[42..46].copy_from_slice(&[c[5], self.stack - 0xf000, capacity, c[2]]);
            self.positions = recorded::<38>(0x261d20, &args);
        }

        fn select_internal(&mut self) -> FiringPositionRef {
            let p = self.positions;
            let mut args = [0; 51];
            args[3] = p[2];
            args[4] = self.stack - 0xf028;
            args[5..8].copy_from_slice(&p[3..6]);
            args[12..40].copy_from_slice(&p[10..38]);
            args[40] = self.fs_base;
            FiringPositionRef(recorded::<37>(0x260670, &args)[0])
        }
    }

    let actor = DatumIndex((r.word() & 0xffff0000) | r.below(3));
    let none = FiringPositionRef(r.word());
    let mut records: [Actor; 3] = std::array::from_fn(|_| Actor {
        is_swarm: u8::from(r.below(4) == 0),
        requests_firing_position_mark: r.below(3) as u8,
        firing_position_marked: r.below(3) as u8,
    });

    let header = a.take(72);
    let data = a.take(3 * 0x888);
    for m in [&mut *a, &mut *b] {
        m.link(0x4f55f0, header);
        m.link(header + 68, data);
        none.0.store(m, 0x470fa0);
        for (i, record) in records.iter().enumerate() {
            let at = data + 0x888 * i as u32;
            record.is_swarm.store(m, at + 7);
            record.requests_firing_position_mark.store(m, at + 0x220);
        }
    }
    for (i, record) in records.iter().enumerate() {
        record.firing_position_marked.store(a, data + 0x888 * i as u32 + 0x3f2);
    }

    let record = data + 0x888 * actor.index() as u32;
    let (ecx, edx, ebx, esi) = (r.word(), r.word(), r.word(), r.word());
    // The harness's call answers hand EBP back where the lift reads the actor.
    let ebp = record;
    let fs_base = r.word();
    let outputs = [r.word(), r.word(), r.word(), r.word()];
    r.value();
    a.local_seed = u64::from(r.next());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&outputs);
    a.arm(true);
    let raw = match lifted::sub_002605d0(
        ecx,
        edx,
        ebx,
        stack,
        ebp,
        esi,
        actor.0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fs_base,
        outputs[0],
        outputs[1],
        outputs[2],
        outputs[3],
        a,
    ) {
        Ok(x) => x.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());

    let mut services = Services {
        stack,
        edx,
        ebx,
        ebp,
        edi: actor.0,
        record,
        fs_base,
        context: [0; 38],
        positions: [0; 38],
    };
    let own = Actors { data: &mut records }.select_firing_position(actor, none, &mut services);
    if raw != own.0 {
        return Verdict::Result;
    }
    for (i, record) in records.iter().enumerate() {
        record.firing_position_marked.store(b, data + 0x888 * i as u32 + 0x3f2);
    }
    a.compare(b)
}
