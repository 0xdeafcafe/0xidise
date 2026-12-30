fn case_000e6900(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_actors::*;

    struct Services {
        stack: u32,
        ebp: u32,
        ecx: u32,
        unit: u32,
        request: u32,
        definition: u32,
        woken: [u32; 3],
    }

    impl UnitActionServices for Services {
        fn wake(&mut self, unit: DatumIndex) {
            let out = recorded::<5>(0xb7360, &[unit.0, 0, 0, self.definition, 0, 0, 0, 0]);
            self.woken.copy_from_slice(&out[..3]);
        }

        fn submit(&mut self, handler: u32, _: DatumIndex, _: &UnitActionRequest) -> u8 {
            let local = self.stack - 24;
            let mut args = [0; 47];
            args[..14].copy_from_slice(&[
                self.woken[0], self.woken[1], self.woken[2], self.definition, local, self.ebp,
                self.unit, self.request, 0xe6919, 8, 0, 0xe6917, 0x10000, local,
            ]);
            recorded::<39>(handler, &args)[0] as u8
        }

        fn player_submitted_action(&mut self, player: DatumIndex, kind: u32, accepted: u8) {
            let word = (self.ecx & 0xffff_ff00) | u32::from(accepted);
            recorded::<2>(0x1e77c0, &[player.0, 0, 0, 0, 0, 0, 0, 0, kind, word, 0, 0, 0]);
        }
    }

    let kind = r.below(4);
    let unit = if r.below(4) == 0 {
        DatumIndex::NONE
    } else {
        DatumIndex((r.word() & 0xffff0000) | r.below(4))
    };
    let definitions: [UnitActionDefinition; 4] =
        std::array::from_fn(|_| UnitActionDefinition { submit: 0x100000 + 16 * r.below(64) });
    let units: [UnitObject; 4] = std::array::from_fn(|_| UnitObject {
        player: if r.below(2) == 0 { DatumIndex::NONE } else { DatumIndex(r.word()) },
    });

    let request = a.take(8);
    let records = a.take(4 * 16);
    let header = a.take(72);
    let entries = a.take(4 * 12);
    let objects = a.take(4 * 0x140);
    for m in [&mut *a, &mut *b] {
        kind.store(m, request);
        for (i, definition) in definitions.iter().enumerate() {
            let at = records + 16 * i as u32;
            m.link(0x4677c8 + 4 * i as u32, at);
            definition.submit.store(m, at);
        }
        m.link(0x4e0300, header);
        m.link(header + 68, entries);
        for (i, object) in units.iter().enumerate() {
            let at = objects + 0x140 * i as u32;
            m.link(entries + 12 * i as u32 + 8, at);
            object.player.0.store(m, at + 0x13c);
        }
    }

    let (ecx, ebx, ebp, esi) = (r.word(), r.word(), r.word(), r.word());
    r.value();
    a.local_seed = u64::from(r.next());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[]);
    a.arm(true);
    let raw = match lifted::sub_000e6900(unit.0, ecx, ebx, stack, ebp, esi, request, a) {
        Ok(x) => x.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());

    let system = UnitActionSystem { definitions: &definitions, units: &units };
    let mut services = Services {
        stack,
        ebp,
        ecx,
        unit: unit.0,
        request,
        definition: records + 16 * kind,
        woken: [0; 3],
    };
    let own = system.submit(unit, &UnitActionRequest { kind }, &mut services);
    if raw as u8 != own {
        return Verdict::Result;
    }
    a.compare(b)
}
