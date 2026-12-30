fn case_00085a70(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_view::*;
    struct Calls<'a> {
        m: &'a mut Mem,
        base: u32,
        stack: u32,
        stage: i32,
        identifier: i32,
        reply: Option<[u32; 35]>,
    }
    impl Session for Calls<'_> {
        fn reset(&mut self, v: &mut SimulationView, next: Establishment) {
            let sp = self.stack - 24;
            let mut args = [0; 47];
            let edx = if self.stage > 2 && self.identifier == v.current.identifier {
                v.current.stage.wrapping_add(1) as u32
            } else {
                0
            };
            args[..14].copy_from_slice(&[
                0, self.base, edx, 0, sp, 0, self.base, 0, 0x85a9f, 8, 0, 0, 0x10000, sp,
            ]);
            next.identifier.store(self.m, sp + 8);
            next.stage.store(self.m, sp + 4);
            args[8].store(self.m, sp);
            recorded::<39>(0x85a70, &args);
        }
        fn send(&mut self, observer: u32, channel: i32, _: Establishment) {
            let sp = self.stack - 36;
            for (i, word) in [0x85b03, observer, 3, 37, 8].into_iter().enumerate() {
                word.store(self.m, sp + 4 * i as u32);
            }
            let mut args = [0; 48];
            args[..5].copy_from_slice(&[channel as u32, (self.stack - 8) & !255, observer, 0, sp]);
            self.reply = Some(recorded::<35>(0x75e80, &args));
        }
        fn update_activation(&mut self, v: &mut SimulationView) {
            let mut args = [0; 42];
            v.current.stage.store(self.m, self.stack - 8);
            v.current.identifier.store(self.m, self.stack - 4);
            0x85b0au32.store(self.m, self.stack - 16);
            args[0] = self.base;
            args[1] = v.current.stage as u32;
            args[4] = self.stack - 16;
            args[6] = self.base;
            if let Some(reply) = self.reply {
                args[1] = reply[1];
                args[8..40].copy_from_slice(&reply[3..]);
            }
            recorded::<34>(0x861c0, &args);
        }
    }
    let base = a.take(52);
    let stack = a.take(80) + 48;
    let stage = r.below(7) as i32 - 1;
    let identifier = r.below(4) as i32 - 1;
    let mut v = SimulationView {
        observer: r.word(),
        channel: r.below(3) as i32 - 1,
        failure: r.below(2) as i32,
        current: Establishment {
            stage: r.below(6) as i32,
            identifier: r.below(4) as i32 - 1,
        },
    };
    for m in [&mut *a, &mut *b] {
        stage.store(m, stack + 4);
        identifier.store(m, stack + 8);
        v.observer.store(m, base + 32);
        v.channel.store(m, base + 36);
    }
    v.failure.store(a, base + 40);
    v.current.stage.store(a, base + 44);
    v.current.identifier.store(a, base + 48);
    a.arm(false);
    if lifted::sub_00085a70(
        base, 0, 0, stack, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    v.set_view_establishment(
        stage,
        identifier,
        &mut Calls {
            m: b,
            base,
            stack,
            stage,
            identifier,
            reply: None,
        },
    );
    v.failure.store(b, base + 40);
    v.current.stage.store(b, base + 44);
    v.current.identifier.store(b, base + 48);
    a.compare(b)
}
