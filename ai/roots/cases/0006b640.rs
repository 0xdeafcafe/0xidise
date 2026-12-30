fn case_0006b640(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_actors::*;
    const SLOTS: usize = 8;

    struct Services {
        stack: u32,
        ebx: u32,
        ebp: u32,
        edi: u32,
        record: u32,
        edx: u32,
        ecx: u32,
        rest: [u32; 32],
    }

    impl OnlineTaskServices for Services {
        fn continue_task(&mut self) -> i32 {
            let mut args = [0; 42];
            args[..8].copy_from_slice(&[
                0, self.ecx, self.edx, self.ebx, self.stack - 8, self.ebp, self.record, self.edi,
            ]);
            args[8..40].copy_from_slice(&self.rest);
            let out = recorded::<39>(0x6c670, &args);
            self.ecx = out[1];
            self.edx = out[2];
            self.rest = std::array::from_fn(|i| out[7 + i]);
            out[0] as i32
        }

        fn finish_friends_enumeration(&mut self, task: u32) -> i32 {
            let mut args = [0; 43];
            args[..8].copy_from_slice(&[
                0, 0, self.edx, self.ebx, self.stack - 12, self.ebp, self.record, self.edi,
            ]);
            args[42] = task;
            let out = recorded::<39>(0x3a07b9, &args);
            self.ecx = out[1];
            self.edx = out[2];
            self.rest = std::array::from_fn(|i| out[7 + i]);
            out[0] as i32
        }

        fn clear_presence(&mut self, task: u32) {
            let mut args = [0; 42];
            args[0] = task;
            args[2] = self.edi;
            self.edx = recorded::<37>(0x8c550, &args)[2];
        }

        fn close_task(&mut self, task: u32) {
            let mut args = [0; 43];
            args[..8].copy_from_slice(&[
                0, 0, self.edx, self.ebx, self.stack - 12, self.ebp, self.record, self.edi,
            ]);
            args[42] = task;
            recorded::<7>(0x3a062b, &args);
        }
    }

    fn store(task: &OnlineTask, m: &mut Mem, at: u32) {
        task.salt.store(m, at);
        task.flags.store(m, at + 2);
        task.kind.store(m, at + 4);
        task.controller.store(m, at + 8);
        task.task.store(m, at + 12);
        task.result.store(m, at + 16);
    }

    let mut tasks: [OnlineTask; SLOTS] = std::array::from_fn(|_| OnlineTask {
        salt: [0, 1, 2, 0x8001][r.below(4) as usize],
        flags: r.word() as u16,
        kind: [0, 1, 2, 3, 33, 34][r.below(6) as usize],
        controller: r.word(),
        task: match r.below(5) {
            0 => 0,
            1 => u32::MAX,
            _ => r.word(),
        },
        result: r.word(),
    });
    let index = r.below(SLOTS as u32);
    let salt = if r.below(4) == 0 {
        r.below(4)
    } else {
        u32::from(tasks[index as usize].salt)
    };
    let handle = if r.below(12) == 0 {
        DatumIndex::NONE
    } else {
        DatumIndex((salt << 16) | index)
    };
    let flags = if r.below(2) == 0 { 0u8 } else { 8 };
    let high_water = r.below(SLOTS as u32 + 1) as i32;
    let free_scan_start = r.below(SLOTS as u32 + 1) as i32;
    let active_count = r.below(SLOTS as u32 + 1) as i32;
    let mut in_use = [r.word()];

    let pool = a.take(76);
    let data = a.take(20 * SLOTS as u32);
    let bits = a.take(4);
    for m in [&mut *a, &mut *b] {
        m.link(0x4cf78c, pool);
        20u32.store(m, pool + 36);
        flags.store(m, pool + 42);
        m.link(pool + 68, data);
        m.link(pool + 72, bits);
    }
    free_scan_start.store(a, pool + 52);
    high_water.store(a, pool + 56);
    active_count.store(a, pool + 60);
    in_use[0].store(a, bits);
    for (i, task) in tasks.iter().enumerate() {
        store(task, a, data + 20 * i as u32);
    }

    let (eax, ecx, edx, ebx) = (r.word(), r.word(), r.word(), r.word());
    let (ebp, esi) = (r.word(), r.word());
    r.value();
    a.local_seed = u64::from(r.next());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[]);
    a.arm(true);
    if lifted::sub_0006b640(
        eax,
        ecx,
        edx,
        ebx,
        stack,
        ebp,
        esi,
        handle.0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());

    let mut services = Services {
        stack,
        ebx,
        ebp,
        edi: handle.0,
        record: data + 20 * (handle.0 & 0xffff),
        edx: pool,
        ecx: 0,
        rest: [0; 32],
    };
    let mut own = OnlineTaskPool {
        flags,
        free_scan_start,
        high_water,
        active_count,
        tasks: &mut tasks,
        in_use: &mut in_use,
    };
    own.dispose(handle, &mut services);
    own.free_scan_start.store(b, pool + 52);
    own.high_water.store(b, pool + 56);
    own.active_count.store(b, pool + 60);
    in_use[0].store(b, bits);
    for (i, task) in tasks.iter().enumerate() {
        store(task, b, data + 20 * i as u32);
    }
    a.compare(b)
}
