// vt2 has no lifted body for this entry. Execute the retail function in
// an isolated x86 emulator. Only the four callees use fixture answers.
mod cache_reference {
    use super::*;
    use g_texture::*;
    use unicorn_engine::{Arch, Mode, Prot, RegisterX86 as Reg, Unicorn};

    const BITMAP: u32 = 0x601000;
    const ROWS: u32 = 0x602000;
    const AGES: u32 = 0x603000;
    const SP: u32 = 0x609000;
    const DONE: u32 = 0x610000;

    #[derive(Default, Clone, Copy)]
    struct Answers {
        game: bool,
        ideal: u32,
        texture: u32,
        failed: bool,
        waited: bool,
    }

    impl TextureServices for Answers {
        fn initialize_reduced(&mut self, _: &mut BitmapData) {
            recorded::<0>(0x12c820, &[BITMAP]);
        }
        fn game_usage(&mut self, policy: u8) -> bool {
            recorded::<0>(0x12ccb0, &[policy.into()]);
            self.game
        }
        fn ideal_size(&mut self, _: &BitmapData, level: f32) -> u32 {
            recorded::<0>(0x12cb10, &[BITMAP, level.to_bits()]);
            self.ideal
        }
        fn specified(
            &mut self,
            _: &mut BitmapData,
            _: &mut [CacheSlot],
            q: Request,
            waited: &mut bool,
            failed: &mut bool,
        ) -> Option<Texture> {
            recorded::<0>(
                0x12c990,
                &[
                    BITMAP,
                    q.size,
                    q.wait.into(),
                    q.load.into(),
                    q.forced.into(),
                    q.priority,
                    SP + 8,
                    SP - 15,
                ],
            );
            *failed = self.failed;
            *waited = self.waited;
            (self.texture != 0).then_some(Texture(self.texture))
        }
    }

    #[derive(Default)]
    struct State {
        answers: Answers,
        calls: Vec<(u32, u32)>,
    }
    type Machine = Unicorn<'static, State>;
    fn read(cpu: &Unicorn<State>, at: u32) -> u32 {
        let mut bytes = [0; 4];
        cpu.mem_read(at.into(), &mut bytes).unwrap();
        u32::from_le_bytes(bytes)
    }
    fn put(cpu: &mut Unicorn<State>, at: u32, v: u32) {
        cpu.mem_write(at.into(), &v.to_le_bytes()).unwrap();
    }
    fn oracle() -> Machine {
        let mut cpu = Unicorn::new_with_data(Arch::X86, Mode::MODE_32, State::default()).unwrap();
        cpu.mem_map(0x120000, 0x10000, Prot::ALL).unwrap();
        cpu.mem_map(0x450000, 0xa0000, Prot::ALL).unwrap();
        cpu.mem_map(0x600000, 0x11000, Prot::ALL).unwrap();
        cpu.mem_write(
            0x12ce00,
            &IMAGE_BYTES[0x12ce00 - 0x12000..0x12d092 - 0x12000],
        )
        .unwrap();
        for target in [0x12c820, 0x12ccb0, 0x12cb10, 0x12c990] {
            let ret: &[u8] = if target == 0x12c990 {
                &[0xc2, 20, 0]
            } else {
                &[0xc3]
            };
            cpu.mem_write(target, ret).unwrap();
            cpu.add_code_hook(target, target, |cpu, pc, _| {
                let reg = |r| cpu.reg_read(r).unwrap() as u32;
                let data = cpu.get_data().answers;
                let sp = reg(Reg::ESP);
                let stack = |n: u32| read(cpu, sp + n * 4);
                let (args, value) = match pc {
                    0x12c820 => (vec![reg(Reg::ESI)], 0),
                    0x12ccb0 => (vec![reg(Reg::ECX)], data.game as u32),
                    0x12cb10 => {
                        let x = cpu.reg_read_long(Reg::XMM0).unwrap();
                        (
                            vec![
                                reg(Reg::EDX),
                                u32::from_le_bytes(x[..4].try_into().unwrap()),
                            ],
                            data.ideal,
                        )
                    }
                    0x12c990 => {
                        let args = vec![
                            stack(1),
                            reg(Reg::EAX),
                            stack(2) & 255,
                            reg(Reg::ECX) & 255,
                            stack(3) & 255,
                            reg(Reg::EBX),
                            stack(4),
                            stack(5),
                        ];
                        if data.waited {
                            cpu.mem_write(args[6].into(), &[1]).unwrap();
                        }
                        if data.failed {
                            cpu.mem_write(args[7].into(), &[1]).unwrap();
                        }
                        (args, data.texture)
                    }
                    _ => unreachable!(),
                };
                let calls = &mut cpu.get_data_mut().calls;
                calls.extend(args.into_iter().map(|v| (pc as u32, v)));
                calls.push((pc as u32, MADE));
                cpu.reg_write(Reg::EAX, value.into()).unwrap();
            })
            .unwrap();
        }
        cpu
    }
    thread_local! { static CPU: std::cell::RefCell<Machine> = std::cell::RefCell::new(oracle()); }

    pub fn case(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
        let mut host = Answers {
            game: r.below(2) != 0,
            ideal: r.below(3),
            texture: if r.below(3) == 0 { 0x605000 } else { 0 },
            failed: r.below(2) != 0,
            waited: r.below(2) != 0,
        };
        let mut slots: [CacheSlot; 4] = std::array::from_fn(|i| CacheSlot {
            resident: r.below(2) != 0,
            texture: Texture(ROWS + i as u32 * 40 + 20),
            last_used: r.word(),
        });
        let mut bitmap = BitmapData {
            kind: r.below(4) as i16,
            flags: if r.below(6) == 0 {
                0
            } else {
                0x200 | (r.word() as u16 & 0x80)
            },
            lod_bias: r.word() as u8,
            cache_policy: r.below(5) as u8,
            cache_handles: std::array::from_fn(|_| {
                if r.below(3) == 0 {
                    -1
                } else {
                    ((r.word() & 0xffff0000) | r.below(4)) as i32
                }
            }),
            hardware: (r.below(2) == 0).then_some(Texture(0x606000)),
            cached_mip_level: f32::from_bits(r.word()),
            reduced: Texture(BITMAP + 92),
            reduced_state: r.below(3) as i32 - 1,
            reduced_image_size: r.below(2) as i32,
        };
        let mut cache = TextureCache {
            slots: &mut slots,
            frame: r.word(),
            defaults: [Texture(17), Texture(18), Texture(19)],
            adjust_bias: r.below(2) != 0,
            bias_step: 0.125,
            bias_offset: 0.25,
            force_zero: r.below(5) == 0,
            force_one: r.below(5) == 0,
            allow_reduced: r.below(2) != 0,
            force_mode: r.below(4) as i32 - 1,
            policy_filter: r.below(3) as i32,
            check_game: r.below(2) != 0,
            missed: r.below(4) == 0,
        };
        let flags = r.word();
        let level = if r.below(8) == 0 {
            f32::NAN
        } else {
            (r.below(100) as f32 - 50.0) * 0.125
        };
        CPU.with(|cell| {
            let cpu = &mut *cell.borrow_mut();
            cpu.get_data_mut().answers = host;
            cpu.get_data_mut().calls.clear();
            cpu.mem_write((SP - 128).into(), &[0; 144]).unwrap();
            for (at, value) in [
                (SP, DONE),
                (SP + 4, BITMAP),
                (SP + 8, flags),
                (BITMAP + 10, bitmap.kind as u32),
                (BITMAP + 14, bitmap.flags.into()),
                (
                    BITMAP + 22,
                    bitmap.lod_bias as u32 | ((bitmap.cache_policy as u32) << 8),
                ),
                (BITMAP + 80, bitmap.hardware.map_or(0, |t| t.0)),
                (BITMAP + 88, bitmap.cached_mip_level.to_bits()),
                (BITMAP + 92, bitmap.reduced_state as u32),
                (BITMAP + 100, bitmap.reduced_image_size as u32),
                (0x468841, cache.adjust_bias.into()),
                (
                    0x46883c,
                    cache.force_one as u32 | ((cache.force_zero as u32) << 8),
                ),
                (0x45dc7c, cache.bias_step.to_bits()),
                (0x45dbc0, 1.0f32.to_bits()),
                (0x4e6468, cache.allow_reduced.into()),
                (0x4e6470, cache.force_mode as u32),
                (0x4e6474, cache.policy_filter as u32),
                (
                    0x4e6478,
                    ((cache.missed as u32) << 16) | ((cache.check_game as u32) << 24),
                ),
                (0x4e647c, cache.bias_offset.to_bits()),
                (0x4e6454, 0x607000),
                (0x607044, ROWS),
                (0x4e6464, 0x607100),
                (0x607164, 0x607200),
                (0x607244, AGES),
                (0x607138, cache.frame),
            ] {
                put(cpu, at, value);
            }
            for i in 0..3 {
                put(
                    cpu,
                    BITMAP + 40 + i * 4,
                    bitmap.cache_handles[i as usize] as u32,
                );
                put(cpu, 0x485ae4 + i * 4, cache.defaults[i as usize].0);
            }
            for (i, s) in cache.slots.iter().enumerate() {
                put(cpu, ROWS + i as u32 * 40, (s.resident as u32) << 24);
                put(cpu, AGES + i as u32 * 24 + 20, s.last_used);
            }
            cpu.reg_write(Reg::ESP, SP.into()).unwrap();
            cpu.reg_write_long(Reg::XMM1, &(level.to_bits() as u128).to_le_bytes())
                .unwrap();
            if cpu.emu_start(0x12ce00, DONE.into(), 0, 500).is_err()
                || cpu.reg_read(Reg::EIP).unwrap() != DONE as u64
                || cpu.reg_read(Reg::ESP).unwrap() != u64::from(SP + 12)
            {
                return Verdict::Error;
            }
            let raw = cpu.reg_read(Reg::EAX).unwrap() as u32;
            a.calls.clone_from(&cpu.get_data().calls);
            CALLS.with(|c| c.borrow_mut().clear());
            let ours = cache.hardware_format(&mut bitmap, flags, level, &mut host);
            if raw != ours.map_or(0, |t| t.0) {
                return Verdict::Result;
            }
            (read(cpu, 0x4e647a) as u8).store(a, 0x4e647a);
            u8::from(cache.missed).store(b, 0x4e647a);
            for (i, s) in cache.slots.iter().enumerate() {
                let at = AGES + i as u32 * 24 + 20;
                read(cpu, at).store(a, HEAP + i as u32 * 4);
                s.last_used.store(b, HEAP + i as u32 * 4);
            }
            a.compare(b)
        })
    }
}
use cache_reference::case as case_0012ce00;
