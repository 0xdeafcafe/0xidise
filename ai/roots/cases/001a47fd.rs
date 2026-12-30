fn case_001a47fd(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_widgets::*;
    let [ecx, edx, ebx, ebp, esi, edi, size]: [u32; 7] = std::array::from_fn(|_| r.word());
    let x: [u32; 32] = std::array::from_fn(|_| r.word());
    a.local_seed = u64::from(r.word());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[size]);
    a.arm(true);
    let raw = match lifted::sub_001a47fd(
        ecx, edx, ebx, stack, ebp, esi, edi, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8],
        x[9], x[10], x[11], x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19], x[20], x[21],
        x[22], x[23], x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31], size, a,
    ) {
        Ok(out) => out.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let mut passed = [u32::MAX; 3];
    let own = UiMemory.allocate(size, |size, file, line| {
        passed = [size, u32::from(file.is_some()), line as u32];
        let mut args = vec![0, ecx, edx, ebx, stack - 16, ebp, 0, 0];
        args.extend(x);
        args.extend([0, 0]);
        recorded::<36>(0x1a47b1, &args)[0]
    });
    if raw != own {
        return Verdict::Result;
    }
    for (n, word) in passed.iter().enumerate() {
        if lifted::Memory::read(a, stack - 12 + 4 * n as u32, 4) != Ok(*word) {
            return Verdict::Result;
        }
    }
    a.compare(b)
}
