fn case_000259d0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_math::*;
    let mut stream = RandomStream {
        seed: r.below(u32::MAX),
    };
    let min = r.float();
    let max = r.float();
    let at = a.take(4);
    stream.seed.store(a, at);
    a.arm(true);
    let raw = match lifted::sub_000259d0(at, min.to_bits(), max.to_bits(), a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let own = stream.real_range(min, max);
    // ST0 is compared as the float the signature returns.
    if raw.2.to_f32() != own.to_bits() {
        return Verdict::Result;
    }
    stream.seed.store(b, at);
    a.compare(b)
}
