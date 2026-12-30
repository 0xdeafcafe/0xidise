fn case_00030bf0(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_math::*;
    let short = r.below(8) == 0;
    let mut part = |r: &mut Rng| {
        if short {
            (r.below(5) as f32 - 2.0) * 0.00004
        } else {
            r.float()
        }
    };
    let mut vector = RealVector3d {
        x: part(r),
        y: part(r),
        z: part(r),
    };
    let at = a.take(12);
    // The original reads the numerator 1.0 from a global outside the image.
    for m in [&mut *a, &mut *b] {
        1.0f32.store(m, 0x45dbc0);
    }
    vector.x.store(a, at);
    vector.y.store(a, at + 4);
    vector.z.store(a, at + 8);
    a.arm(true);
    let raw = match lifted::sub_00030bf0(at, a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let own = vector.normalize();
    if raw != own.to_bits() {
        return Verdict::Result;
    }
    vector.x.store(b, at);
    vector.y.store(b, at + 4);
    vector.z.store(b, at + 8);
    a.compare(b)
}
