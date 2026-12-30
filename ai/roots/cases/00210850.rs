fn case_00210850(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_math::*;
    let reference_frame = if r.below(3) == 0 {
        -1
    } else {
        r.below(0x1_0000) as u16 as i16
    };
    let point = AiPoint3d {
        position: RealPoint3d {
            x: r.float(),
            y: r.float(),
            z: r.float(),
        },
        reference_frame,
    };
    let mut out = RealPoint3d {
        x: r.float(),
        y: r.float(),
        z: r.float(),
    };
    let (edx, stack) = (r.word(), r.word());
    let point_at = a.take(16);
    let out_at = a.take(12);
    for m in [&mut *a, &mut *b] {
        point.position.x.store(m, point_at);
        point.position.y.store(m, point_at + 4);
        point.position.z.store(m, point_at + 8);
        point.reference_frame.store(m, point_at + 12);
    }
    out.x.store(a, out_at);
    out.y.store(a, out_at + 4);
    out.z.store(a, out_at + 8);
    a.arm(true);
    let raw = match lifted::sub_00210850(
        out_at, edx, 0, stack, 0, point_at, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, a,
    ) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    point.world_position(&mut out, |frame, _, _| {
        let mut args = [0; 43];
        args[0] = u32::from(frame as u16);
        args[2] = edx;
        args[4] = stack.wrapping_sub(12);
        args[7] = out_at;
        args[42] = point_at;
        recorded::<26>(0x2104b0, &args)[0] as u8 != 0
    });
    if raw.0 != out_at {
        return Verdict::Result;
    }
    out.x.store(b, out_at);
    out.y.store(b, out_at + 4);
    out.z.store(b, out_at + 8);
    a.compare(b)
}
