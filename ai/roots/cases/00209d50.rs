fn case_00209d50(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_script::*;
    let count = r.below(8) as i16;
    let first = r.below(2) != 0;
    let thread = (r.word() & 0xffff0000) | r.below(4);
    let pool = a.take(72);
    let threads = a.take(4 * 0x418);
    let frame = a.take(160);
    let syntax = a.take(72);
    let data = a.take(20 * 8);
    let params = a.take(16);
    let cursor = (r.below(14) * 2) as u16;
    let values = frame + 14 + u32::from(cursor);
    let slot = values + count as u32 * 4;
    let expression = |r: &mut Rng| Expression((r.word() & 0xffff0000) | r.below(8));
    let root = expression(r);
    let mut buffer = [0i32; 8];
    let mut list = ScriptThread {
        cursor,
        frame_expression: root,
        arguments: ArgumentList {
            values: &mut buffer,
            next_parameter: r.below(9) as i16,
            expression: expression(r),
        },
    };
    let nodes: [ScriptNode; 8] = std::array::from_fn(|_| ScriptNode {
        result_type: r.below(2) as i16,
        next: expression(r),
        first_child: expression(r),
    });
    let types: [i16; 8] = std::array::from_fn(|_| r.below(2) as i16);
    for m in [&mut *a, &mut *b] {
        m.link(0x4f9384, pool);
        m.link(pool + 68, threads);
        m.link(threads + (thread & 65535) * 0x418 + 16, frame);
        root.0.store(m, frame + 4);
        m.link(0x4f9394, syntax);
        m.link(syntax + 68, data);
        for (i, node) in nodes.iter().enumerate() {
            let at = data + 20 * i as u32;
            node.result_type.store(m, at + 4);
            node.next.0.store(m, at + 8);
            node.first_child.0.store(m, at + 16);
            types[i].store(m, params + 2 * i as u32);
        }
    }
    cursor.store(a, frame + 12);
    list.arguments.next_parameter.store(a, slot);
    list.arguments.expression.0.store(a, slot + 2);
    let stack = a.take(64) + 48;
    a.arm(true);
    let raw = match lifted::sub_00209d50(
        0,
        stack,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        thread,
        count as u32,
        params,
        u32::from(first),
        a,
    ) {
        Ok(x) => x.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let base = list.arguments.values.as_ptr();
    let own = list.evaluate_arguments(thread, count, &types, first, &nodes, |id, expr, dst| {
        let mut args = [0; 43];
        args[2] = id;
        args[3] = values + ((std::ptr::from_ref(dst) as usize) - (base as usize)) as u32;
        args[4] = stack - 28;
        args[42] = expr.0;
        recorded::<38>(0x2099f0, &args);
    });
    if raw != if own.is_some() { values } else { 0 } {
        return Verdict::Result;
    }
    list.cursor.store(b, frame + 12);
    list.arguments.next_parameter.store(b, slot);
    list.arguments.expression.0.store(b, slot + 2);
    a.compare(b)
}
