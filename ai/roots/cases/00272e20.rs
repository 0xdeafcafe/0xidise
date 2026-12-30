fn case_00272e20(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_objects::*;
    fn handle(r: &mut Rng) -> DatumHandle {
        if r.below(2) == 0 {
            DatumHandle::NONE
        } else {
            DatumHandle((r.word() & 0xffff0000) | r.below(4))
        }
    }
    let pool = a.take(72);
    let data = a.take(4 * 0x888);
    let iterator = a.take(48);
    let actors: [u32; 4] = std::array::from_fn(|i| data + 0x888 * i as u32);
    let mut own_iterator = AiIndexActorIterator {
        squad: handle(r),
        squad_group: handle(r),
        actor: handle(r),
        single_actor_pending: r.below(2) != 0,
        squad_actors: SquadActorIterator {
            squad: handle(r),
            actor: handle(r),
            next_actor: handle(r),
        },
        group_squads: SquadGroupSquadIterator {
            groups: (),
            squad: handle(r),
            next_squad: handle(r),
            previous_squad: handle(r),
        },
    };
    for m in [&mut *a, &mut *b] {
        m.link(0x4f55f0, pool);
        m.link(pool + 68, data);
        own_iterator.squad_group.0.store(m, iterator + 4);
        own_iterator.squad_actors.actor.0.store(m, iterator + 20);
        own_iterator.group_squads.squad.0.store(m, iterator + 36);
    }
    own_iterator.squad.0.store(a, iterator);
    own_iterator.actor.0.store(a, iterator + 8);
    u8::from(own_iterator.single_actor_pending).store(a, iterator + 12);
    a.local_seed = u64::from(r.word());
    a.arm(true);
    lifted::unfinished_start(a.local_seed);
    let raw = match lifted::sub_00272e20(iterator, a) {
        Ok(x) => x,
        Err(()) => return Verdict::Error,
    };
    let calls = lifted::unfinished_start(a.local_seed);
    fn call(target: u32) -> u32 {
        let mut results = [0; 2];
        lifted::unfinished(target, &[], &mut results);
        results[0]
    }
    let own = own_iterator.next(
        &actors,
        |_| Some(call(0x00204d70)).filter(|&actor| actor != 0),
        |_| call(0x00204e10) != 0,
        |_, _| {
            call(0x00204d30);
        },
    );
    if raw != own.unwrap_or(0) {
        return Verdict::Result;
    }
    if lifted::unfinished_start(0) != calls {
        return Verdict::Calls;
    }
    own_iterator.squad.0.store(b, iterator);
    own_iterator.actor.0.store(b, iterator + 8);
    u8::from(own_iterator.single_actor_pending).store(b, iterator + 12);
    a.compare(b)
}
