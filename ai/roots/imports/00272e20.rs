use super::*;

/// `squad_actor_iterator_next`: the actor, or zero.
pub fn sub_00204d70() -> (u32, u32) {
    let mut results = [0; 2];
    unfinished(0x00204d70, &[], &mut results);
    (results[0], results[1])
}

/// `squad_group_squad_iterator_next`: the squad, or zero.
pub fn sub_00204e10() -> (u32, u32) {
    let mut results = [0; 2];
    unfinished(0x00204e10, &[], &mut results);
    (results[0], results[1])
}

/// `squad_actor_iterator_new`.
pub fn sub_00204d30() -> (u32, u32) {
    let mut results = [0; 2];
    unfinished(0x00204d30, &[], &mut results);
    (results[0], results[1])
}
