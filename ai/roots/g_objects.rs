//! The data array, object and actor iterators, and the matchmaking hopper lookup.

/// A salted datum index: the identifier above the absolute index.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DatumHandle(pub u32);

impl DatumHandle {
    pub const NONE: Self = Self(u32::MAX);

    /// `index` is ORed in whole, as the original does with a sign extended slot.
    pub fn new(identifier: u16, index: u32) -> Self {
        Self((u32::from(identifier) << 16) | index)
    }

    pub fn is_none(self) -> bool {
        self == Self::NONE
    }

    pub fn index(self) -> usize {
        usize::from(self.0 as u16)
    }
}

pub struct ObjectHeader<D> {
    pub identifier: u16,
    pub flags: u8,
    pub object_type: u8,
    pub datum: D,
}

pub struct ObjectIterator {
    pub type_mask: u32,
    pub required_flags: u8,
    pub next_index: i16,
    pub handle: DatumHandle,
}

impl ObjectIterator {
    /// `headers` ends at the object array's high water mark.
    // original 000baeb0: arg_1=self -> own
    pub fn next<D: Copy>(&mut self, headers: &[ObjectHeader<D>]) -> Option<D> {
        let mut index = self.next_index;

        while let Some(header) = usize::try_from(index).ok().and_then(|at| headers.get(at)) {
            let handle = DatumHandle::new(header.identifier, i32::from(index) as u32);
            index = index.wrapping_add(1);

            if header.identifier == 0 {
                continue;
            }
            if header.flags & self.required_flags != self.required_flags {
                continue;
            }
            if self.type_mask & (1 << (header.object_type & 31)) == 0 {
                continue;
            }

            self.handle = handle;
            self.next_index = index;
            return Some(header.datum);
        }

        self.next_index = index;
        None
    }
}

/// Proposed name: the player flag that this iterator passes over.
pub const PLAYER_LEFT_GAME: u16 = 1 << 1;

pub struct PlayerDatum {
    pub identifier: u16,
    pub flags: u16,
}

pub struct PlayerData<'a> {
    pub maximum_count: i32,
    pub high_water: i32,
    pub occupied: &'a [u32],
    pub players: &'a [PlayerDatum],
}

impl PlayerData<'_> {
    fn is_occupied(&self, index: i32) -> bool {
        self.occupied[(index >> 5) as usize] & (1 << (index & 31)) != 0
    }
}

pub struct PlayerInGameIterator<'a> {
    pub data: &'a PlayerData<'a>,
    pub player: Option<&'a PlayerDatum>,
    pub handle: DatumHandle,
    pub absolute_index: i32,
}

impl PlayerInGameIterator<'_> {
    /// `next_absolute_index` is `data_next_absolute_index` on this player
    /// array, from the index it is given.
    // original 0019f240: esi=self -> own
    pub fn next(&mut self, next_absolute_index: impl FnOnce(i32) -> Option<usize>) -> bool {
        match next_absolute_index(self.absolute_index.wrapping_add(1)) {
            Some(index) => self.select(index as i32),
            None => self.finish(),
        }

        while self
            .player
            .is_some_and(|player| player.flags & PLAYER_LEFT_GAME != 0)
        {
            self.advance();
        }

        self.player.is_some()
    }

    fn advance(&mut self) {
        let start = self.absolute_index.wrapping_add(1);
        if start < 0 {
            return self.finish();
        }

        match (start..self.data.high_water).find(|&index| self.data.is_occupied(index)) {
            Some(index) => self.select(index),
            None => self.finish(),
        }
    }

    fn select(&mut self, index: i32) {
        let player = &self.data.players[index as usize];

        self.absolute_index = index;
        self.handle = DatumHandle::new(player.identifier, index as u32);
        self.player = Some(player);
    }

    fn finish(&mut self) {
        self.absolute_index = self.data.maximum_count;
        self.handle = DatumHandle::NONE;
        self.player = None;
    }
}

pub struct SquadActorIterator {
    pub squad: DatumHandle,
    pub actor: DatumHandle,
    pub next_actor: DatumHandle,
}

/// `G` is the walk through the squad group tree, which only the callee reads.
pub struct SquadGroupSquadIterator<G> {
    pub groups: G,
    pub squad: DatumHandle,
    pub next_squad: DatumHandle,
    pub previous_squad: DatumHandle,
}

pub struct AiIndexActorIterator<G> {
    pub squad: DatumHandle,
    pub squad_group: DatumHandle,
    pub actor: DatumHandle,
    pub single_actor_pending: bool,
    pub squad_actors: SquadActorIterator,
    pub group_squads: SquadGroupSquadIterator<G>,
}

impl<G> AiIndexActorIterator<G> {
    // original 00272e20: esi=self -> own
    pub fn next<A: Copy>(
        &mut self,
        actors: &[A],
        mut next_squad_actor: impl FnMut(&mut SquadActorIterator) -> Option<A>,
        mut next_group_squad: impl FnMut(&mut SquadGroupSquadIterator<G>) -> bool,
        mut new_squad_actors: impl FnMut(&mut SquadActorIterator, DatumHandle),
    ) -> Option<A> {
        while !self.squad.is_none() {
            let actor = next_squad_actor(&mut self.squad_actors);
            self.actor = self.squad_actors.actor;
            if actor.is_some() {
                return actor;
            }

            self.actor = DatumHandle::NONE;
            if self.squad_group.is_none() {
                return None;
            }

            let found = next_group_squad(&mut self.group_squads);
            self.squad = self.group_squads.squad;
            if !found {
                return None;
            }

            new_squad_actors(&mut self.squad_actors, self.squad);
        }

        if !self.single_actor_pending {
            return None;
        }

        let actor = (!self.actor.is_none()).then(|| actors[self.actor.index()]);
        self.single_actor_pending = false;
        actor
    }
}

pub const HOPPER_COUNT: usize = 16;

/// Proposed name.
pub const HOPPERS_LOADED: u16 = 1 << 1;

/// `flags` and `status` are proposed names.
pub struct MultiplayerGameHoppers<H> {
    pub flags: u16,
    pub status: u16,
    pub configurations: [H; HOPPER_COUNT],
}

impl<H> MultiplayerGameHoppers<H> {
    /// `is_valid` is the hopper configuration's own validity check.
    // original 00192e60: eax=hopper -> own
    pub fn configuration(&self, hopper: i32, is_valid: impl FnOnce(&H) -> bool) -> Option<&H> {
        let configuration = self.configurations.get(usize::try_from(hopper).ok()?)?;

        if self.status == 0 || self.flags & HOPPERS_LOADED == 0 {
            return None;
        }

        is_valid(configuration).then_some(configuration)
    }
}
