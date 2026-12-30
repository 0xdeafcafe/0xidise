//! Actor, unit action, online task and collision agent roots.
//! Names marked "proposed" have no name in the symbols or tables.

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DatumIndex(pub u32);

impl DatumIndex {
    pub const NONE: Self = Self(u32::MAX);

    pub fn index(self) -> usize {
        usize::from(self.0 as u16)
    }

    pub fn salt(self) -> i32 {
        (self.0 as i32) >> 16
    }
}

pub struct UnitActionRequest {
    pub kind: u32,
}

pub struct UnitActionDefinition {
    pub submit: u32,
}

pub struct UnitObject {
    pub player: DatumIndex,
}

pub trait UnitActionServices {
    fn wake(&mut self, unit: DatumIndex);
    fn submit(&mut self, handler: u32, unit: DatumIndex, request: &UnitActionRequest) -> u8;
    fn player_submitted_action(&mut self, player: DatumIndex, kind: u32, accepted: u8);
}

pub struct UnitActionSystem<'a> {
    pub definitions: &'a [UnitActionDefinition],
    pub units: &'a [UnitObject],
}

impl UnitActionSystem<'_> {
    /// The result is the byte that the action's own handler answers.
    // original 000e6900: eax=unit, edi=request -> own
    pub fn submit(
        &self,
        unit: DatumIndex,
        request: &UnitActionRequest,
        services: &mut impl UnitActionServices,
    ) -> u8 {
        let definition = &self.definitions[request.kind as usize];
        services.wake(unit);

        let accepted = services.submit(definition.submit, unit, request);
        if unit == DatumIndex::NONE {
            return accepted;
        }

        let player = self.units[unit.index()].player;
        if player == DatumIndex::NONE {
            return accepted;
        }

        services.player_submitted_action(player, request.kind, accepted);
        accepted
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FiringPositionRef(pub u32);

pub struct Actor {
    pub is_swarm: u8,
    /// Proposed name for the byte that asks for the mark below.
    pub requests_firing_position_mark: u8,
    /// Proposed name.
    pub firing_position_marked: u8,
}

/// The evaluation context, the candidate list and the caller's outputs live
/// with the implementor.
pub trait FiringPositionServices {
    fn set_up_evaluation_context(&mut self, actor: DatumIndex);
    fn available_firing_positions(&mut self, capacity: u32);
    fn select_internal(&mut self) -> FiringPositionRef;
}

pub struct Actors<'a> {
    pub data: &'a mut [Actor],
}

impl Actors<'_> {
    pub const FIRING_POSITION_CAPACITY: u32 = 0x200;

    // original 002605d0: edi=actor, ebx=context, arg_1=position, arg_2=index, arg_3=path, arg_4=valid -> own
    pub fn select_firing_position(
        &mut self,
        actor: DatumIndex,
        none: FiringPositionRef,
        services: &mut impl FiringPositionServices,
    ) -> FiringPositionRef {
        let record = &mut self.data[actor.index()];
        if record.is_swarm != 0 {
            return none;
        }

        services.set_up_evaluation_context(actor);
        if record.requests_firing_position_mark != 0 {
            record.firing_position_marked = 1;
        }

        services.available_firing_positions(Self::FIRING_POSITION_CAPACITY);
        services.select_internal()
    }
}

#[derive(Clone, Copy)]
pub struct AgentFunctions {
    pub create: u32,
    pub penetrations: u32,
    pub closest_points: u32,
    pub linear_cast: u32,
}

#[derive(Clone, Copy)]
pub struct AgentRegistration {
    pub type_a: u32,
    pub type_b: u32,
    /// Proposed name.
    pub secondary: u8,
    /// Moves with the record when the list closes a gap.
    pub padding: [u8; 3],
    pub functions: AgentFunctions,
}

pub struct CollisionDispatcher<'a> {
    pub registrations: &'a mut [AgentRegistration],
    pub count: i32,
    pub capacity_and_flags: u32,
    /// Proposed name.
    pub registering_secondary: u8,
}

impl CollisionDispatcher<'_> {
    const CAPACITY_MASK: u32 = 0x7fff_ffff;

    /// Replaces every registration of this pair of shape types.
    // original 002e5d50: ecx=self, arg_1=functions, arg_2=type_a, arg_3=type_b -> nothing
    pub fn register_collision_agent(
        &mut self,
        functions: &AgentFunctions,
        type_a: u32,
        type_b: u32,
        reserve_more: impl FnOnce(),
        register_types: impl FnOnce(&AgentFunctions, u32, u32),
    ) {
        self.remove_registrations(type_a, type_b);

        if self.count as u32 == self.capacity_and_flags & Self::CAPACITY_MASK {
            reserve_more();
        }

        let entry = &mut self.registrations[self.count as usize];
        self.count += 1;
        entry.type_a = type_a;
        entry.type_b = type_b;
        entry.functions = *functions;
        entry.secondary = self.registering_secondary;

        register_types(functions, type_a, type_b);
    }

    fn remove_registrations(&mut self, type_a: u32, type_b: u32) {
        let mut index = 0;
        while index < self.count {
            let entry = &self.registrations[index as usize];
            if entry.type_a != type_a || entry.type_b != type_b {
                index += 1;
                continue;
            }

            self.count -= 1;
            for slot in index..self.count {
                self.registrations[slot as usize] = self.registrations[slot as usize + 1];
            }
        }
    }
}

#[derive(Clone, Copy)]
pub struct OnlineTask {
    pub salt: u16,
    pub flags: u16,
    pub kind: u32,
    pub controller: u32,
    pub task: u32,
    pub result: u32,
}

impl OnlineTask {
    /// What a pool with debug fill writes over a freed record.
    const FREED: Self = Self {
        salt: 0xbaba,
        flags: 0xbaba,
        kind: 0xbaba_baba,
        controller: 0xbaba_baba,
        task: 0xbaba_baba,
        result: 0xbaba_baba,
    };

    fn has_handle(&self) -> bool {
        self.task != 0 && self.task != u32::MAX
    }
}

/// Proposed names for the task kinds that need work before they close.
pub mod task_kind {
    pub const CONTINUE_UNTIL_COMPLETE: u32 = 2;
    pub const FRIENDS_ENUMERATION: u32 = 3;
    pub const PRESENCE: u32 = 33;
}

/// Proposed name for the status of a finished task.
pub const TASK_COMPLETE: i32 = 0x0015_00f2;

pub trait OnlineTaskServices {
    fn continue_task(&mut self) -> i32;
    fn finish_friends_enumeration(&mut self, task: u32) -> i32;
    fn clear_presence(&mut self, task: u32);
    fn close_task(&mut self, task: u32);
}

pub struct OnlineTaskPool<'a> {
    pub flags: u8,
    pub free_scan_start: i32,
    pub high_water: i32,
    pub active_count: i32,
    pub tasks: &'a mut [OnlineTask],
    pub in_use: &'a mut [u32],
}

impl OnlineTaskPool<'_> {
    const DEBUG_FILL: u8 = 1 << 3;

    // original 0006b640: edi=handle -> nothing
    pub fn dispose(&mut self, handle: DatumIndex, services: &mut impl OnlineTaskServices) {
        if handle == DatumIndex::NONE {
            return;
        }

        let index = handle.index();
        if index as i32 >= self.high_water {
            return;
        }

        let task = &mut self.tasks[index];
        if task.salt == 0 || i32::from(task.salt as i16) != handle.salt() {
            return;
        }

        if task.has_handle() {
            Self::close(task, services);
        }

        self.release(index);
    }

    fn close(task: &mut OnlineTask, services: &mut impl OnlineTaskServices) {
        match task.kind {
            task_kind::CONTINUE_UNTIL_COMPLETE => loop {
                let status = services.continue_task();
                if status < 0 || status == TASK_COMPLETE {
                    break;
                }
            },
            task_kind::FRIENDS_ENUMERATION => {
                if services.finish_friends_enumeration(task.task) >= 0 {
                    services.continue_task();
                }
            }
            task_kind::PRESENCE => services.clear_presence(task.task),
            _ => {}
        }

        services.close_task(task.task);
        task.task = 0;
    }

    fn release(&mut self, index: usize) {
        if self.flags & Self::DEBUG_FILL != 0 {
            self.tasks[index] = OnlineTask::FREED;
        }

        self.in_use[index >> 5] &= !(1 << (index & 31));
        self.tasks[index].salt = 0;
        if self.free_scan_start > index as i32 {
            self.free_scan_start = index as i32;
        }

        if index as i32 + 1 == self.high_water {
            self.lower_high_water();
        }

        self.active_count = self.active_count.wrapping_sub(1);
    }

    fn lower_high_water(&mut self) {
        loop {
            self.high_water -= 1;
            if self.high_water <= 0 {
                return;
            }

            if self.tasks[self.high_water as usize - 1].salt != 0 {
                return;
            }
        }
    }
}
