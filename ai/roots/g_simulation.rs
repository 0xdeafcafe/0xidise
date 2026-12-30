//! Simulation entity priority, the multiplayer event send and the session
//! leave protocol.
#![allow(dead_code)]

#[derive(Clone, Copy, Debug)]
pub struct Point3d {
    pub x: f32,
    pub y: f32,
    pub z: f32,
}

/// Which side of the simulation this machine is. Proposed names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SimulationMode(pub i8);

impl SimulationMode {
    pub const DISTRIBUTED_SERVER: Self = Self(5);
}

/// A multiplayer event. Players are salted handles, `u32::MAX` for none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GameEngineEventData {
    pub kind: u32,
    pub index: u32,
    pub audience_player: u32,
    pub cause_player: u32,
    pub cause_team: u32,
    pub effect_player: u32,
    pub effect_team: u32,
    pub value: u32,
    pub detail: u32,
}

pub const MULTIPLAYER_EVENT: u32 = 7;

/// A salted handle becomes the slot it names; none stays none.
fn absolute_index(handle: u32) -> u32 {
    if handle == u32::MAX {
        handle
    } else {
        handle & 0xffff
    }
}

impl GameEngineEventData {
    /// Tell the other machines of an event. `generate` gets the event type,
    /// the event as it goes over the network and the delivery flags.
    // original 000a7c50: edx=self -> nothing
    pub fn send_to_simulation(
        &self,
        mode: SimulationMode,
        flags: u32,
        generate: impl FnOnce(u32, &GameEngineEventData, u32),
    ) {
        if mode != SimulationMode::DISTRIBUTED_SERVER {
            return;
        }

        let sent = GameEngineEventData {
            audience_player: absolute_index(self.audience_player),
            cause_player: absolute_index(self.cause_player),
            effect_player: absolute_index(self.effect_player),
            ..*self
        };

        generate(MULTIPLAYER_EVENT, &sent, flags);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SessionState {
    None,
    PeerJoining,
    PeerJoinAbort,
    PeerEstablished,
    PeerLeaving,
    HostEstablished,
    HostDisband,
    HostHandoff,
    HostReestablish,
    Election,
    Dead,
}

impl SessionState {
    pub const ALL: [Self; 11] = [
        Self::None,
        Self::PeerJoining,
        Self::PeerJoinAbort,
        Self::PeerEstablished,
        Self::PeerLeaving,
        Self::HostEstablished,
        Self::HostDisband,
        Self::HostHandoff,
        Self::HostReestablish,
        Self::Election,
        Self::Dead,
    ];
}

/// The message that tells every peer this one leaves during an election.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeaveElectionMessage {
    pub session_identifier: [u32; 2],
    pub reason: u32,
    pub padding: [u32; 10],
}

impl LeaveElectionMessage {
    pub const TYPE: i32 = 23;
    pub const SIZE: i32 = 52;
    /// Proposed name.
    const LEAVING: u32 = 10;
}

pub struct NetworkSession {
    pub state: SessionState,
    pub identifier: [u32; 2],
    /// Proposed name: while set, nothing is started.
    pub leave_suppressed: bool,
    /// Set when the host leaves once its current step ends.
    pub leave_requested: bool,
}

/// What the session does in each state. The methods are other functions of
/// the original.
pub trait LeaveActions {
    fn leaving_session(&mut self, session: &NetworkSession) -> bool;
    fn change_local_state_peer_join_abort(&mut self, session: &mut NetworkSession);
    fn change_local_state_peer_leaving(&mut self, session: &mut NetworkSession);
    fn change_local_state_host_disband(&mut self, session: &mut NetworkSession);
    fn change_local_state_host_handoff(&mut self, session: &mut NetworkSession, leave: bool, peer: i32);
    fn disconnect(&mut self, session: &mut NetworkSession);
    fn send_message_to_all_peers(&mut self, session: &NetworkSession, message: &LeaveElectionMessage);
}

impl NetworkSession {
    /// Start leaving, in the way the current state calls for. `disband` ends
    /// the session for everybody where this machine hosts it.
    // original 0005a400: ecx=self, arg_1=disband -> nothing
    pub fn initiate_leave_protocol(&mut self, disband: bool, actions: &mut impl LeaveActions) {
        if self.state == SessionState::None {
            return;
        }

        if actions.leaving_session(self) || self.leave_suppressed {
            return;
        }

        match self.state {
            SessionState::PeerJoining => actions.change_local_state_peer_join_abort(self),
            SessionState::PeerEstablished => actions.change_local_state_peer_leaving(self),

            SessionState::HostEstablished | SessionState::HostHandoff => {
                if disband {
                    actions.change_local_state_host_disband(self);
                } else if self.state == SessionState::HostHandoff {
                    self.leave_requested = true;
                } else {
                    actions.change_local_state_host_handoff(self, true, -1);
                }
            }

            SessionState::HostReestablish => self.leave_requested = true,

            SessionState::Election => {
                if !disband {
                    actions.disconnect(self);
                    return;
                }

                let message = LeaveElectionMessage {
                    session_identifier: self.identifier,
                    reason: LeaveElectionMessage::LEAVING,
                    padding: [0; 10],
                };
                actions.send_message_to_all_peers(self, &message);
            }

            SessionState::Dead => {
                if !disband {
                    actions.disconnect(self);
                }
            }

            // `leaving_session` answers true for these, and the original has
            // no branch for them.
            SessionState::None
            | SessionState::PeerJoinAbort
            | SessionState::PeerLeaving
            | SessionState::HostDisband => {}
        }
    }
}

/// Where one player at the other end of a view is and looks.
#[derive(Clone, Copy)]
pub struct TelemetrySample {
    /// The entity of the player's unit.
    pub unit: u32,
    pub position: Point3d,
    pub forward: Point3d,
    /// Negative when not zoomed. Proposed name.
    pub zoom_level: i8,
}

pub struct SimulationViewTelemetry<'a> {
    pub samples: &'a [TelemetrySample],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ObjectHandle(pub u32);

#[derive(Clone, Copy)]
pub struct SimulationEntity {
    pub entity_index: u32,
    pub entity_type: i16,
    pub object: ObjectHandle,
}

#[derive(Clone, Copy)]
pub struct ObjectKind(pub u8);

impl ObjectKind {
    /// Bipeds and vehicles.
    fn is_unit(self) -> bool {
        matches!(self.0 & 31, 0 | 1)
    }
}

/// The dot product a zoomed view must reach to aim at an object, and the
/// least relevance an aimed-at object then has, per zoom level.
#[derive(Clone, Copy)]
pub struct AimCones {
    pub cones: [f32; 2],
    pub floors: [f32; 2],
}

/// The entity tables and objects that relevance reads.
pub trait EntityWorld {
    /// The live entity in this index's slot, if it is the one named.
    fn entity(&mut self, index: u32) -> Option<SimulationEntity>;
    /// The entity definition's own say on whether the entity counts.
    fn is_relevant(&mut self, entity: &SimulationEntity) -> bool;
    fn object_origin(&mut self, object: ObjectHandle) -> Point3d;
    fn object_kind(&mut self, object: ObjectHandle) -> ObjectKind;
}

#[derive(Clone, Copy)]
pub struct Relevance {
    /// From 0 to 1.
    pub value: f32,
    /// One of the players at the other end controls one of the entities.
    pub followed: bool,
}

/// Where the closest and best aimed-at of the entities stand so far.
struct Nearest {
    distance_squared: f32,
    aimed: bool,
    floor: f32,
}

const EPSILON: f32 = 1e-4;

impl SimulationViewTelemetry<'_> {
    /// How much these entities matter to this view: 1 for a player's own
    /// unit, else falling to 0 at `reach` from the nearest player.
    // original 000aa4d0: arg_1=count, arg_2=entities, arg_3=reach, arg_4=self, arg_5=followed -> own
    pub fn entity_relevance(
        &self,
        entities: &[u32],
        reach: f32,
        aim: &AimCones,
        world: &mut impl EntityWorld,
    ) -> Relevance {
        let mut nearest = Nearest {
            distance_squared: f32::MAX,
            aimed: false,
            floor: 0.0,
        };

        for &index in entities {
            for sample in self.samples {
                if sample.unit == index {
                    return Relevance {
                        value: 1.0,
                        followed: true,
                    };
                }
                if index == u32::MAX {
                    continue;
                }

                let Some(entity) = world.entity(index) else {
                    continue;
                };
                if !world.is_relevant(&entity) || entity.object.0 == u32::MAX {
                    continue;
                }

                sample.consider(entity.object, aim, world, &mut nearest);
            }
        }

        let mut value = 0.0;
        if reach > 0.0 {
            // The original keeps the extended precision until the last store.
            let reach = f64::from(reach);
            let ratio = (reach - f64::from(nearest.distance_squared).sqrt()) / reach;
            if !(ratio < 0.0) {
                value = ratio as f32;
            }
        }
        if nearest.aimed && !(nearest.floor < value) {
            value = nearest.floor;
        }

        Relevance {
            value,
            followed: false,
        }
    }
}

impl TelemetrySample {
    fn consider(
        &self,
        object: ObjectHandle,
        aim: &AimCones,
        world: &mut impl EntityWorld,
        nearest: &mut Nearest,
    ) {
        let origin = world.object_origin(object);

        let x = self.position.x - origin.x;
        let y = self.position.y - origin.y;
        let z = self.position.z - origin.z;
        let distance_squared = z * z + y * y + x * x;
        if distance_squared < nearest.distance_squared {
            nearest.distance_squared = distance_squared;
        }

        if !world.object_kind(object).is_unit() || self.zoom_level == -1 {
            return;
        }

        let dx = origin.x - self.position.x;
        let dy = origin.y - self.position.y;
        let dz_wide = f64::from(origin.z) - f64::from(self.position.z);
        let dz = dz_wide as f32;
        let length_squared = dz_wide * f64::from(dz)
            + f64::from(dy) * f64::from(dy)
            + f64::from(dx) * f64::from(dx);
        let length = length_squared.sqrt();
        if length.abs() < f64::from(EPSILON) {
            return;
        }

        let length = length as f32;
        if length == 0.0 {
            return;
        }

        let scale = 1.0 / length;
        let toward = Point3d {
            x: scale * dx,
            y: dy * scale,
            z: dz * scale,
        };

        // Other zoom levels need a perfect aim and keep the floor.
        let (cone, floor) = match self.zoom_level {
            0 => (aim.cones[0], aim.floors[0]),
            1 => (aim.cones[1], aim.floors[1]),
            _ => (1.0, nearest.floor),
        };

        let dot = self.forward.z * toward.z + self.forward.y * toward.y + self.forward.x * toward.x;
        if dot >= cone {
            nearest.aimed = true;
        }
        nearest.floor = floor;
    }
}

/// How one entity type is put in order. Proposed names.
#[derive(Clone, Copy)]
pub struct EntityPriorityParameters {
    /// Used alone when positive.
    pub fixed_priority: f32,
    pub reach: f32,
    pub low_relevance: f32,
    pub high_relevance: f32,
    pub high_relevance_period: i32,
    pub low_relevance_period: i32,
    pub recent_minimum: f32,
    pub recent_maximum: f32,
    pub stale_age: i32,
    pub overdue_minimum: f32,
    pub overdue_maximum: f32,
    pub stale_priority: f32,
    pub followed_priority: f32,
    pub flagged_priority: f32,
    pub driven_bonus: f32,
}

/// The unit and crate entity types that get their own rules.
pub const PLAYER_ENTITY: i16 = 9;
pub const VEHICLE_ENTITY: i16 = 12;

pub struct EntityUpdateContext {
    pub flags: u32,
    pub last_sent_milliseconds: i32,
}

impl EntityUpdateContext {
    const URGENT: u32 = 1;
}

pub trait PriorityHost {
    /// The relevance of one entity to the view in this update.
    fn relevance(&mut self, entity: &SimulationEntity, reach: f32) -> Relevance;
    fn network_time(&mut self) -> i32;
    /// Whether a unit drives this object.
    fn has_driver(&mut self, object: ObjectHandle) -> bool;
}

/// The cvttss2si conversion: what does not fit becomes the least value.
fn truncate(value: f32) -> i32 {
    if (-2_147_483_648.0..2_147_483_648.0).contains(&value) {
        value as i32
    } else {
        i32::MIN
    }
}

impl EntityPriorityParameters {
    fn period(&self, relevance: f32) -> i32 {
        if relevance >= self.high_relevance {
            return self.high_relevance_period;
        }
        if relevance <= self.low_relevance {
            return self.low_relevance_period;
        }

        let along = (relevance - self.low_relevance) / (self.high_relevance - self.low_relevance);
        let step = along * self.low_relevance_period.wrapping_sub(self.high_relevance_period) as f32;
        truncate(self.low_relevance_period as f32 - step)
    }
}

impl SimulationEntity {
    /// How soon this entity should be sent again. `relevance_out` and
    /// `period_out` report the relevance and the wanted update period.
    // original 000abac0: eax=relevance_out, arg_1=self, arg_2=context, arg_3=period_out -> own
    pub fn update_priority(
        &self,
        parameters: &EntityPriorityParameters,
        context: &EntityUpdateContext,
        mut relevance_out: Option<&mut f32>,
        mut period_out: Option<&mut i32>,
        host: &mut impl PriorityHost,
    ) -> f32 {
        if let Some(out) = relevance_out.as_deref_mut() {
            *out = -1.0;
        }
        if let Some(out) = period_out.as_deref_mut() {
            *out = -1;
        }
        if parameters.fixed_priority > 0.0 {
            return parameters.fixed_priority;
        }

        let relevance = host.relevance(self, parameters.reach);
        if let Some(out) = relevance_out {
            *out = relevance.value;
        }

        if self.entity_type == PLAYER_ENTITY {
            if relevance.followed {
                return parameters.followed_priority;
            }
            if context.flags & EntityUpdateContext::URGENT != 0 {
                return parameters.flagged_priority;
            }
        }

        let value = relevance.value;
        let period = parameters.period(value);
        if let Some(out) = period_out {
            *out = period;
        }

        let age = host.network_time().wrapping_sub(context.last_sent_milliseconds);
        let mut priority = if age < period {
            (parameters.recent_maximum - parameters.recent_minimum) * value + parameters.recent_minimum
        } else if age < parameters.stale_age {
            (parameters.overdue_maximum - parameters.overdue_minimum) * value + parameters.overdue_minimum
        } else {
            parameters.stale_priority
        };

        if self.entity_type == VEHICLE_ENTITY && self.object.0 != u32::MAX && host.has_driver(self.object) {
            priority += parameters.driven_bonus;
        }

        priority
    }
}
