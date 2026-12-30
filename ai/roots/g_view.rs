#[derive(Clone, Copy, PartialEq)]
pub struct Establishment {
    pub stage: i32,
    pub identifier: i32,
}

pub struct SimulationView {
    pub observer: u32,
    pub channel: i32,
    pub failure: i32,
    pub current: Establishment,
}

pub trait Session {
    fn reset(&mut self, view: &mut SimulationView, initial: Establishment);
    fn send(&mut self, observer: u32, channel: i32, message: Establishment);
    fn update_activation(&mut self, view: &mut SimulationView);
}

impl SimulationView {
    const NO_CHANNEL: i32 = -1;
    const NO_IDENTIFIER: i32 = -1;
    const ESTABLISHMENT_FAILURE: i32 = 7;

    // original 00085a70: ecx=self, arg_1=stage, arg_2=identifier -> nothing
    pub fn set_view_establishment(
        &mut self,
        stage: i32,
        identifier: i32,
        session: &mut impl Session,
    ) {
        let valid = match stage {
            ..=1 => identifier == Self::NO_IDENTIFIER,
            2 => identifier >= 0,
            _ => {
                self.current.identifier == identifier && self.current.stage.wrapping_add(1) == stage
            }
        };
        if !valid {
            if self.failure == 0 {
                session.reset(
                    self,
                    Establishment {
                        stage: 0,
                        identifier: Self::NO_IDENTIFIER,
                    },
                );
                self.failure = Self::ESTABLISHMENT_FAILURE;
            }
            return;
        }

        let next = Establishment { stage, identifier };
        if self.current == next {
            return;
        }
        self.current = next;
        if self.channel != Self::NO_CHANNEL {
            session.send(self.observer, self.channel, next);
        }
        session.update_activation(self);
    }
}
