//! Evidence required to add a callee that the discovery walk did not seed.
use super::{Discovery, Exits, Image, Profile, exits_walk, switch};
use crate::binary::externals::Slots;
use iced_x86::Code;
use std::collections::{BTreeMap, BTreeSet};

const MAX_ADDED: usize = 1024;

pub(super) struct Starts<'a, 'data> {
    discovery: &'a Discovery,
    profile: &'a Profile,
    slots: &'a Slots,
    image: &'a Image<'data>,
    /// Instructions found by private walks, with their exclusive end.
    claimed: BTreeMap<u32, u32>,
    walked: BTreeSet<u32>,
    admitted: BTreeSet<u32>,
    reported_limit: bool,
}

impl<'a, 'data> Starts<'a, 'data> {
    pub fn new(
        discovery: &'a Discovery,
        profile: &'a Profile,
        slots: &'a Slots,
        image: &'a Image<'data>,
    ) -> Self {
        Self {
            discovery,
            profile,
            slots,
            image,
            claimed: BTreeMap::new(),
            walked: BTreeSet::new(),
            admitted: BTreeSet::new(),
            reported_limit: false,
        }
    }

    pub fn record(&mut self, code: BTreeMap<u32, u32>) {
        self.claimed.extend(code);
    }

    pub fn admit(&mut self, caller: u32, pc: u32, target: u32) -> Result<(), &'static str> {
        let d = self.discovery;
        let image = self.image;
        if self.slots.contains_key(&target) {
            return Err("import has no guest body");
        }
        let section = image
            .span(target)
            .ok_or("call target is outside the image")?;
        if !section.code {
            return Err("call target is in a non-executable section");
        }
        if !d
            .code
            .get(&pc)
            .copied()
            .or_else(|| switch::decode(image, pc))
            .is_some_and(|i| {
                i.code() == Code::Call_rel32_32
                    && i.near_branch32() == target
                    && i.next_ip32() != target
            })
        {
            return Err("call target has no direct call evidence");
        }
        if self.admitted.contains(&target) {
            return Ok(());
        }
        if self.admitted.len() >= MAX_ADDED {
            if !std::mem::replace(&mut self.reported_limit, true) {
                eprintln!("call discovery reached the limit of {MAX_ADDED} additional functions");
            }
            return Err("additional call target limit reached");
        }
        if self.walked.insert(caller) {
            // Include private switch arms and the continuation of this call.
            exits_walk(d, caller, self.profile, image, self.slots, false, |i| {
                self.claimed.insert(i.ip32(), i.next_ip32());
                true
            });
        }
        let interior = |pc: u32| {
            d.code
                .range(pc.saturating_sub(14)..pc)
                .any(|(_, i)| i.next_ip32() > pc)
                || self
                    .claimed
                    .range(pc.saturating_sub(14)..pc)
                    .any(|(_, &end)| end > pc)
        };
        if interior(target) {
            return Err("call target is inside a decoded instruction");
        }
        let known_start = d.evidence.get(&target).is_some_and(|source| {
            source.boundary.call_site.is_some()
                && source.boundary.switch_site.is_none()
                && source.boundary.branch_site.is_none()
                && source.boundary.fallthrough_site.is_none()
        });
        if self.claimed.contains_key(&target) || d.code.contains_key(&target) && !known_start {
            return Err("call target is inside another function's body");
        }
        if switch::decode(image, target).is_none() {
            return Err("call target has no decodable instruction");
        }
        let mut body = BTreeMap::new();
        let mut overlap = false;
        let exits = exits_walk(d, target, self.profile, image, self.slots, true, |i| {
            let (pc, end) = (i.ip32(), i.next_ip32());
            // A new body cannot join an existing one or overlap an
            // instruction range, even if its own first byte was unclaimed.
            overlap = interior(pc)
                || self.claimed.contains_key(&pc)
                || !known_start && d.code.contains_key(&pc)
                || pc != target
                    && d.evidence
                        .get(&pc)
                        .is_some_and(|e| e.image_seed || e.call_site.is_some())
                || d.code.range(pc + 1..end).next().is_some()
                || self.claimed.range(pc + 1..end).next().is_some()
                || body.range(pc + 1..end).next().is_some()
                || body
                    .range(pc.saturating_sub(14)..pc)
                    .any(|(_, &other)| other > pc);
            if !overlap {
                body.insert(pc, end);
            }
            !overlap
        });
        if overlap {
            return Err("call target's body overlaps decoded code");
        }
        if !matches!(exits, Some(Exits::Returns(_))) {
            return Err("call target has no proven return within the instruction limit");
        }
        self.claimed.extend(body);
        self.walked.insert(target);
        self.admitted.insert(target);
        Ok(())
    }
}
