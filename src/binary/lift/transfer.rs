//! Hand the live machine state to a guest implementation outside this graph.
//! The word layout is documented on [crate::ir::WordHost].
use super::super::calls::lanes::Traffic;
use super::*;

/// RET cleanup of a tail transfer whose target is unknown here.
pub(in crate::binary) const OPEN_CLEANUP: u16 = u16::MAX;

/// State a call site exchanges beyond the integer registers.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::binary) struct Site {
    pub xmm: bool,
    /// Lanes that the target is known to read. Any other lane without a
    /// value of its own here is marked absent.
    pub needs: u32,
    /// Needed lanes that have no value on some path. Mark those absent too.
    pub partial: bool,
    /// Change in the number of live x87 values.
    pub x87: i8,
    /// What the target can do with the vector registers, if all of it is known.
    pub traffic: Option<Traffic>,
}

impl Site {
    /// Lanes that the target may read.
    fn read(self) -> u32 {
        self.traffic.map_or(u32::MAX, |t| t.reads)
    }

    /// Lanes that can differ after the call.
    pub(super) fn written(self) -> u32 {
        self.traffic.map_or(u32::MAX, |t| t.writes)
    }
}

const XMM_FLAG: u32 = 1 << 16;
const TAIL_FLAG: u32 = 1 << 17;

/// Definitions that must run first in the continuation.
pub(super) struct Resume(Vec<Op>);

impl Resume {
    pub(super) fn before(self, mut next: Block) -> Block {
        next.ops.splice(0..0, self.0);
        next
    }
}

impl Builder {
    pub(super) fn split(&mut self, value: Value) -> [Value; 3] {
        let bits = self.emit(Op::Unary(Unary::F80Significand, value));
        let high = self.bin(B::Shr, bits, 32u32.into());
        [
            self.emit(Op::Cast(Cast::Truncate, bits, Type::U32)),
            self.emit(Op::Cast(Cast::Truncate, high, Type::U32)),
            self.emit(Op::Unary(Unary::F80SignExponent, value)),
        ]
    }

    pub(super) fn assemble(&mut self, [low, high, sign]: [Value; 3]) -> Value {
        let low = self.emit(Op::Cast(Cast::ZeroExtend, low, Type::U64));
        let high = self.emit(Op::Cast(Cast::ZeroExtend, high, Type::U64));
        let high = self.bin(B::Shl, high, 32u32.into());
        let bits = self.bin(B::Or, high, low);
        self.bin(B::F80FromParts, bits, sign)
    }

    /// Append the extended form to twelve ordinary words. `slot` is the
    /// address of the return address that ends this transfer.
    fn widen(
        &mut self,
        arguments: &mut Vec<Value>,
        site: Site,
        slot: Value,
        tail: bool,
    ) -> Result<u8> {
        let live = self.state.fp.live()?;
        let depth = live.len() as u8;
        let after = depth
            .checked_add_signed(site.x87)
            .filter(|&n| n <= 8)
            .ok_or("unavailable x87 argument")?;
        let mut flags = u32::from(depth) | u32::from(after) << 8;
        if site.xmm {
            flags |= XMM_FLAG;
        }
        if tail {
            flags |= TAIL_FLAG;
        }
        arguments.push(flags.into());
        arguments.push(slot);
        for value in live {
            let words = self.split(value);
            arguments.extend(words);
        }
        if site.xmm {
            // The host learns which lanes this function can vouch for. One
            // that still has its incoming value is listed outside the mask,
            // unless the target reads it. [vouch::settle] decides on those.
            // A lane that the target can neither read nor write stays here.
            let entry = |n: usize| Some(Value::Slot(INPUTS.len() + n));
            let mut present = 0;
            let mut lanes = [0u32.into(); 32];
            for (n, lane) in self.state.xmm.into_iter().flatten().take(32).enumerate() {
                let needed = site.needs & (1 << n) != 0;
                if !needed && (site.read() | site.written()) & (1 << n) == 0 {
                    continue;
                }
                match lane {
                    Some(value) => {
                        if needed || lane != entry(n) {
                            present |= 1 << n;
                        }
                        lanes[n] = value;
                    }
                    None if needed && !site.partial => return Err("unknown XMM input"),
                    _ => {}
                }
            }
            arguments.push(present.into());
            arguments.extend(lanes);
        }
        Ok(after)
    }

    /// Bind the extra result words in order after the seven registers.
    fn receive(&mut self, site: Site, depth: u8, pc: u32) -> Result<Resume> {
        let words: Vec<[Value; 3]> = (0..depth)
            .map(|_| {
                let first = self.state.next;
                self.state.next += 3;
                [0, 1, 2].map(|n| Value::Slot(first + n))
            })
            .collect();
        if site.xmm {
            for (n, lane) in self.state.xmm.iter_mut().flatten().take(32).enumerate() {
                // The answer is the old value if the target left the lane alone.
                // Without one the lane stays lost, so the earlier call gets
                // the wide form.
                let known = lane.is_some() || self.state.lost[n / 4].pc == 0;
                if known && site.written() & (1 << n) != 0 {
                    *lane = Some(Value::Slot(self.state.next));
                }
                self.state.next += 1;
            }
            for (lanes, lost) in self.state.xmm.iter().zip(&mut self.state.lost) {
                if lanes.iter().all(Option::is_some) {
                    *lost = Loss::default();
                }
            }
        } else {
            xmm_input::retain(&mut self.state, !site.written(), [pc; 8]);
        }
        let mut entry = Builder {
            state: self.state,
            ops: vec![],
        };
        let mut values = Vec::new();
        for parts in words {
            values.push(entry.assemble(parts));
        }
        entry.state.fp = x87::Stack::holding(&values)?;
        self.state = entry.state;
        Ok(Resume(entry.ops))
    }

    fn result_types(site: Site, depth: u8) -> Vec<Type> {
        let words = RESULTS.len() + 3 * usize::from(depth) + if site.xmm { 32 } else { 0 };
        vec![Type::U32; words]
    }

    /// Finish a host call after its ten ordinary words. Registers other than
    /// ESP come back from the host. Use the plain form if it can carry
    /// everything that is live.
    pub(super) fn host_call(
        &mut self,
        arguments: &mut Vec<Value>,
        site: Site,
        (pc, by_site): (u32, bool),
        preserve_ebp: bool,
    ) -> Result<(Vec<Type>, Resume)> {
        let slot = arguments[4];
        let wide = site.xmm || site.x87 != 0 || self.state.fp.balanced().is_err();
        let mut tail = Vec::new();
        let depth = if wide {
            self.widen(&mut tail, site, slot, false)?
        } else {
            0
        };
        self.state.flags = None;
        self.state.status_ax = None;
        frame::host_results(&mut self.state, arguments, preserve_ebp);
        if wide || by_site {
            arguments.resize(11, 0u32.into());
            arguments.push(if by_site { pc } else { 0 }.into());
        }
        arguments.extend(tail);
        let resume = self.receive(site, depth, pc)?;
        Ok((Self::result_types(site, depth), resume))
    }

    /// Continue at a runtime address that has no recovered edge. The host
    /// runs the guest from here until this function's own return.
    pub(super) fn tail_transfer(
        mut self,
        target: Value,
        pc: u32,
        cx: &mut Context<'_>,
    ) -> Result<Block> {
        if !cx.indirect {
            cx.wants_host = true;
            return Err("unsupported instruction");
        }
        if self.state.volatile != 0 {
            return Err("unavailable register input after external call");
        }
        if self.state.direction != Direction::Forward {
            return Err("guest bridge requires forward direction");
        }
        cx.indirect_sites.insert(pc, OPEN_CLEANUP);
        let entry = Value::Slot(4);
        let site = Site {
            xmm: cx.site(pc).xmm || cx.xmm_outputs != 0,
            needs: 0,
            partial: false,
            x87: cx.fp_contract.1 as i8 - self.state.fp.depth() as i8,
            traffic: None,
        };
        cx.can_carry(site)?;
        let mut arguments = self.state.regs.to_vec();
        arguments.push(0u32.into());
        arguments.push(u32::from(OPEN_CLEANUP).into());
        arguments.push(0u32.into());
        arguments.push(pc.into());
        let depth = self.widen(&mut arguments, site, entry, true)?;
        for reg in RESULTS {
            self.state.regs[reg] = Value::Slot(self.state.next);
            self.state.next += 1;
        }
        self.state.regs[4] = entry;
        self.state.flags = None;
        self.state.status_ax = None;
        let resume = self.receive(site, depth, pc)?;
        let fp = self.state.fp.results(cx.fp_contract.1)?;
        let exit = cx.finish(self.state, None, fp)?;
        Ok(Block {
            ops: self.ops,
            exit: Exit::CallMany {
                target,
                arguments,
                results: Self::result_types(site, depth),
                next: Box::new(resume.before(Block { ops: vec![], exit })),
            },
        })
    }
}
