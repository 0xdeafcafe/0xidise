fn case_0005a400(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_simulation::*;
    struct Host {
        this: u32,
        eax: u32,
        ebp: u32,
        edi: u32,
        fs_base: u32,
        stack: u32,
        state: u32,
        answers: [u32; 34],
        message: Option<LeaveElectionMessage>,
    }
    impl Host {
        /// The registers that the calls after the first one see unchanged.
        fn call<const N: usize, const R: usize>(&self, target: u32, head: &[u32], tail: &[u32]) {
            let mut args = [0; N];
            let n = head.len();
            args[..n].copy_from_slice(head);
            args[n..n + 32].copy_from_slice(&self.answers[2..]);
            args[n + 32..].copy_from_slice(tail);
            recorded::<R>(target, &args);
        }
    }
    impl LeaveActions for Host {
        fn leaving_session(&mut self, _: &NetworkSession) -> bool {
            let mut args = [0; 42];
            args[0] = self.eax;
            args[2] = self.this;
            self.answers = recorded::<34>(0x58d90, &args);
            self.answers[0] as u8 != 0
        }
        fn change_local_state_peer_join_abort(&mut self, _: &mut NetworkSession) {
            self.call::<42, 35>(0x61180, &[0, 0, 0, self.this, self.stack - 64, 0, 0, 0], &[0, 0]);
        }
        fn change_local_state_peer_leaving(&mut self, _: &mut NetworkSession) {
            self.call::<42, 35>(0x61330, &[self.this, 0, 0, self.this, self.stack - 64, 0, 0, 0], &[self.fs_base, 0]);
        }
        fn change_local_state_host_disband(&mut self, _: &mut NetworkSession) {
            self.call::<42, 35>(0x61450, &[0, 0, 0, 0, self.stack - 64, 0, self.this, 0], &[self.fs_base, 0]);
        }
        fn change_local_state_host_handoff(&mut self, _: &mut NetworkSession, leave: bool, peer: i32) {
            let s = self.stack - 64;
            let head = [u32::from(leave), peer as u32, self.this, self.this, s, self.ebp, self.state, self.edi, 0x5a47e, 0, 0, 0, 0x10000, s, u32::MAX];
            self.call::<47, 39>(0x614a0, &head, &[]);
        }
        fn disconnect(&mut self, _: &mut NetworkSession) {
            let s = self.stack - 64;
            let head = [self.this, self.answers[1], self.this, self.this, s, self.ebp, self.state, self.edi, 0x5a4e3, 0, 0, 0, 0x10000, s, u32::MAX];
            self.call::<47, 39>(0x5a520, &head, &[]);
        }
        fn send_message_to_all_peers(&mut self, _: &NetworkSession, message: &LeaveElectionMessage) {
            self.message = Some(*message);
            let head = [2, self.this, message.session_identifier[1], 0, self.stack - 80, 0, 0, 0];
            let tail = [self.fs_base, 0, LeaveElectionMessage::TYPE as u32, LeaveElectionMessage::SIZE as u32, self.stack - 52];
            self.call::<45, 39>(0x62da0, &head, &tail);
        }
    }

    let state = r.below(11);
    let suppressed = u8::from(r.below(4) == 0);
    let requested = u8::from(r.below(2) == 0);
    let identifier = [r.word(), r.word()];
    let disband = r.below(2) != 0;
    let arg = (r.word() & !0xff) | u32::from(disband);
    let (eax, edx, ebx, ebp, esi, edi, fs_base) = (r.word(), r.word(), r.word(), r.word(), r.word(), r.word(), r.word());
    let this = a.take(0x7428);
    for m in [&mut *a, &mut *b] {
        state.store(m, this + 0x741c);
        suppressed.store(m, this + 72);
        requested.store(m, this + 0x7420);
        identifier[0].store(m, this + 28);
        identifier[1].store(m, this + 32);
    }
    let stack = a.stack(&[]);
    // SessionState::Leaving variants never reach their empty jump-table
    // slots. Give the import its documented answer on those inputs.
    if matches!(state, 2 | 4 | 6) {
        let mut args = [0; 42];
        args[0] = eax;
        args[2] = this;
        let seed = (0..256).find(|&seed| {
            let mut answer = [0];
            call_answers(&[(0x58d90, MADE)], 0x58d90, seed, &args, &mut answer);
            answer[0] as u8 != 0
        }).unwrap();
        a.local_seed = seed;
    }
    LOCAL_SEED.with(|s| s.set(a.local_seed));
    a.arm(true);

    if lifted::sub_0005a400(
        eax, this, edx, ebx, stack, ebp, esi, edi,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fs_base, arg, a,
    )
    .is_err()
    {
        return Verdict::Error;
    }
    CALLS.with(|c| c.borrow_mut().clear());
    let mut session = NetworkSession {
        state: SessionState::ALL[state as usize],
        identifier,
        leave_suppressed: suppressed != 0,
        leave_requested: requested != 0,
    };
    let mut host = Host { this, eax, ebp, edi, fs_base, stack, state, answers: [0; 34], message: None };
    session.initiate_leave_protocol(disband, &mut host);
    if let Some(m) = host.message {
        let mut ours = [0; 13];
        ours[..2].copy_from_slice(&m.session_identifier);
        ours[2] = m.reason;
        ours[3..].copy_from_slice(&m.padding);
        if (0..13).any(|i| a.read(stack - 52 + 4 * i as u32, 4) != Ok(ours[i])) {
            return Verdict::Result;
        }
    }
    u8::from(session.leave_requested).store(b, this + 0x7420);
    a.compare(b)
}
