fn case_0022f8df(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_widgets::*;
    let [ebx, ebp, esi, edi]: [u32; 4] = std::array::from_fn(|_| r.word());
    let x: [u32; 32] = std::array::from_fn(|_| r.word());
    let count = r.below(5) as i32 - 1;
    let flags = (r.word() & !0x22) | (r.below(2) * 2) | (r.below(2) * 32);
    let shape = r.word() as i16;
    let focus = r.word() as i16;
    let has_group = r.below(2) != 0;
    let layout_index = if r.below(3) == 0 { -1 } else { r.word() as i32 };
    let initial_focus = r.word() as i16;
    let initial_pane = r.word() as i16;
    let initial_large = r.below(2) != 0;
    let child_panes: [i16; 3] = std::array::from_fn(|_| r.word() as i16);

    let ecx = a.take(0x600);
    let eax = a.take(8);
    let group = a.take(32);
    let children: [u32; 3] = std::array::from_fn(|_| a.take(0x600));
    let panes_at = a.take(64);
    let group_word = if has_group { group } else { 0 };
    let stack = a.stack(&[]);

    // The first callee returns the definition. Its answer depends only on the
    // seed, so search for a null or a pointer into the heap.
    let first = [ecx, ecx, 0, 0, 0, 0, 0, 0];
    let null = r.below(6) == 0;
    let base = u64::from(r.word());
    let range = HEAP + 0x10_0000..HEAP + 0x1f0_0000;
    let mut chosen = None;
    for seed in base..base + 200_000 {
        LOCAL_SEED.with(|s| s.set(seed));
        CALLS.with(|c| c.borrow_mut().clear());
        let out = recorded::<3>(0x22f871, &first);
        if if null { out[0] == 0 } else { range.contains(&out[0]) } {
            chosen = Some((seed, out));
            break;
        }
    }
    let Some((seed, answer)) = chosen else {
        return Verdict::Skip;
    };
    a.local_seed = seed;
    LOCAL_SEED.with(|s| s.set(seed));
    let at = answer[0];

    for m in [&mut *a, &mut *b] {
        group_word.store(m, eax);
        layout_index.store(m, eax + 4);
        children[0].store(m, group + 20);
        children[1].store(m, children[0] + 24);
        children[2].store(m, children[1] + 24);
        focus.store(m, panes_at + 2);
        if at != 0 {
            flags.store(m, at);
            count.store(m, at + 32);
            panes_at.store(m, at + 36);
            shape.store(m, at + 40);
        }
    }
    initial_focus.store(a, ecx + 0x68);
    initial_pane.store(a, ecx + 0x5f0);
    initial_large.store(a, ecx + 0x5f4);
    for n in 0..3 {
        child_panes[n].store(a, children[n] + 0x5f0);
    }
    a.arm(false);
    let raw = lifted::sub_0022f8df(
        eax, ecx, ebx, stack, ebp, esi, edi, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8],
        x[9], x[10], x[11], x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19], x[20], x[21],
        x[22], x[23], x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31], a,
    )
    .map(|_| ());
    // With panes, the lift ends in the shared epilogue of 0022facd. Its stack
    // result is made up here, so only then may the return fail.
    let has_panes = at != 0 && count > 0;
    if !has_panes && raw.is_err() {
        return Verdict::Error;
    }

    struct Calls<'d> {
        definition: Option<&'d ScreenDefinition<'d>>,
        answer: [u32; 3],
        eax: u32,
        ecx: u32,
        stack: u32,
        panes_at: u32,
        children: [u32; 3],
        x: [u32; 32],
        added: [u32; 3],
        last: Option<(PaneTarget, [u32; 39])>,
        mirrored: Option<bool>,
        shapes: Option<i16>,
    }
    impl Calls<'_> {
        fn text(&self, edx: u32, ecx_slot: u32) -> Vec<u32> {
            let mut args = vec![
                0,
                ecx_slot,
                edx,
                self.eax,
                self.stack - 36,
                self.stack - 4,
                self.ecx,
                self.answer[0],
                0,
                0,
                0,
                0,
            ];
            args.extend_from_slice(&self.x[4..32]);
            args.extend([0, 0]);
            args
        }
    }
    impl<'d> ScreenSetupCalls<'d> for Calls<'d> {
        fn screen_definition(&mut self) -> Option<&'d ScreenDefinition<'d>> {
            let args = [self.ecx, self.ecx, 0, 0, 0, 0, 0, 0];
            recorded::<3>(0x22f871, &args);
            self.definition
        }
        fn setup_header_text(&mut self) {
            let args = self.text(0, self.answer[1]);
            recorded::<1>(0x22fda6, &args);
        }
        fn setup_button_key_text(&mut self, string_id: u32) {
            let args = self.text(0, string_id);
            recorded::<1>(0x22ff53, &args);
        }
        fn add_child_widget(&mut self, group: std::num::NonZeroU32) {
            let args = [group.get(), 0, 0, 0, 0, 0, self.ecx, 0];
            self.added = recorded::<3>(0x22eb18, &args);
        }
        fn setup_from_pane_reference(&mut self, target: PaneTarget, mirrored: bool) {
            self.mirrored = Some(mirrored);
            let definition = self.definition.unwrap();
            let count = definition.panes.len() as u32;
            let at = self.answer[0];
            let mut args = match target {
                PaneTarget::Screen => {
                    let slot = if count == 1 {
                        ((definition.flags >> 5) & 0xffff_ff00) | ((definition.flags >> 5) & 1)
                    } else {
                        0
                    };
                    vec![slot, self.panes_at, count, self.eax, self.stack - 36, self.stack - 4, self.ecx, self.ecx]
                }
                PaneTarget::Child(n) => {
                    let (slot, edx, ecx) = match self.last {
                        None => (at & 0xffff_0000, self.added[1], self.added[2]),
                        Some((_, out)) => (0, at, out[2]),
                    };
                    vec![slot | n as u32, edx, ecx, self.eax, self.stack - 36, self.stack - 4, self.ecx, self.children[n]]
                }
            };
            match self.last {
                Some((_, out)) => args.extend_from_slice(&out[7..39]),
                None => args.extend(self.x),
            }
            args.extend([0, 0]);
            self.last = Some((target, recorded::<39>(0x22f6ca, &args)));
        }
        fn add_shapes(&mut self, shape_group: i16) {
            self.shapes = Some(shape_group);
            let at = self.answer[0];
            let count = self.definition.unwrap().panes.len() as u32;
            let (edx, ecx) = match self.last {
                None => (self.panes_at, count),
                Some((PaneTarget::Screen, out)) => (out[1], out[2]),
                Some((PaneTarget::Child(_), out)) => (at, out[2]),
            };
            let mut args = vec![0, edx, ecx, self.eax, self.stack - 40, self.stack - 4, self.ecx, at];
            match self.last {
                Some((_, out)) => args.extend_from_slice(&out[7..39]),
                None => args.extend(self.x),
            }
            args.extend([0, 0]);
            recorded::<35>(0x22facd, &args);
        }
    }

    CALLS.with(|c| c.borrow_mut().clear());
    let panes: [ScreenPaneDefinition; 3] = std::array::from_fn(|_| ScreenPaneDefinition {
        initial_focus: focus,
    });
    let definition = ScreenDefinition {
        flags,
        shape_group: shape,
        panes: &panes[..count.max(0) as usize],
    };
    let mut widgets: [PaneWidget; 3] = std::array::from_fn(|n| PaneWidget {
        current_pane: child_panes[n],
    });
    let mut layout = ScreenLayoutMap {
        group: std::num::NonZeroU32::new(group_word).map(|id| PaneGroup {
            id,
            panes: &mut widgets,
        }),
        layout_index,
    };
    let mut screen = ScreenWidget {
        initial_focus,
        current_pane: initial_pane,
        large_layout: initial_large,
    };
    let mut calls = Calls {
        definition: (at != 0).then_some(&definition),
        answer,
        eax,
        ecx,
        stack,
        panes_at,
        children,
        x,
        added: [0; 3],
        last: None,
        mirrored: None,
        shapes: None,
    };
    screen.setup_from_tag(&mut layout, &mut calls);

    // The flag and shape group reach the callees on the stack only.
    if at != 0 {
        let expected = lifted::Memory::read(a, stack - 16, 1);
        if calls.mirrored.is_some_and(|m| expected != Ok(u32::from(m))) {
            return Verdict::Result;
        }
    }
    if let Some(shapes) = calls.shapes {
        if lifted::Memory::read(a, stack - 32, 4) != Ok(u32::from(shapes as u16)) {
            return Verdict::Result;
        }
    }
    screen.initial_focus.store(b, ecx + 0x68);
    screen.current_pane.store(b, ecx + 0x5f0);
    screen.large_layout.store(b, ecx + 0x5f4);
    for n in 0..3 {
        widgets[n].current_pane.store(b, children[n] + 0x5f0);
    }
    a.compare(b)
}
