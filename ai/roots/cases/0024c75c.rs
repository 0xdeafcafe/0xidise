fn case_0024c75c(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_widgets::*;
    let [edx, ebx, ebp, esi, edi]: [u32; 5] = std::array::from_fn(|_| r.word());
    let x: [u32; 32] = std::array::from_fn(|_| r.word());
    let has_item = r.below(8) != 0;
    let text_index = r.word() as i32;
    let count = r.below(6) as i32 - 1;
    let list = a.take(128);
    let item_at = a.take(128);
    let table = a.take(40);
    let data_word = r.word();
    let datum_word = r.word();
    let formats: [TextItemFormat; 5] = std::array::from_fn(|_| TextItemFormat {
        kind: r.below(3) as i16,
        string_id: r.word(),
    });
    let kind = r.below(3) as i16;
    let ecx = if has_item { item_at } else { 0 };
    let stack = a.stack(&[list, text_index as u32, count as u32]);

    let mut first = vec![0, ecx, edx, ebx, stack - 28, stack - 4, ecx, table];
    first.extend(x);
    first.extend([0, 0, text_index as u32]);

    // The callee answers depend only on the seed, so search for one that gives
    // the wanted null results, or a datum that lies in the heap.
    let want = r.below(8);
    let base = u64::from(r.word());
    let range = HEAP + 0x10_0000..HEAP + 0x1f0_0000;
    let mut chosen = None;
    for seed in base..base + 200_000 {
        LOCAL_SEED.with(|s| s.set(seed));
        CALLS.with(|c| c.borrow_mut().clear());
        let text = recorded::<39>(0x22ee17, &first);
        if want == 0 {
            if text[0] == 0 {
                chosen = Some((seed, 0));
                break;
            }
            continue;
        }
        if text[0] == 0 {
            continue;
        }
        let datum = recorded::<4>(0x16bae0, &[datum_word, list, text[2], 0, 0, 0, data_word, 0])[0];
        if (want == 1 && datum == 0) || (want > 1 && range.contains(&datum)) {
            chosen = Some((seed, datum));
            break;
        }
    }
    let Some((seed, datum_at)) = chosen else {
        return Verdict::Skip;
    };
    a.local_seed = seed;
    LOCAL_SEED.with(|s| s.set(seed));

    for m in [&mut *a, &mut *b] {
        data_word.store(m, list + 112);
        datum_word.store(m, item_at + 112);
        for (n, format) in formats.iter().enumerate() {
            format.kind.store(m, table + 8 * n as u32);
            format.string_id.store(m, table + 8 * n as u32 + 4);
        }
        if datum_at != 0 {
            kind.store(m, datum_at + 2);
        }
    }
    a.arm(false);
    let raw = match lifted::sub_0024c75c(
        table, ecx, edx, ebx, stack, ebp, esi, edi, x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7],
        x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19], x[20],
        x[21], x[22], x[23], x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31], a,
    ) {
        Ok(out) => out.0,
        Err(()) => return Verdict::Error,
    };

    struct Calls<'f> {
        first: Vec<u32>,
        text: [u32; 39],
        datum: [u32; 4],
        list: u32,
        data_word: u32,
        stack: u32,
        kind: i16,
        formats: &'f [TextItemFormat],
    }
    impl TextItemCalls for Calls<'_> {
        fn nth_text_widget(&mut self, _: &ListItemWidget, index: i32) -> Option<TextWidgetId> {
            *self.first.last_mut().unwrap() = index as u32;
            self.text = recorded::<39>(0x22ee17, &self.first);
            std::num::NonZeroU32::new(self.text[0]).map(TextWidgetId)
        }
        fn datum(&mut self, data: DataArrayId, index: DatumIndex) -> Option<ListDatum> {
            let args = [index.0, self.list, self.text[2], 0, 0, 0, data.0, 0];
            self.datum = recorded::<4>(0x16bae0, &args);
            (self.datum[0] != 0).then(|| ListDatum { kind: self.kind })
        }
        fn set_string(&mut self, text: TextWidgetId, format: &TextItemFormat) {
            let offset = std::ptr::from_ref(format) as usize - self.formats.as_ptr() as usize;
            let index = (offset / size_of::<TextItemFormat>()) as u32;
            let mut args = vec![
                index,
                (self.datum[1] & 0xffff_0000) | u32::from(self.kind as u16),
                self.datum[2],
                text.0.get(),
                self.stack - 28,
                0,
                self.data_word,
                text.0.get(),
            ];
            args.extend_from_slice(&self.text[7..39]);
            args.extend([0, 0, format.string_id]);
            recorded::<7>(0x253b1a, &args);
        }
    }

    CALLS.with(|c| c.borrow_mut().clear());
    let formats = &formats[..count.max(0) as usize];
    let mut calls = Calls {
        first,
        text: [0; 39],
        datum: [0; 4],
        list,
        data_word,
        stack,
        kind,
        formats,
    };
    let item = ListItemWidget {
        datum: DatumIndex(datum_word),
    };
    let items = ListItems {
        data: DataArrayId(data_word),
    };
    let own = items.format_text_item(has_item.then_some(&item), text_index, formats, &mut calls);
    if raw & 0xff != u32::from(own) {
        return Verdict::Result;
    }
    a.compare(b)
}
