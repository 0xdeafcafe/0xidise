fn case_0024bb00(r: &mut Rng, a: &mut Mem, b: &mut Mem) -> Verdict {
    use g_widgets::*;
    let [ebx, ebp, esi, edi]: [u32; 4] = std::array::from_fn(|_| r.word());
    let user_flags = r.word() as i16;
    let argument = i32::from(user_flags) as u32;
    let mut image = [0u8; 136];
    for byte in &mut image {
        *byte = r.word() as u8;
    }
    let object = a.take(136);
    for (n, byte) in image.iter().enumerate() {
        byte.store(a, object + n as u32);
    }
    a.local_seed = u64::from(r.word());
    LOCAL_SEED.with(|seed| seed.set(a.local_seed));
    let stack = a.stack(&[argument]);
    a.arm(true);
    let raw = match lifted::sub_0024bb00(object, ebx, stack, ebp, esi, edi, argument, a) {
        Ok(out) => out.0,
        Err(()) => return Verdict::Error,
    };
    CALLS.with(|c| c.borrow_mut().clear());
    let mut widget = ListWidget {
        class: WidgetClass::Other,
        data: std::num::NonZeroU32::new(1),
        first_visible_item: 1,
        visible_item_count: 1,
        item_source: std::num::NonZeroU32::new(1),
        is_scrolling: true,
        scrolling_up: true,
        scrolling_down: true,
        wraps: false,
        item_selected_signal: std::num::NonZeroU32::new(1),
        item_focused_signal: std::num::NonZeroU32::new(1),
    };
    widget.construct(user_flags, |kind, flags| {
        let args = [kind as u32, 0, 0, 0, stack - 12, 0, object, 0, i32::from(flags) as u32];
        recorded::<7>(0x22e27b, &args);
    });
    if raw != object {
        return Verdict::Result;
    }
    let word = |x: Option<std::num::NonZeroU32>| x.map_or(0, |x| x.get());
    let class = match widget.class {
        WidgetClass::List => 0x45a030u32,
        WidgetClass::Other => u32::MAX,
    };
    image[0..4].copy_from_slice(&class.to_le_bytes());
    image[112..116].copy_from_slice(&word(widget.data).to_le_bytes());
    image[116..118].copy_from_slice(&widget.first_visible_item.to_le_bytes());
    image[118..120].copy_from_slice(&widget.visible_item_count.to_le_bytes());
    image[120..124].copy_from_slice(&word(widget.item_source).to_le_bytes());
    image[124] = u8::from(widget.is_scrolling);
    image[125] = u8::from(widget.scrolling_up);
    image[126] = u8::from(widget.scrolling_down);
    image[127] = u8::from(widget.wraps);
    image[128..132].copy_from_slice(&word(widget.item_selected_signal).to_le_bytes());
    image[132..136].copy_from_slice(&word(widget.item_focused_signal).to_le_bytes());
    for (n, byte) in image.iter().enumerate() {
        byte.store(b, object + n as u32);
    }
    a.compare(b)
}
