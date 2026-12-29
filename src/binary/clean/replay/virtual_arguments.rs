use std::cell::RefCell;
use std::collections::HashMap;

type Place = (usize, &'static str);
pub(super) type Places = HashMap<Place, u32>;

thread_local! {
    static ADDRESSES: RefCell<Places> = RefCell::new(Places::new());
    static FRAME_ALIASES: RefCell<Vec<&'static [(u32, u32)]>> = const { RefCell::new(Vec::new()) };
}

pub(super) struct FrameAlias;

pub(super) fn alias_frame(addresses: &'static [(u32, u32)]) -> FrameAlias {
    FRAME_ALIASES.with(|frames| frames.borrow_mut().push(addresses));
    FrameAlias
}

impl Drop for FrameAlias {
    fn drop(&mut self) {
        FRAME_ALIASES.with(|frames| frames.borrow_mut().pop());
    }
}

/// A shared body uses the original guest addresses of its caller's frame.
pub(super) fn frame_address(at: u32) -> u32 {
    FRAME_ALIASES.with(|frames| {
        let frames = frames.borrow();
        frames
            .iter()
            .rev()
            .flat_map(|frame| frame.iter())
            .find_map(|&(from, to)| (from == at).then_some(to))
            .unwrap_or(at)
    })
}

/// Different types can start at the same guest address.
pub(super) fn place<T>(x: &T) -> Place {
    (&raw const *x as usize, std::any::type_name::<T>())
}

pub(super) fn start(placed: &Places) {
    ADDRESSES.with(|p| p.borrow_mut().clone_from(placed));
}

pub(super) struct UnrecordedArgument;

pub(super) fn word<T>(x: &T) -> u32 {
    if std::mem::size_of::<T>() != 0
        && let Some(at) = ADDRESSES.with(|p| p.borrow().get(&place(x)).copied())
    {
        return at;
    }
    std::panic::resume_unwind(Box::new(UnrecordedArgument))
}

/// The guest address of an object that a placeholder hands to lifted code.
pub(super) fn word_at(place: Place) -> u32 {
    match ADDRESSES.with(|p| p.borrow().get(&place).copied()) {
        Some(at) => at,
        None => std::panic::resume_unwind(Box::new(UnrecordedArgument)),
    }
}

/// A stack slot ceases to identify the guest object when the local goes out
/// of scope. The next local can reuse its native address.
pub(super) struct LocalAddress(Place);

pub(super) fn local<T>(x: &T, at: u32) -> LocalAddress {
    let key = place(x);
    if std::mem::size_of::<T>() != 0 {
        ADDRESSES.with(|p| p.borrow_mut().insert(key, at));
    }
    LocalAddress(key)
}

impl Drop for LocalAddress {
    fn drop(&mut self) {
        ADDRESSES.with(|p| p.borrow_mut().remove(&self.0));
    }
}
