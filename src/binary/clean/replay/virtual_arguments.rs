use std::cell::RefCell;
use std::collections::HashMap;

type Place = (usize, &'static str);
pub(super) type Places = HashMap<Place, u32>;

thread_local! {
    static ADDRESSES: RefCell<Places> = RefCell::new(Places::new());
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
