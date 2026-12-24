// A service reached via a pointer in guest memory. Run guest.sh.
include!("generated.rs");
include!("ram.rs");

const SLOT: u32 = 0x2000_0000;
const QUERY: u32 = 0x4000_1000;

fn client(host: &mut Hooks<Ram>) -> Result<u32, HookError<u32>> {
    // All eight incoming registers are live across an unknown call.
    sub_10001000(0, 0, 0, 0, 0x1000, 0, 0, 0, host)
}

fn main() {
    let mut host = Hooks::new(Ram::default());
    host.memory.0.insert(SLOT, QUERY);

    // Unknown services fail at the call site.
    assert!(
        matches!(client(&mut host), Err(HookError::MissingGuest(call)) if call.target == QUERY)
    );

    // This service returns -1 when offline. The caller adds one.
    host.reload_fallbacks("guest 0x40001000 8 0xffffffff")
        .unwrap();
    assert_eq!(client(&mut host), Ok(0));
    println!("offline result = 0");

    // Replace the fallback while the client is running. Query pops two words.
    host.bind_guest(QUERY, 8, |memory, call| {
        let token = call.argument(memory, 0)?;
        let delta = call.argument(memory, 1)?;
        Ok(call.returning(token.wrapping_add(delta)))
    });
    assert_eq!(client(&mut host), Ok(32));
    println!("bound result = 32");

    host.unbind_guest(QUERY);
    assert_eq!(client(&mut host), Ok(0));
    host.reload_fallbacks("").unwrap();
    assert!(matches!(client(&mut host), Err(HookError::MissingGuest(_))));
}
