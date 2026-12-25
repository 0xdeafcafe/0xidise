// Runtime support included in generated code only with --hooks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestPtr(pub u32);

#[derive(Debug, PartialEq, Eq)]
pub enum HookError<E> {
    Host(E),
    Missing(&'static str),
    InvalidCall(u32),
    MissingGuest(GuestCall),
    CleanupMismatch {
        target: u32,
        expected: u16,
        actual: u16,
    },
    PreservedRegister {
        target: u32,
        mask: u32,
    },
    ZeroDivisor,
    QuotientOverflow,
    Frame(FrameError),
    Target(TargetError),
}

impl<E> From<FrameError> for HookError<E> {
    fn from(error: FrameError) -> Self {
        Self::Frame(error)
    }
}

impl<E> From<TargetError> for HookError<E> {
    fn from(error: TargetError) -> Self {
        Self::Target(error)
    }
}

type Handler<M, A, R> = dyn FnMut(&mut M, A) -> Result<R, <M as Memory>::Error>;

/// Each binding belongs to this host, never to a global dispatch table.
pub struct Hook<M: Memory, A, R> {
    handler: Option<Box<Handler<M, A, R>>>,
    /// Only consulted for an unbound call. A handler's error always propagates.
    pub fallback: Option<R>,
    configured: Option<R>,
}

// A guest-only workspace has no typed import slots to use new and call.
#[allow(dead_code)]
impl<M: Memory, A, R: Copy> Hook<M, A, R> {
    fn new() -> Self {
        Self {
            handler: None,
            fallback: None,
            configured: None,
        }
    }

    pub fn bind(&mut self, handler: impl FnMut(&mut M, A) -> Result<R, M::Error> + 'static) {
        self.handler = Some(Box::new(handler));
    }

    pub fn unbind(&mut self) {
        self.handler = None;
    }

    fn call(
        &mut self,
        memory: &mut M,
        args: A,
        name: &'static str,
        words: &[u32],
        log: &mut impl std::io::Write,
        stub: fn(&mut M, A) -> Result<Option<R>, M::Error>,
    ) -> Result<R, HookError<M::Error>> {
        if let Some(handler) = &mut self.handler {
            return handler(memory, args).map_err(HookError::Host);
        }
        let Some(value) = self.fallback.or(self.configured) else {
            return stub(memory, args)
                .map_err(HookError::Host)?
                .ok_or(HookError::Missing(name));
        };
        // Diagnostic output is best effort. A closed pipe must not panic.
        let _ = writeln!(log, "missing {name} args={words:08x?}");
        Ok(value)
    }
}

impl<M: Memory, L: std::io::Write> Memory for Hooks<M, L> {
    type Error = HookError<M::Error>;

    fn read(&mut self, address: u32, width: u8) -> Result<u32, Self::Error> {
        self.memory.read(address, width).map_err(HookError::Host)
    }

    fn write(&mut self, address: u32, width: u8, value: u32) -> Result<(), Self::Error> {
        self.memory
            .write(address, width, value)
            .map_err(HookError::Host)
    }

    fn store_fence(&mut self) -> Result<(), Self::Error> {
        self.memory.store_fence().map_err(HookError::Host)
    }
}

impl<M: WideMemory, L: std::io::Write> WideMemory for Hooks<M, L> {
    fn read_words<const N: usize>(
        &mut self,
        address: u32,
        alignment: u8,
    ) -> Result<[u32; N], Self::Error> {
        self.memory
            .read_words(address, alignment)
            .map_err(HookError::Host)
    }

    fn write_words<const N: usize>(
        &mut self,
        address: u32,
        alignment: u8,
        words: [u32; N],
    ) -> Result<(), Self::Error> {
        self.memory
            .write_words(address, alignment, words)
            .map_err(HookError::Host)
    }
}

impl<M: Memory> Hooks<M, std::io::Stderr> {
    pub fn new(memory: M) -> Self {
        Self::with_log(memory, std::io::stderr())
    }
}

/// Guest registers returned by an x86 replacement. ESP follows the
/// registered cleanup contract and cannot be changed by a replacement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestRegisters {
    pub eax: u32,
    pub ecx: u32,
    pub edx: u32,
    pub ebx: u32,
    pub ebp: u32,
    pub esi: u32,
    pub edi: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestCall {
    pub target: u32,
    pub site: Option<u32>,
    pub registers: GuestRegisters,
    pub esp: u32,
    pub return_address: u32,
    pub cleanup_bytes: u16,
}

impl GuestCall {
    /// Read one stack word, indexed from zero just after the return address.
    /// No implicit stack arguments are fetched for register-based conventions.
    pub fn argument<M: Memory>(&self, memory: &mut M, index: u16) -> Result<u32, M::Error> {
        memory.read(self.esp.wrapping_add(4 * (1 + u32::from(index))), 4)
    }

    pub fn returning(self, eax: u32) -> GuestRegisters {
        GuestRegisters {
            eax,
            ..self.registers
        }
    }
}

struct GuestBinding<M: Memory> {
    cleanup: u16,
    action: GuestAction<M>,
}

enum GuestAction<M: Memory> {
    Handler(Box<Handler<M, GuestCall, GuestRegisters>>),
    Fallback(u32),
}

fn fallback_word(text: &str) -> Option<u32> {
    if let Some(hex) = text.strip_prefix("0x") {
        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        u32::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

// The caller stages typed results in local variables. No live bindings
// change until the entire input, including guest entries, has validated.
fn parse_fallbacks<M: Memory>(
    text: &str,
    mut import: impl FnMut(&str, &str) -> Result<(), &'static str>,
) -> Result<std::collections::BTreeMap<u32, GuestBinding<M>>, String> {
    let mut guest = std::collections::BTreeMap::new();
    let mut names = std::collections::BTreeSet::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.split('#').next().unwrap().trim();
        let error = |why: &str| format!("line {}: {why}: {line}", i + 1);
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            [] => continue,
            ["import", name, result] => {
                if !names.insert(*name) {
                    return Err(error("duplicate import"));
                }
                import(name, result).map_err(error)?;
            }
            ["guest", target, bytes, result] => {
                let target = fallback_word(target).ok_or_else(|| error("invalid guest target"))?;
                let cleanup = bytes
                    .parse::<u16>()
                    .map_err(|_| error("invalid cleanup bytes"))?;
                let eax = fallback_word(result).ok_or_else(|| error("invalid EAX result"))?;
                let binding = GuestBinding {
                    cleanup,
                    action: GuestAction::Fallback(eax),
                };
                if guest.insert(target, binding).is_some() {
                    return Err(error("duplicate guest target"));
                }
            }
            _ => {
                return Err(error(
                    "expected import NAME RESULT or guest TARGET CLEANUP EAX",
                ));
            }
        }
    }
    Ok(guest)
}

impl<M: Memory, L: std::io::Write> Hooks<M, L> {
    /// Bind one replacement by actual guest address. A later binding replaces it.
    pub fn bind_guest(
        &mut self,
        target: u32,
        cleanup_bytes: u16,
        handler: impl FnMut(&mut M, GuestCall) -> Result<GuestRegisters, M::Error> + 'static,
    ) {
        self.guest.insert(
            target,
            GuestBinding {
                cleanup: cleanup_bytes,
                action: GuestAction::Handler(Box::new(handler)),
            },
        );
    }

    /// Explicitly replace this address with a logged, EAX-only result.
    pub fn fallback_guest(&mut self, target: u32, cleanup_bytes: u16, eax: u32) {
        self.guest.insert(
            target,
            GuestBinding {
                cleanup: cleanup_bytes,
                action: GuestAction::Fallback(eax),
            },
        );
    }

    pub fn unbind_guest(&mut self, target: u32) {
        self.guest.remove(&target);
    }
}

impl<M: Memory, L: std::io::Write> WordHost for Hooks<M, L> {
    fn dispatch_words<const N: usize>(
        &mut self,
        target: u32,
        args: &[u32],
    ) -> Result<[u32; N], Self::Error> {
        let &[
            eax,
            ecx,
            edx,
            ebx,
            esp,
            ebp,
            esi,
            edi,
            return_address,
            cleanup,
            ref tail @ ..,
        ] = args
        else {
            return Err(HookError::InvalidCall(target));
        };
        let mask = tail.first().copied().unwrap_or(0);
        if N != 7 || tail.len() > 2 || mask & !(1 << 5) != 0 || cleanup > u16::MAX as u32 {
            return Err(HookError::InvalidCall(target));
        }
        let call = GuestCall {
            target,
            site: tail.get(1).copied(),
            esp,
            return_address,
            registers: GuestRegisters {
                eax,
                ecx,
                edx,
                ebx,
                ebp,
                esi,
                edi,
            },
            cleanup_bytes: cleanup as u16,
        };
        let binding = self
            .guest
            .get_mut(&target)
            .or_else(|| self.configured_guest.get_mut(&target));
        let result = if let Some(binding) = binding {
            if binding.cleanup != call.cleanup_bytes {
                return Err(HookError::CleanupMismatch {
                    target,
                    expected: call.cleanup_bytes,
                    actual: binding.cleanup,
                });
            }
            match &mut binding.action {
                GuestAction::Handler(f) => f(&mut self.memory, call).map_err(HookError::Host)?,
                GuestAction::Fallback(value) => {
                    let _ = writeln!(
                        self.log,
                        "fallback guest {target:#010x} args={args:08x?} eax={value:#010x}"
                    );
                    call.returning(*value)
                }
            }
        } else if let Some(registers) =
            guest_stub(&mut self.memory, call).map_err(HookError::Host)?
        {
            registers
        } else {
            let _ = writeln!(self.log, "missing guest {target:#010x} args={args:08x?}");
            return Err(HookError::MissingGuest(call));
        };
        if mask != 0 && result.ebp != ebp {
            return Err(HookError::PreservedRegister { target, mask });
        }
        // A handler may have written through an argument aliasing the saved PC.
        let actual = self.read(esp, 4)?;
        if actual != return_address {
            return Err(TargetError {
                expected: return_address,
                actual,
            }
            .into());
        }
        let r = result;
        [r.eax, r.ecx, r.edx, r.ebx, r.ebp, r.esi, r.edi]
            .as_slice()
            .try_into()
            .map_err(|_| HookError::InvalidCall(target))
    }
}
