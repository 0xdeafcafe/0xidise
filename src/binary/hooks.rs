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
    /// The call exchanges vector or x87 state. Only bind_guest_state can
    /// supply it.
    UnhandledState(GuestCall),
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

    fn atomic(
        &mut self,
        address: u32,
        width: u8,
        operation: Atomic,
        operand: u32,
    ) -> Result<u32, Self::Error> {
        self.memory
            .atomic(address, width, operation, operand)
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

/// State beyond the integer registers. A handler updates it in place to what
/// the guest function would leave behind.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuestState {
    /// Address of the return address that ends this transfer.
    pub return_slot: u32,
    /// The caller jumped here and has no return address of its own. ESP is
    /// the stack pointer at the jump and the cleanup is unspecified.
    pub tail: bool,
    pub xmm: Option<GuestVectors>,
    /// Live x87 values in FLD m80 byte order, ST(0) first.
    pub x87: Vec<[u8; 10]>,
    /// Number of live x87 values that the caller expects back.
    pub x87_results: usize,
}

/// XMM0 through XMM7, low word first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestVectors {
    /// Bit 4 * register + lane is set if the caller passes this word. An unset
    /// word is zero here, but its guest value is unknown. Reject the call if
    /// the function would read it. Leave a word that the function does not
    /// write as it came. The caller uses an unset word only if it was written.
    pub present: u32,
    pub words: [[u32; 4]; 8],
}

impl GuestState {
    fn parse(words: &[u32]) -> Option<Self> {
        let &[flags, return_slot, ref rest @ ..] = words else {
            return None;
        };
        let depth = (flags & 0xff) as usize;
        let (x87, vectors) = rest.split_at_checked(3 * depth)?;
        let xmm = match vectors {
            [] if flags & (1 << 16) == 0 => None,
            &[present, ref lanes @ ..] if flags & (1 << 16) != 0 && lanes.len() == 32 => {
                Some(GuestVectors {
                    present,
                    words: std::array::from_fn(|r| std::array::from_fn(|n| lanes[4 * r + n])),
                })
            }
            _ => return None,
        };
        Some(Self {
            return_slot,
            tail: flags & (1 << 17) != 0,
            xmm,
            x87: x87
                .chunks_exact(3)
                .map(|w| {
                    let mut bytes = [0; 10];
                    bytes[..4].copy_from_slice(&w[0].to_le_bytes());
                    bytes[4..8].copy_from_slice(&w[1].to_le_bytes());
                    bytes[8..].copy_from_slice(&(w[2] as u16).to_le_bytes());
                    bytes
                })
                .collect(),
            x87_results: (flags >> 8 & 0xff) as usize,
        })
    }

    fn append(&self, words: &mut Vec<u32>) {
        for value in &self.x87 {
            let word = |n| u32::from_le_bytes(std::array::from_fn(|i| value[n + i]));
            let sign = u16::from_le_bytes([value[8], value[9]]);
            words.extend([word(0), word(4), u32::from(sign)]);
        }
        if let Some(xmm) = &self.xmm {
            words.extend(xmm.words.as_flattened());
        }
    }
}

type StateHandler<M> =
    dyn FnMut(&mut M, GuestCall, &mut GuestState) -> Result<GuestRegisters, <M as Memory>::Error>;

struct GuestBinding<M: Memory> {
    cleanup: u16,
    action: GuestAction<M>,
}

enum GuestAction<M: Memory> {
    Handler(Box<Handler<M, GuestCall, GuestRegisters>>),
    State(Box<StateHandler<M>>),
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

    /// Bind a replacement that also receives and returns vector and x87 state.
    /// It handles plain calls too, with no vectors and an empty x87 stack.
    pub fn bind_guest_state(
        &mut self,
        target: u32,
        cleanup_bytes: u16,
        handler: impl FnMut(&mut M, GuestCall, &mut GuestState) -> Result<GuestRegisters, M::Error>
        + 'static,
    ) {
        self.guest.insert(
            target,
            GuestBinding {
                cleanup: cleanup_bytes,
                action: GuestAction::State(Box::new(handler)),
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
        // More than twelve words carry floating-point state explicitly.
        let wide = tail.len() > 2;
        let mut state = if wide {
            GuestState::parse(&tail[2..]).ok_or(HookError::InvalidCall(target))?
        } else {
            GuestState {
                return_slot: esp,
                tail: false,
                xmm: None,
                x87: vec![],
                x87_results: 0,
            }
        };
        let results = 7 + 3 * state.x87_results + if state.xmm.is_some() { 32 } else { 0 };
        if N != results || mask & !(1 << 5) != 0 || cleanup > u16::MAX as u32 {
            return Err(HookError::InvalidCall(target));
        }
        let call = GuestCall {
            target,
            site: tail.get(1).copied().filter(|&pc| pc != 0),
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
            if !state.tail && binding.cleanup != call.cleanup_bytes {
                return Err(HookError::CleanupMismatch {
                    target,
                    expected: call.cleanup_bytes,
                    actual: binding.cleanup,
                });
            }
            match &mut binding.action {
                GuestAction::State(f) => {
                    f(&mut self.memory, call, &mut state).map_err(HookError::Host)?
                }
                _ if wide => return Err(HookError::UnhandledState(call)),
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
            // A stub only returns registers.
            if wide {
                return Err(HookError::UnhandledState(call));
            }
            registers
        } else {
            let _ = writeln!(self.log, "missing guest {target:#010x} args={args:08x?}");
            return Err(HookError::MissingGuest(call));
        };
        if mask != 0 && result.ebp != ebp {
            return Err(HookError::PreservedRegister { target, mask });
        }
        // A handler may have written through an argument aliasing the saved PC.
        // A tail transfer has no continuation of its own to check.
        if !state.tail {
            let actual = self.read(esp, 4)?;
            if actual != return_address {
                return Err(TargetError {
                    expected: return_address,
                    actual,
                }
                .into());
            }
        }
        let r = result;
        let mut words = vec![r.eax, r.ecx, r.edx, r.ebx, r.ebp, r.esi, r.edi];
        state.append(&mut words);
        words
            .try_into()
            .map_err(|_| HookError::InvalidCall(target))
    }
}
