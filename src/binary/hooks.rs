// Runtime support included in generated code only with --hooks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuestPtr(pub u32);

#[derive(Debug, PartialEq, Eq)]
pub enum HookError<E> {
    Host(E),
    Missing(&'static str),
    InvalidCall(u32),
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
}

impl<M: Memory, A, R: Copy> Hook<M, A, R> {
    fn new() -> Self {
        Self {
            handler: None,
            fallback: None,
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
    ) -> Result<R, HookError<M::Error>> {
        if let Some(handler) = &mut self.handler {
            return handler(memory, args).map_err(HookError::Host);
        }
        let Some(value) = self.fallback else {
            return Err(HookError::Missing(name));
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
