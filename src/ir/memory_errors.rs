/// The function cannot resume its caller with this stack pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameError {
    pub expected: u32,
    pub actual: u32,
}

impl From<FrameError> for () {
    fn from(_: FrameError) {}
}

/// A guest jump or relocated return selected an unexpected destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TargetError {
    pub expected: u32,
    pub actual: u32,
}

impl From<TargetError> for () {
    fn from(_: TargetError) {}
}
