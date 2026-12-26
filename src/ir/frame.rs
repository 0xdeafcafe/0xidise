
/// Machine state a typed entry point needs besides its declared parameters.
/// `stack` is the caller's stack pointer before it pushes any argument.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Frame {
    pub eax: u32,
    pub ecx: u32,
    pub edx: u32,
    pub ebx: u32,
    pub stack: u32,
    pub ebp: u32,
    pub esi: u32,
    pub edi: u32,
    pub fs_base: u32,
    pub gs_base: u32,
    pub xmm: [[u32; 4]; 8],
    /// Written to the return slot. The guest code may check it.
    pub return_address: u32,
}
