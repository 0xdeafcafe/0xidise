//! Static C++ symbol information. Signatures name functions, parameters and
//! types. They never change what a body does, and the lifter's own evidence
//! always wins over a symbol.
mod parse;
pub use parse::{Convention, Kind, Name, Signature, Type, parse};
