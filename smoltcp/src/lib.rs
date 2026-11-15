#![forbid(unsafe_code)]
#![allow(clippy::match_like_matches_macro)]

//! TCP sockets over whole IP packets, stepped with an explicit clock,
//! allocator and seeded random stream.

#[macro_use]
mod macros;
pub mod iface;
pub mod socket;
mod storage;
pub mod time;
pub mod wire;

#[cfg(test)]
mod tests;
