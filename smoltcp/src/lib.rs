#![deny(unsafe_code)]
#![no_std]
#![allow(clippy::match_like_matches_macro)]

//! Fictionet's fork of smoltcp 0.14.0.
//!
//! TCP sockets and IPv4/IPv6 packet representations. Fictionet supplies an
//! explicit context, simulation clock, initial sequence numbers, and packet emission.

extern crate alloc;
#[cfg(test)]
extern crate std;

#[macro_use]
mod macros;
mod rand;

pub mod iface;

pub mod socket;
mod storage;
pub mod time;
pub mod wire;


