#![no_std]

//! Ethernet, ARP, and NDP on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;

pub mod arp;
pub mod ethernet;
pub mod ndp;
