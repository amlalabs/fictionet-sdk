#![no_std]

//! IPv4, IPv6, and ICMP on the wire: the messages, with their parsers and
//! encoders, and no I/O. `ipv4`, `ipv6` and `icmp`'s `read`, `write` and
//! checksums read and write a datagram's headers where its octets lie.

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

pub mod address;
pub mod icmp;
pub mod ip;
pub mod ipv4;
pub mod ipv6;
