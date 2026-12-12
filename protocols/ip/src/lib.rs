#![no_std]

//! IPv4, IPv6, and ICMP on the wire: the messages, with their parsers and
//! encoders, and no I/O. `ipv4`, `ipv6` and `icmp`'s `read`, `write` and
//! checksums read and write a datagram's headers where its octets lie.

#[cfg(test)]
#[macro_use]
extern crate std;

#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

pub mod address;
pub mod icmp;
pub mod ip;
pub mod ipv4;
pub mod ipv6;
