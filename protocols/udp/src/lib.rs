#![no_std]

//! UDP on the wire, with no I/O. The header is read and written as a
//! `fictionet-pz` struct (`udp`). Whole datagrams are read and written
//! with their checksum (`datagram`).

#[cfg(test)]
extern crate std;

pub mod datagram;
pub mod udp;
