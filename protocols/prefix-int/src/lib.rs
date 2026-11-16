#![no_std]

//! Prefix integers (RFC 7541, section 5.1) on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod prefix_int;
