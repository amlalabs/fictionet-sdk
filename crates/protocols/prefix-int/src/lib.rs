#![no_std]

//! Prefix integers (RFC 7541, section 5.1) on the wire: an encoder and
//! a decoder, with no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod prefix_int;
