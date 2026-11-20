#![no_std]

//! UDP on the wire: the header, read and written as a `fictionet-pz`
//! struct, and no I/O.

#[cfg(test)]
extern crate std;

pub mod udp;
