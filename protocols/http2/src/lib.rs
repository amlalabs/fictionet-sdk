#![no_std]

//! HTTP/2 on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod http2;
