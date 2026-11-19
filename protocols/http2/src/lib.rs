#![no_std]

//! HTTP/2 on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// Aeneas leaves integer TryFrom opaque. Wire bounds and deliberate field
// extraction make the narrowing casts in the parser and emitter explicit.
#![allow(clippy::cast_possible_truncation)]

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod http2;
