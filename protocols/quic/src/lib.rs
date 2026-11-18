#![no_std]
#![allow(
    clippy::cast_possible_truncation,
    reason = "Aeneas emits axioms for integer TryFrom. The varint width and connection ID length fit in u8. Packet number emission extracts the low byte after shifting."
)]

//! QUIC on the wire: the messages, with their parsers and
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

pub mod quic;
