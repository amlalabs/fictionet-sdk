#![no_std]

//! Modbus on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// The lints whose fix Aeneas cannot translate (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::manual_ok_err,
    reason = "Result::ok is an axiom in Aeneas's library"
)]

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

pub mod modbus;
