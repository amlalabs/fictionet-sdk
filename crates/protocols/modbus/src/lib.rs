#![no_std]

//! Modbus on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// The lints whose fix Aeneas cannot translate (.github/CONTRIBUTING.md, "Lints").
#![allow(
    clippy::manual_ok_err,
    reason = "Result::ok is an axiom in Aeneas's library"
)]

#[cfg(test)]
#[macro_use]
extern crate std;

#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

pub mod modbus;
