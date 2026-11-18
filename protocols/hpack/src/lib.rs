#![no_std]
// `?` on an `Option` translates to an Aeneas axiom (CONTRIBUTING.md), so the
// static table lookup keeps its matches.
#![allow(clippy::question_mark)]

//! HPACK on the wire: the messages, with their parsers and
//! encoders, and no I/O; the dynamic table; and the field block decoder.

extern crate alloc;

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod decoder;
pub mod hpack;
pub mod table;
