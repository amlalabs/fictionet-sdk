#![no_std]
// `?` on an `Option` translates to an Aeneas axiom (.github/CONTRIBUTING.md), so the
// static table lookup keeps its matches.
#![allow(clippy::question_mark)]
// The bounded casts avoid the opaque integer TryFrom operations in Aeneas.
#![allow(clippy::cast_possible_truncation)]

//! HPACK on the wire: the messages, with their parsers and
//! encoders, and no I/O; the dynamic table; and the field block decoder.

extern crate alloc;

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod decoder;
pub mod encoder;
pub mod hpack;
pub mod table;
