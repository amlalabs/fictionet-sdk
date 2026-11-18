#![no_std]
// `?` on an `Option` translates to an Aeneas axiom (CONTRIBUTING.md), so the
// static table lookup keeps its matches.
#![allow(clippy::question_mark)]

//! HPACK on the wire: the messages, with their parsers and
//! encoders, and no I/O; the dynamic table; and the field block decoder.

extern crate alloc;

// The bounded casts avoid the opaque integer TryFrom operations in Aeneas.
#![allow(clippy::cast_possible_truncation)]
// Aeneas leaves the Try operations on Option opaque in the static table lookup.
#![allow(clippy::question_mark)]

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod decoder;
pub mod hpack;
pub mod table;
