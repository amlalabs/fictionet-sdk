#![no_std]

//! HPACK on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// The bounded casts avoid the opaque integer TryFrom operations in Aeneas.
#![allow(clippy::cast_possible_truncation)]
// Aeneas leaves the Try operations on Option opaque in the static table lookup.
#![allow(clippy::question_mark)]

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod hpack;
