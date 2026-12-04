#![no_std]

//! DNS on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// Aeneas leaves integer TryFrom opaque, including checked conversions
// from the wire lengths and bounded offsets.
#![allow(clippy::cast_possible_truncation, clippy::checked_conversions)]
// The boxed slice proposed for the compression index calls
// Vec::into_boxed_slice, which Aeneas emits without a definition.
#![allow(clippy::large_stack_arrays)]
// Aeneas emits opaque Try operations for ? on Option in pointer decoding.
#![allow(clippy::question_mark)]
// Aeneas emits slice::first as an axiom; the readers take the first octet
// with get(0).
#![allow(clippy::get_first)]

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

#[path = "dns/framing.rs"]
pub mod dns_framing;
#[path = "dns/message.rs"]
pub mod dns_message;
#[path = "dns/options.rs"]
pub mod dns_options;
