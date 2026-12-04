#![no_std]

//! HTTP/3 on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// Aeneas leaves integer TryFrom opaque. Priority urgency is narrowed only
// after matching the nonnegative values zero through seven.
#![allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
// Option::map_or and Result::unwrap_or are axioms in Aeneas's library: the
// readers keep explicit matches.
#![allow(clippy::option_if_let_else)]

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

pub mod http3;
