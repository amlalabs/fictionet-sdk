#![no_std]
// Aeneas leaves Option::map_or and Option::map_or_else opaque.
#![allow(clippy::option_if_let_else)]
// Aeneas cannot pass a method item as FnOnce to Option::map.
#![allow(clippy::redundant_closure_for_method_calls)]

//! X.509 certificates on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
mod drive;

pub mod x509;
