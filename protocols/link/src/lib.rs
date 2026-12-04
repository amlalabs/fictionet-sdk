#![no_std]
// Aeneas leaves Option's Try and residual conversions, Option::map and
// RangeInclusive::contains opaque.
#![allow(
    clippy::question_mark,
    clippy::manual_map,
    clippy::manual_range_contains
)]
// The proofs over the translation unfold each test as the `if`, `%` and
// subtraction written here.
#![allow(
    clippy::collapsible_if,
    clippy::manual_is_multiple_of,
    clippy::implicit_saturating_sub
)]

//! Ethernet, ARP, and NDP on the wire: the messages, with their parsers and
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

pub mod arp;
pub mod ethernet;
pub mod ndp;
