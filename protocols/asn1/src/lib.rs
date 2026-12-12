#![no_std]

//! ASN.1 DER on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// Aeneas leaves integer TryFrom, bit_width, and Option::map_or opaque.
#![allow(
    clippy::cast_possible_truncation,
    clippy::manual_bit_width,
    clippy::option_if_let_else
)]
// Short-circuiting these guards duplicates the translated continuation.
#![allow(clippy::needless_bitwise_bool)]

#[cfg(test)]
#[macro_use]
extern crate std;

#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

pub mod asn1;
