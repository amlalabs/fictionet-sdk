#![no_std]

//! DHCP on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// The bounded cast in Joined::add avoids Aeneas's opaque integer TryFrom.
#![allow(clippy::cast_possible_truncation)]

#[cfg(test)]
#[macro_use]
extern crate std;

#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

pub mod dhcp;
