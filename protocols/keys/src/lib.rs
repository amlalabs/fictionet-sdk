#![no_std]

//! Public and private key encodings on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

#[cfg(test)]
#[path = "../../../base/codec/tests/drive/mod.rs"]
pub mod drive;

pub mod keys;
