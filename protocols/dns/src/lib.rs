#![no_std]

//! DNS on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;

#[path = "dns/framing.rs"]
pub mod dns_framing;
#[path = "dns/message.rs"]
pub mod dns_message;
#[path = "dns/options.rs"]
pub mod dns_options;
