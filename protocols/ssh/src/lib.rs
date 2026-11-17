#![no_std]

//! SSH on the wire: the messages, with their parsers and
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

pub mod ident;
pub mod packet;
pub mod ssh;
#[path = "ssh/connection.rs"]
pub mod ssh_connection;
#[path = "ssh/transport/host.rs"]
pub mod ssh_host;
#[path = "ssh/transport.rs"]
pub mod ssh_transport;
