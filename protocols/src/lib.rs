#![no_std]

//! Wire formats: the messages of each protocol, with their parsers and
//! encoders, and no I/O.
//!
//! Every message is a `layout!` declaration, or a struct with a
//! hand-written `Parse` and `Emit`, from `fictionet_codec`. A parser is
//! fed the bytes there are, cut anywhere, and an encoder fills the room it
//! is given. Nothing here allocates, and nothing names a network, a
//! service or the web.
//!
//! Each protocol is a module at the crate root. The modules listed here
//! are the ones written on `fictionet_codec` so far.

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every module share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../codec/tests/drive/mod.rs"]
mod drive;

pub mod modbus;
pub mod ssh;
#[path = "ssh/connection.rs"]
pub mod ssh_connection;
#[path = "ssh/transport/host.rs"]
pub mod ssh_host;
#[path = "ssh/transport.rs"]
pub mod ssh_transport;
