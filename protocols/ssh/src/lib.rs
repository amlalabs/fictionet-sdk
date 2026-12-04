#![no_std]
#![allow(
    clippy::cast_possible_truncation,
    reason = "Aeneas emits axioms for integer TryFrom. Packet sizes are bounded before narrowing and byte extraction keeps one octet."
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "Aeneas cannot join the signal name loop states when lazy boolean operators branch on the flags carried across iterations."
)]
#![allow(
    clippy::option_if_let_else,
    reason = "Aeneas emits axioms for Option::map_or and Option::map_or_else."
)]
#![allow(
    clippy::question_mark,
    reason = "The Try implementation for Option becomes axioms in Aeneas."
)]

//! SSH on the wire: the messages, with their parsers and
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

pub mod ident;
pub mod packet;
pub mod ssh;
#[path = "ssh/connection.rs"]
pub mod ssh_connection;
#[path = "ssh/transport/host.rs"]
pub mod ssh_host;
#[path = "ssh/transport.rs"]
pub mod ssh_transport;
