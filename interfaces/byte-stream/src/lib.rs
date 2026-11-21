#![no_std]

//! A byte stream: one connection, between a provider (one TCP connection,
//! TLS, one QUIC stream) and a user (HTTP/1, HTTP/2, TLS, SSH, Modbus, DNS
//! over TCP).
//!
//! Down: write a span, finish writing, close, abort ([`Command`]). Up: data,
//! ended (normal or truncated), read failed, write failed, failed, write
//! finished, closed ([`Event`]). The Lean is `ByteStream.Service`
//! (`core/verification/byte-stream-spec/ByteStream/Service.lean`), the only
//! interface with laws of its own. It cites RFC 9293 2.2 and 3.6, RFC 8446
//! 6.1, and RFC 9000 3.1, 3.2 and 4.5.
//!
//! The types are defined in core, in `fictionet_core::byte_stream::service`,
//! and this crate is where the stack names them. They stay in core because
//! core's pipe (`fictionet_core::byte_stream::pipe`) is written against them
//! and proved there, and this crate depends on core for [`Octets`], so core
//! cannot depend on it.

pub use fictionet_core::byte_stream::service::{
    Command, Control, Event, Failure, Octets, ReceiveEnd, SHORT, Short,
};
