#![no_std]
#![forbid(unsafe_code)]
//! Sans-I/O TLS 1.3 endpoint components.
//!
//! Record processing uses caller-owned buffers and statically dispatched
//! cryptographic services. Positions returned by the parsers are relative
//! to the corresponding record or reassembly buffer.

// Option question marks and mapping helpers translate to Aeneas axioms.
// Integer TryFrom conversions translate to Aeneas axioms.
// Lazy boolean operators before early returns duplicate the remaining translation.
// Let chains, the collapsed form of a nested `if let`, do not translate.
#![allow(
    clippy::question_mark,
    clippy::option_if_let_else,
    clippy::cast_possible_truncation,
    clippy::needless_bitwise_bool,
    clippy::collapsible_if
)]

extern crate alloc;

pub mod control;
pub mod delivery;
pub mod exporter;
pub mod handshake;
pub mod input;
pub mod read;
pub mod record;
pub mod send;
pub mod share;
pub mod tickets;
pub mod transport;
pub mod write;
