#![no_std]
#![forbid(unsafe_code)]
//! Sans-I/O TLS 1.3 endpoint components.
//!
//! Record processing uses caller-owned buffers and statically dispatched
//! cryptographic services. Positions returned by the parsers are relative
//! to the corresponding record or reassembly buffer.

// Keep error handling in the explicit match form translated by Aeneas.
#![allow(clippy::collapsible_if, clippy::question_mark)]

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
