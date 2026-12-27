#![no_std]

//! The SSH server engine: the transport (RFC 4253), user authentication
//! (RFC 4252) and connection (RFC 4254) layers of one connection, above a
//! packet adapter, with no I/O.
//!
//! The engine is the spec `SshSpec` (in `verification/`) written in Rust:
//! its state is `SshSpec.State`, one `step` takes one `SshSpec.Input`, and
//! each spec function has one Rust function of the same shape. Cryptography,
//! the codec's measurements and local policy are the caller's (`World`,
//! `Accounts`), as they are the spec `Config`'s services.
//!
//! Performance: every queue is allocated at setup with the size the spec
//! bounds it to, and nothing in a data step allocates. Message bytes are
//! owned ranges `B` of the adapter's buffers, moved from input to output
//! without copying. There is no dynamic dispatch.

extern crate alloc;

#[cfg(test)]
extern crate std;

mod auth;
mod connection;
mod engine;
mod names;
mod ring;
mod step;
mod types;
mod world;

pub use engine::{
    Arrival, Authentication, Channel, Exchange, ExtInfo, Inbound, Opening, PendingGlobal,
    PendingRequest, Segment, Settings, Spare, Ssh, Strict,
};
pub use ring::{Ordered, Ring, Slab};
pub use step::{Input, Observation, preamble_ok, reason_sendable};
pub use types::{
    AuthMethod, AuthRequest, ChanReq, ChanType, Dimension, GlobalReq, Ident, KexInit, Method,
    Methods, Msg, Negotiated, Notice, Packet, TerminalMode, TransportOutput, number,
};
pub use world::{Accounts, Bytes, Field, Forward, Group, HashAlg, Kex, World};

#[cfg(test)]
mod tests;
