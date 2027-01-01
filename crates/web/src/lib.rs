//! HTTP/1.1 clients and servers over Fictionet TCP. The caller drives the network.
#![no_std]

extern crate alloc;
pub use fictionet_interface_http::*;
mod channel;
mod client;
mod connection;
mod head;
mod server;
mod writer;
#[cfg(feature = "rustls")]
pub use channel::Https;
pub use client::{Client, Id, Progress, Response};
pub use server::{Ready, Server, Turn};

const MAX_METHOD: usize = 32;
const MAX_TARGET: usize = 4096;
const MAX_HEADER: usize = 8192;
const MAX_LINE: usize = 4096;
const MAX_FIELDS: usize = 128;
const PIECE: usize = 8192;

/// Connection limits. Time is measured in microseconds.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Simultaneous server connections.
    pub connections: core::num::NonZeroUsize,
    /// Unix seconds at tick zero, if the program supplies civil time.
    pub unix_epoch: Option<i64>,
    /// Maximum decoded content length in either direction.
    pub max_body: u64,
    /// Time without activity before an idle connection closes.
    pub idle_timeout: Option<u64>,
    /// Client wait for a Continue response.
    pub continue_wait: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            connections: core::num::NonZeroUsize::new(16).unwrap(),
            unix_epoch: None,
            max_body: 1 << 30,
            idle_timeout: Some(60_000_000),
            continue_wait: 1_000_000,
        }
    }
}

/// The reason a call failed or a connection ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Wait for capacity before retrying.
    Busy,
    /// Invalid local input.
    Invalid,
    /// A configured limit was exceeded.
    Limit,
    /// Connection no longer usable.
    Closed,
    /// TCP or the listener failed.
    Transport,
    /// Invalid message or sequence.
    Protocol,
    /// A producer or consumer broke its length contract.
    Body,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "HTTP {self:?}")
    }
}
impl core::error::Error for Error {}
