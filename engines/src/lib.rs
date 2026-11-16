#![no_std]
//! Fictionet's protocol engines. Each engine is a state machine (`SM`) that
//! holds its bytes in `Piece`s, calls the proved parsers in
//! `fictionet-protocols`, and keeps its own policy: limits, its table of
//! children, and the order they run in. A world wires engines together.

extern crate alloc;

pub(crate) mod shape;

pub mod dns;
#[path = "dns/wire.rs"]
mod dns_wire;
pub mod http1;
pub mod http2;
pub mod http3;
pub mod ip;
pub mod modbus;
pub mod net;
#[path = "quic-conn.rs"]
pub mod quic_conn;
#[path = "quic-endpoint.rs"]
pub mod quic_endpoint;
#[path = "quic-streams.rs"]
pub mod quic_streams;
pub mod ssh;
pub mod tcp;
pub mod tls;
pub mod udp;
