#![no_std]
//! The host IP engine: IPv4 and IPv6 between the link and the transports
//! (RFC 791, RFC 1122 3, RFC 8200, RFC 1191, RFC 8201, RFC 6864), with the
//! ICMP errors IP itself sends and reads (RFC 792, RFC 4443). No I/O.
//!
//! Its sides are the shared interfaces: packets with link facts below
//! (`fictionet-interface-packets`: [`Incoming`] up from the link,
//! [`Downward`] down to it) and datagrams with network facts above
//! (`fictionet-interface-datagrams`: [`Upward`] items, each naming the
//! protocol it is for, so a demux takes it there, and [`Request`]s, each
//! stamped by the demux with the number of the protocol that sent it).
//! Echo and Timestamp are answered by the host's ICMP part, a machine of its
//! own above IP.
//!
//! Memory: packets come from the network's one packet pool ([`Packets`],
//! given when the engine is built), and the engine moves them by handle; a
//! received datagram stays in the packet it came in, and a sent payload
//! stays in the packet the transport gave. Every table is memory the caller
//! gives once ([`Memory`], [`Tables`]); the engine allocates nothing and its
//! type names no size. Reassemblies, routes and paths are found through hash
//! indexes, so a packet costs the same however many there are.
//!
//! [`Packets`]: fictionet_core::pool::Packets

// The shapes these lints ask for translate to axioms or copied code in
// Aeneas (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::implicit_saturating_sub,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::question_mark,
    clippy::redundant_pattern_matching
)]

#[cfg(test)]
extern crate std;

mod addresses;
mod config;
mod engine;
mod errors;
mod ids;
mod layer;
mod options4;
mod paths;
mod reassembly;
mod reassembly6;
mod receive;
mod receive6;
mod send;
mod send6;
mod table;
mod walk6;
mod wire;

pub use addresses::{Addresses, Own, Standing};
pub use config::{ADDRESSES, Config, List, Local4, Prefix6, Set256, valid};
pub use engine::{
    Delivery, Downward, Errored, Fragment, Held, Ids, Incoming, Ip, Key, Memory, PathMtu,
    Reassembly, Request, Route, Send, Sent, Tables, Upward, Zero,
};
pub use table::{END, Row};

#[cfg(test)]
mod tests;
