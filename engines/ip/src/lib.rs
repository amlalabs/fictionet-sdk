#![no_std]
//! The host IP engine: IPv4 and IPv6 receive and send, ICMP and ICMPv6,
//! routing and Path MTU state (RFC 791, RFC 1122 3, RFC 8200, RFC 792,
//! RFC 4443, RFC 1191, RFC 8201), written from
//! `engines/ip/verification/IpEngineSpec.lean`. No I/O and no allocation
//! after construction: packets come in as owned buffers `B`, and every
//! datagram, frame and report the engine hands out names its octets by a
//! range of a buffer it was given (`Held`), so payloads are never copied.
//!
//! The state is fixed by the types: `Q` items in each queue, `S`
//! reassemblies, `F` fragments per reassembly and `H` entries in each
//! history (sent packets, identifications, paths, routes, failed gateways).

// The shapes these lints ask for translate to axioms or copied code in
// Aeneas (crm/ideas/aeneas-rust-guide.md): `?` and `map` on an `Option`,
// `unwrap_or`, `unwrap_or_default`, `saturating_sub`, `contains` on a range and
// `is_multiple_of` are standard-library calls Aeneas's library lacks, and a
// collapsed `if` becomes a `&&` or a let chain, a join Charon copies the rest
// of the function into. The scratch buffer stays a `Vec` because the
// translation models `Vec` indexing, not its slice coercion.
#![allow(
    clippy::collapsible_if,
    clippy::implicit_saturating_sub,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::ptr_arg,
    clippy::question_mark
)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod buffer;
mod config;
mod engine;
mod layer;
mod options;
mod pmtu;
mod reassembly;
mod reassembly6;
mod receive;
mod receive6;
mod send;
mod send6;
mod types;
mod wake;
mod walk6;
mod wire;

pub use buffer::Buffer;
pub use config::{ADDRESSES, Config, List, Local4, Prefix6, Set256, valid};
pub use engine::{
    Control, Delivery, Fragment, Frame, Handle, IcmpOut, IcmpOutgoing, Ip, Key, LinkFailure,
    Message, Output, PathMtu, PathNotice, Reassembly, Recent, Report, Route, Send, Sent,
    TransportError, Zero,
};
pub use layer::{IpLayer, Link, Request};
pub use types::{Address, Chain, END, Held, LinkCast, Links, Rows};

#[cfg(test)]
mod tests;
