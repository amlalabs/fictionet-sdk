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

pub mod arp;
pub mod asn1;
pub mod dhcp;
#[path = "dns/framing.rs"]
pub mod dns_framing;
#[path = "dns/message.rs"]
pub mod dns_message;
#[path = "dns/options.rs"]
pub mod dns_options;
pub mod ethernet;
pub mod hpack;
pub mod http1;
pub mod http2;
pub mod http3;
pub mod huffman;
pub mod icmp;
pub mod ip;
pub mod keys;
pub mod modbus;
pub mod mptcp;
pub mod ndp;
pub mod prefix_int;
pub mod qpack;
pub mod quic;
pub mod ssh;
#[path = "ssh/connection.rs"]
pub mod ssh_connection;
#[path = "ssh/transport/host.rs"]
pub mod ssh_host;
#[path = "ssh/transport.rs"]
pub mod ssh_transport;
pub mod tcp;
pub mod tls;
pub mod udp;
pub mod x509;
