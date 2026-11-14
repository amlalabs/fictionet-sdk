//! Wire formats: message types, parsers, encoders and framers, with no
//! I/O.
//!
//! [`codec`] holds the pieces every module is built from: a `Wire` value
//! reads one message from a slice and writes it back, a `Decode` is a
//! framer, and a `Stream` drives one over unread input. Each protocol is a
//! module at the crate root. [`test_support`] is
//! what the tests of a codec are written with.
//!
//! Nothing here names a network, a service or the web: the crate depends
//! on the world core and the layer framework alone.

/// The allocator the tests measure with, and the cost harness over it.
#[cfg(test)]
#[allow(unsafe_code)]
#[path = "../../verification/resources/alloc.rs"]
mod alloc;
#[cfg(test)]
#[path = "../../verification/resources/cost.rs"]
mod cost;

pub mod codec;
pub mod test_support;

pub mod arp;
pub mod asn1;
pub mod dhcp;
pub mod dns;
pub mod ethernet;
pub mod hpack;
pub mod http1;
pub mod http2;
pub mod http3;
pub mod huffman;
pub mod ip;
pub mod keys;
pub mod modbus;
pub mod mptcp;
pub mod ndp;
pub mod prefix_int;
pub mod qpack;
pub mod quic;
pub mod ssh;
pub mod x509;
