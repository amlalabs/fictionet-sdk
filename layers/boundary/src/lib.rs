#![no_std]
//! What the layers of the fused stack say to each other with the octets
//! they pass: between the link and IP ([`Frame`], [`Hop`]) and between IP
//! and a transport ([`Datagram`]). Each layer names only these records,
//! never another layer.

use fictionet_core::layer::Number;

/// The two addresses of a datagram: its source and its destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Addresses {
    /// IPv4.
    V4 {
        /// The source address.
        source: u32,
        /// The destination address.
        destination: u32,
    },
    /// IPv6.
    V6 {
        /// The source address.
        source: u128,
        /// The destination address.
        destination: u128,
    },
}

impl Addresses {
    /// The same two addresses the other way round: the addresses of a
    /// reply.
    #[must_use]
    pub const fn reversed(&self) -> Self {
        match *self {
            Self::V4 {
                source,
                destination,
            } => Self::V4 {
                source: destination,
                destination: source,
            },
            Self::V6 {
                source,
                destination,
            } => Self::V6 {
                source: destination,
                destination: source,
            },
        }
    }
}

/// A transport's unit and IP's datagram that carries it: the addresses
/// and the protocol number. IP hands one up with each payload, and a
/// transport hands one down with each unit it sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Datagram {
    /// The addresses: on the way up, the peer's is the source; on the way
    /// down, this host's.
    pub addresses: Addresses,
    /// The protocol number (RFC 791 section 3.1, RFC 8200 section 3).
    pub protocol: u8,
}

impl Number for Datagram {
    fn number(&self) -> u32 {
        u32::from(self.protocol)
    }
}

/// The IP versions a link carries (RFC 894, RFC 2464).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    /// IPv4.
    V4,
    /// IPv6.
    V6,
}

/// How a frame was addressed at the link (RFC 1122 section 3.3.6, RFC
/// 1812 section 3.2): to this host alone, to a group, or to every host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cast {
    /// To this host alone.
    Unicast,
    /// To a multicast group.
    Multicast,
    /// To every host on the link.
    Broadcast,
}

/// What the link says of a packet it hands IP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The version its type field named.
    pub version: Version,
    /// How the frame was addressed.
    pub cast: Cast,
}

/// The node IP sends a packet to on the link: the next hop's address
/// (RFC 1122 section 3.3.1), or every node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hop {
    /// An IPv4 neighbour.
    V4(u32),
    /// An IPv6 neighbour.
    V6(u128),
    /// Every IPv4 node on the link (the limited broadcast).
    Broadcast,
    /// An IPv4 multicast group.
    Group4(u32),
    /// An IPv6 multicast group.
    Group6(u128),
}

/// Why a transport refused a datagram: it has no endpoint on the
/// destination port (RFC 1122 section 4.1.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PortRefusal {
    /// No endpoint.
    Unreachable,
}

/// Nothing said: what a layer that says nothing of an item, or refuses
/// nothing, passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blank {
    /// The one value.
    Empty,
}

/// No request: the request type of a layer that no layer above sends
/// through, a transport whose units come from its sockets. It has no
/// value, so no layer above can ask for a header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoRequest {}

/// The rows of a layer that keeps one row per endpoint (a transport's
/// sockets), wherever the caller keeps them: a place that holds no row of
/// this kind answers `None`.
pub trait Rows<T> {
    /// How many places.
    fn count(&self) -> usize;
    /// The row at `at`.
    fn row(&self, at: usize) -> Option<&T>;
    /// The row at `at`, to change.
    fn row_mut(&mut self, at: usize) -> Option<&mut T>;
}

impl<T, S: AsRef<[T]> + AsMut<[T]>> Rows<T> for S {
    fn count(&self) -> usize {
        self.as_ref().len()
    }
    fn row(&self, at: usize) -> Option<&T> {
        self.as_ref().get(at)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut T> {
        self.as_mut().get_mut(at)
    }
}
