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
    /// down, this host's. For an ICMP error, the reported datagram's: this
    /// host's is the source.
    pub addresses: Addresses,
    /// The protocol number (RFC 791 section 3.1, RFC 8200 section 3); for
    /// an ICMP error, the reported datagram's.
    pub protocol: u8,
    /// What the octets are: the transport's unit, or an ICMP error about
    /// one this host sent. A transport sends only units.
    pub kind: Kind,
}

/// What the octets IP hands a transport are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The transport's own unit: a segment, a datagram. (Not `Unit`, a
    /// name Lean's prelude holds.)
    Payload,
    /// An ICMP or `ICMPv6` error about a unit this host sent, for the
    /// transport that sent it (RFC 1122 sections 3.2.2 and 4.1.3.3, RFC
    /// 4443 section 2.4 (a)): the octets are the quoted unit, from its
    /// transport header on, as many as the message quotes.
    Error(Message),
}

/// An ICMP or `ICMPv6` error message, as a transport reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Destination Unreachable (RFC 792 type 3, RFC 4443 type 1), with its
    /// code; fragmentation needed is `TooBig`.
    Unreachable(u8),
    /// Fragmentation needed and DF set (RFC 792 type 3 code 4, with RFC
    /// 1191's Next-Hop MTU, zero when the router gave none), or Packet Too
    /// Big (RFC 4443 type 2): the MTU it reported.
    TooBig(u32),
    /// Time Exceeded (RFC 792 type 11, RFC 4443 type 3), with its code.
    TimeExceeded(u8),
    /// Parameter Problem (RFC 792 type 12, RFC 4443 type 4), with its code
    /// and pointer.
    Problem {
        /// The code.
        code: u8,
        /// The pointer.
        pointer: u32,
    },
    /// Source Quench (RFC 792 type 4), which every transport discards (RFC
    /// 6633 sections 3 and 5).
    Quench,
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
