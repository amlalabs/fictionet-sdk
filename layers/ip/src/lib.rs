#![no_std]
//! IP as one layer of Fictionet's fused stack: an IPv4 host (RFC 791, RFC
//! 1122 section 3) and an IPv6 node (RFC 8200, RFC 4291), with ICMP (RFC
//! 792, RFC 4443).
//!
//! A packet from the link is read where it lies: its header is checked and
//! the range of its payload goes up with the datagram's addresses and
//! protocol. ICMP's echo is answered here, and a transport's refusal is
//! answered with Destination Unreachable. A transport's unit goes down with
//! the header written in front of it, and the next hop for the link.

mod icmp;
mod v4;
mod v6;

pub use icmp::{Icmp, MESSAGE_MAX, Message, QUEUE};
pub use v4::{V4, header_ok4};
pub use v6::V6;

use fictionet_core::layer::{Arrival, Header, Layer, PairRefusal};
use fictionet_layer_boundary::{Addresses, Blank, Datagram, Frame, Hop, PortRefusal, Version};

/// The most addresses of each version an interface holds.
pub const ADDRESSES: usize = 4;

/// One IPv4 address of the interface, with its prefix length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cidr4 {
    /// The address.
    pub address: u32,
    /// The prefix length, at most 32.
    pub prefix: u8,
}

/// One IPv6 address of the interface, with its prefix length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cidr6 {
    /// The address.
    pub address: u128,
    /// The prefix length, at most 128.
    pub prefix: u8,
}

/// The interface's addresses, routes and limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// The IPv4 addresses, first `v4_len`.
    pub v4: [Cidr4; ADDRESSES],
    /// How many.
    pub v4_len: usize,
    /// The IPv6 addresses, first `v6_len`.
    pub v6: [Cidr6; ADDRESSES],
    /// How many.
    pub v6_len: usize,
    /// The IPv4 default gateway, or zero.
    pub gateway4: u32,
    /// The IPv6 default router, or zero.
    pub gateway6: u128,
    /// The TTL and hop limit of datagrams this host sends (RFC 1122
    /// section 3.2.1.7, RFC 8200 section 3).
    pub hop_limit: u8,
    /// The link's MTU, the largest datagram it carries.
    pub mtu: usize,
}

impl Config {
    /// No addresses, no routes, a hop limit of 64 and the MTU `mtu`.
    #[must_use]
    pub const fn new(mtu: usize) -> Self {
        Self {
            v4: [Cidr4 {
                address: 0,
                prefix: 0,
            }; ADDRESSES],
            v4_len: 0,
            v6: [Cidr6 {
                address: 0,
                prefix: 0,
            }; ADDRESSES],
            v6_len: 0,
            gateway4: 0,
            gateway6: 0,
            hop_limit: 64,
            mtu,
        }
    }
}

/// The mask of a prefix of `prefix` bits of 32.
#[must_use]
pub const fn mask4(prefix: u8) -> u32 {
    if prefix == 0 {
        0
    } else if prefix >= 32 {
        u32::MAX
    } else {
        u32::MAX << (32 - prefix)
    }
}

/// The mask of a prefix of `prefix` bits of 128.
#[must_use]
pub const fn mask6(prefix: u8) -> u128 {
    if prefix == 0 {
        0
    } else if prefix >= 128 {
        u128::MAX
    } else {
        u128::MAX << (128 - prefix)
    }
}

/// The IP layer: the configuration, the identification counter, the
/// ICMP messages owed, and the last IPv4 route looked up.
pub struct Ip {
    /// The configuration. A change to it is followed by `configured`.
    pub config: Config,
    /// The last IPv4 destination routed, and its next hop: most datagrams
    /// go where the last one went.
    pub last4: (u32, Option<Hop>),
    /// The next IPv4 Identification (RFC 6864).
    pub identification: u16,
    /// The ICMP messages owed.
    pub icmp: Icmp,
}

impl Ip {
    /// The layer on `config`.
    #[must_use]
    pub const fn new(config: Config) -> Self {
        Self {
            config,
            last4: (0, None),
            identification: 0,
            icmp: Icmp::new(),
        }
    }

    /// Forgets the routes looked up, after a change to the configuration.
    pub const fn configured(&mut self) {
        self.last4 = (0, None);
    }

    /// The IPv4 next hop for `destination`, from the last one looked up
    /// when it went to the same place.
    #[must_use]
    pub const fn route4(&self, destination: u32) -> Option<Hop> {
        let (last, hop) = self.last4;
        if (last == destination) & hop.is_some() {
            return hop;
        }
        self.next_hop4(destination)
    }

    /// The IPv4 next hop for `destination`: the destination when it is on
    /// the link of one of the interface's prefixes (or a broadcast or
    /// multicast), else the gateway; `None` without one.
    #[must_use]
    pub const fn next_hop4(&self, destination: u32) -> Option<Hop> {
        if destination == u32::MAX {
            return Some(Hop::Broadcast);
        }
        if destination >> 28 == 14 {
            return Some(Hop::Group4(destination));
        }
        let mut at = 0;
        while at < self.config.v4_len {
            let cidr = self.config.v4[at];
            let mask = mask4(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                if (destination | mask) == u32::MAX {
                    return Some(Hop::Broadcast);
                }
                return Some(Hop::V4(destination));
            }
            at += 1;
        }
        if self.config.gateway4 == 0 {
            return None;
        }
        Some(Hop::V4(self.config.gateway4))
    }

    /// The IPv6 next hop for `destination`: the destination when it is
    /// link-local, multicast or on one of the interface's prefixes, else
    /// the default router; `None` without one (RFC 4861 section 5.2).
    #[must_use]
    pub const fn next_hop6(&self, destination: u128) -> Option<Hop> {
        if destination >> 120 == 0xff {
            return Some(Hop::Group6(destination));
        }
        if destination >> 118 == 0x3fa {
            return Some(Hop::V6(destination));
        }
        let mut at = 0;
        while at < self.config.v6_len {
            let cidr = self.config.v6[at];
            let mask = mask6(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                return Some(Hop::V6(destination));
            }
            at += 1;
        }
        if self.config.gateway6 == 0 {
            return None;
        }
        Some(Hop::V6(self.config.gateway6))
    }

    /// Whether `address` is one of the interface's IPv6 addresses: an
    /// address assigned to it. A tentative address is not, and is not used
    /// as a source until its test ends (RFC 4862 section 5.4: "A tentative
    /// address is not considered "assigned to an interface" in the
    /// traditional sense").
    #[must_use]
    pub const fn holds6(&self, address: u128) -> bool {
        let mut at = 0;
        while at < self.config.v6_len {
            if self.config.v6[at].address == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The IPv6 header from `source` to `destination`: none from an address
    /// the interface does not hold, or without a next hop.
    #[must_use]
    #[inline(never)]
    pub const fn header6(&self, source: u128, destination: u128) -> Option<Header<Hop>> {
        if !self.holds6(source) {
            return None;
        }
        match self.next_hop6(destination) {
            Some(hop) => Some(Header {
                len: v6::HEADER,
                requested: hop,
                least: 0,
            }),
            None => None,
        }
    }

    /// The header for a transport's unit sent with `datagram`; for IPv6,
    /// only from one of the interface's addresses.
    #[must_use]
    #[inline]
    pub const fn header_for(&self, datagram: &Datagram) -> Option<Header<Hop>> {
        match datagram.addresses {
            Addresses::V4 { destination, .. } => match self.route4(destination) {
                Some(hop) => Some(Header {
                    len: v4::HEADER,
                    requested: hop,
                    least: 0,
                }),
                None => None,
            },
            Addresses::V6 {
                source,
                destination,
            } => self.header6(source, destination),
        }
    }
}

/// IP as a layer between the link and the transports.
impl Layer for Ip {
    type Below = Frame;
    type Above = Datagram;
    type Request = Datagram;
    type Requested = Hop;
    type Refusal = Blank;
    type UpperRefusal = PairRefusal<PortRefusal>;

    #[inline]
    fn arrive(&mut self, now: u64, below: &Frame, octets: &[u8]) -> Arrival<Datagram, Blank> {
        match below.version {
            Version::V4 => v4::arrive(self, now, *below, octets),
            Version::V6 => v6::arrive(self, now, *below, octets),
        }
    }

    fn refused(&mut self, now: u64, below: &Frame, octets: &[u8], why: PairRefusal<PortRefusal>) {
        match below.version {
            Version::V4 => v4::refused(self, now, *below, octets, why),
            Version::V6 => v6::refused(self, now, *below, octets, why),
        }
    }

    #[inline]
    fn header(&self, request: &Datagram) -> Option<Header<Hop>> {
        self.header_for(request)
    }

    fn want(&mut self, _now: u64, _request: &Datagram) {}

    #[inline]
    fn prepare(&mut self, _now: u64) -> Option<Header<Hop>> {
        self.icmp.front()
    }

    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        self.icmp.pop_into(out);
    }

    #[inline]
    fn wrap(&mut self, _now: u64, request: &Datagram, out: &mut [u8]) {
        match request.addresses {
            Addresses::V4 {
                source,
                destination,
            } => {
                if self.last4.0 != destination {
                    self.last4 = (destination, self.next_hop4(destination));
                }
                let id = self.identification;
                self.identification = id.wrapping_add(1);
                let ttl = self.config.hop_limit;
                v4::write_header(out, request.protocol, ttl, id, source, destination);
            }
            Addresses::V6 {
                source,
                destination,
            } => {
                let hops = self.config.hop_limit;
                v6::write_header(out, request.protocol, hops, source, destination);
            }
        }
    }

    #[inline]
    fn wake(&self) -> u64 {
        if self.icmp.len > 0 { 0 } else { u64::MAX }
    }
}
