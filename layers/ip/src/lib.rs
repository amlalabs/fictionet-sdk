#![no_std]
//! IP as one layer of Fictionet's fused stack: an IPv4 host (RFC 791, RFC
//! 1122 section 3) and an IPv6 node (RFC 8200, RFC 4291), with ICMP (RFC
//! 792, RFC 4443).
//!
//! A packet from the link is read where it lies: its header is checked and
//! the range of its payload goes up with the datagram's addresses and
//! protocol. A fragment is copied into the reassembly memory the caller
//! hands in (RFC 791 section 3.2, RFC 815, RFC 8200 section 4.5), and the
//! datagram it completes goes up from there ([`Arrival::Held`]). ICMP's
//! echo is answered here; an ICMP error goes up to the transport whose
//! datagram it quotes; a transport's refusal is answered with Destination
//! Unreachable, an option the node must not skip with Parameter Problem,
//! and a reassembly that times out with Time Exceeded, every error under a
//! rate limit. A transport's unit goes down with the header written in
//! front of it, and the next hop for the link.

mod icmp;
mod reasm;
mod v4;
mod v6;

pub use icmp::{BURST, Icmp, Limit, MESSAGE_MAX, Message, PER_SECOND, QUEUE};
pub use reasm::{DATA_MAX, HEAD, Key, Phase, Reasm, SLOTS, Slot, reassembly_bytes, slot_bytes};
pub use v4::{V4, header_ok4};
pub use v6::{Problem, V6, Walked, walk};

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
    /// The IPv4 reassembly timeout, in milliseconds: a fixed value (RFC
    /// 1122 section 3.3.2: "There MUST be a reassembly timeout. The
    /// reassembly timeout value SHOULD be a fixed value ... It is
    /// recommended that the value lie between 60 seconds and 120
    /// seconds"). IPv6's is RFC 8200 section 4.5's sixty seconds.
    pub reassembly_timeout_ms: u64,
}

impl Config {
    /// No addresses, no routes, a hop limit of 64, the MTU `mtu` and a
    /// reassembly timeout of sixty seconds.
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
            reassembly_timeout_ms: 60_000,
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

/// The host's IP state apart from reassembly: the configuration, the
/// identification counter, the ICMP messages owed, the error rate limit,
/// and the last IPv4 route looked up.
pub struct Host {
    /// The configuration. A change to it is followed by `configured`.
    pub config: Config,
    /// The last IPv4 destination routed, and its next hop: most datagrams
    /// go where the last one went.
    pub last4: (u32, Option<Hop>),
    /// The next IPv4 Identification (RFC 6864).
    pub identification: u16,
    /// The ICMP messages owed.
    pub icmp: Icmp,
    /// The limit on the rate of ICMP errors sent.
    pub limit: Limit,
}

impl Host {
    /// The host on `config`.
    #[must_use]
    pub const fn new(config: Config) -> Self {
        Self {
            config,
            last4: (0, None),
            identification: 0,
            icmp: Icmp::new(),
            limit: Limit::new(),
        }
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

    /// The header for a transport's unit sent with `datagram`.
    #[must_use]
    pub const fn header_for(&self, datagram: &Datagram) -> Option<Header<Hop>> {
        match datagram.addresses {
            Addresses::V4 { destination, .. } => match self.route4(destination) {
                Some(hop) => Some(Header {
                    len: v4::HEADER,
                    requested: hop,
                }),
                None => None,
            },
            Addresses::V6 { destination, .. } => match self.next_hop6(destination) {
                Some(hop) => Some(Header {
                    len: v6::HEADER,
                    requested: hop,
                }),
                None => None,
            },
        }
    }
}

/// The IP layer: the host's state, and the datagrams in reassembly in the
/// memory `B` the caller hands in ([`reassembly_bytes`] says how much).
pub struct Ip<B> {
    /// The host's state.
    pub host: Host,
    /// The datagrams in reassembly.
    pub reasm: Reasm<B>,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Ip<B> {
    /// The layer on `config`, reassembling into `memory`.
    #[must_use]
    pub fn new(config: Config, memory: B) -> Self {
        Self {
            host: Host::new(config),
            reasm: Reasm::new(memory),
        }
    }

    /// Forgets the routes looked up, after a change to the configuration.
    pub const fn configured(&mut self) {
        self.host.last4 = (0, None);
    }

    /// Ends every reassembly whose deadline has come by `now` (RFC 1122
    /// section 3.3.2, RFC 8200 section 4.5), owing Time Exceeded for those
    /// whose first fragment came.
    #[cold]
    #[inline(never)]
    pub fn expire(&mut self, now: u64) {
        let mut at = 0;
        while at < SLOTS {
            if self.reasm.expired(at, now) {
                let slot = self.reasm.slots[at];
                if matches!(slot.phase, Phase::Gathering) & (slot.head > 0) {
                    match slot.key.version {
                        Version::V4 => v4::timed_out(&mut self.host, &self.reasm, at, now),
                        Version::V6 => v6::timed_out(&mut self.host, &self.reasm, at, now),
                    }
                }
                self.reasm.free(at);
            }
            at += 1;
        }
    }
}

/// IP as a layer between the link and the transports.
impl<B: AsRef<[u8]> + AsMut<[u8]>> Layer for Ip<B> {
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
            Version::V4 => v4::refused(&mut self.host, now, below.cast, octets, why),
            Version::V6 => v6::refused(&mut self.host, now, below.cast, octets, why),
        }
    }

    fn held(&self) -> &[u8] {
        self.reasm.held()
    }

    fn refused_held(&mut self, now: u64, why: PairRefusal<PortRefusal>) {
        let at = self.reasm.holding;
        if at >= SLOTS {
            return;
        }
        let slot = self.reasm.slots[at];
        let unit = self.reasm.unit(at);
        match slot.key.version {
            Version::V4 => v4::refused(&mut self.host, now, slot.cast, unit, why),
            Version::V6 => v6::refused(&mut self.host, now, slot.cast, unit, why),
        }
    }

    fn release(&mut self) {
        self.reasm.release();
    }

    #[inline]
    fn header(&self, request: &Datagram) -> Option<Header<Hop>> {
        self.host.header_for(request)
    }

    fn want(&mut self, _now: u64, _request: &Datagram) {}

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Hop>> {
        if self.reasm.wake() <= now {
            self.expire(now);
        }
        self.host.icmp.front()
    }

    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        self.host.icmp.pop_into(out);
    }

    #[inline]
    fn wrap(&mut self, _now: u64, request: &Datagram, out: &mut [u8]) {
        let host = &mut self.host;
        match request.addresses {
            Addresses::V4 {
                source,
                destination,
            } => {
                if host.last4.0 != destination {
                    host.last4 = (destination, host.next_hop4(destination));
                }
                let id = host.identification;
                host.identification = id.wrapping_add(1);
                let ttl = host.config.hop_limit;
                v4::write_header(out, request.protocol, ttl, id, source, destination);
            }
            Addresses::V6 {
                source,
                destination,
            } => {
                let hops = host.config.hop_limit;
                v6::write_header(out, request.protocol, hops, source, destination);
            }
        }
    }

    #[inline]
    fn wake(&self) -> u64 {
        if self.host.icmp.len > 0 {
            return 0;
        }
        self.reasm.wake()
    }
}
