#![no_std]
#![allow(
    clippy::inline_always,
    reason = "the fused pass is the design: the datagram path inlines into the stack's one call"
)]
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
mod memory;
mod reasm;
mod v4;
mod v6;

pub use icmp::{BURST, Icmp, Limit, MESSAGE_MAX, Message, NO_MESSAGE, PER_SECOND, QUEUE};
pub use memory::{Arenas, Layout, Limits, Memory, layout};
pub use reasm::{
    DATA_MAX, FREE, HEAD, Key, Phase, Reasm, SLOTS, Slot, Version, reassembly_bytes, slot_bytes,
};
pub use v4::{HEADER as HEADER4, V4, header_ok4};
pub use v6::{HEADER as HEADER6, Problem, V6, Walked, walk};

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, PairRefusal, Takes};
use fictionet_interface_datagrams::{Datagram, Errored, IpSend, PortUnreachable, Up, Upward};
use fictionet_interface_packets::{Frame, IpInput, LinkCast, Taken};

/// What IP hands its transports: a datagram or an ICMP error for one.
///
/// What IP hands up: a datagram for a transport in the packet it came in
/// (its octets in the frame, or in IP's reassembly memory for a datagram
/// that came in fragments), or an ICMP error for the transport of the
/// datagram it quotes, its octets in its packet.
pub type Above<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;

/// A refusal from the transports: no transport takes the protocol (the
/// record handed back), or the transport has no port for the datagram.
pub type Refusal<'a> = PairRefusal<Above<'a>, PortUnreachable<Datagram<&'a [u8]>>>;

/// Which Destination Unreachable answers a refused datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// No transport takes its protocol: protocol unreachable.
    Protocol,
    /// The transport has no port for it: port unreachable.
    Port,
}

/// The datagram a refusal hands back, and which unreachable answers it;
/// `None` for an ICMP error no transport takes (no error answers an error,
/// RFC 1122 section 3.2.2).
#[allow(
    clippy::needless_pass_by_value,
    reason = "records cross by value: Aeneas reads no field through a reference that holds a borrow"
)]
const fn refusal_of(why: Refusal<'_>) -> Option<(Datagram<&[u8]>, Refused)> {
    match why {
        PairRefusal::Neither(Up::Upward(Upward::Transport { d, .. })) => {
            Some((d, Refused::Protocol))
        }
        PairRefusal::Refused(PortUnreachable { datagram }) => Some((datagram, Refused::Port)),
        PairRefusal::Neither(_) => None,
    }
}

/// A transport's SEND, its payload written in place behind the header.
pub type Send = IpSend<(), ()>;

/// How many addresses of each version an interface holds by default
/// (`Limits::addresses4`, `Limits::addresses6`).
pub const ADDRESSES: usize = 4;

/// An empty IPv4 address place.
pub const NO_CIDR4: Cidr4 = Cidr4 {
    address: 0,
    prefix: 0,
};

/// An empty IPv6 address place.
pub const NO_CIDR6: Cidr6 = Cidr6 {
    address: 0,
    prefix: 0,
};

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

/// The interface's routes and settings; its addresses are in the
/// layer's address arenas ([`Host::v4`], [`Host::v6`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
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
/// addresses, the identification counter, the ICMP messages owed, the
/// error rate limit, and the last IPv4 route looked up.
pub struct Host<M: Memory> {
    /// The configuration. A change to it is followed by `configured`.
    pub config: Config,
    /// The IPv4 addresses, first `v4_len`. A change to them is followed by
    /// `configured`.
    pub v4: M::Addresses4,
    /// How many.
    pub v4_len: usize,
    /// The IPv6 addresses, first `v6_len`.
    pub v6: M::Addresses6,
    /// How many.
    pub v6_len: usize,
    /// The last IPv4 destination routed, and its next hop: most datagrams
    /// go where the last one went.
    pub last4: (u32, Option<u32>),
    /// The last IPv6 `(source, destination)` pair routed, and its next hop.
    pub last6: (u128, u128, Option<u128>),
    /// The next IPv4 Identification (RFC 6864).
    pub identification: u16,
    /// The limit on the rate of ICMP errors sent. (Before `icmp`: in the
    /// Lean translation a field named like the module would shadow the
    /// module in the fields after it.)
    pub limit: Limit,
    /// The ICMP messages owed.
    pub icmp: Icmp<M>,
}

impl<M: Memory> Host<M> {
    /// The host on `config`, with no addresses, in the address arenas
    /// `v4` and `v6`, owing the ICMP messages of `owed`. (The ICMP queue is
    /// not named `icmp` here: in the Lean translation a parameter named
    /// like a module hides the module.)
    #[must_use]
    pub fn new(config: Config, v4: M::Addresses4, v6: M::Addresses6, owed: Icmp<M>) -> Self {
        let mut host = Self {
            config,
            v4,
            v4_len: 0,
            v6,
            v6_len: 0,
            last4: (0, None),
            last6: (0, 0, None),
            identification: 0,
            limit: Limit::new(),
            icmp: owed,
        };
        host.v4.as_mut().fill(NO_CIDR4);
        host.v6.as_mut().fill(NO_CIDR6);
        host
    }

    /// The IPv4 addresses held.
    #[must_use]
    pub fn addresses4(&self) -> &[Cidr4] {
        &self.v4.as_ref()[..self.v4_len]
    }

    /// The IPv6 addresses held.
    #[must_use]
    pub fn addresses6(&self) -> &[Cidr6] {
        &self.v6.as_ref()[..self.v6_len]
    }

    /// Adds `cidr` to the IPv4 addresses; answers whether its arena had
    /// room.
    pub fn add4(&mut self, cidr: Cidr4) -> bool {
        let places = self.v4.as_mut();
        if self.v4_len >= places.len() {
            return false;
        }
        places[self.v4_len] = cidr;
        self.v4_len += 1;
        true
    }

    /// Adds `cidr` to the IPv6 addresses; answers whether its arena had
    /// room.
    pub fn add6(&mut self, cidr: Cidr6) -> bool {
        let places = self.v6.as_mut();
        if self.v6_len >= places.len() {
            return false;
        }
        places[self.v6_len] = cidr;
        self.v6_len += 1;
        true
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, from
    /// the last one looked up when it went to the same place.
    #[inline]
    #[must_use]
    pub fn route4_v4(&self, destination: u32) -> Option<u32> {
        if let Some(hop) = self.last4.1
            && self.last4.0 == destination
        {
            return Some(hop);
        }
        self.next_hop4_v4(destination)
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address: the
    /// destination when it is on the link of one of the interface's
    /// prefixes (or a broadcast or multicast), else the gateway; `None`
    /// without one.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_v4(&self, destination: u32) -> Option<u32> {
        if destination == u32::MAX {
            return Some(u32::MAX);
        }
        if destination >> 28 == 14 {
            return Some(destination);
        }
        let addresses = self.v4.as_ref();
        let mut at = 0;
        while at < self.v4_len {
            let cidr = addresses[at];
            let mask = mask4(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                if (destination | mask) == u32::MAX {
                    return Some(u32::MAX);
                }
                return Some(destination);
            }
            at += 1;
        }
        if self.config.gateway4 == 0 {
            return None;
        }
        Some(self.config.gateway4)
    }

    /// The IPv4 next hop for `destination`, from the last one looked up
    /// when it went to the same place.
    #[must_use]
    pub fn route4(&self, destination: u32) -> Option<Address> {
        match self.route4_v4(destination) {
            Some(hop) => Some(Address::v4(hop)),
            None => None,
        }
    }

    /// The IPv4 next hop for `destination`: the destination when it is on
    /// the link of one of the interface's prefixes (or a broadcast or
    /// multicast), else the gateway; `None` without one.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4(&self, destination: u32) -> Option<Address> {
        match self.next_hop4_v4(destination) {
            Some(hop) => Some(Address::v4(hop)),
            None => None,
        }
    }

    /// The IPv6 next hop for `destination`: the destination when it is
    /// link-local, multicast or on one of the interface's prefixes, else
    /// the default router; `None` without one (RFC 4861 section 5.2).
    #[must_use]
    #[inline(never)]
    pub fn next_hop6(&self, destination: u128) -> Option<Address> {
        if destination >> 120 == 0xff {
            return Some(Address::v6(destination));
        }
        if destination >> 118 == 0x3fa {
            return Some(Address::v6(destination));
        }
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            let cidr = addresses[at];
            let mask = mask6(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                return Some(Address::v6(destination));
            }
            at += 1;
        }
        if self.config.gateway6 == 0 {
            return None;
        }
        Some(Address::v6(self.config.gateway6))
    }

    /// Whether `address` is one of the interface's IPv6 addresses: an
    /// address assigned to it. A tentative address is not, and is not used
    /// as a source until its test ends (RFC 4862 section 5.4: "A tentative
    /// address is not considered "assigned to an interface" in the
    /// traditional sense").
    #[must_use]
    pub fn holds6(&self, address: u128) -> bool {
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            if addresses[at].address == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The IPv6 next hop for a datagram from `source` to `destination`, as a
    /// raw IPv6 address, from the last one looked up when it went between
    /// the same addresses.
    #[inline]
    #[must_use]
    pub fn route6_v6(&self, source: u128, destination: u128) -> Option<u128> {
        if let Some(hop) = self.last6.2
            && (self.last6.0 == source) & (self.last6.1 == destination)
        {
            return Some(hop);
        }
        self.next_hop6_v6(source, destination)
    }

    /// The IPv6 next hop for a datagram from `source` to `destination`, as a
    /// raw IPv6 address: none from an address the interface does not hold.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop6_v6(&self, source: u128, destination: u128) -> Option<u128> {
        if !self.holds6(source) {
            return None;
        }
        match self.next_hop6(destination) {
            Some(Address::V6(bytes)) => Some(u128::from_be_bytes(bytes)),
            _ => None,
        }
    }

    /// The IPv6 next hop for a datagram from `source` to `destination`:
    /// none from an address the interface does not hold.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn hop6(&self, source: &Address, destination: u128) -> Option<Address> {
        let Address::V6(s) = *source else {
            return None;
        };
        if !self.holds6(u128::from_be_bytes(s)) {
            return None;
        }
        self.next_hop6(destination)
    }

    /// The header for a transport's unit sent with `send`: its length and
    /// the next hop the link takes it to, with its TOS (RFC 1122 2.4).
    #[inline]
    #[must_use]
    pub fn header_for(&self, send: &Send) -> Option<Header<Frame<()>>> {
        match send.destination {
            Address::V4(d) => match self.route4_v4(u32::from_be_bytes(d)) {
                Some(hop) => Some(Header {
                    len: v4::HEADER,
                    requested: Frame {
                        next_hop: Address::v4(hop),
                        bytes: (),
                        tos: send.tos,
                    },
                    least: 0,
                }),
                None => None,
            },
            Address::V6(d) => {
                let Address::V6(s) = send.source else {
                    return None;
                };
                match self.route6_v6(u128::from_be_bytes(s), u128::from_be_bytes(d)) {
                    Some(hop) => Some(Header {
                        len: v6::HEADER,
                        requested: Frame {
                            next_hop: Address::v6(hop),
                            bytes: (),
                            tos: send.tos,
                        },
                        least: 0,
                    }),
                    None => None,
                }
            }
        }
    }
}

/// The IP layer: the host's state, and the datagrams in reassembly, in
/// the arenas `M` names.
pub struct Ip<M: Memory> {
    /// The host's state.
    pub host: Host<M>,
    /// The datagrams in reassembly.
    pub reasm: Reasm<M>,
}

impl<M: Memory> Ip<M> {
    /// The layer on `config` for `limits`, on the arenas `arenas`; `None`
    /// when an arena is smaller than `layout(limits)` says.
    #[must_use]
    pub fn new(config: Config, limits: &Limits, arenas: Arenas<M>) -> Option<Self> {
        let need = layout(limits);
        if !arenas.fit(&need) {
            return None;
        }
        let Arenas {
            addresses4,
            addresses6,
            slots,
            reassembly,
            messages,
            message_bytes,
        } = arenas;
        let owed = Icmp::new(messages, message_bytes, &need);
        Some(Self {
            host: Host::new(config, addresses4, addresses6, owed),
            reasm: Reasm::new(reassembly, slots, &need),
        })
    }

    /// Forgets the routes looked up, after a change to the configuration.
    pub const fn configured(&mut self) {
        self.host.last4 = (0, None);
        self.host.last6 = (0, 0, None);
    }

    /// Ends every reassembly whose deadline has come by `now` (RFC 1122
    /// section 3.3.2, RFC 8200 section 4.5), owing Time Exceeded for those
    /// whose first fragment came.
    #[cold]
    #[inline(never)]
    pub fn expire(&mut self, now: u64) {
        let mut at = 0;
        while at < self.reasm.count {
            if self.reasm.expired(at, now) {
                let slot = self.reasm.slot(at);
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
impl<'a, M: Memory> Takes<'a> for Ip<M> {
    type Below = IpInput<&'a [u8]>;
    type Above = Above<'a>;
    type Refusal = Taken;
    type UpperRefusal = Refusal<'a>;

    #[allow(
        clippy::inline_always,
        reason = "fusing IPv4 arrival with Chain::arrive avoids spilling Arrival onto the stack"
    )]
    #[inline(always)]
    fn arrive(&mut self, now: u64, below: IpInput<&'a [u8]>) -> Arrival<Above<'a>, Taken> {
        match below {
            IpInput::Ipv4 { bytes, link } => v4::arrive(self, now, link, bytes),
            IpInput::Ipv6 { bytes, multicast } => v6::arrive(self, now, cast6(multicast), bytes),
            IpInput::Failure(_) => Arrival::Done,
        }
    }

    /// A transport refused a datagram that came in a frame: Destination
    /// Unreachable about the packet the refusal hands back.
    #[cold]
    #[inline(never)]
    fn refused(&mut self, now: u64, why: Refusal<'a>) {
        let Some((d, which)) = refusal_of(why) else {
            return;
        };
        let packet = d.packet;
        let version = if packet.is_empty() { 0 } else { packet[0] >> 4 };
        if version == 6 {
            v6::refused(&mut self.host, now, d.link, packet, which);
        } else {
            v4::refused(&mut self.host, now, d.link, packet, which);
        }
    }

    /// The datagram reassembly completed, in IP's reassembly memory.
    fn held(&'a self) -> Option<Above<'a>> {
        let at = self.reasm.holding;
        if at >= self.reasm.count {
            return None;
        }
        let version = self.reasm.slots.as_ref()[at].key.version;
        let cast = self.reasm.slots.as_ref()[at].cast;
        let unit = self.reasm.unit(at);
        match version {
            Version::V4 => v4::held(&self.host, cast, unit),
            Version::V6 => v6::held(cast, unit),
        }
    }

    /// Which unreachable answers the refused datagram: the datagram is the
    /// one IP holds, so no more of the refusal is kept.
    fn held_refused(&self, why: Refusal<'a>) -> Option<Refused> {
        match refusal_of(why) {
            Some((_, which)) => Some(which),
            None => None,
        }
    }
}

impl<M: Memory> Layer for Ip<M> {
    type Request = Send;
    type Requested = Frame<()>;

    #[inline]
    fn header(&self, request: &Send) -> Option<Header<Frame<()>>> {
        self.host.header_for(request)
    }

    fn want(&mut self, _now: u64, _request: &Send) {}

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Frame<()>>> {
        if self.reasm.wake() <= now {
            self.expire(now);
        }
        self.host.icmp.front()
    }

    #[cold]
    #[inline(never)]
    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        self.host.icmp.pop_into(out);
    }

    #[inline]
    fn wrap(&mut self, _now: u64, request: &Send, out: &mut [u8]) {
        let host = &mut self.host;
        let hops = match request.hop_limit {
            Some(h) => h,
            None => host.config.hop_limit,
        };
        match (request.source, request.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let destination = u32::from_be_bytes(d);
                if host.last4.0 != destination {
                    host.last4 = (destination, host.next_hop4_v4(destination));
                }
                let id = host.identification;
                host.identification = id.wrapping_add(1);
                let source = u32::from_be_bytes(s);
                v4::write_header_tos(
                    out,
                    request.tos,
                    request.protocol,
                    hops,
                    id,
                    source,
                    destination,
                );
            }
            (Address::V6(s), Address::V6(d)) => {
                let (source, destination) = (u128::from_be_bytes(s), u128::from_be_bytes(d));
                if (host.last6.0 != source) | (host.last6.1 != destination) {
                    host.last6 = (source, destination, host.next_hop6_v6(source, destination));
                }
                v6::write_header(out, request.protocol, hops, source, destination);
            }
            _ => {}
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

impl<M: Memory> Holds for Ip<M> {
    type Answer = Option<Refused>;

    /// The transports are done with the datagram reassembly completed:
    /// Destination Unreachable about it if they refused it, and the slot
    /// let go.
    #[cold]
    #[inline(never)]
    fn release(&mut self, now: u64, refused: Option<Option<Refused>>) {
        let at = self.reasm.holding;
        if at < self.reasm.count
            && let Some(Some(which)) = refused
        {
            let slot = self.reasm.slot(at);
            let unit = self.reasm.unit(at);
            match slot.key.version {
                Version::V4 => v4::refused(&mut self.host, now, slot.cast, unit, which),
                Version::V6 => v6::refused(&mut self.host, now, slot.cast, unit, which),
            }
        }
        self.reasm.release();
    }
}

/// How the link addressed an IPv6 packet's frame: to a group (broadcast
/// included) or to this node.
const fn cast6(multicast: bool) -> LinkCast {
    if multicast {
        LinkCast::Multicast
    } else {
        LinkCast::Unicast
    }
}
