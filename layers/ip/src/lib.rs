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
mod routes;
pub mod tx_frag;
mod v4;
mod v6;

pub use icmp::{BURST, Icmp, Limit, MESSAGE_MAX, Message, NO_MESSAGE, PER_SECOND, QUEUE};
pub use memory::{Arenas, Layout, Limits, Memory, layout};
pub use reasm::{
    DATA_MAX, FREE, HEAD, Key, Phase, Reasm, SLOTS, Slot, Version, reassembly_bytes, slot_bytes,
};
pub use routes::{
    NO_ROUTE4, NO_ROUTE6, ROUTES, Route4, Route6, common_prefix_len6, is_unicast4, is_unicast6,
    lookup4, lookup6, prefer6, scope6, select_source4, select_source6,
};
pub use tx_frag::{
    FragmentPlan, MAX_PAYLOAD as TX_FRAG_MAX_PAYLOAD, MIN_MTU as TX_FRAG_MIN_MTU, TxFrag,
    fragment_count, max_fragment_payload, plan_fragment, write_fragment_at,
};
pub use v4::HEADER as HEADER4;
pub use v6::{HEADER as HEADER6, Problem};

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, PairRefusal, Pulled, Sending, Takes};
use fictionet_interface_datagrams::{
    Datagram, Errored, IpSend, PortUnreachable, SendRefusal, Up, Upward, length,
};
use fictionet_interface_packets::{Frame, IpInput, LinkCast, Taken, ToIp};
use fictionet_proto_ip::{ipv4, ipv6};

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

/// A transport's SEND, its payload written in place behind the header:
/// the record carries the payload's length (RFC 1122 3.4 SEND's `len`).
pub type Send = IpSend<u32, ()>;

/// The most octets a 16-bit length field says.
///
/// RFC 791 3.1: "Total Length is the length of the datagram ... in octets,
/// including internet header and data"; RFC 8200 3: "Payload Length 16-bit
/// unsigned integer".
pub const LENGTH_MAX: usize = 65_535;

/// The longest payload of an IPv4 and an IPv6 datagram on a link of `mtu`:
/// the length field's limit, and the MTU less the header.
#[must_use]
pub const fn payload_limits(mtu: usize) -> (u32, u32) {
    // Not named `v4` and `v6`: in the Lean translation a local named like
    // a module hides the module.
    let four = mtu.saturating_sub(v4::HEADER);
    let six = mtu.saturating_sub(v6::HEADER);
    (
        length(if four < LENGTH_MAX - v4::HEADER {
            four
        } else {
            LENGTH_MAX - v4::HEADER
        }),
        length(if six < LENGTH_MAX { six } else { LENGTH_MAX }),
    )
}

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
    /// When `true`, accept non-local unicast destinations whose longest-prefix
    /// unexpired static route points to one of this host's own addresses.
    pub any_ip: bool,
}

impl Config {
    /// No addresses, no routes, a hop limit of 64, the MTU `mtu`, a
    /// reassembly timeout of sixty seconds, and `any_ip` disabled.
    #[must_use]
    pub const fn new(mtu: usize) -> Self {
        Self {
            gateway4: 0,
            gateway6: 0,
            hop_limit: 64,
            mtu,
            reassembly_timeout_ms: 60_000,
            any_ip: false,
        }
    }
}

/// The mask of a prefix of `prefix` bits of 32.
#[inline(always)]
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

/// The host's IP state apart from reassembly.
///
/// Holds the configuration, addresses, static route tables, identification
/// counter, ICMP messages owed, error rate limit, and last IPv4/IPv6 routes
/// looked up.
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
    /// The longest payload an IPv4 and an IPv6 datagram this host sends may
    /// carry: within the length field (RFC 791 3.1, RFC 8200 3) and the
    /// link's MTU less the header. Kept by `configured`.
    pub payload_max: (u32, u32),
    /// How many static IPv4 routes are active in the table.
    pub routes4_len: usize,
    /// How many static IPv6 routes are active in the table.
    pub routes6_len: usize,
    /// Current time in milliseconds used for route expiry checks.
    pub now: u64,
    /// Expiry bound for `last4` when static IPv4 routes are installed.
    pub last4_until: u64,
    /// Expiry bound for `last6` when static IPv6 routes are installed.
    pub last6_until: u64,
    /// Static IPv4 CIDR routes, first `routes4_len` (cold tail).
    pub routes4: M::Routes4,
    /// Static IPv6 CIDR routes, first `routes6_len` (cold tail).
    pub routes6: M::Routes6,
}

impl<M: Memory> Host<M> {
    /// The host on `config`, with no addresses and no static routes, in the
    /// address arenas `v4` and `v6`, route arenas `rt4` and `rt6`, owing the
    /// ICMP messages of `owed`. (Parameters are not named like modules so they
    /// never shadow module namespaces in the Lean translation.)
    #[must_use]
    pub fn new(
        config: Config,
        v4: M::Addresses4,
        v6: M::Addresses6,
        rt4: M::Routes4,
        rt6: M::Routes6,
        owed: Icmp<M>,
    ) -> Self {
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
            payload_max: payload_limits(config.mtu),
            routes4_len: 0,
            routes6_len: 0,
            now: 0,
            last4_until: u64::MAX,
            last6_until: u64::MAX,
            routes4: rt4,
            routes6: rt6,
        };
        host.v4.as_mut().fill(NO_CIDR4);
        host.v6.as_mut().fill(NO_CIDR6);
        host.routes4.as_mut().fill(NO_ROUTE4);
        host.routes6.as_mut().fill(NO_ROUTE6);
        host
    }

    /// Updates the host's clock used for route expiry checks, invalidating
    /// cached next hops if their expiry bound has been reached.
    #[cold]
    #[inline(never)]
    pub const fn set_now(&mut self, now: u64) {
        self.now = now;
        if now >= self.last4_until {
            self.last4 = (0, None);
            self.last4_until = u64::MAX;
        }
        if now >= self.last6_until {
            self.last6 = (0, 0, None);
            self.last6_until = u64::MAX;
        }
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

    /// The static IPv4 routes held.
    #[must_use]
    pub fn routes4(&self) -> &[Route4] {
        &self.routes4.as_ref()[..self.routes4_len]
    }

    /// The static IPv6 routes held.
    #[must_use]
    pub fn routes6(&self) -> &[Route6] {
        &self.routes6.as_ref()[..self.routes6_len]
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

    /// Adds a static IPv4 route; answers whether its arena had room.
    pub fn add_route4(&mut self, route: Route4) -> bool {
        let places = self.routes4.as_mut();
        if self.routes4_len >= places.len() {
            return false;
        }
        places[self.routes4_len] = route;
        self.routes4_len += 1;
        self.last4 = (0, None);
        self.last4_until = u64::MAX;
        true
    }

    /// Removes all static IPv4 routes.
    pub const fn clear_routes4(&mut self) {
        self.routes4_len = 0;
        self.last4 = (0, None);
        self.last4_until = u64::MAX;
    }

    /// Adds a static IPv6 route; answers whether its arena had room.
    pub fn add_route6(&mut self, route: Route6) -> bool {
        let places = self.routes6.as_mut();
        if self.routes6_len >= places.len() {
            return false;
        }
        places[self.routes6_len] = route;
        self.routes6_len += 1;
        self.last6 = (0, 0, None);
        self.last6_until = u64::MAX;
        true
    }

    /// Removes all static IPv6 routes.
    pub const fn clear_routes6(&mut self) {
        self.routes6_len = 0;
        self.last6 = (0, 0, None);
        self.last6_until = u64::MAX;
    }

    /// Selects the best IPv4 source address for `destination` (multi-homed
    /// longest matching connected prefix, else first valid interface address).
    #[must_use]
    pub fn source_for4(&self, destination: u32) -> Option<u32> {
        select_source4(self.v4.as_ref(), self.v4_len, destination)
    }

    /// Selects the best IPv6 source address for `destination` under RFC 6724
    /// section 5 (Rules 1, 2, and 8).
    #[must_use]
    pub fn source_for6(&self, destination: u128) -> Option<u128> {
        select_source6(self.v6.as_ref(), self.v6_len, destination)
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, from
    /// the last one looked up when it went to the same place.
    #[inline(always)]
    #[must_use]
    pub fn route4_v4(&self, destination: u32) -> Option<u32> {
        if let Some(hop) = self.last4.1
            && self.last4.0 == destination
        {
            return Some(hop);
        }
        self.next_hop4_v4(destination)
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, at
    /// `self.now`: on-link prefixes, then longest-prefix unexpired static
    /// route, then default gateway.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_v4(&self, destination: u32) -> Option<u32> {
        self.next_hop4_v4_at(destination, self.now)
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, at time
    /// `now`: the destination when it is on the link of one of the interface's
    /// prefixes (or a broadcast or multicast), else the longest-prefix
    /// unexpired static route, else the default gateway; `None` without one.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_v4_at(&self, destination: u32, now: u64) -> Option<u32> {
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
        if self.routes4_len > 0
            && let Some(gw) = lookup4(self.routes4.as_ref(), self.routes4_len, destination, now)
        {
            return Some(gw);
        }
        if self.config.gateway4 == 0 {
            return None;
        }
        Some(self.config.gateway4)
    }

    /// Updates the cached IPv4 next hop and its expiry bound for `destination`
    /// at `self.now`.
    #[cold]
    #[inline(never)]
    fn cache_hop4(&mut self, destination: u32) {
        self.last4 = (destination, self.next_hop4_v4_at(destination, self.now));
        self.last4_until = if self.routes4_len > 0 {
            routes::earliest_expiry4(self.routes4.as_ref(), self.routes4_len, self.now)
        } else {
            u64::MAX
        };
    }

    /// The IPv4 next hop for `destination` at time `now`.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_at(&self, destination: u32, now: u64) -> Option<Address> {
        match self.next_hop4_v4_at(destination, now) {
            Some(hop) => Some(Address::v4(hop)),
            None => None,
        }
    }

    /// The IPv4 next hop for `destination`, from the last one looked up
    /// when it went to the same place.
    #[inline(always)]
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

    /// The IPv6 next hop for `destination` at `self.now`: link-local,
    /// multicast, or on-link prefixes, then longest-prefix unexpired static
    /// route, then default router (RFC 4861 section 5.2).
    #[must_use]
    #[inline(never)]
    pub fn next_hop6(&self, destination: u128) -> Option<Address> {
        self.next_hop6_at(destination, self.now)
    }

    /// The IPv6 next hop for `destination` at time `now`: the destination when
    /// it is link-local, multicast or on one of the interface's prefixes, else
    /// the longest-prefix unexpired static route, else the default router;
    /// `None` without one (RFC 4861 section 5.2).
    #[must_use]
    pub fn next_hop6_at(&self, destination: u128, now: u64) -> Option<Address> {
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
        if self.routes6_len > 0
            && let Some(gw) = lookup6(self.routes6.as_ref(), self.routes6_len, destination, now)
        {
            return Some(Address::v6(gw));
        }
        if self.config.gateway6 == 0 {
            return None;
        }
        Some(Address::v6(self.config.gateway6))
    }

    /// Whether `address` is one of the interface's IPv4 addresses.
    #[inline(always)]
    #[must_use]
    pub fn holds4(&self, address: u32) -> bool {
        let addresses = self.v4.as_ref();
        let mut at = 0;
        while at < self.v4_len {
            if addresses[at].address == address {
                return true;
            }
            at += 1;
        }
        false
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
        let src = u128::from_be_bytes(s);
        if let Some(hop) = self.last6.2
            && (self.last6.0 == src) & (self.last6.1 == destination)
        {
            return Some(Address::v6(hop));
        }
        if !self.holds6(src) {
            return None;
        }
        self.next_hop6(destination)
    }

    /// The IPv6 next hop for `send` to `destination`, or what `header_for`
    /// answers instead: never for a source of the other family, an
    /// extension-header or `IPsec` next-header value, the unspecified source
    /// outside address initialization, or a source the interface does not
    /// hold (RFC 4862 5.4: a tentative address is not assigned to an
    /// interface). Out of line, so the IPv4 header stays a few instructions
    /// where it is asked.
    #[cold]
    #[inline(never)]
    fn hop6_for(
        &self,
        send: &Send,
        destination: u128,
    ) -> Result<Option<Address>, Sending<Frame<u32>, SendRefusal>> {
        let Address::V6(s) = send.source else {
            return Err(Sending::Never(SendRefusal::Arguments));
        };
        if matches!(send.protocol, 0 | 43 | 44 | 46 | 50 | 51 | 59 | 60) {
            return Err(Sending::Never(SendRefusal::Arguments));
        }
        let scope = ((destination >> 112) as u8) & 0x0f;
        if (destination == 0) | (destination == 1) | ((destination >> 120 == 0xff) & (scope == 0)) {
            return Err(Sending::Never(SendRefusal::Arguments));
        }
        let source = u128::from_be_bytes(s);
        if (source == 1) | (source >> 120 == 0xff) {
            return Err(Sending::Never(SendRefusal::Arguments));
        }
        if source == 0 {
            if !send.initializing {
                return Err(Sending::Never(SendRefusal::Arguments));
            }
        } else {
            if let Some(hop) = self.last6.2
                && (self.last6.0 == source) & (self.last6.1 == destination)
            {
                return Ok(Some(Address::v6(hop)));
            }
            if !self.holds6(source) {
                return Err(Sending::Later);
            }
        }
        Ok(self.next_hop6(destination))
    }

    /// The header for a transport's unit sent with `send`: its length and
    /// the next hop the link takes it to, with the datagram's length and its
    /// TOS (RFC 1122 2.4). Never, with SEND's error (RFC 1122 3.4; RFC 791
    /// 3.3: "Error = error in arguments or local network error"), for a
    /// send that breaks IP's rules (a source of the other family, a zero
    /// TTL on IPv4, a source not assigned to this host or a this-network
    /// source outside address initialization, a this-network or loopback
    /// IPv4 destination, RFC 1122 3.2.1.3 and 3.2.1.7), a destination with
    /// no route, or a datagram longer than its length field says or the
    /// link carries (this host does not fragment what it sends).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked twice for every unit sent: out of line it costs a call and the answer's copies"
    )]
    #[inline(always)]
    pub fn header_for(&self, send: &Send) -> Sending<Frame<u32>, SendRefusal> {
        let (len, most, hop) = match send.destination {
            Address::V4(d) => {
                let Address::V4(s) = send.source else {
                    return Sending::Never(SendRefusal::Arguments);
                };
                let ttl = match send.hop_limit {
                    Some(h) => h,
                    None => self.config.hop_limit,
                };
                if ttl == 0 {
                    return Sending::Never(SendRefusal::Arguments);
                }
                let source = u32::from_be_bytes(s);
                if source >> 24 == 0 {
                    if !send.initializing {
                        return Sending::Never(SendRefusal::Arguments);
                    }
                } else if !self.holds4(source) {
                    return Sending::Never(SendRefusal::Arguments);
                }
                let destination = u32::from_be_bytes(d);
                if (destination >> 24 == 0) | (destination >> 24 == 127) {
                    return Sending::Never(SendRefusal::Arguments);
                }
                (v4::HEADER, self.payload_max.0, self.route4(destination))
            }
            Address::V6(d) => match self.hop6_for(send, u128::from_be_bytes(d)) {
                Ok(hop) => (v6::HEADER, self.payload_max.1, hop),
                Err(answer) => return answer,
            },
        };
        let Some(next_hop) = hop else {
            return Sending::Never(SendRefusal::NoRoute);
        };
        if send.payload > most {
            return Sending::Never(SendRefusal::TooLarge);
        }
        Sending::Now(Header {
            len,
            requested: Frame {
                next_hop,
                bytes: length(len) + send.payload,
                tos: send.tos,
            },
            least: 0,
        })
    }

    /// Validates an IPv4 send request and stages `payload` into `tx` for
    /// RFC 791 section 3.2 fragmentation over the host's configured MTU,
    /// allocating one IPv4 Identification shared across all fragments.
    ///
    /// # Errors
    ///
    /// Returns [`SendRefusal::Arguments`] for non-IPv4, zero TTL, invalid
    /// source, or `0/8` / `127/8` destination; [`SendRefusal::NoRoute`] when
    /// no route exists; [`SendRefusal::TooLarge`] when `send.dont_fragment`
    /// is set, `mtu < 68`, or `payload` exceeds `65,515` or the `tx` arena.
    #[cold]
    #[inline(never)]
    pub fn stage_ipv4_fragment<B: AsRef<[u8]> + AsMut<[u8]>>(
        &mut self,
        tx: &mut TxFrag<B>,
        send: &Send,
        payload: &[u8],
    ) -> Result<usize, SendRefusal> {
        let (Address::V4(s), Address::V4(d)) = (send.source, send.destination) else {
            return Err(SendRefusal::Arguments);
        };
        let ttl = match send.hop_limit {
            Some(h) => h,
            None => self.config.hop_limit,
        };
        if ttl == 0 {
            return Err(SendRefusal::Arguments);
        }
        let source = u32::from_be_bytes(s);
        if source >> 24 == 0 {
            if !send.initializing {
                return Err(SendRefusal::Arguments);
            }
        } else if !self.holds4(source) {
            return Err(SendRefusal::Arguments);
        }
        let destination = u32::from_be_bytes(d);
        if (destination >> 24 == 0) | (destination >> 24 == 127) {
            return Err(SendRefusal::Arguments);
        }
        let Some(next_hop) = self.route4(destination) else {
            return Err(SendRefusal::NoRoute);
        };
        if send.dont_fragment {
            return Err(SendRefusal::TooLarge);
        }
        let id = self.identification;
        let header = ipv4::Outgoing {
            tos: send.tos,
            identification: id,
            dont_fragment: false,
            ttl,
            protocol: send.protocol,
            source,
            destination,
        };
        let count = match tx.stage(header, next_hop, self.config.mtu, payload) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        self.identification = id.wrapping_add(1);
        Ok(count)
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
            routes4,
            routes6,
            slots,
            reassembly,
            messages,
            message_bytes,
        } = arenas;
        let owed = Icmp::new(messages, message_bytes, &need);
        Some(Self {
            host: Host::new(config, addresses4, addresses6, routes4, routes6, owed),
            reasm: Reasm::new(reassembly, slots, &need),
        })
    }

    /// Forgets the routes looked up, after a change to the configuration.
    pub const fn configured(&mut self) {
        self.host.last4 = (0, None);
        self.host.last4_until = u64::MAX;
        self.host.last6 = (0, 0, None);
        self.host.last6_until = u64::MAX;
        self.host.payload_max = payload_limits(self.host.config.mtu);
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
    type Below = ToIp<&'a [u8]>;
    type Above = Above<'a>;
    type Refusal = Taken;
    type UpperRefusal = Refusal<'a>;

    #[allow(
        clippy::inline_always,
        reason = "fusing IPv4 arrival with Chain::arrive avoids spilling Arrival onto the stack"
    )]
    #[inline(always)]
    fn arrive(&mut self, now: u64, below: ToIp<&'a [u8]>) -> Arrival<Above<'a>, Taken> {
        match below {
            ToIp::Packet(IpInput::Ipv4 { bytes, link }) => v4::arrive(self, now, link, bytes),
            ToIp::Packet(IpInput::Ipv6 { bytes, multicast }) => {
                if self.host.routes6_len != 0 {
                    self.host.set_now(now);
                }
                v6::arrive(self, now, cast6(multicast), bytes)
            }
            ToIp::Packet(IpInput::Failure(_))
            | ToIp::Address(_)
            | ToIp::Unreachable(_)
            | ToIp::Parameters(_) => Arrival::Done,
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

    /// IP owes its transports no record with no datagram.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: it answers nothing and must cost nothing"
    )]
    #[inline(always)]
    fn pull(&mut self, _now: u64) -> Pulled<Above<'a>> {
        Pulled::Nothing
    }
}

impl<M: Memory> Layer for Ip<M> {
    type Request = Send;
    type Requested = Frame<u32>;
    type Unsendable = SendRefusal;

    #[inline(always)]
    fn header(&self, request: &Send) -> Sending<Frame<u32>, SendRefusal> {
        self.host.header_for(request)
    }

    fn want(&mut self, _now: u64, _request: &Send) {}

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Frame<u32>>> {
        if (self.host.routes4_len | self.host.routes6_len) != 0 {
            self.host.set_now(now);
        }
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

    /// The ICMP message `prepare` answered can never go: it is dropped, as
    /// one lost on the way (no ICMP message answers an ICMP error, and an
    /// echo reply is not owed again, RFC 1122 3.2.2).
    fn unsent(&mut self, _now: u64, _why: SendRefusal) {
        self.host.icmp.pop();
    }

    #[inline(always)]
    fn wrap(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        let host = &mut self.host;
        let hops = match request.hop_limit {
            Some(h) => h,
            None => host.config.hop_limit,
        };
        match (request.source, request.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let destination = u32::from_be_bytes(d);
                if host.last4.0 != destination {
                    host.cache_hop4(destination);
                }
                let id = host.identification;
                host.identification = id.wrapping_add(1);
                let header = ipv4::Outgoing {
                    tos: request.tos,
                    identification: id,
                    dont_fragment: request.dont_fragment,
                    ttl: hops,
                    protocol: request.protocol,
                    source: u32::from_be_bytes(s),
                    destination,
                };
                let _ = ipv4::write(out, &header);
            }
            (Address::V6(s), Address::V6(d)) => {
                if host.routes6_len != 0 {
                    host.set_now(now);
                }
                wrap6(host, request.tos, request.protocol, hops, s, d, out);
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

/// Out-of-line IPv6 header wrap so `Ip::wrap`'s IPv4 fast path stays tiny
/// and inlines into `Interface::poll`.
#[cold]
#[inline(never)]
fn wrap6<M: Memory>(
    host: &mut Host<M>,
    tos: u8,
    protocol: u8,
    hops: u8,
    s: [u8; 16],
    d: [u8; 16],
    out: &mut [u8],
) {
    let (source, destination) = (u128::from_be_bytes(s), u128::from_be_bytes(d));
    if host.last6.0 != source
        || host.last6.1 != destination
        || (host.routes6_len != 0 && host.now >= host.last6_until)
    {
        host.last6 = (source, destination, host.next_hop6_v6(source, destination));
        if host.routes6_len > 0 {
            host.last6_until =
                routes::earliest_expiry6(host.routes6.as_ref(), host.routes6_len, host.now);
        }
    }
    let header = ipv6::Outgoing {
        traffic_class: tos,
        flow_label: 0,
        next_header: protocol,
        hop_limit: hops,
        source,
        destination,
    };
    let _ = ipv6::write(out, &header);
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
