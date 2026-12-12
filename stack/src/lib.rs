#![no_std]
//! Fictionet's Aeneas-translatable fused TCP/IP/UDP/link stack core.
//!
//! Owns the lower chain (`Link<LinkArrays>` + `Ip<IpArena<R, MB>>`), configuration,
//! source address selection, secret-key and ephemeral-port helpers, the single
//! monotonic millisecond clock watermark (`last_now`), fused frame delivery,
//! and right-associated transmit planning and emission in pure safe Rust
//! without closures or heap allocation.

/// Separability: layers joined in the wrong order do not compile.
#[cfg(doctest)]
mod compose;

pub mod facade;
mod tx;
mod upper;

use fictionet_core::layer::{Arrival, Holds, Layer, Pulled, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Above as IpAbove, Arenas as IpArenas, Cidr4, Cidr6,
    Config as IpConfig, FREE, HEADER4, Ip, Limits as IpLimits, Memory as IpMemory, Message,
    NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6, PMTU4_SLOTS,
    PMTU6_SLOTS, PathMtu4, Pmtu6, QUEUE, ROUTES as IP_ROUTES, Refusal as IpRefusal, Route4, Route6,
    SLOTS, Slot, data_in, reassembly_bytes, reassembly_data,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link, Medium as LinkMedium,
};
use fictionet_layer_udp::{ADDRESSES as UDP_ADDRESSES, Addresses as UdpAddresses};

pub use tx::{
    EthPlan, IpOnlyPlan, IpPlan, IpStep, LinkPlan, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep,
};
pub use upper::Transports;

/// High bit reserved on generation stamps so a facade can flag auxiliary
/// (DNS / `DHCPv4`) sockets and detect both config changes and auxiliary
/// sockets in a single comparison.
pub const AUX_GEN_BIT: u64 = 1 << 63;

/// The octets of the reassembly arena a stack on a link of `mtu` needs.
///
/// [`SLOTS`] datagrams of `EMTU_R` octets, `EMTU_R` at least 576 and the
/// link MTU (RFC 1122 section 3.3.2): what `R` of [`Stack`] is for that
/// link. RFC 9293 section 3.7.1 bounds the MSS TCP offers by what IP
/// receives and reassembles (`MMS_R`).
#[must_use]
pub const fn reassembly_arena(mtu: usize) -> usize {
    reassembly_bytes(reassembly_data(mtu))
}

/// The octets of the ICMP message arena a stack on a link of `mtu` needs:
/// [`QUEUE`] messages of up to the link MTU. What `MB` of [`Stack`] is for
/// that link.
#[must_use]
pub const fn message_arena(mtu: usize) -> usize {
    QUEUE * mtu
}

/// The largest link MTU a stack with `reassembly` and `messages` octets of
/// arena takes: what its IP reassembles and the longest ICMP message it
/// keeps. [`Stack::new`] refuses a larger device MTU.
#[must_use]
pub const fn arena_mtu(reassembly: usize, messages: usize) -> usize {
    let reassembled = data_in(reassembly, SLOTS) + HEADER4;
    let message = messages / QUEUE;
    if reassembled < message {
        reassembled
    } else {
        message
    }
}

/// The reassembly arena of a stack configured for a 1500-octet link.
pub const STANDARD_REASSEMBLY: usize = reassembly_arena(1500);

/// The ICMP message arena of a stack configured for a 1500-octet link.
pub const STANDARD_MESSAGES: usize = message_arena(1500);

/// Combined IPv4 and IPv6 address capacity of the inline IP layer.
pub const IFACE_MAX_ADDR_COUNT: usize = 2 * IP_ADDRESSES;

/// The most routes of each family an interface holds besides the
/// prefixes of its own addresses: as many as IP's static route table.
pub const IFACE_MAX_ROUTE_COUNT: usize = IP_ROUTES;

/// What [`Stack::configure`] routes by.
///
/// The IPv4 and IPv6 default gateways (`0` for none), and the static
/// routes IP searches before them, longest prefix first and only until
/// each expires. Under `any_ip`
/// a static route whose gateway is one of the host's own addresses makes
/// IP take datagrams for its prefix ([`Stack::set_any_ip`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Routing {
    /// The IPv4 default gateway, or `0`.
    pub gateway4: u32,
    /// The IPv6 default router, or `0` for the one Router Discovery finds.
    pub gateway6: u128,
    /// The static IPv4 routes, the first `routes4_len` of them.
    pub routes4: [Route4; IFACE_MAX_ROUTE_COUNT],
    /// How many of `routes4` are routes.
    pub routes4_len: usize,
    /// The static IPv6 routes, the first `routes6_len` of them.
    pub routes6: [Route6; IFACE_MAX_ROUTE_COUNT],
    /// How many of `routes6` are routes.
    pub routes6_len: usize,
}

impl Routing {
    /// No gateway and no static route.
    pub const NONE: Self = Self {
        gateway4: 0,
        gateway6: 0,
        routes4: [NO_ROUTE4; IFACE_MAX_ROUTE_COUNT],
        routes4_len: 0,
        routes6: [NO_ROUTE6; IFACE_MAX_ROUTE_COUNT],
        routes6_len: 0,
    };
}

/// `count`, at most [`IFACE_MAX_ADDR_COUNT`]: the addresses of a list given
/// to [`Stack::configure`] that it reads.
const fn address_count(count: usize) -> usize {
    if count < IFACE_MAX_ADDR_COUNT {
        count
    } else {
        IFACE_MAX_ADDR_COUNT
    }
}

/// Replaces IP's static routes with `routing`'s.
#[cold]
#[inline(never)]
fn install_routes<const R: usize, const MB: usize>(
    host: &mut fictionet_layer_ip::Host<IpArena<R, MB>>,
    routing: &Routing,
) {
    host.clear_routes4();
    let mut at = 0;
    while (at < routing.routes4_len) & (at < IFACE_MAX_ROUTE_COUNT) {
        let _ = host.add_route4(routing.routes4[at]);
        at += 1;
    }
    host.clear_routes6();
    let mut at = 0;
    while (at < routing.routes6_len) & (at < IFACE_MAX_ROUTE_COUNT) {
        let _ = host.add_route6(routing.routes6[at]);
        at += 1;
    }
}

/// The IP layer's memory in a [`Stack`]: fixed-size arrays for every table
/// and byte arena, requiring no heap allocation; `R` octets of reassembly
/// arena and `MB` of ICMP messages, from the stack's configuration.
pub struct IpArena<const R: usize, const MB: usize>;

impl<const R: usize, const MB: usize> IpMemory for IpArena<R, MB> {
    type Addresses4 = [Cidr4; IP_ADDRESSES];
    type Addresses6 = [Cidr6; IP_ADDRESSES];
    type Routes4 = [Route4; IP_ROUTES];
    type Routes6 = [Route6; IP_ROUTES];
    type Slots = [Slot; SLOTS];
    type Reassembly = [u8; R];
    type Messages = [Message; QUEUE];
    type MessageBytes = [u8; MB];
    type PathMtu4 = [PathMtu4; PMTU4_SLOTS];
    type PathMtu6 = [Pmtu6; PMTU6_SLOTS];
}

/// An ephemeral port for an active open that names none (RFC 6056 section
/// 3.3.1), drawn from the interface's port stream `random`.
pub fn ephemeral_port(random: &mut fictionet_core::Stream) -> u16 {
    fictionet_layer_tcp::ephemeral_port(random.random_u32())
}

/// Selects the IPv4 source address for `destination`: the first configured
/// IPv4 address in the same subnet, else the first configured IPv4 address.
#[must_use]
pub const fn select_source4(addrs: &[Cidr4], len: usize, destination: u32) -> Option<u32> {
    let limit = if len < addrs.len() { len } else { addrs.len() };
    let mut has_first = false;
    let mut first = 0u32;
    let mut has_match = false;
    let mut matched = 0u32;
    let mut at = 0;
    while at < limit {
        let cidr = addrs[at];
        if !has_first {
            has_first = true;
            first = cidr.address;
        }
        if (!has_match) & (cidr.prefix <= 32) {
            let mask = fictionet_layer_ip::mask4(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                has_match = true;
                matched = cidr.address;
            }
        }
        at += 1;
    }
    if has_match {
        Some(matched)
    } else if has_first {
        Some(first)
    } else {
        None
    }
}

/// Selects the best IPv6 source address for `destination` using RFC 6724
/// Rules 1, 2, and 8.
#[must_use]
pub const fn select_source6(addrs: &[Cidr6], len: usize, destination: u128) -> Option<u128> {
    fictionet_layer_ip::select_source6(addrs, len, destination)
}

/// Left-rotates `x` by `bits` (`0 < bits < 64`).
#[allow(
    clippy::manual_rotate,
    reason = "pure shift-and-or avoids Aeneas rotate_left intrinsic"
)]
const fn rotl64(x: u64, bits: u32) -> u64 {
    (x << bits) | (x >> (64 - bits))
}

/// Computes the non-zero configuration generation stamp with [`AUX_GEN_BIT`]
/// cleared.
#[must_use]
pub const fn config_gen_hash(v4: u32, v6: u128, s4: usize, s6: usize) -> u64 {
    (((v4 as u64)
        ^ rotl64(s4 as u64, 32)
        ^ (v6 as u64)
        ^ rotl64((v6 >> 64) as u64, 17)
        ^ rotl64(s6 as u64, 49))
        | 1)
        & !AUX_GEN_BIT
}

/// Mixes every address of `addresses` into one word, so a change of any
/// address changes the configuration generation stamp.
const fn addresses_hash(addresses: &UdpAddresses) -> u64 {
    let v4 = &addresses.v4;
    let v6 = &addresses.v6;
    let mut h = 0u64;
    let mut at = 0;
    while at < UDP_ADDRESSES {
        h = rotl64(h, 13)
            ^ (v4[at] as u64)
            ^ rotl64(v6[at] as u64, 29)
            ^ rotl64((v6[at] >> 64) as u64, 47);
        at += 1;
    }
    h ^ (addresses.any_ip as u64)
}

/// Builds the stack's link layer on arrays of the default sizes.
fn link_layer(
    medium: LinkMedium,
    address: [u8; 6],
    mtu: u32,
    sources: fictionet_layer_link::Sources,
) -> Option<Link<LinkArrays>> {
    Link::new(
        &LinkConfig::DEFAULT,
        LinkArenas::arrays(),
        medium,
        address,
        sources,
        mtu,
    )
}

/// Builds the stack's IP layer on fixed-size arrays with zero heap
/// allocation, each slot holding the data its share of `R` octets holds and
/// each ICMP message its share of `MB`; `None` when that cannot reassemble a
/// datagram of the link's MTU or keep an ICMP message of it, or a share is
/// past what a datagram carries (RFC 1122 section 3.3.2, RFC 791 section
/// 3.1: `limits_valid`, which `Ip::new` checks as `Ip::build` does).
#[allow(
    clippy::large_stack_arrays,
    reason = "the reassembly arena is a field of the stack, which owns its memory without a heap"
)]
fn ip_layer<const R: usize, const MB: usize>(mtu: usize) -> Option<Ip<IpArena<R, MB>>> {
    let limits = IpLimits::new(MB / QUEUE, data_in(R, SLOTS));
    let arenas = IpArenas {
        addresses4: [NO_CIDR4; IP_ADDRESSES],
        addresses6: [NO_CIDR6; IP_ADDRESSES],
        routes4: [NO_ROUTE4; IP_ROUTES],
        routes6: [NO_ROUTE6; IP_ROUTES],
        slots: [FREE; SLOTS],
        reassembly: [0; R],
        messages: [NO_MESSAGE; QUEUE],
        message_bytes: [0; MB],
        path_mtu4: [NO_PMTU4; PMTU4_SLOTS],
        path_mtu6: [NO_PMTU6; PMTU6_SLOTS],
    };
    Ip::new(IpConfig::new(mtu), &limits, arenas)
}

/// Returns whether `address` appears in `addrs6[..len]`.
const fn contains_addr6(addrs6: &[Cidr6; IFACE_MAX_ADDR_COUNT], len: usize, address: u128) -> bool {
    let limit = if len < IFACE_MAX_ADDR_COUNT {
        len
    } else {
        IFACE_MAX_ADDR_COUNT
    };
    let mut found = false;
    let mut at = 0;
    while at < limit {
        if addrs6[at].address == address {
            found = true;
        }
        at += 1;
    }
    found
}

/// The Aeneas-translatable core of a Fictionet network interface: link, IP,
/// address/route configuration, fused RX/TX operations, and the single
/// monotonic millisecond clock watermark.
pub struct Stack<const R: usize = STANDARD_REASSEMBLY, const MB: usize = STANDARD_MESSAGES> {
    /// Single monotonic millisecond clock watermark: every time entry clamps
    /// incoming timestamps to `max(raw_now_ms, last_now)`.
    last_now: u64,
    /// Cached earliest link timer (`min(link.due, link.arp_due)`), refreshed
    /// whenever a cold link operation may update ND or ARP timers.
    link_due: u64,
    /// Generation stamp updated whenever `sources` or `sizes` change.
    config_gen: u64,
    /// The link's count of IPv6 address and router changes IP last took.
    generation: u64,
    /// The first assigned address of each family.
    sources: (u32, u128),
    /// Every assigned address of each family UDP may send from, `0` in
    /// empty places.
    addresses: UdpAddresses,
    /// IP's `MMS_S` to an IPv4 and an IPv6 destination (RFC 1122 section 3.3.3).
    sizes: (usize, usize),
    addrs6: [Cidr6; IFACE_MAX_ADDR_COUNT],
    addrs6_len: usize,
    gateway6: u128,
    link: Link<LinkArrays>,
    ip: Ip<IpArena<R, MB>>,
    link_failed: bool,
}

const fn link_notice_is_unreachable(record: &fictionet_interface_packets::ToIp<&[u8]>) -> bool {
    matches!(record, fictionet_interface_packets::ToIp::Unreachable(_))
}

/// Delivers one upward link notice to `ip` and returns whether IP handled it
/// directly (`Arrival::Done`).
fn deliver_link_up_notice<const R: usize, const MB: usize>(
    ip: &mut Ip<IpArena<R, MB>>,
    now: u64,
    record: fictionet_interface_packets::ToIp<&[u8]>,
) -> bool {
    match ip.arrive(now, record) {
        Arrival::Done => true,
        Arrival::Up(_) | Arrival::Held | Arrival::Refused(_) => false,
    }
}

impl<const R: usize, const MB: usize> Stack<R, MB> {
    /// Creates a new stack for `medium`, hardware `address`, IP `mtu`, the
    /// link's entropy sources `sources`, and initial millisecond clock
    /// `initial_now_ms`.
    ///
    /// Returns `None` if the underlying link or IP constructor rejects the
    /// parameters. The device IP MTU must be between 68 octets and what the
    /// stack's arenas take, [`arena_mtu(R, MB)`][arena_mtu]: its IP reassembles
    /// datagrams of that MTU and keeps ICMP messages of it.
    #[must_use]
    pub fn new(
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        initial_now_ms: u64,
    ) -> Option<Self> {
        if mtu > fictionet_layer_link::MAX_DEVICE_MTU as usize {
            return None;
        }
        #[allow(
            clippy::cast_possible_truncation,
            reason = "checked above against MAX_DEVICE_MTU (65535)"
        )]
        let Some(link) = link_layer(medium, address, mtu as u32, sources) else {
            return None;
        };
        let Some(ip) = ip_layer(mtu) else {
            return None;
        };
        let mut stack = Self {
            last_now: initial_now_ms,
            link_due: u64::MAX,
            config_gen: 1,
            generation: 0,
            link_failed: false,
            sources: (0, 0),
            addresses: UdpAddresses::NONE,
            sizes: (0, 0),
            addrs6: [NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            addrs6_len: 0,
            gateway6: 0,
            link,
            ip,
        };
        stack.link.advance(initial_now_ms);
        let _ = stack.configure(
            &[NO_CIDR4; IFACE_MAX_ADDR_COUNT],
            0,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE,
        );
        Some(stack)
    }

    /// The latest millisecond timestamp accepted by the stack.
    #[must_use]
    #[inline]
    pub const fn last_now(&self) -> u64 {
        self.last_now
    }

    /// Returns `max(raw_now_ms, self.last_now)` without mutating the clock.
    #[must_use]
    #[inline]
    pub const fn clamped_now(&self, raw_now_ms: u64) -> u64 {
        if raw_now_ms < self.last_now {
            self.last_now
        } else {
            raw_now_ms
        }
    }

    /// Single-point monotonic clock clamp: advances `last_now` to
    /// `max(raw_now_ms, self.last_now)` and returns it.
    #[allow(
        clippy::inline_always,
        reason = "single-point clock clamp stays inline in poll entry points"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn advance_clock(&mut self, raw_now_ms: u64) -> u64 {
        let now = self.clamped_now(raw_now_ms);
        self.last_now = now;
        self.ip.host.path_mtu_clock(now);
        now
    }

    /// Advances the link layer's internal clock to `self.last_now`.
    #[inline]
    pub const fn advance_link_now(&mut self) {
        self.link.advance(self.last_now);
    }

    /// The link medium (`Ethernet` or `Ip`).
    #[must_use]
    #[inline]
    pub const fn medium(&self) -> LinkMedium {
        self.link.medium
    }

    /// Whether the stack runs over a bare IP medium (no Ethernet header).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path medium dispatch in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn is_ip_medium(&self) -> bool {
        let medium = self.link.medium;
        matches!(medium, LinkMedium::Ip)
    }

    /// The first configured IPv4 and IPv6 addresses.
    #[must_use]
    #[inline]
    pub const fn sources(&self) -> (u32, u128) {
        self.sources
    }

    /// Every assigned IPv4 and IPv6 address, as many as UDP holds, `0` in
    /// empty places.
    #[must_use]
    #[inline]
    pub const fn addresses(&self) -> UdpAddresses {
        self.addresses
    }

    /// Maximum IPv4 and IPv6 transport payload sizes (`MMS_S`).
    #[must_use]
    #[inline]
    pub const fn sizes(&self) -> (usize, usize) {
        self.sizes
    }

    /// IP's link MTU for each family, IPv4 then IPv6: the most IP sends to
    /// a destination on the link, its header included.
    #[must_use]
    pub const fn link_mtu(&self) -> (u32, u32) {
        let (v4, v6) = self.ip.host.payload_max;
        (v4 + HEADER4 as u32, v6 + fictionet_layer_ip::HEADER6 as u32)
    }

    /// IP's path MTU to `destination`: the most IP sends there, its header
    /// included, the link's or less when an ICMP Fragmentation Needed or
    /// Packet Too Big lowered the path (RFC 1191 section 3, RFC 8201
    /// section 4; RFC 1122 section 3.4 `GET_MAXSIZES`: `MMS_S` is this less
    /// the IP header).
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn path_mtu(&self, destination: &fictionet_core::Address) -> u32 {
        match destination {
            fictionet_core::Address::V4(d) => {
                self.ip.host.payload_max4(u32::from_be_bytes(*d)) + HEADER4 as u32
            }
            fictionet_core::Address::V6(d) => {
                self.ip.host.payload_max6(u128::from_be_bytes(*d))
                    + fictionet_layer_ip::HEADER6 as u32
            }
        }
    }

    /// The current configuration generation stamp (with [`AUX_GEN_BIT`] clear).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "checked once per poll to skip slow socket synchronization"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn config_gen(&self) -> u64 {
        self.config_gen
    }

    /// The packet reassembly timeout in milliseconds.
    #[must_use]
    pub const fn reassembly_timeout_ms(&self) -> u64 {
        self.ip.host.config.reassembly_timeout_ms
    }

    /// Whether IP takes datagrams for addresses it does not hold whose
    /// static route points at one of its own ([`Stack::set_any_ip`]).
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.ip.host.config.any_ip
    }

    /// Turns `any_ip` on or off. With it on, IP takes a unicast datagram
    /// for an address it does not hold when that address's longest-prefix
    /// static route points at one of the host's own addresses, and answers
    /// from that address; UDP then leaves such a source to IP. It is
    /// outside the RFC host model (RFC 1122 3.2.1.3), so `Ip::build`, which
    /// the proofs start from, never turns it on.
    #[cold]
    #[inline(never)]
    pub fn set_any_ip(&mut self, any_ip: bool) {
        self.ip.host.config.any_ip = any_ip;
        self.configure6();
    }

    /// Sets whether this stack receives its own transmissions over the link.
    pub const fn set_loopback(&mut self, loopback: bool) {
        self.ip.host.config.loopback = loopback;
    }

    /// The longest frame the stack takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.link.receive_limit()
    }

    /// Sets the longest frame the stack takes, apart from the transmit MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.link.set_receive_limit(limit);
    }

    /// Sets the packet reassembly timeout in milliseconds.
    /// Existing IPv4 identification reservations retain their deadlines.
    pub const fn set_reassembly_timeout_ms(&mut self, timeout_ms: u64) {
        self.ip.host.config.reassembly_timeout_ms = timeout_ms;
    }

    /// Updates the Ethernet hardware address; returns `false` if the stack's
    /// medium is not Ethernet.
    pub const fn set_ethernet_addr(&mut self, address: [u8; 6]) -> bool {
        let medium = self.link.medium;
        if matches!(medium, LinkMedium::Ethernet) {
            self.link.address = address;
            true
        } else {
            false
        }
    }

    /// Applies IPv4/IPv6 interface addresses, default gateways and static
    /// routes to the link and IP layers at the stack's current monotonic
    /// clock (`last_now`). Returns `false` and changes nothing if a host may
    /// not hold the addresses (IP's rule, `Ip::addrs_valid`: RFC 1122
    /// section 3.2.1.3, RFC 4291 sections 2.5 and 2.7).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn configure(
        &mut self,
        addrs4: &[Cidr4; IFACE_MAX_ADDR_COUNT],
        addrs4_len: usize,
        addrs6: &[Cidr6; IFACE_MAX_ADDR_COUNT],
        addrs6_len: usize,
        routing: &Routing,
    ) -> bool {
        let now = self.last_now;
        let len4 = address_count(addrs4_len);
        let len6 = address_count(addrs6_len);
        if !Ip::<IpArena<R, MB>>::addrs_valid(&addrs4[..len4], &addrs6[..len6]) {
            return false;
        }
        self.addrs6 = *addrs6;
        self.addrs6_len = len6;
        self.gateway6 = routing.gateway6;

        let host = &mut self.ip.host;
        host.v4_len = 0;
        let link = &mut self.link;
        while link.addresses_len > 0 {
            let held = link.addresses[0];
            link.address4(fictionet_interface_packets::Address4Request::Withdraw(held));
        }

        let mut broadcasts = [0; LinkConfig::DEFAULT.addresses];
        let mut broadcast_count = 0;
        let mut i = 0;
        while i < len4 {
            let cidr = addrs4[i];
            let added = host.add4(cidr);
            if added && cidr.prefix < 31 && broadcast_count < broadcasts.len() {
                broadcasts[broadcast_count] =
                    cidr.address | !fictionet_layer_ip::mask4(cidr.prefix);
                broadcast_count += 1;
            }
            link.address4(fictionet_interface_packets::Address4Request::Install(
                cidr.address,
            ));
            i += 1;
        }
        link.set_ipv4_broadcasts(&broadcasts[..broadcast_count]);

        let mut j = 0;
        while j < len6 {
            link.request(
                now,
                AddressRequest::Install {
                    address: addrs6[j].address,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                },
            );
            j += 1;
        }

        let mut at = 0;
        while at < link.nd.own_len {
            let held = link.nd.own[at].address;
            if contains_addr6(addrs6, len6, held) {
                at += 1;
            } else {
                link.request(now, AddressRequest::Withdraw(held));
            }
        }
        host.config.gateway4 = routing.gateway4;
        install_routes(host, routing);
        self.ip.configured();
        self.configure6();
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
        true
    }

    /// Refreshes `self.link_due` from `min(self.link.due, self.link.arp_due)`.
    #[inline]
    pub(crate) const fn sync_link_due(&mut self) {
        let a = self.link.due;
        let b = self.link.arp_due;
        self.link_due = if a < b { a } else { b };
    }

    /// Gives IP the IPv6 addresses the link reports assigned (RFC 4862
    /// section 5.4) and the default router (RFC 4861 section 6.3.6).
    #[cold]
    #[inline(never)]
    fn configure6(&mut self) {
        let link = &self.link;
        let host = &mut self.ip.host;
        host.v6_len = 0;
        let mut i = 0;
        while i < self.addrs6_len {
            let cidr = self.addrs6[i];
            let assigned = matches!(link.report(cidr.address), Some(AddressReport::Assigned(_)));
            if assigned {
                let _ = host.add6(cidr);
            }
            i += 1;
        }
        host.config.gateway6 = if self.gateway6 != 0 {
            self.gateway6
        } else {
            link.nd.default_router()
        };
        host.last6 = (0, 0, None);
        host.last6_until = u64::MAX;
        if host.icmp.len != 0 {
            host.revalidate_owed6(self.last_now);
        }
        self.generation = link.nd.generation;
        self.sources = self.first_addresses();
        self.addresses = self.all_addresses();
        let mtu = self.ip.host.config.mtu;
        self.sizes = (
            mtu.saturating_sub(HEADER4),
            if link.ipv6_disabled() {
                0
            } else {
                mtu.saturating_sub(fictionet_layer_ip::HEADER6)
            },
        );
        let (v4, v6) = self.sources;
        let (s4, s6) = self.sizes;
        let base = config_gen_hash(v4, v6, s4, s6);
        let gw4 = u64::from(self.ip.host.config.gateway4);
        let gw6 = self.ip.host.config.gateway6;
        let extra = rotl64(gw4, 11)
            ^ rotl64(gw6 as u64, 23)
            ^ rotl64((gw6 >> 64) as u64, 41)
            ^ rotl64(self.generation, 7)
            ^ addresses_hash(&self.addresses);
        self.config_gen = ((base ^ extra) | 1) & !AUX_GEN_BIT;
    }

    /// Syncs link-layer IPv6 address and router changes to IP; returns
    /// whether anything changed.
    #[allow(
        clippy::inline_always,
        reason = "generation check runs at the end of egress_loop and stays a single compare"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn sync6(&mut self) -> bool {
        if self.link.nd.generation == self.generation {
            return false;
        }
        self.configure6();
        true
    }

    /// Whether a binding acquires the host's IPv4 address, and IP so takes
    /// a unicast UDP datagram for it to an address the host does not hold
    /// (`fictionet_layer_ip::Acquiring`, RFC 2131 section 4.1). Only on a
    /// link that addresses its frames: on a bare IP medium a frame says
    /// nothing of whom it is for, and the acquisition takes broadcasts
    /// alone.
    #[cold]
    #[inline(never)]
    pub const fn set_acquiring4(&mut self, acquiring: bool) {
        self.ip
            .set_acquiring4(acquiring & matches!(self.link.medium, LinkMedium::Ethernet));
    }

    /// Learns that the IPv4 neighbour `address` is at the link address
    /// `link` (RFC 826's merge, as for an ARP packet from it), so a
    /// datagram to it goes there with no ARP request: a DHCP server's reply
    /// to the address it gives a client that cannot answer ARP for it yet
    /// (RFC 2131 section 4.1: "the server unicasts DHCPOFFER and DHCPACK
    /// messages to the client's hardware address and 'yiaddr' address").
    #[cold]
    #[inline(never)]
    pub fn learn_neighbour4(&mut self, address: u32, link: [u8; 6]) {
        let _ = self.link.learn(
            address,
            link,
            self.last_now,
            fictionet_layer_link::Insert::Yes,
            fictionet_layer_link::Announced::No,
        );
    }

    /// Joins an IPv4 multicast group and queues an `IGMPv2` Membership Report.
    #[cold]
    #[inline(never)]
    pub fn join_group4(&mut self, group: u32) -> bool {
        if self.ip.host.join_group4(group) {
            let _ = self.ip.host.emit_igmp_report(group);
            true
        } else {
            false
        }
    }

    /// Joins an IPv6 multicast group and queues an `MLDv2` Report.
    #[cold]
    #[inline(never)]
    pub fn join_group6(&mut self, group: u128) -> bool {
        if self.ip.host.join_group6(group) {
            let _ = self.ip.host.emit_mld_report(group, true);
            true
        } else {
            false
        }
    }

    /// Leaves an IPv4 multicast group and queues an `IGMPv2` Leave Group.
    #[cold]
    #[inline(never)]
    pub fn leave_group4(&mut self, group: u32) -> bool {
        if self.ip.host.leave_group4(group) {
            let _ = self.ip.host.emit_igmp_leave(group);
            true
        } else {
            false
        }
    }

    /// Leaves an IPv6 multicast group and queues an `MLDv2` Leave Report.
    #[cold]
    #[inline(never)]
    pub fn leave_group6(&mut self, group: u128) -> bool {
        if self.ip.host.leave_group6(group) {
            let _ = self.ip.host.emit_mld_report(group, false);
            true
        } else {
            false
        }
    }

    /// Whether `group` is in IP's dynamic IPv4 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub const fn has_group4(&self, group: u32) -> bool {
        self.ip.host.has_group4(group)
    }

    /// Whether `group` is in IP's dynamic IPv6 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub const fn has_group6(&self, group: u128) -> bool {
        self.ip.host.has_group6(group)
    }

    /// The first assigned IPv4 and IPv6 addresses.
    const fn first_addresses(&self) -> (u32, u128) {
        let host = &self.ip.host;
        let v4 = if host.v4_len > 0 {
            host.v4[0].address
        } else {
            0
        };
        let v6 = if host.v6_len > 0 {
            host.v6[0].address
        } else {
            0
        };
        (v4, v6)
    }

    /// Every assigned IPv4 and IPv6 address, as many as UDP holds.
    const fn all_addresses(&self) -> UdpAddresses {
        let host = &self.ip.host;
        let mut v4 = [0; UDP_ADDRESSES];
        let mut v6 = [0; UDP_ADDRESSES];
        let mut at = 0;
        while at < UDP_ADDRESSES {
            if at < host.v4_len {
                v4[at] = host.v4[at].address;
            }
            if at < host.v6_len {
                v6[at] = host.v6[at].address;
            }
            at += 1;
        }
        UdpAddresses {
            v4,
            v6,
            any_ip: host.config.any_ip,
        }
    }

    /// The IP size response for a UDP query. Both counts include the UDP header.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn udp_max_sizes(
        &self,
        local: fictionet_core::Address,
        remote: fictionet_core::Address,
        tos: u8,
    ) -> (usize, usize) {
        use fictionet_core::Address;

        match remote {
            Address::V4(bytes) => {
                let source = match local {
                    Address::V4(bytes) => u32::from_be_bytes(bytes),
                    Address::V6(_) => 0,
                };
                let (receive, send) = self
                    .ip
                    .max_sizes4(self.last_now, (source, u32::from_be_bytes(bytes), tos));
                (receive as usize, send as usize)
            }
            Address::V6(bytes) => {
                let (receive, send) = self.ip.max_sizes6(u128::from_be_bytes(bytes));
                (receive as usize, send as usize)
            }
        }
    }

    /// Drains pending upward notices from the link layer (RFC 4861/4862
    /// address reports, link parameters, and unreachable next-hop records)
    /// into IP so `link.owed_up_len` never leaves `lower_wake` pinned at `0`.
    #[cold]
    #[inline(never)]
    pub fn drain_link_up(&mut self) {
        let now = self.last_now;
        let mut done = false;
        while !done {
            match self.link.pull(now) {
                Pulled::Up(record) => {
                    self.link_failed |= link_notice_is_unreachable(&record);
                    let is_done = deliver_link_up_notice(&mut self.ip, now, record);
                    debug_assert!(is_done);
                }
                Pulled::Nothing | Pulled::Taken => done = true,
            }
        }
        self.sync_link_due();
    }

    /// Whether a link failure may have unblocked deferred Ethernet datagrams.
    #[must_use]
    pub const fn link_failed(&self) -> bool {
        self.link_failed
    }

    /// Runs bounded maintenance at the current clamped clock (`self.last_now`):
    /// expires timed-out IP reassembly slots, drains link-up timers/notices,
    /// and syncs IPv6 link state.
    #[inline]
    pub fn poll_maintenance_now(&mut self) {
        let now = self.last_now;
        if self.ip.reasm.wake() <= now {
            self.ip.expire(now);
        }
        if (self.link.owed_up_len > 0) | (now >= self.link.due) {
            self.drain_link_up();
        }
        let _ = self.sync6();
    }

    /// Runs bounded maintenance at `raw_now_ms`: clamps the clock, expires
    /// timed-out IP reassembly slots, syncs IPv6 link state, and returns the
    /// clamped millisecond timestamp.
    #[inline]
    pub fn poll_maintenance(&mut self, raw_now_ms: u64) -> u64 {
        let now = self.advance_clock(raw_now_ms);
        self.poll_maintenance_now();
        now
    }

    /// Earliest millisecond deadline at which the lower stack (link or IP) has
    /// scheduled work, or `u64::MAX` for never. An ICMP message that waits on
    /// the link ([`Self::ip_head_waits_on_link`]) is due at the link's
    /// deadline. IP reassembly and retry deadlines still count.
    #[must_use]
    pub fn lower_wake(&self) -> u64 {
        let a = self.link.wake();
        let mut b = self.ip.wake();
        if (b == 0) && self.ip_head_waits_on_link() {
            let rw = self.ip.reasm.wake();
            let ww = self.ip.host.want_wake;
            b = if ww < rw { ww } else { rw };
            let ident = self.ip.host.identification_wake();
            if ident < b {
                b = ident;
            }
        }
        if a < b { a } else { b }
    }

    /// Next millisecond deadline at which the stack or its transports need a
    /// poll, clamped to `max(raw_now_ms, self.last_now)`, or `None` for never.
    #[must_use]
    pub fn next_poll_ms(&self, raw_now_ms: u64, transport_wake: u64) -> Option<u64> {
        let now = self.clamped_now(raw_now_ms);
        let a = self.lower_wake();
        let at = if a < transport_wake {
            a
        } else {
            transport_wake
        };
        if at == u64::MAX {
            None
        } else if at < now {
            Some(now)
        } else {
            Some(at)
        }
    }

    /// Milliseconds until the next poll relative to the clamped clock
    /// `max(raw_now_ms, self.last_now)`, or `None` for never.
    #[must_use]
    pub fn poll_delay_ms(&self, raw_now_ms: u64, transport_wake: u64) -> Option<u64> {
        let now = self.clamped_now(raw_now_ms);
        match self.next_poll_ms(raw_now_ms, transport_wake) {
            Some(at) => Some(at.saturating_sub(now)),
            None => None,
        }
    }
}

/// Upper transport consumer above [`Stack`]'s link and IP layers.
///
/// Implemented by transport dispatchers (such as `fictionet-net`'s
/// `SocketSet` and `DirectSockets`, or a concrete TCP+UDP pair).
pub trait Upper {
    /// Takes one IP-delivered datagram or ICMP error at `now`; returns
    /// `Some(refusal)` if no transport or port accepts it.
    fn arrive<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>>;

    /// Notifies upper transports that a link-layer frame (such as an ARP reply
    /// or Neighbor Advertisement) may have resolved a previously deferred send.
    fn link_resolved(&mut self) {}

    /// What a transport took of the ICMP error last handed to it: the path
    /// a Fragmentation Needed or Packet Too Big about a packet it sent
    /// reports (TCP: quoting a sequence number in SND.UNA up to SND.MAX;
    /// UDP: from one of its sockets), so IP lowers the path MTU (Linux
    /// `tcp_v4_err` before `tcp_v4_mtu_reduced`). Asking clears it. Upper
    /// layers that take no such error answer `None`, and IP learns no path
    /// from them.
    fn too_big_taken(&mut self) -> Option<fictionet_interface_datagrams::TooBig> {
        None
    }
}

/// Whether `record` is an ICMP error for a transport.
const fn is_error(record: &IpAbove<'_>) -> bool {
    matches!(
        record,
        fictionet_interface_datagrams::Up::Upward(
            fictionet_interface_datagrams::Upward::Error { .. }
        )
    )
}

/// Delivers a held IP reassembly datagram to `upper` and releases the slot.
#[cold]
#[inline(never)]
fn deliver_ip_held<U: Upper, const R: usize, const MB: usize>(
    ip: &mut Ip<IpArena<R, MB>>,
    upper: &mut U,
    now: u64,
) {
    let refused = match ip.held() {
        Some(record) => match upper.arrive(now, record) {
            Some(why) => Some(ip.held_refused(why)),
            None => None,
        },
        None => None,
    };
    if refused.is_none() {
        error_taken(ip, upper, now);
    }
    ip.release(now, refused);
}

/// `upper` took a record IP handed up: if it was an ICMP error reporting a
/// path that a transport took as about a packet it sent, IP learns that
/// path. Asking clears what the transport said.
#[cold]
#[inline(never)]
fn error_taken<U: Upper, const R: usize, const MB: usize>(
    ip: &mut Ip<IpArena<R, MB>>,
    upper: &mut U,
    now: u64,
) {
    if let Some(t) = upper.too_big_taken() {
        ip.path_too_big(now, t);
    }
}

/// Delivers one IP packet from the link layer through `ip` and `upper`.
#[allow(
    clippy::inline_always,
    reason = "keeps IP and transport arrival fused into one pass per frame"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
fn deliver_ip_packet<U: Upper, const R: usize, const MB: usize>(
    ip: &mut Ip<IpArena<R, MB>>,
    upper: &mut U,
    now: u64,
    packet: fictionet_interface_packets::ToIp<&[u8]>,
) -> Option<fictionet_interface_packets::Taken> {
    match ip.arrive(now, packet) {
        Arrival::Up(handed) => {
            let error = is_error(&handed);
            if let Some(why) = upper.arrive(now, handed) {
                ip.refused(now, why);
            } else if error {
                error_taken(ip, upper, now);
            }
            None
        }
        Arrival::Held => {
            deliver_ip_held(ip, upper, now);
            None
        }
        Arrival::Refused(why) => Some(why),
        Arrival::Done => None,
    }
}

/// Reads any packet held by `link`, delivers it through `ip` and `upper`,
/// and records any refusal before the shared borrow of `link` ends.
fn take_link_held<U: Upper, const R: usize, const MB: usize>(
    link: &Link<LinkArrays>,
    ip: &mut Ip<IpArena<R, MB>>,
    upper: &mut U,
    now: u64,
) -> Option<()> {
    match Takes::held(link) {
        Some(packet) => match deliver_ip_packet(ip, upper, now, packet) {
            Some(why) => {
                link.held_refused(why);
                Some(())
            }
            None => None,
        },
        None => None,
    }
}

/// Returns whether `frame` (`frame.len() < MIN_FRAME`) is a complete Ethernet
/// II frame emitted without physical-wire zero-padding by a virtual device
/// (such as Linux `virtio-net`, `veth`, `tap`, or `smoltcp`), verified strictly
/// against its inner protocol length so truncated or runt frames are never
/// padded into synthetic validity.
#[cold]
#[inline(never)]
const fn is_complete_short_eth(frame: &[u8]) -> bool {
    let len = frame.len();
    if (len < fictionet_layer_link::HEADER) | (len >= fictionet_layer_link::MIN_FRAME) {
        return false;
    }
    let outer = ((frame[12] as u16) << 8) | (frame[13] as u16);
    let (etype, start) = if outer == 0x8100 {
        if len < 18 {
            return false;
        }
        (((frame[16] as u16) << 8) | (frame[17] as u16), 18)
    } else {
        (outer, 14)
    };
    if etype == 0x0806 {
        if len < start + 8 {
            return false;
        }
        let hlen = frame[start + 4] as usize;
        let plen = frame[start + 5] as usize;
        (hlen > 0) & (plen > 0) & (len >= start + 8 + 2 * hlen + 2 * plen)
    } else if etype == 0x0800 {
        if len < start + 20 {
            return false;
        }
        let total = (((frame[start + 2] as u16) << 8) | (frame[start + 3] as u16)) as usize;
        (total >= 20) & (len >= start + total)
    } else if etype == 0x86dd {
        if len < start + 40 {
            return false;
        }
        let payload = (((frame[start + 4] as u16) << 8) | (frame[start + 5] as u16)) as usize;
        ((payload > 0) | (frame[start + 6] == 59)) & (len >= start + 40 + payload)
    } else {
        false
    }
}

impl<const R: usize, const MB: usize> Stack<R, MB> {
    /// Delivers a held link-layer frame out-of-line so the common direct RX
    /// path stays small and inlined.
    #[cold]
    #[inline(never)]
    fn deliver_held<U: Upper>(
        link: &mut Link<LinkArrays>,
        ip: &mut Ip<IpArena<R, MB>>,
        upper: &mut U,
        now: u64,
    ) {
        let refused = take_link_held(link, ip, upper, now);
        link.release(now, refused);
    }

    /// Zero-pads a verified complete short Ethernet II frame from a virtual
    /// device to IEEE 802.3's 60-octet wire minimum before entering `Link`.
    #[cold]
    #[inline(never)]
    fn deliver_short_eth<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let mut padded = [0u8; fictionet_layer_link::MIN_FRAME];
        let mut i = 0;
        while (i < frame.len()) & (i < fictionet_layer_link::MIN_FRAME) {
            padded[i] = frame[i];
            i += 1;
        }
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        match link.arrive(now, Wire { bytes: &padded[..] }) {
            Arrival::Up(packet) => {
                if let Some(why) = deliver_ip_packet(ip, upper, now, packet) {
                    link.refused(now, why);
                }
            }
            Arrival::Held => Self::deliver_held(link, ip, upper, now),
            Arrival::Refused(_) => {}
            Arrival::Done => upper.link_resolved(),
        }
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
    }

    /// Delivers one received frame up through link, IP, and `upper` in a
    /// right-associated pass at the stack's current clamped clock (`last_now`).
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll keeps RX fused across link, IP, and transports"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        if matches!(self.link.medium, LinkMedium::Ethernet) && is_complete_short_eth(frame) {
            self.deliver_short_eth(upper, frame);
            return;
        }
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        match link.arrive(now, Wire { bytes: frame }) {
            Arrival::Up(packet) => {
                if let Some(why) = deliver_ip_packet(ip, upper, now, packet) {
                    link.refused(now, why);
                }
            }
            Arrival::Held => Self::deliver_held(link, ip, upper, now),
            Arrival::Refused(_) => {}
            Arrival::Done => upper.link_resolved(),
        }
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
    }

    /// Out-of-line fallback for non-unicast-IPv4 frames (ARP, IPv6, broadcast,
    /// multicast, or short frames).
    #[cold]
    #[inline(never)]
    fn deliver_frame_slow<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        self.deliver_frame(upper, frame);
    }

    /// Delivers one received frame on a bare IP medium, keeping the IPv4 hot
    /// path free of Ethernet and IPv6 framing code.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<true> keeps bare-IP RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_ip<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        if !frame.is_empty() && frame.len() <= self.link.receive_limit() {
            let ver = frame[0] >> 4;
            if ver == 4 {
                let packet = fictionet_interface_packets::ToIp::Packet(
                    fictionet_interface_packets::IpInput::Ipv4 {
                        bytes: frame,
                        link: fictionet_interface_packets::LinkCast::Unicast,
                    },
                );
                if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                    self.link.refused(now, why);
                }
            } else if ver == 6 {
                self.deliver_frame_slow(upper, frame);
            }
        }
    }

    /// Delivers one received frame on an Ethernet medium, taking a fast path
    /// for unicast IPv4 frames of at least the 60-octet minimum and at most
    /// the 1996-octet envelope addressed to this interface and falling back
    /// to [`Self::deliver_frame`] for ARP, IPv6, broadcast, multicast, short
    /// frames (IEEE 802.3 4.2.4.2.2: a frame under the minimum is the link's
    /// to pad or drop, never IP's), or jumbo frames, which the link takes up
    /// to its device MTU.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<false> keeps Ethernet unicast IPv4 RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_eth<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        let addr = self.link.address;
        if (frame.len() >= fictionet_layer_link::MIN_FRAME)
            && (frame.len() <= 1996)
            && (frame.len() <= self.link.receive_limit())
            && ((frame[12] == 0x08)
                & (frame[13] == 0x00)
                & ((frame[0] & 1) == 0)
                & (frame[0] == addr[0])
                & (frame[1] == addr[1])
                & (frame[2] == addr[2])
                & (frame[3] == addr[3])
                & (frame[4] == addr[4])
                & (frame[5] == addr[5]))
        {
            let packet = fictionet_interface_packets::ToIp::Packet(
                fictionet_interface_packets::IpInput::Ipv4 {
                    bytes: &frame[fictionet_layer_link::HEADER..],
                    link: fictionet_interface_packets::LinkCast::Unicast,
                },
            );
            if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                self.link.refused(now, why);
            }
        } else {
            self.deliver_frame_slow(upper, frame);
        }
    }
}

#[cfg(test)]
mod family_order_tests;

#[cfg(test)]
mod link_decision_tests;

#[cfg(test)]
mod own_tests;

#[cfg(test)]
mod driven_step_tests;

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;

    /// A stack with `R` and `MB` octets of arena on a device of `mtu`.
    fn configured<const R: usize, const MB: usize>(
        medium: LinkMedium,
        mtu: usize,
    ) -> Option<Stack<R, MB>> {
        Stack::<R, MB>::new(
            medium,
            [2, 0, 0, 0, 0, 1],
            mtu,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
    }

    #[test]
    fn stack_footprint_tracks_its_configured_arenas() {
        type Standard = Stack<STANDARD_REASSEMBLY, STANDARD_MESSAGES>;
        type Jumbo = Stack<{ reassembly_arena(9000) }, { message_arena(9000) }>;
        assert_eq!(size_of::<Stack>(), size_of::<Standard>());

        let arena_growth =
            reassembly_arena(9000) - STANDARD_REASSEMBLY + message_arena(9000) - STANDARD_MESSAGES;
        let stack_growth = size_of::<Jumbo>() - size_of::<Standard>();
        // Layout padding can vary with the target, but the footprint must
        // grow by the configured arenas rather than a fixed jumbo allocation.
        let padding = 2 * align_of::<Jumbo>();
        assert!(stack_growth.abs_diff(arena_growth) <= padding);
    }

    /// The stack's arenas take their size from its configuration: one for
    /// a 1500-octet link takes device MTUs up to 1500, one for a 9000-octet
    /// link up to 9000, and each refuses a larger one, which its IP could
    /// not reassemble (RFC 1122 section 3.3.2; RFC 9293 section 3.7.1,
    /// MUST-67: the MSS TCP offers from the MTU must be received and
    /// reassembled). `MMS_R` is what the arena reassembles.
    #[test]
    fn a_device_mtu_past_what_the_arenas_take_is_refused() {
        const JUMBO_REASSEMBLY: usize = reassembly_arena(9000);
        const M9: usize = message_arena(9000);
        assert_eq!((STANDARD_REASSEMBLY, STANDARD_MESSAGES), (7172, 3000));
        assert_eq!((JUMBO_REASSEMBLY, M9), (40940, 18000));
        assert_eq!(arena_mtu(STANDARD_REASSEMBLY, STANDARD_MESSAGES), 1500);
        assert_eq!(arena_mtu(JUMBO_REASSEMBLY, M9), 9000);
        for medium in [LinkMedium::Ethernet, LinkMedium::Ip] {
            for mtu in [68, 576, 1500] {
                let stack = configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(medium, mtu)
                    .expect("a device MTU the arenas take");
                assert_eq!(stack.ip.reasm.data_max, 1480);
                assert_eq!(stack.ip.max_sizes4(0, (0, 0, 0)).0, 1480);
            }
            for mtu in [68, 1500, 9000] {
                let stack = configured::<JUMBO_REASSEMBLY, M9>(medium, mtu)
                    .expect("a device MTU the arenas take");
                assert_eq!(stack.ip.reasm.data_max, 8984);
                assert_eq!(stack.ip.max_sizes4(0, (0, 0, 0)).0, 8984);
            }
            for mtu in [1501, 9000, 65535] {
                assert!(
                    configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(medium, mtu).is_none(),
                    "{mtu}"
                );
            }
            for mtu in [9001, 9005, 65535] {
                assert!(
                    configured::<JUMBO_REASSEMBLY, M9>(medium, mtu).is_none(),
                    "{mtu}"
                );
            }
        }
    }

    /// `ip_layer` makes the IP layer exactly when `limits_valid` accepts
    /// the limits it computes from the arenas at the device MTU, and the
    /// layer's payload limits are the MTU less each family's header (the
    /// statement of `tcp_mss_fits_ip_payload_max_rfc` and
    /// `ip_layer_none_of_limits_invalid`).
    #[test]
    fn ip_layer_answers_as_limits_valid_does() {
        fn check<const R: usize, const MB: usize>() {
            let limits = IpLimits::new(MB / QUEUE, data_in(R, SLOTS));
            for mtu in (0..=9100).chain([65_535, 65_536, 70_000]) {
                let made = ip_layer::<R, MB>(mtu);
                assert_eq!(
                    made.is_some(),
                    fictionet_layer_ip::limits_valid(&limits, mtu),
                    "R {R} MB {MB} mtu {mtu}"
                );
                if let Some(ip) = made {
                    #[allow(
                        clippy::cast_possible_truncation,
                        reason = "mtu is at most 65,535 here"
                    )]
                    let expected = (mtu.saturating_sub(20) as u32, mtu.saturating_sub(40) as u32);
                    assert_eq!(ip.host.payload_max, expected, "R {R} MB {MB} mtu {mtu}");
                }
            }
        }
        check::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>();
        check::<{ reassembly_arena(9000) }, { message_arena(9000) }>();
        check::<STANDARD_REASSEMBLY, { message_arena(9000) }>();
        check::<{ reassembly_arena(9000) }, STANDARD_MESSAGES>();
        check::<600, 1200>();
    }

    /// An ICMP message arena whose share per message is past 65,535
    /// octets, the 16-bit Total Length of a datagram (RFC 791 section 3.1),
    /// is refused, as `Ip::build` refuses it.
    #[test]
    fn a_message_share_past_the_ip_length_is_refused() {
        const PAST: usize = 2 * 65_536;
        for medium in [LinkMedium::Ethernet, LinkMedium::Ip] {
            assert!(configured::<STANDARD_REASSEMBLY, PAST>(medium, 1500).is_none());
        }
    }

    #[test]
    fn ipv6_sync_preserves_ipv4_redirect() {
        let mut stack = <Stack>::new(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap();
        let host = &mut stack.ip.host;
        host.redirect4_set = true;
        host.redirect4_src = 0x0a00_0001;
        host.redirect4_dst = 0x0a00_0101;
        host.redirect4_gw = 0x0a00_0002;
        host.last6 = (1, 2, Some(3));
        host.last6_until = 1000;
        stack.link.nd.generation = stack.generation.wrapping_add(1);

        assert!(stack.sync6());
        assert!(stack.ip.host.redirect4_set);
        assert_eq!(stack.ip.host.redirect4_gw, 0x0a00_0002);
        assert_eq!(stack.ip.host.last6, (0, 0, None));
        assert_eq!(stack.ip.host.last6_until, u64::MAX);

        assert!(stack.configure(
            &[NO_CIDR4; IFACE_MAX_ADDR_COUNT],
            0,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE,
        ));
        assert!(!stack.ip.host.redirect4_set);
    }

    #[test]
    fn ipv6_sync_removes_an_owed_packet_from_a_withdrawn_source() {
        let source = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
        let ipv4_group = 0xef00_0001;
        let mut stack = <Stack>::new(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap();
        let mut addresses4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        addresses4[0] = Cidr4 {
            address: 0x0a00_0001,
            prefix: 24,
        };
        let mut addresses6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        addresses6[0] = Cidr6 {
            address: source,
            prefix: 64,
        };
        assert!(stack.configure(&addresses4, 1, &addresses6, 1, &Routing::NONE));
        assert!(stack.ip.host.holds6(source));

        assert!(
            stack
                .ip
                .host
                .emit_mld_report(0xff02_0000_0000_0000_0000_0000_0000_0003, true)
        );
        assert!(stack.ip.host.emit_igmp_report(ipv4_group));
        stack.link.request(0, AddressRequest::Withdraw(source));

        assert!(stack.sync6());
        assert!(!stack.ip.host.holds6(source));
        assert_eq!(stack.ip.host.icmp.len, 1);
        let remaining = stack.ip.host.icmp.front().unwrap();
        assert_eq!(
            remaining.requested.next_hop,
            fictionet_core::Address::v4(ipv4_group)
        );
    }

    /// The largest device MTU a stack takes is what its arenas are
    /// configured for: 1500 for the standard ones; the link's own 65535
    /// ceiling stays, so 65536 is refused whatever the arenas.
    #[test]
    fn stack_new_accepts_1500_mtu_and_rejects_1501_and_65536() {
        const R: usize = reassembly_arena(65_535);
        const MB: usize = message_arena(65_535);
        assert!(
            configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(LinkMedium::Ethernet, 1500)
                .is_some()
        );
        assert!(
            configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(LinkMedium::Ethernet, 1501)
                .is_none()
        );
        assert!(
            configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(LinkMedium::Ethernet, 65_536)
                .is_none()
        );
        assert!(configured::<R, MB>(LinkMedium::Ethernet, 65_536).is_none());
    }

    fn ip_stack() -> Stack {
        <Stack>::new(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap()
    }

    /// Calls `configure` with `a4` and `a6` and no routes.
    fn apply(stack: &mut Stack, a4: &[Cidr4], a6: &[Cidr6]) -> bool {
        let mut v4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        v4[..a4.len()].copy_from_slice(a4);
        let mut v6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        v6[..a6.len()].copy_from_slice(a6);
        stack.configure(&v4, a4.len(), &v6, a6.len(), &Routing::NONE)
    }

    /// Every table of IP that a reader can see, as text.
    fn ip_tables(ip: &Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>) -> std::string::String {
        let h = &ip.host;
        let r = &ip.reasm;
        std::format!(
            "config={:?} v4={:?}/{} v6={:?}/{} last4={:?} last6={:?} limit={:?} limit4={:?} \
             icmp={}/{}/{}/{} payload_max={:?} routes4={:?}/{} routes6={:?}/{} now={} \
             last4_until={} last6_until={} want_wake={} redirect4=({},{},{},{},{}) \
             groups4={:?}/{} groups6={:?}/{} link_mtu6={} mtu6={} \
             reasm=({:?},{},{},{},{}) slots={:?} pmtu4={:?} pmtu6={:?}",
            h.config,
            h.v4,
            h.v4_len,
            h.v6,
            h.v6_len,
            h.last4,
            h.last6,
            h.limit,
            h.limit4,
            h.icmp.count,
            h.icmp.size,
            h.icmp.start,
            h.icmp.len,
            h.payload_max,
            h.routes4,
            h.routes4_len,
            h.routes6,
            h.routes6_len,
            h.now,
            h.last4_until,
            h.last6_until,
            h.want_wake,
            h.redirect4_src,
            h.redirect4_dst,
            h.redirect4_tos,
            h.redirect4_set,
            h.redirect4_gw,
            h.groups4,
            h.groups4_len,
            h.groups6,
            h.groups6_len,
            h.link_mtu6,
            h.mtu6(),
            r.memory.iter().map(|b| u64::from(*b)).sum::<u64>(),
            r.count,
            r.data_max,
            r.holding,
            r.earliest,
            r.slots,
            [0x0a00_0002u32, 0x0a00_00fe, 0x0808_0808, 0xc0a8_0102].map(|d| h.payload_max4(d)),
            [v6(2), v6(9), 0x2001_0db8_0000_0000_0000_0000_0000_0009].map(|d| h.payload_max6(d)),
        )
    }

    const fn v6(last: u8) -> u128 {
        0xfd00_0000_0000_0000_0000_0000_0000_0000 | last as u128
    }

    /// The IP layer `Ip::build` gives for the addresses `stack`'s IP holds,
    /// its MTU and loopback, and the gateways `gateway4` and `gateway6`.
    #[allow(
        clippy::large_stack_arrays,
        reason = "the arenas of the stack's IP, as the stack makes them"
    )]
    fn built(
        stack: &Stack,
        gateway4: u32,
        gateway6: u128,
    ) -> Option<Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>> {
        let host = &stack.ip.host;
        let mut config = IpConfig::new(host.config.mtu);
        config.gateway4 = gateway4;
        config.gateway6 = gateway6;
        config.loopback = host.config.loopback;
        let limits = IpLimits::new(
            STANDARD_MESSAGES / QUEUE,
            data_in(STANDARD_REASSEMBLY, SLOTS),
        );
        let arenas = IpArenas {
            addresses4: [NO_CIDR4; IP_ADDRESSES],
            addresses6: [NO_CIDR6; IP_ADDRESSES],
            routes4: [NO_ROUTE4; IP_ROUTES],
            routes6: [NO_ROUTE6; IP_ROUTES],
            slots: [FREE; SLOTS],
            reassembly: [0; STANDARD_REASSEMBLY],
            messages: [NO_MESSAGE; QUEUE],
            message_bytes: [0; STANDARD_MESSAGES],
            path_mtu4: [NO_PMTU4; PMTU4_SLOTS],
            path_mtu6: [NO_PMTU6; PMTU6_SLOTS],
        };
        Ip::build(
            config,
            &limits,
            arenas,
            &host.v4[..host.v4_len],
            &host.v6[..host.v6_len],
            &[],
            &[],
        )
    }

    /// One case of `configure_is_ip_build_on_the_held_addresses`: `None`
    /// when `configure` refuses the addresses, else how many IPv6
    /// addresses IP holds.
    #[allow(clippy::type_complexity)]
    fn configured_against_built(
        (medium, mtu, a4, a6, gateway4, gateway6, loopback): (
            LinkMedium,
            usize,
            &[Cidr4],
            &[Cidr6],
            u32,
            u128,
            bool,
        ),
    ) -> Option<usize> {
        let mut stack = <Stack>::new(
            medium,
            [2, 0, 0, 0, 0, 1],
            mtu,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap();
        stack.set_loopback(loopback);
        let mut v4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        v4[..a4.len()].copy_from_slice(a4);
        let mut v6s = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        v6s[..a6.len()].copy_from_slice(a6);
        let routing = Routing {
            gateway4,
            gateway6,
            ..Routing::NONE
        };
        if !stack.configure(&v4, a4.len(), &v6s, a6.len(), &routing) {
            return None;
        }
        let Some(ip) = built(&stack, gateway4, gateway6) else {
            panic!("Ip::build refused {a4:?} {a6:?} on {mtu}");
        };
        assert_eq!(
            ip_tables(&stack.ip),
            ip_tables(&ip),
            "{medium:?} {mtu} {a4:?} {a6:?} {gateway4} {gateway6}"
        );
        Some(stack.ip.host.v6_len)
    }

    /// The stack `net` builds (`Stack::new` at time 0, then one
    /// `configure` with addresses and default gateways and no static
    /// route) holds the IP layer `Ip::build` gives for the addresses IP
    /// took and the gateways, table by table: the start the IP proofs take.
    #[test]
    fn configure_is_ip_build_on_the_held_addresses() {
        let c4 = |a: [u8; 4], prefix| Cidr4 {
            address: u32::from_be_bytes(a),
            prefix,
        };
        let c6 = |address, prefix| Cidr6 { address, prefix };
        let lists4: [&[Cidr4]; 7] = [
            &[],
            &[c4([10, 0, 0, 1], 24)],
            &[c4([10, 0, 0, 1], 24), c4([192, 168, 1, 5], 16)],
            &[
                c4([10, 0, 0, 1], 31),
                c4([10, 0, 1, 1], 32),
                c4([172, 16, 0, 9], 12),
            ],
            &[
                c4([10, 0, 0, 1], 24),
                c4([10, 1, 0, 1], 24),
                c4([10, 2, 0, 1], 24),
                c4([10, 3, 0, 1], 24),
                c4([10, 4, 0, 1], 24),
            ],
            &[c4([10, 0, 0, 1], 24), c4([10, 0, 0, 1], 24)],
            &[c4([10, 0, 0, 1], 8), c4([10, 0, 0, 2], 30)],
        ];
        let lists6: [&[Cidr6]; 3] = [
            &[],
            &[c6(v6(1), 64)],
            &[
                c6(v6(1), 64),
                c6(0x2001_0db8_0000_0000_0000_0000_0000_0005, 64),
            ],
        ];
        let mut compared = 0;
        let mut held6 = std::collections::BTreeMap::new();
        for (medium, mtu) in [
            (LinkMedium::Ethernet, 1500),
            (LinkMedium::Ethernet, 1000),
            (LinkMedium::Ip, 1500),
            (LinkMedium::Ip, 1280),
            (LinkMedium::Ip, 600),
        ] {
            for a4 in lists4 {
                for a6 in lists6 {
                    for (gateway4, gateway6) in [
                        (0, 0),
                        (u32::from_be_bytes([10, 0, 0, 254]), 0),
                        (0, 0xfe80_0000_0000_0000_0000_0000_0000_0001),
                    ] {
                        for loopback in [false, true] {
                            let case = (medium, mtu, a4, a6, gateway4, gateway6, loopback);
                            if let Some(v6_len) = configured_against_built(case) {
                                *held6
                                    .entry(std::format!("{medium:?} {mtu} {}", a6.len()))
                                    .or_insert(0) += v6_len;
                                compared += 1;
                            }
                        }
                    }
                }
            }
        }
        std::println!("compared {compared}; IPv6 addresses IP held: {held6:?}");
        assert!(compared > 100);
    }

    /// RFC 1122 section 3.2.1.3 and RFC 4291 sections 2.5 and 2.7: a host
    /// never holds a loopback, multicast, limited broadcast, unspecified or
    /// directed broadcast IPv4 address, an IPv4 prefix longer than 32, or a
    /// multicast, unspecified or loopback IPv6 address. `configure` refuses
    /// such a list and changes nothing.
    #[test]
    fn configure_refuses_addresses_a_host_may_not_hold() {
        let held4 = Cidr4 {
            address: 0x0a00_0001,
            prefix: 24,
        };
        let held6 = Cidr6 {
            address: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
            prefix: 64,
        };
        let v4 = |address, prefix| Cidr4 { address, prefix };
        let v6 = |address, prefix| Cidr6 { address, prefix };
        let refused: [(&[Cidr4], &[Cidr6]); 11] = [
            (&[v4(0x7f00_0001, 8)], &[]),
            (&[v4(0xe000_0005, 24)], &[]),
            (&[v4(0xffff_ffff, 32)], &[]),
            (&[v4(0, 0)], &[]),
            (&[v4(0x0a00_00ff, 24)], &[]),
            (&[v4(0x0a00_0001, 40)], &[]),
            (&[held4, v4(0x0a00_00ff, 32)], &[]),
            (&[held4], &[v6(0xff02 << 112 | 1, 64)]),
            (&[held4], &[v6(0, 0)]),
            (&[held4], &[v6(1, 128)]),
            (&[held4], &[v6(held6.address, 129)]),
        ];
        for (a4, a6) in refused {
            let mut stack = ip_stack();
            assert!(apply(&mut stack, &[held4], &[held6]));
            let host = &stack.ip.host;
            let before = (
                host.v4,
                host.v4_len,
                host.v6,
                host.v6_len,
                stack.link.addresses,
                stack.link.addresses_len,
                stack.link.nd.own_len,
                stack.addrs6,
                stack.addrs6_len,
                stack.config_gen,
            );
            assert!(!apply(&mut stack, a4, a6), "{a4:?} {a6:?}");
            let host = &stack.ip.host;
            let after = (
                host.v4,
                host.v4_len,
                host.v6,
                host.v6_len,
                stack.link.addresses,
                stack.link.addresses_len,
                stack.link.nd.own_len,
                stack.addrs6,
                stack.addrs6_len,
                stack.config_gen,
            );
            assert_eq!(before, after, "{a4:?} {a6:?}");
        }
    }
}
