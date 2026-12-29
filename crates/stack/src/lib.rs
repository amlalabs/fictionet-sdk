#![no_std]
//! The link, IP, UDP and TCP layers joined into one stack.
//!
//! A program has an [`InterfaceOf`](iface::InterfaceOf), the link and IP of
//! one device, and a [`SocketSet`](sockets::SocketSet), the TCP and UDP
//! sockets on it. Their calls are the only way to the stack, and the ones the
//! proofs speak of.
//!
//! The layers are crates of their own, each with its own proof. For another
//! stack, join them with core's [`Chain`](fictionet_core::layer::Chain) and
//! [`Pair`](fictionet_core::layer::Pair): this one is
//! `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>`, and `tests/swap.rs` joins four,
//! each with a layer swapped.

/// Every way past the interface and its sockets, refused by the compiler.
#[cfg(doctest)]
mod closed;
/// Separability: layers joined in the wrong order do not compile.
#[cfg(doctest)]
mod compose;

pub mod device;
mod facade;
pub mod iface;
pub mod sockets;
pub mod time;
mod tx;

use fictionet_core::layer::{Arrival, Holds, Layer, Pulled, Takes, Turn};
use fictionet_core::sat_mul_usize;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Above as IpAbove, Arenas as IpArenas, Cidr4, Cidr6,
    Config as IpConfig, FREE, HEADER4, Ip, LENGTH_MAX, Limits as IpLimits, Memory as IpMemory,
    Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_PMTU4, NO_PMTU6, NO_ROUTE4, NO_ROUTE6, PMTU4_SLOTS,
    PMTU6_SLOTS, PathMtu4, Pmtu6, QUEUE, ROUTES as IP_ROUTES, Refusal as IpRefusal, Route4, Route6,
    SLOTS, Slot, data_answered, data_in, mask4, reassembly_bytes, reassembly_data, reply_bytes,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Config as LinkConfig, Link, Medium as LinkMedium, Memory as LinkMemory,
};
use fictionet_layer_udp::{ADDRESSES as UDP_ADDRESSES, Addresses as UdpAddresses};
use time::Duration;

pub(crate) use tx::{EthPlan, IpPlan, LowerStep, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep};

/// High bit reserved on generation stamps so a facade can flag auxiliary
/// (DNS / `DHCPv4`) sockets and detect both config changes and auxiliary
/// sockets in a single comparison.
pub const AUX_GEN_BIT: u64 = 1 << 63;

/// The octets of the reassembly arena a stack on a link of `mtu` needs.
///
/// [`SLOTS`] datagrams of `EMTU_R` octets, `EMTU_R` at least 576 and the
/// link MTU (RFC 1122 section 3.3.2): what `R` of an
/// [`InterfaceOf`](iface::InterfaceOf) is for that
/// link. RFC 9293 section 3.7.1 bounds the MSS TCP offers by what IP
/// receives and reassembles (`MMS_R`). `usize::MAX` when they do not fit a
/// `usize`. No stack is made on a link below 68 octets.
#[must_use]
pub const fn reassembly_arena(mtu: usize) -> usize {
    reassembly_bytes(reassembly_data(mtu))
}

/// The octets of the ICMP message arena a stack on a link of `mtu` needs to
/// keep `messages` messages, 4 to 16.
///
/// Each place has room for the Echo Reply to the longest datagram the arena
/// of [`reassembly_arena`] reassembles ([`reply_bytes`]). A smaller arena
/// keeps fewer messages, and below 4 lowers the MTU ([`arena_mtu`]).
///
/// It is what `MB` of an [`InterfaceOf`](iface::InterfaceOf) is for that
/// link; `usize::MAX` when they do not fit a `usize`. No stack is made on a
/// link below 68 octets.
///
/// # Panics
///
/// If `messages` is less than 4 or more than 16, which no stack keeps. In a
/// constant that is an error of the compiler.
#[must_use]
pub const fn message_arena(mtu: usize, messages: usize) -> usize {
    assert!(
        messages >= SLOTS && messages <= QUEUE,
        "a stack keeps 4 to 16 ICMP messages"
    );
    sat_mul_usize(messages, reply_bytes(reassembly_data(mtu)))
}

/// The largest link MTU an interface with `reassembly` and `messages` octets
/// of arena uses: the longest IPv4 datagram its IP reassembles and answers.
///
/// It is at most the 65,535 octets of the longest datagram (RFC 791 section
/// 3.1).
#[must_use]
pub const fn arena_mtu(reassembly: usize, messages: usize) -> usize {
    let mtu = arena_data(reassembly, messages) + HEADER4;
    if mtu < LENGTH_MAX { mtu } else { LENGTH_MAX }
}

/// How many ICMP messages a stack with `reassembly` and `messages` octets of
/// arena keeps: as many as there is room for with the longest reply to what
/// a slot holds, at least one for each slot and at most [`QUEUE`].
const fn arena_messages(reassembly: usize, messages: usize) -> usize {
    let places = messages / reply_bytes(data_in(reassembly, SLOTS));
    if places < SLOTS {
        SLOTS
    } else if places > QUEUE {
        QUEUE
    } else {
        places
    }
}

/// The most data octets of a datagram a stack with `reassembly` and
/// `messages` octets of arena reassembles: what a slot holds, and no more
/// than it can answer an Echo Request with.
const fn arena_data(reassembly: usize, messages: usize) -> usize {
    let held = data_in(reassembly, SLOTS);
    let answered = data_answered(messages, arena_messages(reassembly, messages));
    if held < answered { held } else { answered }
}

/// The limits of the IP layer on these two arenas.
const fn ip_limits(reassembly: usize, messages: usize) -> IpLimits {
    let mut limits = IpLimits::new(arena_data(reassembly, messages));
    limits.messages = arena_messages(reassembly, messages);
    limits
}

/// The reassembly arena of a stack configured for a 1500-octet link.
pub const STANDARD_REASSEMBLY: usize = reassembly_arena(1500);

/// The ICMP message arena of a stack configured for a 1500-octet link, for
/// 16 messages.
pub const STANDARD_MESSAGES: usize = message_arena(1500, QUEUE);

pub use fictionet_layer_ip::{
    GivenAddrs, GivenRoute, GivenRoutes, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT,
    NO_GIVEN_ROUTE, Routing,
};

/// `count`, at most [`IFACE_MAX_ADDR_COUNT`]: the addresses of a list given
/// to [`Stack::configure`] that it reads.
const fn address_count(count: usize) -> usize {
    if count < IFACE_MAX_ADDR_COUNT {
        count
    } else {
        IFACE_MAX_ADDR_COUNT
    }
}

/// Replaces IP's static routes with `routing`'s at `now`.
#[cold]
#[inline(never)]
fn install_routes<const R: usize, const MB: usize>(
    host: &mut fictionet_layer_ip::Host<IpArena<R, MB>>,
    now: u64,
    routing: &Routing,
) {
    host.clear_routes4();
    let mut at = 0;
    while (at < routing.routes4_len) & (at < IFACE_MAX_ROUTE_COUNT) {
        let _ = host.add_route4(now, routing.routes4[at]);
        at += 1;
    }
    host.clear_routes6();
    let mut at = 0;
    while (at < routing.routes6_len) & (at < IFACE_MAX_ROUTE_COUNT) {
        let _ = host.add_route6(now, routing.routes6[at]);
        at += 1;
    }
}

/// The IP layer's memory in an interface: fixed-size arrays for every table
/// and byte arena, requiring no heap allocation; `R` octets of reassembly
/// arena and `MB` of ICMP messages.
#[derive(Clone)]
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

/// The count after `count` copies of the configuration: one more, with
/// [`AUX_GEN_BIT`] cleared, and never 0, the count of sockets that have
/// taken no copy.
const fn next_config_gen(count: u64) -> u64 {
    let next = count.wrapping_add(1) & !AUX_GEN_BIT;
    if next == 0 { 1 } else { next }
}

/// Builds the stack's link layer on `arenas`: it holds as many neighbours of
/// each family as they have places.
fn link_layer<LM: LinkMemory>(
    arenas: LinkArenas<LM>,
    medium: LinkMedium,
    address: [u8; 6],
    mtu: u32,
    sources: fictionet_layer_link::Sources,
) -> Option<Link<LM>> {
    let config = LinkConfig {
        neighbours: arenas.neighbours.as_ref().len(),
        neighbours6: arenas.neighbours6.as_ref().len(),
        ..LinkConfig::DEFAULT
    };
    Link::new(&config, arenas, medium, address, sources, mtu)
}

/// Builds the stack's IP layer on fixed-size arrays with zero heap
/// allocation, each slot holding the data its share of `R` octets holds and
/// each ICMP message its share of `MB`; `None` when that cannot reassemble a
/// datagram of the link's MTU or keep an ICMP message of it, or a share is
/// past what a datagram carries (RFC 1122 section 3.3.2, RFC 791 section
/// 3.1: `limits_valid`), or when the MTU is below 68. `Ip::new` checks both.
#[allow(
    clippy::large_stack_arrays,
    reason = "the reassembly arena is a field of the stack, which owns its memory without a heap"
)]
fn ip_layer<const R: usize, const MB: usize>(
    mtu: usize,
    ipv4_ids: [u8; 32],
) -> Option<Ip<IpArena<R, MB>>> {
    let limits = ip_limits(R, MB);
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
    let mut config = IpConfig::new(mtu);
    config.ipv4_id_key = ipv4_ids;
    Ip::new(config, &limits, arenas)
}

/// Returns whether `address` appears in `addrs4[..len]`.
const fn contains_addr4(addrs4: &[Cidr4; IFACE_MAX_ADDR_COUNT], len: usize, address: u32) -> bool {
    let limit = if len < IFACE_MAX_ADDR_COUNT {
        len
    } else {
        IFACE_MAX_ADDR_COUNT
    };
    let mut found = false;
    let mut at = 0;
    while at < limit {
        if addrs4[at].address == address {
            found = true;
        }
        at += 1;
    }
    found
}

/// How many of the IPv4 addresses `link` holds, from the first on, are those
/// of `addrs4[..len]` in the same order. The link holds one given twice once.
fn kept_addrs4<LM: LinkMemory>(
    link: &Link<LM>,
    addrs4: &[Cidr4; IFACE_MAX_ADDR_COUNT],
    len: usize,
) -> usize {
    let mut kept = 0;
    let mut at = 0;
    while (at < len) & (kept < link.addresses_len) {
        let place = link.place4(addrs4[at].address);
        if place > kept {
            return kept;
        }
        if place == kept {
            kept += 1;
        }
        at += 1;
    }
    kept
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
pub(crate) struct Stack<
    LM: LinkMemory,
    const R: usize = STANDARD_REASSEMBLY,
    const MB: usize = STANDARD_MESSAGES,
> {
    /// Single monotonic millisecond clock watermark: every time entry clamps
    /// incoming timestamps to `max(raw_now_ms, last_now)`.
    last_now: u64,
    /// Cached earliest link timer (`min(link.due, link.arp_due)`), refreshed
    /// whenever a cold link operation may update ND or ARP timers.
    link_due: u64,
    /// Counts the copies made of IP's addresses and sizes, so that sockets see
    /// each one: up by one at every `copied`, never 0, [`AUX_GEN_BIT`] clear.
    config_gen: u64,
    /// IP's count of changes to its IPv6 addresses and default router
    /// (`Configured6::changes`) when `sources`, `addresses` and `sizes`
    /// were last copied from IP.
    generation: u64,
    /// The first assigned address of each family.
    sources: (u32, u128),
    /// Every assigned address of each family UDP may send from, `0` in
    /// empty places.
    addresses: UdpAddresses,
    /// IP's `MMS_S` to an IPv4 and an IPv6 destination (RFC 1122 section 3.3.3).
    sizes: (usize, usize),
    link: Link<LM>,
    ip: Ip<IpArena<R, MB>>,
    /// Which transport goes first at the next egress step: TCP's turn
    /// (`Turn::First`) or UDP's, as core's `Pair` takes them in turn.
    turn: Turn,
    /// How far the egress is with the lookups that would take a known
    /// neighbour's place.
    lookups: Lookups,
}

impl<LM: LinkMemory, const R: usize, const MB: usize> Clone for Stack<LM, R, MB>
where
    Link<LM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            last_now: self.last_now,
            link_due: self.link_due,
            config_gen: self.config_gen,
            generation: self.generation,
            sources: self.sources,
            addresses: self.addresses,
            sizes: self.sizes,
            link: self.link.clone(),
            ip: self.ip.clone(),
            turn: self.turn,
            lookups: self.lookups,
        }
    }
}

#[cfg(test)]
extern crate std;
#[cfg(test)]
use std::alloc::Global;

/// The stack of a host, as the tests make it.
#[cfg(test)]
type HostStack = Stack<fictionet_layer_link::OwnedLink<Global>>;

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
#[cfg(test)]
fn host_arenas() -> fictionet_layer_link::Arenas<fictionet_layer_link::OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        fictionet_block::Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        fictionet_block::Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        fictionet_block::Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
    )
}

/// The lookups that would take the place of a neighbour whose link address is
/// known. They come after all other output, so that what waited for the address
/// goes first (RFC 4861 section 7.2.2: "Once address resolution completes, the
/// node transmits any queued packets").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lookups {
    /// Other output goes first; no lookup is put off.
    Last,
    /// Other output goes first; a lookup is put off.
    PutOff,
    /// Nothing else can go: they take their places.
    Now,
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

impl<LM: LinkMemory, const R: usize, const MB: usize> Stack<LM, R, MB> {
    /// Creates a new stack on `link_arenas`, for `medium`, hardware `address`, IP `mtu`, the
    /// link's entropy sources `sources`, and initial millisecond clock
    /// `initial_now_ms`.
    ///
    /// Returns `None` if the underlying link or IP constructor rejects the
    /// parameters. The device IP MTU must be between 68 octets and what the
    /// stack's arenas take, [`arena_mtu(R, MB)`][arena_mtu]: its IP reassembles
    /// datagrams of that MTU and keeps ICMP messages of it. Below 68 octets
    /// no stack is made (RFC 791 section 3.2).
    #[must_use]
    pub fn new(
        link_arenas: LinkArenas<LM>,
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        ipv4_ids: fictionet_core::Ipv4IdKey,
        initial_now_ms: u64,
    ) -> Option<Self> {
        if mtu > fictionet_layer_link::MAX_DEVICE_MTU as usize {
            return None;
        }
        #[allow(
            clippy::cast_possible_truncation,
            reason = "checked above against MAX_DEVICE_MTU (65535)"
        )]
        let Some(link) = link_layer(link_arenas, medium, address, mtu as u32, sources) else {
            return None;
        };
        let Some(ip) = ip_layer(mtu, ipv4_ids.into_key()) else {
            return None;
        };
        // The empty configuration is made at time zero, before the clock starts.
        let mut stack = Self {
            last_now: 0,
            link_due: u64::MAX,
            config_gen: 1,
            generation: 0,
            sources: (0, 0),
            addresses: UdpAddresses::NONE,
            sizes: (0, 0),
            link,
            ip,
            turn: Turn::First,
            lookups: Lookups::Last,
        };
        let _ = stack.configure(
            &[NO_CIDR4; IFACE_MAX_ADDR_COUNT],
            0,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE,
        );
        stack.last_now = initial_now_ms;
        stack.link.advance(initial_now_ms);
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
    /// `max(raw_now_ms, self.last_now)` and returns it. The layers' own
    /// clocks move when they are next called at it, as in core's join.
    #[allow(
        clippy::inline_always,
        reason = "single-point clock clamp stays inline in poll entry points"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn advance_clock(&mut self, raw_now_ms: u64) -> u64 {
        let now = self.clamped_now(raw_now_ms);
        self.last_now = now;
        now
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

    /// Of the addresses the host holds now, the one to send to `remote` from
    /// (RFC 1122 sections 3.3.4.3 and 4.1.3.5, RFC 6724 section 5), if it
    /// holds one of the family. An IPv6 address under test or found to be a
    /// duplicate is not held (RFC 4862 sections 5.4 and 5.4.5).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "keeps a UDP send fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn source_for(&self, remote: fictionet_core::Address) -> Option<fictionet_core::Address> {
        use fictionet_core::Address;
        let host = &self.ip.host;
        match remote {
            Address::V4(o) => {
                let remote = u32::from_be_bytes(o);
                match fictionet_layer_ip::select_source4(&host.v4, host.v4_len, remote) {
                    Some(source) => Some(Address::V4(source.to_be_bytes())),
                    None => None,
                }
            }
            Address::V6(o) => match host.source_for6(u128::from_be_bytes(o)) {
                Some(source) => Some(Address::V6(source.to_be_bytes())),
                None => None,
            },
        }
    }

    /// Whether the last datagram went to `remote`, and its next hop still
    /// stands. A datagram from a source that [`Self::holds_source`] takes then
    /// has a next hop too, and [`Self::reaches`] need not look for it: a
    /// program mostly sends where it sent before.
    #[must_use]
    #[inline]
    pub const fn went(&self, remote: &fictionet_core::Address) -> bool {
        use fictionet_core::Address;
        match remote {
            Address::V4(d) => self.ip.host.went4(u32::from_be_bytes(*d)),
            Address::V6(d) => self.ip.host.went6(u128::from_be_bytes(*d), self.last_now),
        }
    }

    /// Whether IP has a next hop for a datagram from `source` to `remote`, by
    /// the routes it has at the stack's clock. None between two families.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn reaches(
        &self,
        source: fictionet_core::Address,
        remote: fictionet_core::Address,
    ) -> bool {
        use fictionet_core::Address;
        let host = &self.ip.host;
        match (source, remote) {
            (Address::V4(s), Address::V4(d)) => {
                host.reaches4(u32::from_be_bytes(s), u32::from_be_bytes(d), self.last_now)
            }
            (Address::V6(_), Address::V6(d)) => host
                .next_hop6_at(u128::from_be_bytes(d), self.last_now)
                .is_some(),
            _ => false,
        }
    }

    /// Whether a datagram may go from `local` now: IP holds it, or under
    /// `any_ip` UDP's rule takes it (any nonzero unicast address, IP then
    /// deciding; `fictionet_layer_udp::holds` over no address). RFC 1122
    /// section 3.2.1.3: the source "MUST be one of its own IP addresses".
    #[must_use]
    #[inline]
    pub fn holds_source(&self, local: &fictionet_core::Address) -> bool {
        let held = match *local {
            fictionet_core::Address::V4(o) => self.ip.host.holds4(u32::from_be_bytes(o)),
            fictionet_core::Address::V6(o) => self.ip.host.holds6(u128::from_be_bytes(o)),
        };
        if held {
            return true;
        }
        let none = UdpAddresses {
            v4: [0; UDP_ADDRESSES],
            v6: [0; UDP_ADDRESSES],
            any_ip: self.ip.any_ip(),
        };
        fictionet_layer_udp::holds(0, 0, &none, local)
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

    /// The packet reassembly timeout, or the longest duration when its
    /// milliseconds do not fit one.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        Duration::from_millis(self.ip.reassembly_timeout_ms())
    }

    /// Whether IP takes datagrams for addresses it does not hold whose
    /// static route points at one of its own
    /// ([`iface::InterfaceOf::set_any_ip`]).
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.ip.any_ip()
    }

    /// Turns `any_ip` on or off, before the sockets hear of it
    /// ([`iface::InterfaceOf::set_any_ip`]).
    #[cold]
    #[inline(never)]
    pub(crate) fn set_any_ip(&mut self, any_ip: bool) {
        self.ip.set_any_ip(self.last_now, any_ip);
        self.copied();
    }

    /// Sets whether this stack receives its own transmissions over the link.
    /// With it on, IP takes a datagram from one of its own IPv4 addresses and
    /// an IPv6 packet to an interface-local group (`ff01::/16`), and sends
    /// one; with it off, it drops all of them.
    pub const fn set_loopback(&mut self, loopback: bool) {
        self.ip.set_loopback(loopback);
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

    /// Sets the packet reassembly timeout to the whole milliseconds of
    /// `timeout` ([`Ip::set_reassembly_timeout_ms`]): `false`, and the
    /// timeout kept, when that is zero.
    #[must_use]
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) -> bool {
        self.ip.set_reassembly_timeout_ms(timeout.total_millis())
    }

    /// Sets the hardware address: on Ethernet one neither all-zero nor a
    /// group, on IP none. `false`, with nothing changed, for any other.
    pub const fn set_hardware_addr(&mut self, address: Option<[u8; 6]>) -> bool {
        self.link.set_hardware_addr(address)
    }

    /// The hardware address: the link's on Ethernet, none on IP.
    #[must_use]
    pub const fn hardware_addr(&self) -> Option<[u8; 6]> {
        self.link.hardware_addr()
    }

    /// Applies IPv4/IPv6 interface addresses, default gateways and static
    /// routes to the link and IP layers at the stack's current monotonic
    /// clock (`last_now`), as the difference from what they hold: an address
    /// held already keeps its state, a new IPv6 one is tested first, one left
    /// out is withdrawn. A learned path MTU stays; a learned Redirect stays
    /// while it stands, and an owed ICMP message while the host may send
    /// from its source, by its new next hop (`Ip::set_gateway4`). Returns `false` and changes nothing if a
    /// host may not hold the addresses (IP's rule, `Ip::addrs_valid`: RFC
    /// 1122 section 3.2.1.3, RFC 4291 sections 2.5 and 2.7).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub(crate) fn configure(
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
        // Every question below is asked at one time: IP's clock comes first.
        let host = &mut self.ip.host;
        host.set_now(now);
        let redirect = host.take_redirect4(now);
        host.v4_len = 0;
        let link = &mut self.link;
        // As for IPv6 below: the addresses left out go first, and one the link
        // holds already stays, with the ARP replies queued for it. The first
        // address is the sender of the link's ARP requests, so the ones out of
        // the order given are installed again, which puts each last.
        let mut at = 0;
        while at < link.addresses_len {
            let held = link.addresses.as_ref()[at];
            if contains_addr4(addrs4, len4, held) {
                at += 1;
            } else {
                link.address4(Address4Request::Withdraw(held));
            }
        }
        let kept = kept_addrs4(link, addrs4, len4);

        let mut broadcasts = [0; LinkConfig::DEFAULT.addresses];
        let mut broadcast_count = 0;
        let mut i = 0;
        while i < len4 {
            let cidr = addrs4[i];
            let added = host.add4(cidr);
            if added && cidr.prefix < 31 && broadcast_count < broadcasts.len() {
                broadcasts[broadcast_count] = cidr.address | !mask4(cidr.prefix);
                broadcast_count += 1;
            }
            if !contains_addr4(addrs4, i, cidr.address) & (link.place4(cidr.address) >= kept) {
                link.address4(Address4Request::Install(cidr.address));
            }
            i += 1;
        }
        let broadcasts = &broadcasts[..broadcast_count];
        if !link.has_ipv4_broadcasts(broadcasts) {
            link.set_ipv4_broadcasts(broadcasts);
        }

        // The addresses left out go first, so the new ones find their
        // places. One the link holds already keeps its state, its test not
        // started over.
        let mut at = 0;
        while at < link.nd.own_len {
            let held = link.nd.own.as_ref()[at].address;
            if contains_addr6(addrs6, len6, held) {
                at += 1;
            } else {
                link.request(now, AddressRequest::Withdraw(held));
            }
        }
        let mut j = 0;
        while j < len6 {
            let address = addrs6[j].address;
            if link.nd.own_place(address) == link.nd.own_len {
                let install = AddressRequest::Install {
                    address,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                };
                link.request(now, install);
            }
            j += 1;
        }
        install_routes(host, now, routing);
        self.ip.configured();
        self.ip.set_gateway4(now, routing.gateway4, redirect);
        self.ip.configure6(now, &addrs6[..len6], routing.gateway6);
        self.copied();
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

    /// Recomputes what the stack keeps of IP's addresses and sizes for the
    /// transports' configuration (`sources`, `addresses`, `sizes`,
    /// `config_gen`).
    #[cold]
    #[inline(never)]
    const fn copied(&mut self) {
        self.generation = self.ip.host.configured6().changes;
        self.sources = self.first_addresses();
        self.addresses = self.all_addresses();
        let mtu = self.ip.mtu();
        self.sizes = (
            mtu.saturating_sub(HEADER4),
            if self.link.ipv6_disabled() {
                0
            } else {
                mtu.saturating_sub(fictionet_layer_ip::HEADER6)
            },
        );
        self.config_gen = next_config_gen(self.config_gen);
    }

    /// Copies IP's IPv6 addresses and default router again once IP took a
    /// change of them from the link; returns whether anything changed.
    #[allow(
        clippy::inline_always,
        reason = "generation check runs at the end of egress_loop and stays a single compare"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) const fn sync6(&mut self) -> bool {
        if self.ip.host.configured6().changes == self.generation {
            return false;
        }
        self.copied();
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

    /// Learns that the IPv4 neighbor `address` is at the link address
    /// `link` (RFC 826's merge, as for an ARP packet from it), so a
    /// datagram to it goes there with no ARP request: a DHCP server's reply
    /// to the address it gives a client that cannot answer ARP for it yet
    /// (RFC 2131 section 4.1: "the server unicasts DHCPOFFER and DHCPACK
    /// messages to the client's hardware address and 'yiaddr' address").
    /// IP and the transports in `upper` may then send what they were told
    /// to wait for, as after an ARP packet the link took.
    #[cold]
    #[inline(never)]
    pub fn learn_neighbour4<U: Upper>(&mut self, upper: &mut U, address: u32, link: [u8; 6]) {
        let _ = self.link.learn(
            address,
            link,
            self.last_now,
            fictionet_layer_link::Insert::Yes,
            fictionet_layer_link::Announced::No,
        );
        self.sync_link_due();
        self.link_took(upper);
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
    pub(crate) const fn first_addresses(&self) -> (u32, u128) {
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
    pub(crate) const fn all_addresses(&self) -> UdpAddresses {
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
            any_ip: self.ip.any_ip(),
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

    /// The records the link owes IP with no input (RFC 4861/4862 address
    /// reports, link parameters, an unreachable next hop), each taken by
    /// IP; each one IP takes may let the transports send what they were
    /// told to wait for (`Upper::unblocked`), as core's `pull_through`
    /// does for a record taken on the way.
    #[cold]
    #[inline(never)]
    fn drain_link_up<U: Upper>(&mut self, upper: &mut U) {
        let now = self.last_now;
        let mut done = false;
        while !done {
            match self.link.pull(now) {
                Pulled::Up(record) => {
                    let taken = deliver_link_up_notice(&mut self.ip, now, record);
                    debug_assert!(taken);
                    if let Some(hop) = self.ip.take_failed_v6() {
                        upper.failed_v6(now, hop);
                    }
                    upper.unblocked();
                }
                Pulled::Taken => upper.unblocked(),
                Pulled::Nothing => done = true,
            }
        }
        self.sync_link_due();
    }

    /// What the layers owe up with no input, as core's join pulls it until
    /// nothing is owed: the link's records to IP, then the transports'
    /// records to their users (`Upper::pull`). IP owes nothing up.
    #[allow(
        clippy::inline_always,
        reason = "two compares when nothing is owed, on every frame and every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn pull<U: Upper>(&mut self, upper: &mut U) -> bool {
        let linked = (self.link.owed_up_len > 0) | (self.last_now >= self.link_due);
        if linked {
            self.drain_link_up(upper);
        }
        upper.pull(self.last_now);
        linked
    }

    /// Pulls what the layers owe up at the current clamped clock
    /// (`self.last_now`), then copies IP's IPv6 addresses for the
    /// transports' configuration when a record the link owed IP changed
    /// them, on this pull or an arrival's; returns whether they changed.
    #[allow(
        clippy::inline_always,
        reason = "a few compares when nothing is owed, on every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn poll_maintenance_now<U: Upper>(&mut self, upper: &mut U) -> bool {
        let _ = self.pull(upper);
        self.sync6()
    }

    /// Earliest millisecond deadline at which the lower stack (link or IP) has
    /// scheduled work, or `u64::MAX` for never: the earlier of the link's
    /// and IP's `wake`, as core's chain answers it.
    #[must_use]
    pub fn lower_wake(&self) -> u64 {
        let a = self.link.wake();
        let b = self.ip.wake();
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
}

/// Upper transport consumer above [`Stack`]'s link and IP layers.
///
/// [`sockets::SocketSet`] is the one a program has.
pub(crate) trait Upper {
    /// Takes one IP-delivered datagram or ICMP error at `now`; returns
    /// `Some(refusal)` if no transport or port accepts it.
    fn arrive<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>>;

    /// The layers below took an arrival themselves (ARP, Neighbor
    /// Discovery, an ICMP message for IP, a datagram IP dropped) or IP took
    /// a record the link owed it: what the transports were told to wait for
    /// may go now (`Layer::unblocked`, as core's join tells its upper layer).
    fn unblocked(&mut self) {}

    /// Delivers a failed IPv6 neighbor resolution to the waiting transports.
    fn failed_v6(&mut self, _now: u64, _hop: u128) {}

    /// What a transport took of the ICMP error last handed to it: the path
    /// a Fragmentation Needed or Packet Too Big about a packet it sent
    /// reports (TCP: quoting a sequence number in SND.UNA up to SND.MAX;
    /// UDP: from one of its sockets), so IP lowers the path MTU
    /// (`Learns`, RFC 1191 section 3, RFC 8201 section 4). Asking clears it.
    /// Upper layers that take no such error answer `None`, and IP learns no
    /// path from them.
    fn too_big_taken(&mut self) -> Option<fictionet_interface_datagrams::TooBig> {
        None
    }

    /// Pulls what the transports owe their users with no input (TCP's
    /// reports, then UDP's send errors and refusals) until nothing is
    /// owed, as core's `Pair` pulls the first layer's, then the second's.
    fn pull(&mut self, _now: u64) {}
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

/// Delivers a held IP reassembly datagram to `upper` and releases the slot,
/// as core's `held_through` does: IP is told what the transport learned from
/// it once the slot is gone.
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
    ip.release(now, refused);
    error_taken(ip, upper, now);
}

/// `upper` took a record IP handed up: if it was an ICMP error reporting a
/// path that a transport took as about a packet it sent, IP learns that
/// path (core's `teach`). Asking clears what the transport said.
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

/// Answers the transport's refusal before any later IP or transport work.
#[allow(
    clippy::inline_always,
    reason = "keeps the refusal in the ingress path"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
fn answer_ip_refusal<const R: usize, const MB: usize>(
    ip: &mut Ip<IpArena<R, MB>>,
    now: u64,
    refusal: Option<IpRefusal<'_>>,
) {
    if let Some(why) = refusal {
        ip.refused(now, why);
    }
}

/// Delivers one IP packet from the link layer through `ip` and `upper`.
///
/// A record IP hands up goes to `upper`, whose refusal IP answers; a
/// transport learns a path only from an ICMP error, so only after one is
/// IP told what it learned. When a route ends by the packet's time, and
/// when IP takes the packet itself, the transports may send what waited
/// (`Upper::unblocked`). IP's refusal is the link's to answer, and is
/// answered.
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
    if ip.route_ends(now) {
        upper.unblocked();
    }
    match ip.arrive(now, packet) {
        Arrival::Up(handed) => {
            let error = is_error(&handed);
            answer_ip_refusal(ip, now, upper.arrive(now, handed));
            if error {
                error_taken(ip, upper, now);
            }
            None
        }
        Arrival::Held => {
            deliver_ip_held(ip, upper, now);
            None
        }
        Arrival::Refused(why) => Some(why),
        Arrival::Done => {
            upper.unblocked();
            None
        }
    }
}

impl<LM: LinkMemory, const R: usize, const MB: usize> Stack<LM, R, MB> {
    /// The link took a frame itself (ARP, Neighbor Discovery, one dropped):
    /// IP, and then the transports, may send what they were told to wait
    /// for, as core's chain tells its upper layers.
    #[cold]
    #[inline(never)]
    pub(crate) fn link_took<U: Upper>(&mut self, upper: &mut U) {
        self.ip.unblocked();
        upper.unblocked();
    }

    /// IP refused a packet the link handed up: the link answers the
    /// refusal, and the transports may send what waited.
    #[cold]
    #[inline(never)]
    fn ip_refused<U: Upper>(
        &mut self,
        upper: &mut U,
        now: u64,
        why: fictionet_interface_packets::Taken,
    ) {
        self.link.refused(now, why);
        upper.unblocked();
    }

    /// Delivers one received frame up through link, IP, and `upper` in a
    /// right-associated pass at the stack's current clamped clock
    /// (`last_now`), as core's chain does with `arrive`. What the layers
    /// then owe up waits for the caller's [`Self::pull`].
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll keeps RX fused across link, IP, and transports"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        match self.link.arrive(now, Wire { bytes: frame }) {
            Arrival::Up(packet) => {
                if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                    self.ip_refused(upper, now, why);
                }
            }
            Arrival::Done => self.link_took(upper),
            // The link holds no frame of its own (`Link::held` is `None`):
            // the chain lets go of nothing and tells the transports.
            Arrival::Held => upper.unblocked(),
            Arrival::Refused(_) => {}
        }
        self.sync_link_due();
    }

    /// Out-of-line fallback for every frame but a unicast IPv4 one (ARP,
    /// IPv6, broadcast, multicast, short, cut or over-long frames).
    #[cold]
    #[inline(never)]
    fn deliver_frame_slow<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        self.deliver_frame(upper, frame);
    }

    /// Delivers one received frame on a bare IP medium, keeping the IPv4 hot
    /// path free of Ethernet and IPv6 framing code: an IPv4 packet within
    /// the receive limit is what the link hands up for it (`arrive_ip`).
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<true> keeps bare-IP RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_ip<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        if !frame.is_empty() && frame.len() <= self.link.receive_limit() && (frame[0] >> 4) == 4 {
            let packet = fictionet_interface_packets::ToIp::Packet(
                fictionet_interface_packets::IpInput::Ipv4 {
                    bytes: frame,
                    link: fictionet_interface_packets::LinkCast::Unicast,
                },
            );
            if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                self.ip_refused(upper, now, why);
            }
            self.sync_link_due();
        } else {
            self.deliver_frame_slow(upper, frame);
        }
    }

    /// Delivers one received frame on an Ethernet medium, taking a fast path
    /// for unicast IPv4 frames of at least the 60-octet minimum and at most
    /// the 1996-octet envelope addressed to this interface (what the link's
    /// `arrive` decides inline for them, `unicast4_here`) and falling back
    /// to [`Self::deliver_frame`] for ARP, IPv6, broadcast, multicast, short
    /// frames, or jumbo frames, which the link takes up to its device MTU.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<false> keeps Ethernet unicast IPv4 RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_eth<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        let addr = self.link.address;
        if (frame.len() >= fictionet_layer_link::MIN_FRAME)
            && (frame.len() <= fictionet_layer_link::ENVELOPE)
            && (frame.len() <= self.link.receive_limit())
            && ((u16::from_be_bytes([frame[12], frame[13]]) == 0x0800)
                & ((frame[0] & 1) == 0)
                & (u32::from_be_bytes([frame[0], frame[1], frame[2], frame[3]])
                    == u32::from_be_bytes([addr[0], addr[1], addr[2], addr[3]]))
                & (u16::from_be_bytes([frame[4], frame[5]])
                    == u16::from_be_bytes([addr[4], addr[5]])))
        {
            self.link.advance(now);
            let packet = fictionet_interface_packets::ToIp::Packet(
                fictionet_interface_packets::IpInput::Ipv4 {
                    bytes: &frame[fictionet_layer_link::HEADER..],
                    link: fictionet_interface_packets::LinkCast::Unicast,
                },
            );
            if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                self.ip_refused(upper, now, why);
            }
            self.sync_link_due();
        } else {
            self.deliver_frame_slow(upper, frame);
        }
    }
}

/// The transports of a test's stack with no socket set: none takes a record.
#[cfg(test)]
pub(crate) struct NoTransports;

#[cfg(test)]
impl Upper for NoTransports {
    fn arrive<'a>(&mut self, _now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>> {
        Some(fictionet_core::layer::PairRefusal::Neither(above))
    }
}

/// The tests name the crate as a program does.
#[cfg(test)]
extern crate self as fictionet_stack;

#[cfg(test)]
mod tests {
    mod configure_config;
    mod configure_redirect;
    mod driven;
    mod driven_step;
    mod egress;
    mod family_order;
    mod glue_chain;
    mod link_decision;
    mod open_stack_init;
    mod own;
    mod redirect_keep;
    mod transports;

    extern crate std;

    use super::*;
    use fictionet_layer_link::OwnedLink;

    /// A stack with `R` and `MB` octets of arena on a device of `mtu`.
    fn configured<const R: usize, const MB: usize>(
        medium: LinkMedium,
        mtu: usize,
    ) -> Option<Stack<OwnedLink<Global>, R, MB>> {
        Stack::new(
            host_arenas(),
            medium,
            [2, 0, 0, 0, 0, 1],
            mtu,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
            0,
        )
    }

    #[test]
    fn stack_footprint_tracks_its_configured_arenas() {
        type Standard = Stack<OwnedLink<Global>, STANDARD_REASSEMBLY, STANDARD_MESSAGES>;
        type Jumbo =
            Stack<OwnedLink<Global>, { reassembly_arena(9000) }, { message_arena(9000, 16) }>;
        assert_eq!(size_of::<HostStack>(), size_of::<Standard>());

        let arena_growth = reassembly_arena(9000) - STANDARD_REASSEMBLY + message_arena(9000, 16)
            - STANDARD_MESSAGES;
        let stack_growth = size_of::<Jumbo>() - size_of::<Standard>();
        // Layout padding can vary with the target, but the footprint must
        // grow by the configured arenas rather than a fixed jumbo allocation.
        let padding = 2 * align_of::<Jumbo>();
        assert!(stack_growth.abs_diff(arena_growth) <= padding);
    }

    /// The stack's arenas take their size from its configuration: one for
    /// a 1500-octet link takes device MTUs up to 1500, one for a 9000-octet
    /// link up to 9004, the whole blocks of eight octets its slots hold and
    /// the IPv4 header, and each refuses a larger one, which its IP could
    /// not reassemble (RFC 1122 section 3.3.2; RFC 9293 section 3.7.1,
    /// MUST-67: the MSS TCP offers from the MTU must be received and
    /// reassembled). `MMS_R` is what the arena reassembles.
    #[test]
    fn a_device_mtu_past_what_the_arenas_take_is_refused() {
        const JUMBO_REASSEMBLY: usize = reassembly_arena(9000);
        const M9: usize = message_arena(9000, 16);
        assert_eq!((STANDARD_REASSEMBLY, STANDARD_MESSAGES), (7172, 24_320));
        assert_eq!((JUMBO_REASSEMBLY, M9), (40940, 144_384));
        assert_eq!(arena_mtu(STANDARD_REASSEMBLY, STANDARD_MESSAGES), 1500);
        assert_eq!(arena_mtu(JUMBO_REASSEMBLY, M9), 9004);
        for medium in [LinkMedium::Ethernet, LinkMedium::Ip] {
            for mtu in [68, 576, 1500] {
                let stack = configured::<STANDARD_REASSEMBLY, STANDARD_MESSAGES>(medium, mtu)
                    .expect("a device MTU the arenas take");
                assert_eq!(stack.ip.reasm.data_max, 1480);
                assert_eq!(stack.ip.max_sizes4(0, (0, 0, 0)).0, 1480);
            }
            for mtu in [68, 1500, 9000, 9004] {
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
            for mtu in [9005, 65535] {
                assert!(
                    configured::<JUMBO_REASSEMBLY, M9>(medium, mtu).is_none(),
                    "{mtu}"
                );
            }
        }
    }

    /// `ip_layer` makes the IP layer exactly when the device MTU is at least
    /// 68 and `limits_valid` accepts the limits it computes from the arenas
    /// at that MTU, and the
    /// layer's payload limits are the MTU less each family's header (the
    /// statement of `tcp_mss_fits_ip_payload_max_rfc` and
    /// `ip_layer_none_of_limits_invalid`).
    #[test]
    fn ip_layer_answers_as_limits_valid_does() {
        fn check<const R: usize, const MB: usize>() {
            let limits = ip_limits(R, MB);
            for mtu in (0..=9100).chain([65_535, 65_536, 70_000]) {
                let made = ip_layer::<R, MB>(mtu, [3; 32]);
                assert_eq!(
                    made.is_some(),
                    mtu >= 68 && fictionet_layer_ip::limits_valid(&limits, mtu),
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
        check::<{ reassembly_arena(9000) }, { message_arena(9000, 16) }>();
        check::<STANDARD_REASSEMBLY, { message_arena(9000, 16) }>();
        check::<{ reassembly_arena(9000) }, STANDARD_MESSAGES>();
        check::<600, 1200>();
    }

    /// The longest ICMP message kept answers the longest datagram
    /// reassembled, whichever of the two arenas is the larger.
    #[test]
    fn a_message_is_as_long_as_the_longest_datagram_reassembled() {
        fn sizes<const R: usize, const MB: usize>() -> (usize, usize) {
            let stack = configured::<R, MB>(LinkMedium::Ethernet, 1500).unwrap();
            (stack.ip.reasm.data_max, stack.ip.host.icmp.size)
        }
        const JUMBO_REASSEMBLY: usize = reassembly_arena(9000);
        const JUMBO_MESSAGES: usize = message_arena(9000, 16);
        assert_eq!(sizes::<JUMBO_REASSEMBLY, JUMBO_MESSAGES>(), (8984, 9024));
        assert_eq!(sizes::<JUMBO_REASSEMBLY, STANDARD_MESSAGES>(), (6040, 6080));
        assert_eq!(sizes::<STANDARD_REASSEMBLY, JUMBO_MESSAGES>(), (1480, 1520));
    }

    #[test]
    fn ipv6_sync_preserves_ipv4_redirect() {
        let mut stack = HostStack::new(
            host_arenas(),
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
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
        stack.ip.configure6(0, &[], 0);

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
        let mut stack = HostStack::new(
            host_arenas(),
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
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
        let _ = stack.poll_maintenance_now(&mut NoTransports);
        assert!(stack.ip.host.holds6(source));

        assert!(
            stack
                .ip
                .host
                .emit_mld_report(0xff02_0000_0000_0000_0000_0000_0000_0003, true)
        );
        assert!(stack.ip.host.emit_igmp_report(ipv4_group));
        assert!(stack.configure(
            &addresses4,
            1,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE
        ));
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
        const MB: usize = message_arena(65_535, 4);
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

    fn ip_stack() -> HostStack {
        HostStack::new(
            host_arenas(),
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
            0,
        )
        .unwrap()
    }

    /// Calls `configure` with `a4` and `a6` and no routes.
    fn apply(stack: &mut HostStack, a4: &[Cidr4], a6: &[Cidr6]) -> bool {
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
             icmp={}/{}/{}/{} payload_max={:?} routes4={:?}/{} routes6={:?}/{} default={}/{} now={} \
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
            h.default4,
            h.default6,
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
        stack: &HostStack,
        gateway4: u32,
        gateway6: u128,
    ) -> Option<Ip<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>> {
        let host = &stack.ip.host;
        let mut config = IpConfig::new(stack.ip.mtu());
        config.gateway4 = gateway4;
        config.ipv4_id_key = [3; 32];
        config.gateway6 = gateway6;
        config.loopback = stack.ip.loopback();
        let limits = ip_limits(STANDARD_REASSEMBLY, STANDARD_MESSAGES);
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
        let mut stack = HostStack::new(
            host_arenas(),
            medium,
            [2, 0, 0, 0, 0, 1],
            mtu,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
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
                *stack.ip.host.configured6(),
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
                *stack.ip.host.configured6(),
                stack.config_gen,
            );
            assert_eq!(before, after, "{a4:?} {a6:?}");
        }
    }

    /// IPv4 addresses with their prefixes: the first seven a host may hold.
    const POOL4: [(u32, u8); 12] = [
        (0x0a00_0001, 24),
        (0x0a00_0102, 24),
        (0xc0a8_0105, 16),
        (0xac10_0001, 12),
        (0x0a00_0001, 32),
        (0x0a00_0203, 31),
        (0x6440_0001, 10),
        (0x0a00_00ff, 24),
        (0x7f00_0001, 8),
        (0xe000_0005, 24),
        (0, 0),
        (0x0a00_0001, 40),
    ];

    /// IPv6 addresses with their prefixes: the first five a host may hold.
    const POOL6: [(u128, u8); 9] = [
        (0x2001_0db8_0000_0000_0000_0000_0000_0001, 64),
        (0x2001_0db8_0000_0001_0000_0000_0000_0002, 64),
        (0xfe80_0000_0000_0000_0000_0000_0000_0003, 64),
        (0xfd00_0000_0000_0000_0000_0000_0000_0004, 48),
        (0x2001_0db8_0000_0000_0000_0000_0000_0001, 128),
        (0xff02 << 112 | 1, 64),
        (0, 0),
        (1, 128),
        (0x2001_0db8_0000_0000_0000_0000_0000_0005, 129),
    ];

    /// `configure` refuses a list for one reason only: IP says a host may
    /// not hold the addresses. Whatever the stack already holds, on either
    /// medium and with up to eight addresses of each family, its answer is
    /// `Ip::addrs_valid`'s.
    #[test]
    fn configure_refuses_only_what_ip_refuses() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut draw = |below: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % below
        };
        let (mut taken, mut refused) = (0, 0);
        for medium in [LinkMedium::Ip, LinkMedium::Ethernet] {
            let mut stack = HostStack::new(
                host_arenas(),
                medium,
                [2, 0, 0, 0, 0, 1],
                1500,
                fictionet_layer_link::Sources {
                    nd: fictionet_core::NdSource::new([1; 32]),
                    dad: fictionet_core::DadSource::new([2; 32]),
                },
                fictionet_core::Ipv4IdKey::new([3; 32]),
                0,
            )
            .unwrap();
            for _ in 0..20_000 {
                let mut a4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
                let n4 = draw(IFACE_MAX_ADDR_COUNT + 1);
                for cidr in &mut a4[..n4] {
                    let among = if draw(4) == 0 { POOL4.len() } else { 7 };
                    let (address, prefix) = POOL4[draw(among)];
                    *cidr = Cidr4 { address, prefix };
                }
                let mut a6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
                let n6 = draw(IFACE_MAX_ADDR_COUNT + 1);
                for cidr in &mut a6[..n6] {
                    let among = if draw(4) == 0 { POOL6.len() } else { 5 };
                    let (address, prefix) = POOL6[draw(among)];
                    *cidr = Cidr6 { address, prefix };
                }
                let valid = Ip::<IpArena<STANDARD_REASSEMBLY, STANDARD_MESSAGES>>::addrs_valid(
                    &a4[..n4],
                    &a6[..n6],
                );
                let answer = apply(&mut stack, &a4[..n4], &a6[..n6]);
                assert_eq!(answer, valid, "{:?} {:?}", &a4[..n4], &a6[..n6]);
                if answer {
                    taken += 1;
                } else {
                    refused += 1;
                }
            }
        }
        assert!(taken > 1_000 && refused > 1_000, "{taken} {refused}");
    }
}
