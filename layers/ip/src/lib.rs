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
pub mod igmp;
mod memory;
pub mod mld;
pub mod multicast;
mod reasm;
mod routes;
mod v4;
mod v6;

pub use fictionet_proto_ip::ipv4::FRAGMENT_OFFSET_UNIT;
pub use icmp::{
    BURST, ErrorRate, Icmp, Limit, MESSAGE_MAX, Message, NO_MESSAGE, NO_PEER, PEER_BURST,
    PEER_INTERVAL_MS, PEERS, PER_SECOND, Peer, QUEUE, peer_allows,
};
pub use memory::{Arenas, Layout, Limits, Memory, layout};
pub use multicast::{
    GROUPS, IGMP_PACKET_LEN, MLD_REPORT_PACKET_LEN, NO_GROUP4, NO_GROUP6, has_group4, has_group6,
    is_link_local6, is_reportable_group4, is_reportable_group6, join_group4, join_group6,
    leave_group4, leave_group6, valid_mld_report_source, write_igmp_leave_packet,
    write_igmp_report_packet, write_mld_report_packet,
};
pub use reasm::{
    DATA_MAX, FREE, HEAD, Key, PAGE, PAGE_BYTES, Phase, Reasm, SLOTS, Slot, Version, arena_bytes,
    pages_for, reassembly_bytes,
};
pub use routes::{
    NO_ROUTE4, NO_ROUTE6, ROUTES, Route4, Route6, common_prefix_len6, earliest_expiry4,
    is_unicast4, is_unicast6, lookup4, lookup6, prefer6, scope6, select_source4, select_source6,
};
pub use v4::HEADER as HEADER4;
pub use v6::{HEADER as HEADER6, Problem};

use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, PairRefusal, Pulled, Sending, Takes, call_time,
};
use fictionet_core::{Address, IcmpSource, MILLIS_PER_SECOND, Stream};
use fictionet_interface_datagrams::{
    Datagram, Errored, IpSend, PortUnreachable, SendRefusal, TooBig, Up, Upward, length,
};
use fictionet_interface_packets::{Frame, IpInput, LinkCast, LinkParameters, Taken, ToIp};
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

/// UDP's protocol number (RFC 768).
const UDP: u8 = 17;

/// The most octets a 16-bit length field says.
///
/// RFC 791 3.1: "Total Length is the length of the datagram ... in octets,
/// including internet header and data"; RFC 8200 3: "Payload Length 16-bit
/// unsigned integer".
pub const LENGTH_MAX: usize = 65_535;

/// The longest payload of an IPv4 and an IPv6 datagram on a link of `mtu`.
///
/// Bounded by the length field's limit and `mtu` less the header. IPv6
/// does Path MTU Discovery (RFC 8201): a path starts at the MTU of the
/// first-hop link (RFC 8201 section 5.2: "Initially, the PMTU value for a
/// path is assumed to be the (known) MTU of the first-hop link"), and a
/// Packet Too Big lowers it for its path ([`Host::payload_max6`]).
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

/// The default number of IPv4 path MTU cache entries.
pub const PMTU4_SLOTS: usize = 61;

/// A cached IPv4 path MTU, its destination, and when it expires: the path
/// is back at the link's MTU then (Linux `ip_rt_mtu_expires`).
#[derive(Clone, Copy)]
pub struct PathMtu4 {
    destination: u32,
    mtu: u16,
    expires: u64,
    floor: PathFloor,
}

/// Whether a learned IPv4 path MTU is held at the floor because a router
/// reported less (Linux's locked `min_pmtu`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathFloor {
    /// The reported MTU, at least the floor.
    Above,
    /// A router reported less than the floor: datagrams to the
    /// destination go without Don't Fragment, so the routers fragment
    /// them (RFC 1191 section 3, "the host MUST force the PMTU Discovery
    /// process to converge"; Linux `ip_dont_fragment`).
    Held,
}

/// An IPv4 path MTU entry holding nothing learned.
pub const NO_PMTU4: PathMtu4 = PathMtu4 {
    destination: 0,
    mtu: 0,
    expires: 0,
    floor: PathFloor::Above,
};

/// How long a learned path MTU holds by default, in milliseconds.
///
/// `Config::path_mtu_expiry_ms`: Linux's `ip_rt_mtu_expires` and
/// `ip6_rt_mtu_expires`, ten minutes (RFC 1191 section 6.3 and RFC 8201
/// section 5.3 recommend the same).
pub const PATH_MTU_EXPIRY_MS: u64 = 600_000;

/// The default number of IPv6 path MTU cache entries.
///
/// RFC 8201 section 5.2: "a node must associate a PMTU value with some
/// local representation of a path. It is left to the implementation to
/// select the local representation of a path." Here the path to a
/// destination is the entry its address picks modulo the configured entry count: one entry serves every destination that picks it,
/// holding the least PMTU learned for them ("the minimum PMTU learned
/// across the set of all paths in use", as RFC 8201 section 5.2 says of a
/// node that keeps one value for all its paths). A prime count, so every
/// bit of the address picks.
pub const PMTU6_SLOTS: usize = 61;

/// One IPv6 Path MTU entry.
///
/// The PMTU a Packet Too Big set for the paths it represents and when that
/// message came, in milliseconds (RFC 8201 sections 4, 5.2). `mtu` is zero
/// while no Packet Too Big has come: the paths are then at the first-hop
/// link's MTU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pmtu6 {
    /// The PMTU estimate, in octets, or zero for none learned.
    pub mtu: u32,
    /// When the Packet Too Big that set it came, in milliseconds.
    pub too_big_at: u64,
}

/// An IPv6 Path MTU entry holding nothing learned.
pub const NO_PMTU6: Pmtu6 = Pmtu6 {
    mtu: 0,
    too_big_at: 0,
};

/// The slot for an IPv6 destination in a cache of the default size.
#[must_use]
pub const fn pmtu6_slot(destination: u128) -> usize {
    (destination % PMTU6_SLOTS as u128) as usize
}

/// The longest payload of an IPv6 packet to `destination`.
///
/// On a link whose longest is `link`, with the Path MTU entries `pmtu6`:
/// the link's, or less when a Packet Too Big lowered the PMTU of its path (RFC 8201
/// section 5.4: a packetization layer "must use the PMTU for the path(s)
/// in use"; RFC 1122 section 3.3.3: "`MMS_S` = `EMTU_S` - &lt;IP header
/// size&gt;").
///
/// An entry learned `expiry_ms` or more before `now` no longer holds: the
/// path is back at the link's (Linux `ip6_rt_mtu_expires`).
#[must_use]
pub const fn path_payload6(
    pmtu6: &[Pmtu6],
    link: u32,
    destination: u128,
    now: u64,
    expiry_ms: u64,
) -> u32 {
    if pmtu6.is_empty() {
        return link;
    }
    let entry = pmtu6[(destination % pmtu6.len() as u128) as usize];
    if !holds6(entry, now, expiry_ms) {
        return link;
    }
    let path = entry.mtu.saturating_sub(HEADER6 as u32);
    if path < link { path } else { link }
}

/// Whether the IPv6 Path MTU entry `entry` holds a PMTU at `now`: one was
/// learned, less than `expiry_ms` before.
#[must_use]
pub const fn holds6(entry: Pmtu6, now: u64, expiry_ms: u64) -> bool {
    (entry.mtu != 0) & (now < entry.too_big_at.saturating_add(expiry_ms))
}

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
    /// Lowest learned IPv4 path MTU. Values below the forwarding minimum
    /// in RFC 791 section 3.2 use that minimum.
    pub ipv4_path_mtu_floor: u16,
    /// How long a path MTU learned from an ICMP message holds, for IPv4
    /// and IPv6, in milliseconds: the path is back at the link's MTU then
    /// (Linux `ip_rt_mtu_expires`, `ip6_rt_mtu_expires`; RFC 1191 section
    /// 6.3, RFC 8201 section 5.3).
    pub path_mtu_expiry_ms: (u64, u64),
    /// The independent error budget granted to IPv4 and IPv6.
    pub icmp_error_rate: ErrorRate,
    /// The time each limited ICMP message to one host costs, in
    /// milliseconds: Linux's `icmp_ratelimit` (and `icmpv6` `ratelimit`),
    /// one second. Zero sets no per-host limit.
    pub icmp_peer_interval_ms: u64,
    /// How many limited ICMP messages go to one host at once after a quiet
    /// spell: Linux's `XRLIM_BURST_FACTOR`, six.
    pub icmp_peer_burst: u64,
    /// The IPv4 reassembly timeout, in milliseconds: a fixed value (RFC
    /// 1122 section 3.3.2: "There MUST be a reassembly timeout. The
    /// reassembly timeout value SHOULD be a fixed value"), by default
    /// Linux's thirty seconds (`ipfrag_time`), which holds memory a set of
    /// fragments takes half as long as RFC 1122's suggested sixty. IPv6's
    /// is RFC 8200 section 4.5's sixty seconds, as Linux's.
    pub reassembly_timeout_ms: u64,
    /// When `true`, accept non-local unicast destinations whose longest-prefix
    /// unexpired static route points to one of this host's own addresses.
    pub any_ip: bool,
    /// Whether the link is a loopback: only there does a datagram from one
    /// of this host's addresses arrive (Linux drops such a "martian
    /// source" on any other device).
    pub loopback: bool,
}

impl Config {
    /// No addresses, no routes, a hop limit of 64, the MTU `mtu`, an IPv4
    /// reassembly timeout of thirty seconds, and `any_ip` disabled.
    #[must_use]
    pub const fn new(mtu: usize) -> Self {
        Self {
            gateway4: 0,
            gateway6: 0,
            hop_limit: 64,
            mtu,
            ipv4_path_mtu_floor: fictionet_interface_datagrams::DEFAULT_IPV4_PATH_MTU_FLOOR,
            path_mtu_expiry_ms: (PATH_MTU_EXPIRY_MS, PATH_MTU_EXPIRY_MS),
            icmp_error_rate: ErrorRate::DEFAULT,
            icmp_peer_interval_ms: PEER_INTERVAL_MS,
            icmp_peer_burst: PEER_BURST,
            reassembly_timeout_ms: 30_000,
            any_ip: false,
            loopback: false,
        }
    }
}

/// Whether an IPv4 SEND with a source on this network (`source`, in
/// 0.0.0.0/8) to `destination` is the one such SEND IP makes: part of an
/// address initialization (`initializing`, from the binding that acquires
/// the host's address), over UDP, from 0.0.0.0 exactly, to the limited
/// broadcast address. RFC 1122 section 3.2.1.3 (a) and (b): {0, 0} and {0,
/// Host-number} "MUST NOT be sent, except as a source address as part of
/// an initialization procedure by which the host learns its own IP
/// address"; this host's one such procedure, DHCP (RFC 2131 section 4.1),
/// broadcasts from {0, 0} over UDP. It names no port.
const fn initialization4(send: &Send, source: u32, destination: u32) -> bool {
    send.initializing & (send.protocol == UDP) & (source == 0) & (destination == u32::MAX)
}

/// The top 104 bits of every solicited-node multicast group,
/// `FF02:0:0:0:0:1:FF00::/104` (RFC 4291 section 2.7.1).
const SOLICITED_NODE_PREFIX: u128 = 0x00ff_0200_0000_0000_0000_0000_01ff;

/// The all-routers multicast group `FF02::2` (RFC 4291 section 2.7.1).
const ALL_ROUTERS6: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0002;

/// Whether an IPv6 SEND from the unspecified address `::` to `destination`
/// is one of address initialization, the datagram itself saying so: an
/// initializing `ICMPv6` datagram with Hop Limit 255 to a solicited-node
/// group (Duplicate Address Detection's Neighbor Solicitation, RFC 4862
/// section 5.4.2: "the IP Source Address is set to the unspecified
/// address" and "the solicited-node multicast address of the target") or
/// to all-routers (a Router Solicitation, RFC 4861 sections 6.3.7 and 4.1).
/// RFC 4291 section 2.5.2: `::` is used "in the Source Address field of any
/// IPv6 packets sent by an initializing host before it has learned its own
/// address". The initialization flag alone is not enough.
const fn initialization6(send: &Send, destination: u128) -> bool {
    let group = ((destination >> 24) == SOLICITED_NODE_PREFIX) | (destination == ALL_ROUTERS6);
    send.initializing
        & (send.protocol == ipv6::ICMPV6)
        & matches!(send.hop_limit, Some(255))
        & group
}

/// The mask of a prefix of `prefix` bits of 32.
#[cfg_attr(not(feature = "small"), inline(always))]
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
/// Holds the configuration, addresses, static route tables, ICMP messages
/// owed, error rate limit, and last IPv4/IPv6 routes looked up.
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
    address_limits: (usize, usize),
    /// The last IPv4 destination routed, and its next hop: most datagrams
    /// go where the last one went.
    pub last4: (u32, Option<u32>),
    // The sole assigned source when the cached route was created.
    last4_source: u32,
    /// The identification of the next datagram this host fragments or
    /// sends without Don't Fragment (RFC 6864 section 4.2: unique per
    /// source, destination and protocol for its lifetime).
    pub identification: u32,
    /// The last IPv6 `(source, destination)` pair routed, and its next hop.
    pub last6: (u128, u128, Option<u128>),
    /// The limit on the rate of ICMP errors sent. (Before `icmp`: in the
    /// Lean translation a field named like the module would shadow the
    /// module in the fields after it.)
    pub limit: Limit,
    /// Separate rate limit for `ICMPv4` errors (before `icmp` for the same
    /// Lean module-shadowing reason; keeps `limit` exact for `ICMPv6`
    /// RFC 4443 section 2.4 (f)).
    pub limit4: Limit,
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
    route_limits: (usize, usize),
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
    /// Deadline scheduled after `Ip::want` on `Sending::Later` (`u64::MAX` when
    /// idle, `0` when freshly armed by `want`, `1..u64::MAX` while pending)
    /// (cold tail).
    pub want_wake: u64,
    /// Active RFC 1122 section 3.2.2.2 IPv4 Redirect cache entry (cold tail;
    /// `redirect4_set == false` means empty).
    pub redirect4_src: u32,
    /// Redirect cache destination IPv4 address.
    pub redirect4_dst: u32,
    /// Redirect cache TOS octet.
    pub redirect4_tos: u8,
    /// Whether the 1-entry IPv4 Redirect cache is populated.
    pub redirect4_set: bool,
    /// Redirect cache next-hop gateway.
    pub redirect4_gw: u32,
    /// How many dynamically joined IPv4 multicast groups are active (cold tail).
    pub groups4_len: usize,
    /// How many dynamically joined IPv6 multicast groups are active (cold tail).
    pub groups6_len: usize,
    /// Dynamically joined IPv4 multicast groups, first `groups4_len` (cold tail).
    pub groups4: M::Groups4,
    multicast_groups: (usize, usize),
    /// Dynamically joined IPv6 multicast groups, first `groups6_len` (cold tail).
    pub groups6: M::Groups6,
    /// The IPv6 Path MTU entries, one per [`pmtu6_slot`] (RFC 8201 section
    /// 5.2) (cold tail).
    pmtu6: M::PathMtu6,
    path_mtu_entries: (usize, usize),
    learned_pmtu: (bool, bool),
    /// The IPv6 link MTU the link last handed up (`LinkParameters`, RFC
    /// 4861 6.3.2 `LinkMTU`), or zero while it handed up none: then
    /// `config.mtu` (cold tail).
    pub link_mtu6: u32,
    /// Whether a binding of the host's acquires its IPv4 address on a link
    /// that addresses its frames, and so takes a unicast for it (`v4`'s
    /// `acquiring4`, RFC 2131 section 4.1) (cold tail).
    acquiring4: Acquiring,
    pmtu4: M::PathMtu4,
    /// The stream of the random cost each ICMP error takes from its
    /// family's budget, from its own source ([`Ip::set_icmp_source`]);
    /// none until one is set, when each error costs one token.
    random: Option<Stream>,
}

/// Whether the host takes a unicast IPv4 datagram to an address it does
/// not hold because a binding of its own is acquiring its address.
///
/// RFC 2131 section 4.1: "If the broadcast bit is not set ... the server
/// unicasts DHCPOFFER and DHCPACK messages to the client's hardware
/// address and 'yiaddr' address", before the client holds it; RFC 1122
/// section 3.2.1.3: "A host MUST silently discard an incoming datagram
/// that is not destined for the host".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Acquiring {
    /// No: a datagram not destined for the host is discarded.
    No,
    /// A binding acquires the host's address, and the link addresses its
    /// frames (Ethernet): a UDP datagram, whole, in a frame to this
    /// interface's own link address, to a unicast address the host does
    /// not hold, is handed up for that binding alone
    /// (`Specific::Acquiring`). It never makes the address the host's, and
    /// no ICMP error answers it.
    OnLink,
}

impl<M: Memory> Host<M> {
    /// The host on `config`, with no addresses and no static routes, in the
    /// address arenas `v4` and `v6`, the route and membership arenas, owing the
    /// ICMP messages of `owed`. (Parameters are not named like modules so they
    /// never shadow module namespaces in the Lean translation.)
    #[must_use]
    pub fn new(
        config: Config,
        v4: M::Addresses4,
        v6: M::Addresses6,
        route_tables: (M::Routes4, M::Routes6),
        owed: Icmp<M>,
        path_mtus: (M::PathMtu4, M::PathMtu6),
        groups: (M::Groups4, M::Groups6),
    ) -> Self {
        let (rt4, rt6) = route_tables;
        let address_limits = (v4.as_ref().len(), v6.as_ref().len());
        let route_limits = (rt4.as_ref().len(), rt6.as_ref().len());
        let (groups4, groups6) = groups;
        let multicast_groups = (groups4.as_ref().len(), groups6.as_ref().len());
        let (pmtu4, pmtu6) = path_mtus;
        let path_mtu_entries = (pmtu4.as_ref().len(), pmtu6.as_ref().len());
        let mut host = Self {
            config,
            v4,
            v4_len: 0,
            v6,
            v6_len: 0,
            address_limits,
            last4: (0, None),
            last4_source: 0,
            identification: 0,
            last6: (0, 0, None),
            limit: Limit::with_burst(config.icmp_error_rate.burst),
            icmp: owed,
            payload_max: payload_limits(config.mtu),
            routes4_len: 0,
            routes6_len: 0,
            route_limits,
            now: 0,
            last4_until: u64::MAX,
            last6_until: u64::MAX,
            routes4: rt4,
            routes6: rt6,
            want_wake: u64::MAX,
            limit4: Limit::with_burst(config.icmp_error_rate.burst),
            redirect4_src: 0,
            redirect4_dst: 0,
            redirect4_tos: 0,
            redirect4_set: false,
            redirect4_gw: 0,
            groups4_len: 0,
            groups6_len: 0,
            groups4,
            groups6,
            multicast_groups,
            pmtu6,
            path_mtu_entries,
            learned_pmtu: (false, false),
            link_mtu6: 0,
            acquiring4: Acquiring::No,
            pmtu4,
            random: None,
        };
        host.v4.as_mut().fill(NO_CIDR4);
        host.v6.as_mut().fill(NO_CIDR6);
        host.routes4.as_mut().fill(NO_ROUTE4);
        host.routes6.as_mut().fill(NO_ROUTE6);
        host.pmtu4.as_mut().fill(NO_PMTU4);
        host.pmtu6.as_mut().fill(NO_PMTU6);
        host.groups4.as_mut().fill(NO_GROUP4);
        host.groups6.as_mut().fill(NO_GROUP6);
        host
    }

    /// Whether an ICMP error of the family `version` may go to `address`
    /// at `now` (Linux `icmp_global_allow`, `icmpv4_xrlim_allow` and
    /// `icmp_global_consume`): its family's budget has a token, and the
    /// host's own limit lets one more go; then the error takes one or two
    /// tokens, drawn at random, so what an observer counts of the errors
    /// it draws does not tell how many others went (CVE-2020-25705). Every
    /// error takes at least one, so within any `w` milliseconds at most the
    /// burst and `w` times the rate go, and at most the per-host burst and
    /// `w` over the per-host interval to one host.
    pub fn error_allowed(&mut self, now: u64, version: Version, address: u128) -> bool {
        let rate = self.config.icmp_error_rate;
        let budget = match version {
            Version::V4 => self.limit4.allows(now, rate),
            Version::V6 => self.limit.allows(now, rate),
        };
        if !budget {
            return false;
        }
        if !self.reply_allowed(now, version, address) {
            return false;
        }
        let cost = self.error_cost();
        match version {
            Version::V4 => self.limit4.consume(cost),
            Version::V6 => self.limit.consume(cost),
        }
        true
    }

    /// Whether an echo reply (or an error the budget let through) may go
    /// to `address` of `version` at `now`: the host's own limit
    /// ([`Icmp::peer_allows`]; Linux `inet_peer_xrlim_allow` with
    /// `icmp_ratelimit`).
    pub fn reply_allowed(&mut self, now: u64, version: Version, address: u128) -> bool {
        let interval = self.config.icmp_peer_interval_ms;
        let burst = self.config.icmp_peer_burst;
        self.icmp
            .peer_allows(now, (version, address), interval, burst)
    }

    /// The tokens an error takes: one or two, from the ICMP stream, or one
    /// with none.
    fn error_cost(&mut self) -> u64 {
        match &mut self.random {
            Some(stream) => {
                if stream.can_draw(4) {
                    1 + u64::from(stream.random_u32() & 1)
                } else {
                    2
                }
            }
            None => 1,
        }
    }

    /// Sets the error rate and starts both IP families with fresh tokens.
    pub const fn set_icmp_error_rate(&mut self, rate: ErrorRate) {
        self.config.icmp_error_rate = rate;
        self.limit = Limit::with_burst(rate.burst);
        self.limit4 = Limit::with_burst(rate.burst);
    }

    /// The last IPv6 link MTU, capped at `config.mtu`, or `config.mtu` before any notice.
    #[must_use]
    pub const fn mtu6(&self) -> usize {
        if self.link_mtu6 == 0 {
            self.config.mtu
        } else {
            self.link_mtu6 as usize
        }
    }

    /// The link handed up its parameters `l` (RFC 4861 6.3.4): IPv6 uses its
    /// link MTU when that is at least the minimum link MTU (RFC 8200 5).
    ///
    /// RFC 4861 6.3.4 Cur Hop Limit (SHOULD) is not applied: a separate IPv6
    /// hop limit costs instructions on the shared send path; `config.hop_limit`
    /// is also IPv4's TTL.
    #[cold]
    #[inline(never)]
    pub const fn link_parameters(&mut self, l: LinkParameters) {
        if l.link_mtu as usize >= v6::MTU_MIN {
            let cap = self.config.mtu as u32;
            self.link_mtu6 = if l.link_mtu > cap { cap } else { l.link_mtu };
            self.payload_max.1 = payload_limits(self.mtu6()).1;
        }
    }

    /// The IPv4 payload limit for this destination, bounded by the link.
    #[must_use]
    #[inline]
    pub fn payload_max4(&self, destination: u32) -> u32 {
        let link = self.payload_max.0;
        if !self.learned_pmtu.0 {
            return link;
        }
        let path = self.pmtu4.as_ref()[(destination as usize) % self.path_mtu_entries.0];
        if (path.mtu != 0) & (path.destination == destination) & (self.now < path.expires) {
            let payload = u32::from(path.mtu).saturating_sub(v4::HEADER as u32);
            if payload < link { payload } else { link }
        } else {
            link
        }
    }

    /// Records the IPv4 path MTU `mtu` to `destination` from a
    /// Fragmentation Needed a transport took, at `self.now`, as Linux's
    /// `__ip_rt_update_pmtu` does: never below the floor, never above the
    /// path's current MTU, held for the expiry; the same MTU again renews
    /// it only once half its time has passed. One below the floor holds
    /// the path at the floor, its datagrams without Don't Fragment, and
    /// is recorded at once (Linux skips the half-time check for a locked
    /// MTU).
    fn lower_pmtu4(&mut self, destination: u32, mtu: u16) {
        let floor = self.config.ipv4_path_mtu_floor.max(ipv4::MIN_FORWARD_MTU);
        let held = mtu < floor;
        let mtu = mtu.max(floor);
        let count = self.path_mtu_entries.0;
        if count == 0 {
            return;
        }
        let current = self.payload_max4(destination) + v4::HEADER as u32;
        if u32::from(mtu) > current {
            return;
        }
        let at = (destination as usize) % count;
        let expiry = self.config.path_mtu_expiry_ms.0;
        if (u32::from(mtu) == current) & !held {
            let entry = self.pmtu4.as_ref()[at];
            let same = (entry.mtu != 0) & (entry.destination == destination);
            if !same | (self.now < entry.expires.saturating_sub(expiry / 2)) {
                return;
            }
        }
        self.pmtu4.as_mut()[at] = PathMtu4 {
            destination,
            mtu,
            expires: self.now.saturating_add(expiry),
            floor: if held {
                PathFloor::Held
            } else {
                PathFloor::Above
            },
        };
        self.learned_pmtu.0 = true;
    }

    /// Whether datagrams to `destination` go with Don't Fragment: all but
    /// those on a path held at the floor ([`PathFloor::Held`]) that has
    /// not expired.
    #[must_use]
    pub fn dont_fragment4(&self, destination: u32) -> bool {
        if !self.learned_pmtu.0 {
            return true;
        }
        let path = self.pmtu4.as_ref()[(destination as usize) % self.path_mtu_entries.0];
        !((path.mtu != 0)
            & (path.destination == destination)
            & (self.now < path.expires)
            & matches!(path.floor, PathFloor::Held))
    }

    /// The longest payload of an IPv6 packet to `destination`: the link's
    /// (`payload_max.1`), or less when a Packet Too Big lowered the PMTU of
    /// its path ([`path_payload6`]).
    #[inline]
    #[must_use]
    pub fn payload_max6(&self, destination: u128) -> u32 {
        let link = self.payload_max.1;
        if !self.learned_pmtu.1 {
            return link;
        }
        path_payload6(
            self.pmtu6_entries(),
            link,
            destination,
            self.now,
            self.config.path_mtu_expiry_ms.1,
        )
    }

    /// The slots in the IPv6 path MTU cache.
    #[must_use]
    pub fn pmtu6_entries(&self) -> &[Pmtu6] {
        &self.pmtu6.as_ref()[..self.path_mtu_entries.1]
    }

    /// A Packet Too Big reporting `mtu`, at least the IPv6 minimum link MTU,
    /// came at `now` about a packet this node sent to `destination`, and a
    /// transport took it: the PMTU of its path becomes the reported MTU
    /// when that is less, and the time is kept (RFC 8201 section 4: "When
    /// a node receives a Packet Too Big message, it must reduce its
    /// estimate of the PMTU for the relevant path, based on the value of
    /// the MTU field in the message"; section 5.2: "If the tentative PMTU
    /// is less than the existing PMTU estimate, the tentative PMTU replaces
    /// the existing PMTU as the PMTU value for the path"). One that does not
    /// lower it changes nothing, as in Linux's `__ip6_rt_update_pmtu`.
    #[cold]
    #[inline(never)]
    pub fn too_big6(&mut self, now: u64, destination: u128, mtu: u32) {
        let now = call_time(now);
        let link = self.mtu6() as u32;
        let count = self.path_mtu_entries.1;
        if count == 0 {
            return;
        }
        let slot = (destination % count as u128) as usize;
        let entry = self.pmtu6.as_ref()[slot];
        let estimate = if holds6(entry, now, self.config.path_mtu_expiry_ms.1) {
            entry.mtu
        } else {
            link
        };
        if mtu >= estimate {
            return;
        }
        self.pmtu6.as_mut()[slot] = Pmtu6 {
            mtu,
            too_big_at: now,
        };
        self.learned_pmtu.1 = true;
    }

    /// Drops the owed messages at the head of the queue that outgrew their
    /// path since they were owed ([`Icmp::front_fitting`]), so the head
    /// fits. `prepare` settles before it expires reassembly (the drops make
    /// room for Time Exceeded messages, which always fit: at most 1280
    /// octets); an arrival left for later because messages are owed settles
    /// first, so what is left at the head goes when `prepare` is next asked.
    /// A drop happens at `now`, so the clock moves to `now` only when
    /// something was dropped.
    #[cold]
    #[inline(never)]
    pub fn settle_owed(&mut self, now: u64) {
        let owed = self.icmp.len;
        let _ = self.icmp.front_fitting(
            &self.pmtu6.as_ref()[..self.path_mtu_entries.1],
            self.payload_max.1,
            (now.max(self.now), self.config.path_mtu_expiry_ms.1),
        );
        if self.icmp.len != owed {
            let _ = self.tick(now);
        }
    }

    /// Rechecks owed IPv6 packets after changing the assigned addresses or
    /// router. Retained packets keep their octets and queue order.
    #[cold]
    #[inline(never)]
    pub fn revalidate_owed6(&mut self, now: u64) {
        let now = now.max(self.now);
        let mut kept = 0;
        let mut index = 0;
        while index < self.icmp.len {
            let from = self.icmp.place(index);
            let message = self.icmp.queue.as_ref()[from];
            let hop = self.revalidated_owed_hop(from, message.hop, now);
            if let Some(hop) = hop {
                let to = self.icmp.place(kept);
                if kept != index {
                    self.icmp.move_message(from, to);
                }
                self.icmp.queue.as_mut()[to].hop = hop;
                kept += 1;
            }
            index += 1;
        }
        self.icmp.len = kept;
    }

    fn revalidated_owed_hop(&self, at: usize, old: Address, now: u64) -> Option<Address> {
        if matches!(old, Address::V4(_)) {
            return Some(old);
        }
        let Some(header) = ipv6::fixed(self.icmp.message_bytes(at)) else {
            return None;
        };
        let unspecified_mld = header.source == 0 && header.destination == mld::ALL_MLDV2_ROUTERS;
        if !unspecified_mld && !self.holds6(header.source) {
            return None;
        }
        self.next_hop6_at(header.destination, now)
    }

    /// Advances the clock to `now` while a learned path MTU may expire by
    /// it, so the path is back at the link's MTU from its expiry on.
    #[inline]
    pub const fn path_mtu_clock(&mut self, now: u64) {
        if self.learned_pmtu.0 | self.learned_pmtu.1 {
            let _ = self.tick(now);
        }
    }

    /// Advances the host's monotonic clock to at least `now` and returns it.
    pub const fn tick(&mut self, now: u64) -> u64 {
        let now = call_time(now);
        if now > self.now {
            self.now = now;
        }
        self.now
    }

    /// Joins an IPv4 multicast group (RFC 2236 sections 3 and 6). Returns
    /// `true` if `group` is now joined (excluding `224.0.0.1`, which is
    /// permanently joined and never dynamically added).
    #[cold]
    #[inline(never)]
    pub fn join_group4(&mut self, group: u32) -> bool {
        join_group4(
            &mut self.groups4.as_mut()[..self.multicast_groups.0],
            &mut self.groups4_len,
            group,
        )
    }

    /// Leaves a dynamically joined IPv4 multicast group (RFC 2236 sections 3
    /// and 6). Returns `true` if removed.
    #[cold]
    #[inline(never)]
    pub fn leave_group4(&mut self, group: u32) -> bool {
        leave_group4(self.groups4.as_mut(), &mut self.groups4_len, group)
    }

    /// Whether `group` is in the dynamic IPv4 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_group4(&self, group: u32) -> bool {
        has_group4(self.groups4.as_ref(), self.groups4_len, group)
    }

    /// Joins an IPv6 multicast group (RFC 3810 sections 3 and 6). Returns
    /// `true` if `group` is now joined (excluding `ff02::1` and scopes 0/1).
    #[cold]
    #[inline(never)]
    pub fn join_group6(&mut self, group: u128) -> bool {
        join_group6(
            &mut self.groups6.as_mut()[..self.multicast_groups.1],
            &mut self.groups6_len,
            group,
        )
    }

    /// Leaves a dynamically joined IPv6 multicast group (RFC 3810 sections 3
    /// and 6). Returns `true` if removed.
    #[cold]
    #[inline(never)]
    pub fn leave_group6(&mut self, group: u128) -> bool {
        leave_group6(self.groups6.as_mut(), &mut self.groups6_len, group)
    }

    /// Whether `group` is in the dynamic IPv6 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_group6(&self, group: u128) -> bool {
        has_group6(self.groups6.as_ref(), self.groups6_len, group)
    }

    /// Queues an `IGMPv2` Membership Report for `group` into the control
    /// output ring (RFC 2236 sections 2, 3, and 6).
    #[cold]
    #[inline(never)]
    pub fn emit_igmp_report(&mut self, group: u32) -> bool {
        let src = if self.v4_len > 0 {
            self.v4.as_ref()[0].address
        } else {
            0
        };
        let Some(place) = self.icmp.slot() else {
            return false;
        };
        let Some(len) = write_igmp_report_packet(src, group, place) else {
            return false;
        };
        self.icmp.push(len, Address::v4(group));
        true
    }

    /// Queues an `IGMPv2` Leave Group message for `group` into the control
    /// output ring (RFC 2236 sections 2, 3, and 6).
    #[cold]
    #[inline(never)]
    pub fn emit_igmp_leave(&mut self, group: u32) -> bool {
        let src = if self.v4_len > 0 {
            self.v4.as_ref()[0].address
        } else {
            0
        };
        let Some(place) = self.icmp.slot() else {
            return false;
        };
        let Some(len) = write_igmp_leave_packet(src, group, place) else {
            return false;
        };
        self.icmp.push(len, Address::v4(igmp::ALL_ROUTERS));
        true
    }

    /// Picks a valid IPv6 link-local source address for `MLDv2` Reports, or
    /// `::` when none is assigned yet (RFC 3810 section 5.2.13).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn mld_report_source(&self) -> u128 {
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            let addr = addresses[at].address;
            if is_link_local6(addr) {
                return addr;
            }
            at += 1;
        }
        0
    }

    /// Queues a single-record `MLDv2` Report for `group` (`ChangeToExclude`
    /// when `join` is `true`, `ChangeToInclude` when `false`, RFC 3810
    /// sections 5.2 and 6.1).
    #[cold]
    #[inline(never)]
    pub fn emit_mld_report(&mut self, group: u128, join: bool) -> bool {
        let src = self.mld_report_source();
        let record_type = if join {
            mld::RecordType::ChangeToExclude
        } else {
            mld::RecordType::ChangeToInclude
        };
        let Some(place) = self.icmp.slot() else {
            return false;
        };
        let Some(len) = write_mld_report_packet(src, group, record_type, place) else {
            return false;
        };
        self.icmp.push(len, Address::v6(mld::ALL_MLDV2_ROUTERS));
        true
    }

    /// Updates the host's clock used for route expiry checks, invalidating
    /// cached next hops if their expiry bound has been reached.
    #[cold]
    #[inline(never)]
    pub const fn set_now(&mut self, now: u64) {
        self.now = call_time(now);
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

    /// Maximum numbers of IPv4 and IPv6 addresses accepted.
    #[must_use]
    pub const fn address_limits(&self) -> (usize, usize) {
        self.address_limits
    }

    /// Adds `cidr` to the IPv4 addresses; answers whether its arena had
    /// room.
    pub fn add4(&mut self, cidr: Cidr4) -> bool {
        let places = self.v4.as_mut();
        if self.v4_len >= places.len().min(self.address_limits.0) {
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
        if self.v6_len >= places.len().min(self.address_limits.1) {
            return false;
        }
        places[self.v6_len] = cidr;
        self.v6_len += 1;
        true
    }

    /// Adds a static IPv4 route; answers whether its arena had room.
    pub fn add_route4(&mut self, route: Route4) -> bool {
        let places = self.routes4.as_mut();
        if self.routes4_len >= places.len().min(self.route_limits.0) {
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
        if self.routes6_len >= places.len().min(self.route_limits.1) {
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

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, at
    /// `self.now`: on-link prefixes, then longest-prefix unexpired static
    /// route, then default gateway.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_v4(&self, destination: u32) -> Option<u32> {
        self.next_hop4_v4_at(destination, self.now)
    }

    /// Whether `destination` is on-link for an IPv4 datagram from `source`
    /// (RFC 1122 section 3.3.1.1, RFC 3927 sections 2.6.2 and 2.7): link-local
    /// source or destination (`169.254/16`), limited broadcast, zero
    /// broadcast, multicast, directed broadcast of any configured prefix, or
    /// matching `source`'s own prefix mask.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn is_direct4(&self, source: u32, destination: u32) -> bool {
        if ((source >> 16) == 0xa9fe)
            | ((destination >> 16) == 0xa9fe)
            | (destination == u32::MAX)
            | (destination == 0)
            | (destination >> 28 == 14)
        {
            return true;
        }
        let addresses = self.v4.as_ref();
        let mut at = 0;
        let mut matched_src = false;
        let mut direct = false;
        while (at < self.v4_len) & !direct {
            let cidr = addresses[at];
            let mask = mask4(cidr.prefix);
            if cidr.prefix < 31 {
                let bcast = (cidr.address & mask) | !mask;
                if bcast == destination {
                    direct = true;
                }
            }
            if !direct && !matched_src && cidr.address == source {
                matched_src = true;
                if (cidr.address & mask) == (destination & mask) {
                    direct = true;
                }
            }
            at += 1;
        }
        direct
    }

    /// The IPv4 next hop for a datagram from `source` to `destination` with
    /// TOS `tos` at time `now` (RFC 1122 sections 3.3.1.1, 3.3.1.2, and
    /// 3.2.2.2; RFC 3927 sections 2.6.2 and 2.7).
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_for_at(
        &self,
        source: u32,
        destination: u32,
        tos: u8,
        now: u64,
    ) -> Option<u32> {
        if self.is_direct4(source, destination) {
            return Some(destination);
        }
        if self.redirect4_set
            & (self.redirect4_src == source)
            & (self.redirect4_dst == destination)
            & (self.redirect4_tos == tos)
        {
            return Some(self.redirect4_gw);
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

    /// The IPv4 next hop for a datagram from `source` to `destination` with
    /// TOS `tos` at `self.now`.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_for(&self, source: u32, destination: u32, tos: u8) -> Option<Address> {
        match self.next_hop4_for_at(source, destination, tos, self.now) {
            Some(hop) => Some(Address::v4(hop)),
            None => None,
        }
    }

    /// The IPv4 next hop for `destination`, as a raw IPv4 address, at time
    /// `now`: the destination when it is on the link of one of the interface's
    /// prefixes (or link-local, broadcast, or multicast), else the
    /// longest-prefix unexpired static route, else the default gateway; `None`
    /// without one.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn next_hop4_v4_at(&self, destination: u32, now: u64) -> Option<u32> {
        if (destination == u32::MAX)
            | (destination == 0)
            | (destination >> 28 == 14)
            | (destination >> 16 == 0xa9fe)
        {
            return Some(destination);
        }
        let addresses = self.v4.as_ref();
        let mut at = 0;
        while at < self.v4_len {
            let cidr = addresses[at];
            let mask = mask4(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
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
    /// at `self.now`. Only caches when a single non-link-local IPv4 address is
    /// configured with no active Redirect entry, so the cache is exact for
    /// every valid source and TOS.
    #[cold]
    #[inline(never)]
    fn cache_hop4(&mut self, source: u32, destination: u32, tos: u8) {
        if self.redirect4_set
            && (self.icmp.len == 0)
            && !((self.redirect4_src == source)
                & (self.redirect4_dst == destination)
                & (self.redirect4_tos == tos))
        {
            self.redirect4_set = false;
        }
        let simple = (self.v4_len == 1)
            & !self.redirect4_set
            & (self.routes4_len == 0)
            & ((source >> 24) != 0)
            & ((source >> 16) != 0xa9fe);
        if simple {
            self.last4_source = self.v4.as_ref()[0].address;
            self.last4 = (
                destination,
                self.next_hop4_for_at(source, destination, tos, self.now),
            );
        } else {
            self.last4 = (0, None);
        }
        self.last4_until = u64::MAX;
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
    #[cfg_attr(not(feature = "small"), inline(always))]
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
    /// answers instead: what [`Host::route6_for`] answers, and never a
    /// payload longer than the PMTU of its path allows when it has a next
    /// hop ([`Host::payload_max6`]; RFC 8201 section 5.4: a packetization
    /// layer "must use the PMTU for the path(s) in use"). Out of line, so
    /// the IPv4 header stays a few instructions where it is asked.
    #[cold]
    #[inline(never)]
    fn hop6_for(
        &self,
        send: &Send,
        destination: u128,
    ) -> Result<Option<Address>, Sending<Frame<u32>, SendRefusal>> {
        let hop = match self.route6_for(send, destination) {
            Ok(hop) => hop,
            Err(answer) => return Err(answer),
        };
        if hop.is_some() && send.payload > self.payload_max6(destination) {
            return Err(Sending::Never(SendRefusal::TooLarge));
        }
        Ok(hop)
    }

    /// The IPv6 next hop for `send` to `destination`, or what `header_for`
    /// answers instead: never for a source of the other family, an
    /// extension-header or `IPsec` next-header value, the unspecified source
    /// outside address initialization, or a source the interface does not
    /// hold (RFC 4862 5.4: a tentative address is not assigned to an
    /// interface).
    fn route6_for(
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
            if !initialization6(send, destination) {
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
    /// no route, or a datagram longer than its length field or MTU
    /// permits. IPv4 uses the current path MTU and sends atomic datagrams.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked twice for every unit sent: out of line it costs a call and the answer's copies"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn header_for(&self, send: &Send) -> Sending<Frame<u32>, SendRefusal> {
        match send.destination {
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
                let destination = u32::from_be_bytes(d);
                if (destination >> 24 == 0) | (destination >> 24 == 127) {
                    return Sending::Never(SendRefusal::Arguments);
                }
                let cached_hop = if self.last4.0 == destination {
                    self.last4.1
                } else {
                    None
                };
                let hop = if source >> 24 == 0 {
                    if !initialization4(send, source, destination) {
                        return Sending::Never(SendRefusal::Arguments);
                    }
                    self.next_hop4_for_at(source, destination, send.tos, self.now)
                } else if cached_hop.is_some() & (self.last4_source == source) {
                    cached_hop
                } else {
                    if !self.holds4(source) {
                        return Sending::Never(SendRefusal::Arguments);
                    }
                    match cached_hop {
                        Some(hop) => Some(hop),
                        None => self.next_hop4_for_at(source, destination, send.tos, self.now),
                    }
                };
                let hop = match hop {
                    Some(nh) => Some(Address::v4(nh)),
                    None => None,
                };
                header_to(send, v4::HEADER, self.payload_max4(destination), hop)
            }
            Address::V6(d) => match self.hop6_for(send, u128::from_be_bytes(d)) {
                Ok(hop) => header_to(send, v6::HEADER, self.payload_max.1, hop),
                Err(answer) => answer,
            },
        }
    }
}

/// The header of `send`'s unit, `len` octets long, to the next hop `hop`
/// on a path whose datagrams carry at most `most` payload octets: Never
/// for no route or a longer payload.
#[allow(
    clippy::inline_always,
    reason = "inlined into each family's arm, the hop goes to the frame from registers"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
const fn header_to(
    send: &Send,
    len: usize,
    most: u32,
    hop: Option<Address>,
) -> Sending<Frame<u32>, SendRefusal> {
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
            path_mtu4,
            path_mtu6,
            groups4,
            groups6,
            peers,
        } = arenas;
        let owed = Icmp::new(messages, message_bytes, peers, &need);
        let mut host = Host::new(
            config,
            addresses4,
            addresses6,
            (routes4, routes6),
            owed,
            (path_mtu4, path_mtu6),
            (groups4, groups6),
        );
        host.address_limits = (need.addresses4, need.addresses6);
        host.route_limits = (need.routes4, need.routes6);
        host.path_mtu_entries = need.path_mtu_entries;
        host.multicast_groups = need.multicast_groups;
        Some(Self {
            host,
            reasm: Reasm::new(reassembly, slots, &need),
        })
    }

    /// Validates a host's initial IPv4 and IPv6 address lists against RFC
    /// 1122 section 3.2.1.3 and RFC 4291 section 2.5/2.7 rules.
    const fn addrs_valid(addrs4: &[Cidr4], addrs6: &[Cidr6]) -> bool {
        let mut ok = true;
        let mut i = 0;
        while (i < addrs4.len()) & ok {
            let e = addrs4[i];
            let first = e.address >> 24;
            if (e.prefix > 32) | (first == 0) | (first == 127) | (first >= 224) {
                ok = false;
            }
            if ok && e.prefix < 31 {
                let m = mask4(e.prefix);
                let bcast = (e.address & m) | !m;
                if bcast == u32::MAX {
                    ok = false;
                }
            }
            let mut j = 0;
            while (j < addrs4.len()) & ok {
                let f = addrs4[j];
                if f.prefix < 31 {
                    let fm = mask4(f.prefix);
                    if e.address == ((f.address & fm) | !fm) {
                        ok = false;
                    }
                }
                j += 1;
            }
            i += 1;
        }
        let mut k = 0;
        while (k < addrs6.len()) & ok {
            let e = addrs6[k];
            if (e.prefix > 128) | (e.address >> 120 == 0xff) | (e.address == 0) | (e.address == 1) {
                ok = false;
            }
            k += 1;
        }
        ok
    }

    /// Builds a validated IP layer with `config`, `limits`, `arenas`, initial
    /// IPv4/IPv6 addresses, and initial multicast groups; returns `None` if
    /// any arena does not fit or any configuration parameter breaks RFC host
    /// validity rules.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn build(
        config: Config,
        limits: &Limits,
        arenas: Arenas<M>,
        addrs4: &[Cidr4],
        addrs6: &[Cidr6],
        groups4: &[u32],
        groups6: &[u128],
    ) -> Option<Self> {
        if (config.hop_limit == 0)
            | (config.reassembly_timeout_ms == 0)
            | (config.reassembly_timeout_ms > u64::MAX / 2)
        {
            return None;
        }
        let min_mtu = if addrs6.is_empty() { 576 } else { v6::MTU_MIN };
        if (config.mtu < min_mtu) | (config.mtu > LENGTH_MAX) {
            return None;
        }
        if (limits.messages == 0) | (limits.messages > usize::MAX / 2) {
            return None;
        }
        if (limits.message_bytes < config.mtu) | (limits.message_bytes > LENGTH_MAX) {
            return None;
        }
        // RFC 1122 section 3.3.2: "The IP layer MUST implement reassembly
        // of IP datagrams", up to EMTU_R, at least 576 and the link MTU: at
        // least one slot, and data room for a datagram of EMTU_R octets
        // with the shortest header.
        let emtu_r = if config.mtu > 576 { config.mtu } else { 576 };
        if (limits.slots == 0)
            | (layout(limits).data_max + v4::HEADER < emtu_r)
            | (limits.pages * PAGE + v4::HEADER < emtu_r)
        {
            return None;
        }
        if config.any_ip || !Self::addrs_valid(addrs4, addrs6) {
            return None;
        }
        let Some(mut ip) = Self::new(config, limits, arenas) else {
            return None;
        };
        let mut ok = true;
        let mut a4 = 0;
        while (a4 < addrs4.len()) & ok {
            if !ip.host.add4(addrs4[a4]) {
                ok = false;
            }
            a4 += 1;
        }
        let mut a6 = 0;
        while (a6 < addrs6.len()) & ok {
            if !ip.host.add6(addrs6[a6]) {
                ok = false;
            }
            a6 += 1;
        }
        let mut g4 = 0;
        while (g4 < groups4.len()) & ok {
            if !ip.host.join_group4(groups4[g4]) {
                ok = false;
            }
            g4 += 1;
        }
        let mut g6 = 0;
        while (g6 < groups6.len()) & ok {
            if !ip.host.join_group6(groups6[g6]) {
                ok = false;
            }
            g6 += 1;
        }
        if !ok {
            return None;
        }
        ip.configured();
        Some(ip)
    }

    /// Answers RFC 1122 section 3.4 `GET_MAXSIZES(local, remote, TOS)` with
    /// `(MMS_R, MMS_S)` for the destination's IPv4 path.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn max_sizes4(&self, _now: u64, query: (u32, u32, u8)) -> (u32, u32) {
        let emtu_r = if self.host.config.mtu > 576 {
            self.host.config.mtu
        } else {
            576
        };
        let mms_r = if emtu_r > LENGTH_MAX {
            (LENGTH_MAX - v4::HEADER) as u32
        } else {
            (emtu_r - v4::HEADER) as u32
        };
        (mms_r, self.host.payload_max4(query.1))
    }

    /// Answers the corresponding transport limits for an IPv6 destination.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn max_sizes6(&self, destination: u128) -> (u32, u32) {
        let link = self.host.payload_max.1;
        let reassembly = length(self.reasm.data_max);
        let receive = if reassembly > link { reassembly } else { link };
        let receive = if receive > LENGTH_MAX as u32 {
            LENGTH_MAX as u32
        } else {
            receive
        };
        (receive, self.host.payload_max6(destination))
    }

    /// Forgets the routes looked up, after a change to the configuration.
    pub fn configured(&mut self) {
        self.host.last4 = (0, None);
        self.host.last4_until = u64::MAX;
        self.host.last6 = (0, 0, None);
        self.host.last6_until = u64::MAX;
        self.host.redirect4_set = false;
        self.host.redirect4_gw = 0;
        self.host.pmtu4.as_mut().fill(NO_PMTU4);
        self.host.learned_pmtu.0 = false;
        self.host.payload_max = (
            payload_limits(self.host.config.mtu).0,
            payload_limits(self.host.mtu6()).1,
        );
    }

    /// A transport took an ICMP error IP handed up as about a packet it
    /// sent, and that error reported the path `t`: for TCP, one whose quoted
    /// sequence number lies in SND.UNA up to SND.MAX (Linux `tcp_v4_err`,
    /// `tcp_v6_err`); for UDP, one a socket of the host sent
    /// (`__udp4_lib_err`, `__udp6_lib_err`). The path MTU is lowered then,
    /// and only then (`tcp_v4_mtu_reduced`, `ipv4_sk_update_pmtu`,
    /// `ip6_sk_update_pmtu`): an error no transport takes changes no path.
    #[cold]
    #[inline(never)]
    pub fn path_too_big(&mut self, now: u64, t: TooBig) {
        let now = self.host.tick(now);
        match t.destination {
            Address::V4(d) => v4::lower_path(&mut self.host, u32::from_be_bytes(d), t),
            Address::V6(d) => {
                // RFC 8201 section 4: one below the minimum link MTU is
                // discarded.
                if t.mtu as usize >= v6::MTU_MIN {
                    self.host.too_big6(now, u128::from_be_bytes(d), t.mtu);
                }
            }
        }
    }

    /// Gives the ICMP error limit its own entropy source, from which each
    /// error's random cost is drawn ([`Host::error_allowed`]).
    pub fn set_icmp_source(&mut self, source: IcmpSource) {
        self.host.random = Some(source.into_stream());
    }

    /// Records whether an application is acquiring this interface's IPv4
    /// address on a link that addresses its frames.
    pub const fn set_acquiring4(&mut self, acquiring: bool) {
        self.host.acquiring4 = if acquiring {
            Acquiring::OnLink
        } else {
            Acquiring::No
        };
    }

    /// Ends every reassembly whose deadline has come by `now` (RFC 1122
    /// section 3.3.2, RFC 8200 section 4.5), owing Time Exceeded for those
    /// whose first fragment came. A full reply ring skips the message, never
    /// the end: the deadline holds whatever is owed.
    #[cold]
    #[inline(never)]
    pub fn expire(&mut self, now: u64) {
        let now = call_time(now);
        let mut at = 0;
        while at < self.reasm.count {
            if self.reasm.expired(at, now) {
                self.end_slot(at, now);
            }
            at += 1;
        }
    }

    /// The link could not resolve `hop` (RFC 4861 section 7.2.2): the ICMP
    /// messages owed to it are dropped, so they no longer hold up the ones
    /// behind them.
    #[cold]
    #[inline(never)]
    fn unreachable(&mut self, hop: Address) {
        self.host.icmp.drop_to(hop);
    }

    /// Ends the reassembly in slot `at`, whose deadline has come by `now`:
    /// Time Exceeded owed when its first fragment came (the message goes
    /// only if the reply ring has room), and the slot freed.
    fn end_slot(&mut self, at: usize, now: u64) {
        let now = call_time(now);
        self.host.now = now;
        let slot = self.reasm.slot(at);
        if matches!(slot.phase, Phase::Gathering) & (slot.head > 0) {
            self.reasm.assemble(at);
            match slot.key.version {
                Version::V4 => v4::timed_out(&mut self.host, &self.reasm, at, now),
                Version::V6 => v6::timed_out(&mut self.host, &self.reasm, at, now),
            }
        }
        self.reasm.free(at);
    }

    /// Ends the reassembly of `key` if its deadline has come by `now`, so a
    /// fragment that comes after the deadline starts a new datagram and
    /// never completes the old one (RFC 1122 section 3.3.2, RFC 8200
    /// section 4.5).
    pub(crate) fn expire_key(&mut self, key: &Key, now: u64) {
        let at = self.reasm.find(key);
        if (at < self.reasm.count) && self.reasm.expired(at, now) {
            self.end_slot(at, now);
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
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive(&mut self, now: u64, below: ToIp<&'a [u8]>) -> Arrival<Above<'a>, Taken> {
        let now = call_time(now);
        match below {
            ToIp::Packet(IpInput::Ipv4 { bytes, link }) => v4::arrive(self, now, link, bytes),
            ToIp::Packet(IpInput::Ipv6 { bytes, multicast }) => {
                if self.host.routes6_len != 0 {
                    self.host.set_now(now);
                }
                v6::arrive(self, now, cast6(multicast), bytes)
            }
            ToIp::Unreachable(u) => {
                self.unreachable(u.next_hop);
                Arrival::Done
            }
            ToIp::Parameters(l) => {
                self.host.link_parameters(l);
                Arrival::Done
            }
            ToIp::Packet(IpInput::Failure(_)) | ToIp::Address(_) => Arrival::Done,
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
        let now = self.host.tick(now);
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
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, _now: u64) -> Pulled<Above<'a>> {
        Pulled::Nothing
    }
}

impl<M: Memory> Layer for Ip<M> {
    type Request = Send;
    type Requested = Frame<u32>;
    type Unsendable = SendRefusal;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header(&self, request: &Send) -> Sending<Frame<u32>, SendRefusal> {
        self.host.header_for(request)
    }

    fn want(&mut self, now: u64, request: &Send) {
        let now = call_time(now);
        if matches!(self.host.header_for(request), Sending::Later) {
            let eff = if now > self.host.now {
                now
            } else {
                self.host.now
            };
            self.host.want_wake = if eff < u64::MAX - MILLIS_PER_SECOND {
                eff + MILLIS_PER_SECOND
            } else {
                0
            };
        }
    }

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Frame<u32>>> {
        let now = call_time(now);
        if self.host.want_wake != u64::MAX {
            let eff = if now > self.host.now {
                now
            } else {
                self.host.now
            };
            if self.host.want_wake == 0 {
                self.host.want_wake = if eff < u64::MAX - 1 {
                    eff + 1
                } else {
                    u64::MAX - 1
                };
            } else if self.host.want_wake <= eff {
                self.host.want_wake = u64::MAX;
            }
        }
        if (self.host.routes4_len | self.host.routes6_len) != 0 {
            self.host.set_now(now);
        }
        self.host.path_mtu_clock(now);
        if self.host.icmp.len != 0 {
            self.host.settle_owed(now);
        }
        if self.reasm.earliest != u64::MAX {
            let eff = if now > self.host.now {
                now
            } else {
                self.host.now
            };
            if self.reasm.wake() <= eff {
                self.expire(eff);
            }
        }
        self.host.icmp.front()
    }

    #[cold]
    #[inline(never)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        let _ = self.host.tick(now);
        self.host.icmp.pop_into(out);
    }

    /// The ICMP message `prepare` answered can never go: it is dropped, as
    /// one lost on the way (no ICMP message answers an ICMP error, and an
    /// echo reply is not owed again, RFC 1122 3.2.2).
    fn unsent(&mut self, _now: u64, _why: SendRefusal) {
        self.host.icmp.pop();
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        self.wrap_packet(now, request, None, out);
    }

    #[inline]
    fn wake(&self) -> u64 {
        if self.host.icmp.len > 0 {
            return 0;
        }
        let rw = self.reasm.wake();
        if self.host.want_wake < rw {
            self.host.want_wake
        } else {
            rw
        }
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
        if at < self.reasm.count {
            let slot = self.reasm.slot(at);
            let unit = self.reasm.unit(at);
            if let Some(Some(which)) = refused {
                let now = self.host.tick(now);
                match slot.key.version {
                    Version::V4 => v4::refused(&mut self.host, now, slot.cast, unit, which),
                    Version::V6 => v6::refused(&mut self.host, now, slot.cast, unit, which),
                }
            }
        }
        self.reasm.release();
    }
}

/// The fields shared by the IPv4 and IPv6 source fragment writers.
#[derive(Clone, Copy, Debug)]
pub struct SourceFragment {
    /// The identification shared by this datagram's fragments.
    pub identification: u32,
    /// The offset in eight-octet units.
    pub offset: u16,
    /// Whether another fragment follows.
    pub more: bool,
}

/// The size of the IPv6 Fragment extension header.
pub const FRAGMENT6_LEN: usize = ipv6::FRAGMENT_HEADER_LEN;

impl<M: Memory> Ip<M> {
    /// Wraps the transport octets of one source fragment.
    #[cold]
    pub fn wrap_fragment(
        &mut self,
        now: u64,
        request: &Send,
        fragment: SourceFragment,
        out: &mut [u8],
    ) {
        self.wrap_packet(now, request, Some(fragment), out);
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap_packet(
        &mut self,
        now: u64,
        request: &Send,
        fragment: Option<SourceFragment>,
        out: &mut [u8],
    ) {
        let now = call_time(now);
        let host = &mut self.host;
        if now > host.now {
            host.now = now;
        }
        let hops = match request.hop_limit {
            Some(h) => h,
            None => host.config.hop_limit,
        };
        match (request.source, request.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let source = u32::from_be_bytes(s);
                let destination = u32::from_be_bytes(d);
                if host.last4.0 != destination {
                    host.cache_hop4(source, destination, request.tos);
                }
                // RFC 6864 sections 4.1-4.2: datagrams are sent unfragmented,
                // as atomic (DF=1, ID=0), but on a path held at the floor,
                // whose routers fragment them (RFC 1191 section 3).
                let (identification, dont_fragment, more, offset) = match fragment {
                    Some(part) => (part.identification as u16, false, part.more, part.offset),
                    None => {
                        if host.dont_fragment4(destination) {
                            (0, true, false, 0)
                        } else {
                            let id = host.identification;
                            host.identification = id.wrapping_add(1);
                            (id as u16, false, false, 0)
                        }
                    }
                };
                let header = ipv4::Outgoing {
                    tos: request.tos,
                    identification,
                    dont_fragment,
                    ttl: hops,
                    protocol: request.protocol,
                    source,
                    destination,
                };
                match fragment {
                    Some(_) => {
                        let _ = ipv4::write_fragment(out, &header, more, offset);
                    }
                    None => {
                        let _ = ipv4::write(out, &header);
                    }
                }
            }
            (Address::V6(s), Address::V6(d)) => {
                if host.routes6_len != 0 {
                    host.set_now(now);
                }
                let protocol = match fragment {
                    Some(part) => {
                        if out.len() < HEADER6 + FRAGMENT6_LEN {
                            return;
                        }
                        let header = ipv6::fragment_octets(&ipv6::Fragment {
                            next_header: request.protocol,
                            offset: part.offset,
                            more: part.more,
                            identification: part.identification,
                        });
                        out[HEADER6..HEADER6 + FRAGMENT6_LEN].copy_from_slice(&header);
                        ipv6::FRAGMENT
                    }
                    None => request.protocol,
                };
                wrap6(host, request.tos, protocol, hops, s, d, out);
            }
            _ => {}
        }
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
