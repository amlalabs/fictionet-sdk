#![no_std]
#![cfg_attr(fictionet_model, feature(allocator_api))]
#![allow(
    clippy::inline_always,
    reason = "the fused pass is the design: the datagram path inlines into the stack's one call"
)]
//! IP as one layer of Fictionet's combined stack: an IPv4 host (RFC 791, RFC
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

pub mod given;
mod icmp;
mod id4;
mod id6;
pub mod igmp;
mod memory;
pub mod mld;
pub mod multicast;
mod options4;
mod reasm;
mod reports;
mod routes;
mod v4;
mod v6;

pub use given::{
    GivenAddrs, GivenRoute, GivenRoutes, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT,
    NO_GIVEN_ROUTE, Routing,
};
pub use icmp::{BURST, Icmp, Limit, Message, NO_MESSAGE, QUEUE};
pub use id4::BUCKETS as ID4_BUCKETS;
pub use memory::{
    Arenas, Limits, Memory, MessageOctets, OwnedIp, data_in, emtu_r, first_messages_bytes, layout,
    limits_valid, messages_bytes, reassembles, reassembly_data, reply_bytes,
};
pub use multicast::{
    GROUPS, NO_GROUP4, NO_GROUP6, has_group4, has_group6, is_link_local6, join_group4, join_group6,
    leave_group4, leave_group6, write_igmp_packet, write_mld_report_packet,
};
pub use options4::{OptionsError, SendOptions};
pub use reasm::{FREE, Key, Phase, Reasm, SLOTS, Slot, Version, reassembly_bytes, slot_bytes};
pub use reports::{GroupReport, GroupReports, REPORTED};
pub use routes::{
    NO_ROUTE4, NO_ROUTE6, ROUTES, Route4, Route6, common_prefix_len6, is_unicast4, lookup4,
    lookup6, prefer6, scope6, select_source4, select_source6, select_source6_avoiding,
};
pub use v4::HEADER as HEADER4;
pub use v6::HEADER as HEADER6;

use fictionet_core::Address;
use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, Learns, NoLesson, PairRefusal, Pulled, Retry, Sending, Takes,
    Told, call_time,
};
use fictionet_core::siphash::fold_key;
use fictionet_interface_datagrams::{
    Datagram, DfMode, Errored, IpSend, Leading, PortUnreachable, SendRefusal, TooBig, Up, Upward,
    length,
};
use fictionet_interface_packets::{
    AddressReport, Frame, IpInput, LinkCast, LinkParameters, Taken, ToIp, UnreachableReason,
};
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
/// the record carries the payload's length (RFC 1122 3.4 SEND's `len`), and
/// how many of its first octets are IP options.
pub type Send = IpSend<u32, Leading>;

/// UDP's protocol number (RFC 768).
const UDP: u8 = 17;

/// 169.254.255.255, "the broadcast address for the Link-Local prefix" (RFC
/// 3927 section 2.6.2).
pub const LINK_LOCAL_BROADCAST: u32 = 0xa9fe_ffff;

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

/// How many IPv6 addresses an interface may have configured: twice what IP
/// holds, so the ones the link finds unique fill IP's places whichever of
/// them those are.
pub const CONFIGURED6: usize = 2 * ADDRESSES;

/// The interface's configured IPv6 addresses and default router.
///
/// IP holds an address once the link reports it unique (RFC 4862 section
/// 5.4: "Once an address is determined to be unique, it may be assigned to
/// an interface"), and never a duplicate (5.4.5): the preferred ones first,
/// then the deprecated ones (5.5.4: a deprecated address "SHOULD NOT be used
/// to initiate new communications if an alternate (non-deprecated) address
/// of sufficient scope can easily be used instead"), each in the order
/// configured. It routes through the configured router, else the one the
/// link names (RFC 4861 section 6.3.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Configured6 {
    /// The configured addresses, the first `len`.
    pub addresses: [Cidr6; CONFIGURED6],
    /// How many of `addresses` are configured.
    pub len: usize,
    /// Which of `addresses` the link reported unique.
    pub assigned: [bool; CONFIGURED6],
    /// Which of `addresses` the link reported deprecated, and not preferred
    /// again since (RFC 4862 section 5.5.4).
    pub deprecated: [bool; CONFIGURED6],
    /// Which of `addresses` the link reported a duplicate or invalid, and
    /// not unique since: none is tested any more, and none may be assigned
    /// (RFC 4862 sections 5.4.5 and 5.5.4).
    pub refused: [bool; CONFIGURED6],
    /// Which of `addresses` the link last reported a duplicate, and not
    /// unique or invalid since: never accepted under `any_ip` either (RFC
    /// 4862 section 5.4.5).
    pub duplicate: [bool; CONFIGURED6],
    /// The configured default router, zero for none.
    pub gateway: u128,
    /// The default router the link last named, zero for none.
    pub router: u128,
    /// How many times IP's IPv6 addresses or default router were set
    /// from these.
    pub changes: u64,
}

impl Configured6 {
    /// Whether the link reported `address` unique, deprecated, refused
    /// (duplicate or invalid), and a duplicate: none when it is not
    /// configured.
    const fn reported(&self, address: u128) -> (bool, bool, bool, bool) {
        let mut at = 0;
        while at < self.len {
            if self.addresses[at].address == address {
                return (
                    self.assigned[at],
                    self.deprecated[at],
                    self.refused[at],
                    self.duplicate[at],
                );
            }
            at += 1;
        }
        (false, false, false, false)
    }

    /// Whether the link last reported `address` a duplicate, and not unique
    /// or invalid since (RFC 4862 section 5.4.5).
    pub(crate) const fn is_duplicate(&self, address: u128) -> bool {
        let mut at = 0;
        while (at < self.len) & (at < CONFIGURED6) {
            if (self.addresses[at].address == address) & self.duplicate[at] {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether `destination` is on the network of a configured address,
    /// whatever the link reported of the address (RFC 5942 section 1: "The
    /// on-link determination is separate from the address assignment.").
    const fn on_link(&self, destination: u128) -> bool {
        let mut at = 0;
        while (at < self.len) & (at < CONFIGURED6) {
            let cidr = self.addresses[at];
            let mask = mask6(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                return true;
            }
            at += 1;
        }
        false
    }
}

/// No IPv6 address configured and no router.
pub const NO_CONFIGURED6: Configured6 = Configured6 {
    addresses: [NO_CIDR6; CONFIGURED6],
    len: 0,
    assigned: [false; CONFIGURED6],
    deprecated: [false; CONFIGURED6],
    refused: [false; CONFIGURED6],
    duplicate: [false; CONFIGURED6],
    gateway: 0,
    router: 0,
    changes: 0,
};

/// No IPv6 address configured, and the configured router `gateway`.
const fn configured6_of(gateway: u128) -> Configured6 {
    let mut six = NO_CONFIGURED6;
    six.gateway = gateway;
    six
}

/// `addresses`, held from the start (`Ip::build`), as configured and
/// assigned, with the configured router `gateway`.
const fn held6(addresses: &[Cidr6], gateway: u128) -> Configured6 {
    let mut six = NO_CONFIGURED6;
    let mut at = 0;
    while (at < addresses.len()) & (at < CONFIGURED6) {
        six.addresses[at] = addresses[at];
        six.assigned[at] = true;
        at += 1;
    }
    six.len = at;
    six.gateway = gateway;
    six
}

/// The default number of IPv4 path MTU cache places.
pub const PMTU4_SLOTS: usize = 61;

/// Whether an IPv4 path allows Don't Fragment in discovery mode `Want`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Df {
    /// DF set: the datagram is atomic (RFC 6864 section 4.1).
    Set,
    /// DF clear: a router on the path may fragment it (RFC 791 section 3.2).
    Clear,
}

/// The smallest IPv4 path MTU learned.
///
/// A Fragmentation Needed reporting less leaves the path at this, and
/// locks it so datagrams in discovery mode `Want` go without DF and a
/// router before the small link can fragment them. Linux's
/// `net.ipv4.route.min_pmtu` default (`ip_rt_min_pmtu`, 512 + 20 + 20);
/// RFC 1191 section 3 sets no floor.
// `rfc/ip/DEVIATIONS.md` has this one.
pub const MIN_PMTU4: u16 = 552;

/// A cached IPv4 path MTU.
///
/// The entry records its destination, when it was last set or renewed,
/// and whether the MTU is locked at the floor. Once the IPv4 expiry has
/// elapsed, the path returns to the link MTU (Linux `ip_rt_mtu_expires`).
#[derive(Clone, Copy)]
pub struct PathMtu4 {
    destination: u32,
    mtu: u16,
    set_at: u64,
    df: Df,
}

/// An IPv4 cache place with no estimate.
pub const NO_PMTU4: PathMtu4 = PathMtu4 {
    destination: 0,
    mtu: 0,
    set_at: 0,
    df: Df::Set,
};

/// How long a learned path MTU holds by default, in milliseconds.
///
/// `Config::path_mtu_expiry_ms`: Linux's `ip_rt_mtu_expires` and
/// `ip6_rt_mtu_expires`, ten minutes (RFC 1191 section 6.3 and RFC 8201
/// section 5.3 recommend the same). This is also the minimum IPv4 expiry
/// accepted by [`Ip::build`], so an equal report ignored before half the
/// expiry still leaves at least five minutes before expiry.
pub const PATH_MTU_EXPIRY_MS: u64 = 600_000;

/// Minimum IPv6 path MTU expiry accepted by [`Ip::build`], in milliseconds
/// (RFC 8201 section 4 five-minute minimum before attempting an increase).
pub const PATH_MTU_EXPIRY_MIN6_MS: u64 = 300_000;

/// The default number of IPv6 path MTU cache places.
///
/// RFC 8201 section 5.2: "a node must associate a PMTU value with some
/// local representation of a path. It is left to the implementation to
/// select the local representation of a path." Here the path to a
/// destination is the entry its address picks, `destination % PMTU6_SLOTS`
/// ([`pmtu6_slot`]): one entry serves every destination that picks it,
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

/// The Path MTU entry of an IPv6 destination ([`PMTU6_SLOTS`]).
#[must_use]
pub const fn pmtu6_slot(destination: u128) -> usize {
    (destination % 61) as usize
}

/// The longest payload of an IPv6 packet to `destination`.
///
/// On a link whose longest is `link`, with the Path MTU entries `pmtu6`:
/// the link's, or less when a Packet Too Big lowered the PMTU of its path (RFC 8201
/// section 5.4: a packetization layer "must use the PMTU for the path(s)
/// in use"; RFC 1122 section 3.3.3: "`MMS_S` = `EMTU_S` - &lt;IP header
/// size&gt;").
/// An entry learned `expiry_ms` or more before `now` no longer holds: the
/// path is back at the link's (Linux `ip6_rt_mtu_expires`).
#[must_use]
pub const fn path_payload6(
    entries: &[Pmtu6],
    link: u32,
    destination: u128,
    now: u64,
    expiry_ms: u64,
) -> u32 {
    if entries.is_empty() {
        return link;
    }
    let entry = entries[(destination % entries.len() as u128) as usize];
    if !holds6(entry, now, expiry_ms) {
        return link;
    }
    let path = entry.mtu.saturating_sub(40);
    if path < link { path } else { link }
}

/// Whether the IPv6 Path MTU entry `entry` holds a PMTU at `now`: one was
/// learned, and less than `expiry_ms` has elapsed since `too_big_at`.
#[must_use]
pub const fn holds6(entry: Pmtu6, now: u64, expiry_ms: u64) -> bool {
    (entry.mtu != 0) & (now.saturating_sub(entry.too_big_at) < expiry_ms)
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
#[derive(Clone, Copy, Debug, Eq)]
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
    /// How long a path MTU learned from an ICMP message holds, for IPv4
    /// and IPv6, in milliseconds: the path is back at the link's MTU then
    /// (Linux `ip_rt_mtu_expires`, `ip6_rt_mtu_expires`; RFC 1191 section
    /// 6.3, RFC 8201 section 5.3).
    pub path_mtu_expiry_ms: (u64, u64),
    /// The IPv4 reassembly timeout, in milliseconds: a fixed value (RFC
    /// 1122 section 3.3.2: "There MUST be a reassembly timeout. The
    /// reassembly timeout value SHOULD be a fixed value ... It is
    /// recommended that the value lie between 60 seconds and 120
    /// seconds"). IPv6's is RFC 8200 section 4.5's sixty seconds.
    pub reassembly_timeout_ms: u64,
    /// When `true`, accept non-local unicast destinations whose longest-prefix
    /// unexpired static route points to one of this host's own addresses.
    pub any_ip: bool,
    /// Whether the interface receives packets sent by this host.
    pub loopback: bool,
    /// The secret key of IPv4's Identifications (`Ipv4IdKey`): which
    /// counter a datagram without DF draws from and where a counter starts
    /// (Linux `ip_id_key`). The stack sets it from the caller's source.
    pub ipv4_id_key: [u8; 32],
}

/// Written out: the comparison of a pair has no translation.
impl PartialEq for Config {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            gateway4,
            gateway6,
            hop_limit,
            mtu,
            path_mtu_expiry_ms,
            reassembly_timeout_ms,
            any_ip,
            loopback,
            ipv4_id_key,
        } = *other;
        self.gateway4 == gateway4
            && self.gateway6 == gateway6
            && self.hop_limit == hop_limit
            && self.mtu == mtu
            && self.path_mtu_expiry_ms.0 == path_mtu_expiry_ms.0
            && self.path_mtu_expiry_ms.1 == path_mtu_expiry_ms.1
            && self.reassembly_timeout_ms == reassembly_timeout_ms
            && self.any_ip == any_ip
            && self.loopback == loopback
            && self.ipv4_id_key == ipv4_id_key
    }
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
            path_mtu_expiry_ms: (PATH_MTU_EXPIRY_MS, PATH_MTU_EXPIRY_MS),
            reassembly_timeout_ms: 60_000,
            any_ip: false,
            loopback: false,
            ipv4_id_key: [0; 32],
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

/// A learned IPv4 Redirect (RFC 1122 section 3.2.2.2) while the addresses
/// and routes change ([`Host::take_redirect4`], [`Host::keep_redirect4`]).
#[derive(Clone, Copy, Debug)]
pub struct Redirect4 {
    source: u32,
    destination: u32,
    tos: u8,
    gateway: u32,
    router: u32,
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
    /// The last IPv4 destination routed, and its next hop: most datagrams
    /// go where the last one went.
    pub last4: (u32, Option<u32>),
    /// The last IPv6 `(source, destination)` pair routed, and its next hop.
    pub last6: (u128, u128, Option<u128>),
    /// The limit on the rate of ICMP errors sent.
    // Before `icmp`, as `limit4` is: in the Lean translation a field named
    // like the module would shadow the module in the fields after it.
    pub limit: Limit,
    /// Separate rate limit for `ICMPv4` errors (keeps `limit` exact for
    /// `ICMPv6`, RFC 4443 section 2.4 (f)).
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
    /// Where in `routes4` the choice of a default route begins: behind the
    /// one whose router did not answer last.
    pub default4: usize,
    /// Where in `routes6` the choice of a default route begins.
    pub default6: usize,
    /// Current time in milliseconds used for route expiry checks.
    pub now: u64,
    /// Expiry bound for `last4` when static IPv4 routes are installed.
    pub last4_until: u64,
    /// Expiry bound for `last6` when static IPv6 routes are installed: `last6`
    /// is used only while `now` is before it.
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
    /// The first hop the path's own route gave when the Redirect was taken:
    /// the Redirect counts only while the route still gives it.
    pub redirect4_router: u32,
    /// How many dynamically joined IPv4 multicast groups are active (cold tail).
    pub groups4_len: usize,
    /// How many dynamically joined IPv6 multicast groups are active (cold tail).
    pub groups6_len: usize,
    /// Dynamically joined IPv4 multicast groups, first `groups4_len` (cold tail).
    pub groups4: [u32; GROUPS],
    /// Dynamically joined IPv6 multicast groups, first `groups6_len` (cold tail).
    pub groups6: [u128; GROUPS],
    /// The reports of groups to send (cold tail).
    pub reports: GroupReports,
    pmtu6: M::PathMtu6,
    path_mtu_entries: (usize, usize),
    has_pmtu4: bool,
    has_pmtu6: bool,
    // The counters of IPv4 Identifications.
    ident4: id4::Identifications,
    // The counter of IPv6 fragment Identifications.
    ident6: id6::Identifications,
    /// The IPv6 link MTU the link last handed up (`LinkParameters`, RFC
    /// 4861 6.3.2 `LinkMTU`), or zero while it handed up none: then
    /// `config.mtu` (cold tail).
    pub link_mtu6: u32,
    /// The configured IPv6 addresses and default router, and which of them
    /// the link found unique (cold tail).
    six: Configured6,
    /// Whether a binding of the host's acquires its IPv4 address on a link
    /// that addresses its frames, and so takes a unicast for it (`v4`'s
    /// `acquiring4`, RFC 2131 section 4.1) (cold tail).
    acquiring4: Acquiring,
    pmtu4: M::PathMtu4,
    address_limits: (usize, usize),
    route_limits: (usize, usize),
}

impl<M: Memory> Clone for Host<M>
where
    Icmp<M>: Clone,
    M::Addresses4: Clone,
    M::Addresses6: Clone,
    M::Routes4: Clone,
    M::Routes6: Clone,
    M::PathMtu4: Clone,
    M::PathMtu6: Clone,
{
    fn clone(&self) -> Self {
        Self {
            config: self.config,
            v4: self.v4.clone(),
            v4_len: self.v4_len,
            v6: self.v6.clone(),
            v6_len: self.v6_len,
            last4: self.last4,
            last6: self.last6,
            limit: self.limit,
            limit4: self.limit4,
            icmp: self.icmp.clone(),
            payload_max: self.payload_max,
            routes4_len: self.routes4_len,
            routes6_len: self.routes6_len,
            default4: self.default4,
            default6: self.default6,
            now: self.now,
            last4_until: self.last4_until,
            last6_until: self.last6_until,
            routes4: self.routes4.clone(),
            routes6: self.routes6.clone(),
            want_wake: self.want_wake,
            redirect4_src: self.redirect4_src,
            redirect4_dst: self.redirect4_dst,
            redirect4_tos: self.redirect4_tos,
            redirect4_set: self.redirect4_set,
            redirect4_gw: self.redirect4_gw,
            redirect4_router: self.redirect4_router,
            groups4_len: self.groups4_len,
            groups6_len: self.groups6_len,
            groups4: self.groups4,
            groups6: self.groups6,
            reports: self.reports,
            pmtu6: self.pmtu6.clone(),
            path_mtu_entries: self.path_mtu_entries,
            has_pmtu4: self.has_pmtu4,
            has_pmtu6: self.has_pmtu6,
            ident4: self.ident4.clone(),
            ident6: self.ident6.clone(),
            link_mtu6: self.link_mtu6,
            six: self.six,
            acquiring4: self.acquiring4,
            pmtu4: self.pmtu4.clone(),
            address_limits: self.address_limits,
            route_limits: self.route_limits,
        }
    }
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
    /// The configured IPv6 addresses and default router, read only: IP
    /// alone sets them, so their count never passes [`CONFIGURED6`].
    ///
    /// ```compile_fail
    /// fn widen<M: fictionet_layer_ip::Memory>(host: &mut fictionet_layer_ip::Host<M>) {
    ///     host.six.len = 9;
    /// }
    /// ```
    #[must_use]
    pub const fn configured6(&self) -> &Configured6 {
        &self.six
    }

    /// The host on `config`, with no addresses and no static routes, in the
    /// address arenas `v4` and `v6`, route arenas `rt4` and `rt6`, owing the
    /// ICMP messages of `owed`.
    // Parameters are not named like modules, so they never shadow module
    // namespaces in the Lean translation.
    #[must_use]
    pub fn new(
        config: Config,
        v4: M::Addresses4,
        v6: M::Addresses6,
        rt4: M::Routes4,
        rt6: M::Routes6,
        owed: Icmp<M>,
        path_mtus: (M::PathMtu4, M::PathMtu6),
    ) -> Self {
        let (pmtu4, pmtu6) = path_mtus;
        let path_mtu_entries = (pmtu4.as_ref().len(), pmtu6.as_ref().len());
        let mut host = Self {
            config,
            v4,
            v4_len: 0,
            v6,
            v6_len: 0,
            last4: (0, None),
            last6: (0, 0, None),
            limit: Limit::new(),
            icmp: owed,
            payload_max: payload_limits(config.mtu),
            routes4_len: 0,
            routes6_len: 0,
            default4: 0,
            default6: 0,
            now: 0,
            last4_until: u64::MAX,
            last6_until: u64::MAX,
            routes4: rt4,
            routes6: rt6,
            want_wake: u64::MAX,
            limit4: Limit::new(),
            redirect4_src: 0,
            redirect4_dst: 0,
            redirect4_tos: 0,
            redirect4_set: false,
            redirect4_gw: 0,
            redirect4_router: 0,
            groups4_len: 0,
            groups6_len: 0,
            groups4: [NO_GROUP4; GROUPS],
            groups6: [NO_GROUP6; GROUPS],
            reports: GroupReports::NONE,
            pmtu6,
            path_mtu_entries,
            has_pmtu4: false,
            has_pmtu6: false,
            ident4: id4::Identifications::new(fold_key(&config.ipv4_id_key)),
            ident6: id6::Identifications::new(fold_key(&config.ipv4_id_key)),
            link_mtu6: 0,
            six: configured6_of(config.gateway6),
            acquiring4: Acquiring::No,
            pmtu4,
            address_limits: (usize::MAX, usize::MAX),
            route_limits: (usize::MAX, usize::MAX),
        };
        host.v4.as_mut().fill(NO_CIDR4);
        host.v6.as_mut().fill(NO_CIDR6);
        host.routes4.as_mut().fill(NO_ROUTE4);
        host.routes6.as_mut().fill(NO_ROUTE6);
        host.pmtu4.as_mut().fill(NO_PMTU4);
        host.pmtu6.as_mut().fill(NO_PMTU6);
        host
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
    #[cold]
    #[inline(never)]
    pub fn payload_max4(&self, destination: u32) -> u32 {
        let link = self.payload_max.0;
        if !self.has_pmtu4 {
            return link;
        }
        let count = self.path_mtu_entries.0;
        let path = self.pmtu4.as_ref()[(destination as usize) % count];
        if (path.mtu != 0)
            & (path.destination == destination)
            & (self.now.saturating_sub(path.set_at) < self.config.path_mtu_expiry_ms.0)
        {
            let payload = u32::from(path.mtu).saturating_sub(v4::HEADER as u32);
            if payload < link { payload } else { link }
        } else {
            link
        }
    }

    /// Records the IPv4 path MTU `mtu` to `destination` from a
    /// Fragmentation Needed a transport took, at `self.now`, as Linux's
    /// `__ip_rt_update_pmtu` does: never above the path's current MTU, held
    /// for the expiry; the same MTU again renews it only once half its time
    /// has passed. An MTU below `MIN_PMTU4` is taken as `MIN_PMTU4` (or
    /// the path's current MTU, if less), locking the route so datagrams
    /// in discovery mode `Want` can be fragmented.
    fn lower_pmtu4(&mut self, destination: u32, mtu: u16) {
        let count = self.path_mtu_entries.0;
        if count == 0 {
            return;
        }
        let current = self.payload_max4(destination) + v4::HEADER as u32;
        let (mtu, df) = if mtu < MIN_PMTU4 {
            let floor = if current < u32::from(MIN_PMTU4) {
                current as u16
            } else {
                MIN_PMTU4
            };
            (floor, Df::Clear)
        } else {
            (mtu, Df::Set)
        };
        if u32::from(mtu) > current {
            return;
        }
        let at = (destination as usize) % count;
        let expiry = self.config.path_mtu_expiry_ms.0;
        if u32::from(mtu) == current {
            let entry = self.pmtu4.as_ref()[at];
            let elapsed = self.now.saturating_sub(entry.set_at);
            let held = (entry.mtu != 0) & (entry.destination == destination) & (elapsed < expiry);
            if held {
                // An equal report cannot unlock a held floor. A report below
                // the floor can lock an existing estimate immediately.
                let unlock = df == Df::Set && entry.df == Df::Clear;
                let premature_renewal = df == entry.df && elapsed < expiry / 2;
                if unlock || premature_renewal {
                    return;
                }
            } else if df == Df::Set {
                return;
            }
        }
        self.pmtu4.as_mut()[at] = PathMtu4 {
            destination,
            mtu,
            set_at: self.now,
            df,
        };
        self.has_pmtu4 = true;
    }

    /// DF for discovery mode `Want`, clear while the path MTU is locked
    /// at the floor by an unexpired estimate.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub(crate) fn df4(&self, destination: u32) -> Df {
        let count = self.path_mtu_entries.0;
        if count == 0 {
            return Df::Set;
        }
        let path = self.pmtu4.as_ref()[(destination as usize) % count];
        if (path.mtu != 0)
            & (path.destination == destination)
            & (self.now.saturating_sub(path.set_at) < self.config.path_mtu_expiry_ms.0)
        {
            path.df
        } else {
            Df::Set
        }
    }

    /// The longest payload of an IPv6 packet to `destination`: the link's
    /// (`payload_max.1`), or less when a Packet Too Big lowered the PMTU of
    /// its path ([`path_payload6`]).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn payload_max6(&self, destination: u128) -> u32 {
        let link = self.payload_max.1;
        if !self.has_pmtu6 {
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

    /// The configured IPv6 path MTU cache places, including empty ones.
    #[must_use]
    pub fn pmtu6_entries(&self) -> &[Pmtu6] {
        &self.pmtu6.as_ref()[..self.path_mtu_entries.1]
    }

    /// A Packet Too Big reporting `mtu`, at least the IPv6 minimum link MTU,
    /// came at `now` about a packet to `destination`. A transport took it or
    /// IP recognized a quote of a local Echo Reply. The PMTU becomes the reported MTU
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
        let count = self.path_mtu_entries.1;
        if count == 0 {
            return;
        }
        let link = self.mtu6() as u32;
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
        self.has_pmtu6 = true;
    }

    /// Drops the owed messages at the head of the queue that outgrew their
    /// path since they were owed ([`Icmp::drop_unfitting`]), so the head
    /// fits. `prepare` settles before it expires reassembly (the drops make
    /// room for Time Exceeded messages, which always fit: at most 1280
    /// octets); an arrival left for later because messages are owed settles
    /// first, so what is left at the head goes when `prepare` is next asked.
    /// A drop happens at `now`, so the clock moves to `now` only when
    /// something was dropped.
    #[cold]
    #[inline(never)]
    pub fn settle_owed(&mut self, now: u64) {
        let count = if self.has_pmtu6 {
            self.path_mtu_entries.1
        } else {
            0
        };
        let entries = &self.pmtu6.as_ref()[..count];
        let dropped = self.icmp.drop_unfitting(
            entries,
            self.payload_max.1,
            (now.max(self.now), self.config.path_mtu_expiry_ms.1),
        );
        if dropped {
            let _ = self.tick(now);
        }
    }

    /// Whether a reply, or an error about a packet, has a place after dropping
    /// any unsendable head.
    fn place_for_answer(&mut self, now: u64) -> bool {
        if self.icmp.is_full() {
            self.settle_owed(now);
        }
        !self.icmp.is_full()
    }

    /// Whether a reply of `len` octets, or an error about a packet, has a place
    /// ([`Self::place_for_answer`]) and octets, after asking the memory for more
    /// when it has none.
    fn room_for_answer(&mut self, now: u64, len: usize) -> bool {
        self.place_for_answer(now) && self.icmp.make_room(self.icmp.kept, len)
    }

    /// Rechecks the owed messages of `family` after its addresses or routes
    /// changed. One whose source the host may no longer send from is dropped
    /// (RFC 1122 section 3.2.1.3: "When a host sends any datagram, the IP
    /// source address MUST be one of its own IP addresses"; RFC 4862 section
    /// 5.5.4), as is one left without a next hop. The others keep their
    /// octets and their order and go by the next hop of the new routes.
    #[cold]
    #[inline(never)]
    pub fn revalidate_owed(&mut self, now: u64, family: Version) {
        let now = now.max(self.now);
        let mut end = self.icmp.head();
        let mut kept = 0;
        let mut index = 0;
        while index < self.icmp.len {
            let from = self.icmp.place(index);
            let message = self.icmp.queue.as_ref()[from];
            let hop = self.revalidated_owed_hop(family, from, message, now);
            if let Some(hop) = hop {
                let to = self.icmp.place(kept);
                end = self.icmp.move_message(from, to, end);
                self.icmp.queue.as_mut()[to].hop = hop;
                kept += 1;
            }
            index += 1;
        }
        self.icmp.keep(kept, end);
    }

    /// The next hop at `now` of the `message` owed in place `at`: the
    /// same when it is not of `family`, none when the message goes no more.
    fn revalidated_owed_hop(
        &self,
        family: Version,
        at: usize,
        message: Message,
        now: u64,
    ) -> Option<Address> {
        match (family, message.hop) {
            (Version::V4, Address::V4(_)) => self.owed_hop4(at, message, now),
            (Version::V6, Address::V6(_)) => self.owed_hop6(at, message, now),
            _ => Some(message.hop),
        }
    }

    /// The next hop at `now` of the IPv4 `message` owed in place `at`, none
    /// when the host may not send from its source. The rest of a datagram of
    /// which a fragment has left keeps its hop, whatever the routes say now, as
    /// in Linux, which routes a datagram once. An `IGMPv2`
    /// message goes from the unspecified address when the host had none.
    fn owed_hop4(&self, at: usize, message: Message, now: u64) -> Option<Address> {
        let Some(h) = v4::taken(self.icmp.message_bytes(at)) else {
            return None;
        };
        let unspecified_igmp = h.source == 0 && h.protocol == igmp::PROTOCOL;
        if !unspecified_igmp && !self.sends_from4(h.source) {
            return None;
        }
        if message.gone != 0 {
            return self.kept_hop4(message.hop, h.destination);
        }
        match self.next_hop4_for_at(h.source, h.destination, h.tos, now) {
            Some(hop) => Some(Address::v4(hop)),
            None => None,
        }
    }

    /// The hop `hop` that the rest of a datagram for `destination` keeps: none
    /// when it is a router's address, not `destination` itself, and now a
    /// broadcast address of the host. That is no router's address (Linux:
    /// `fib_check_nh_v4_gw`, `net/ipv4/fib_semantics.c`), and RFC 1122 section
    /// 3.3.6 lets only a datagram for a broadcast or multicast address go to
    /// every station.
    fn kept_hop4(&self, hop: Address, destination: u32) -> Option<Address> {
        if let Address::V4(octets) = hop
            && u32::from_be_bytes(octets) != destination
            && v4::broadcast_hop4(self, u32::from_be_bytes(octets))
        {
            return None;
        }
        Some(hop)
    }

    /// The next hop at `now` of the IPv6 `message` owed in place `at`, as
    /// [`Host::owed_hop4`] says for IPv4. An `MLDv2` Report goes
    /// from the unspecified address before the host has a link-local one
    /// (RFC 3810 section 5.2.13).
    fn owed_hop6(&self, at: usize, message: Message, now: u64) -> Option<Address> {
        let Some(header) = ipv6::fixed(self.icmp.message_bytes(at)) else {
            return None;
        };
        let unspecified_mld = header.source == 0 && header.destination == mld::ALL_MLDV2_ROUTERS;
        if !unspecified_mld && !self.sends_from6(header.source) {
            return None;
        }
        if message.gone != 0 {
            return Some(message.hop);
        }
        self.next_hop6_at(header.destination, now)
    }

    /// Whether the host answers from `address`: one it holds, or one it
    /// takes datagrams for under `any_ip` that is no broadcast address of
    /// its networks (RFC 1122 section 3.2.1.3 (d) and (e): a directed
    /// broadcast "MUST NOT be used as a source address").
    fn sends_from4(&self, address: u32) -> bool {
        self.holds4(address) || (self.any_ip_ours4(address) && !v4::broadcast4(self, address))
    }

    /// Whether the host answers from `address`: one it holds, or one it
    /// takes datagrams for under `any_ip`.
    fn sends_from6(&self, address: u128) -> bool {
        self.holds6(address) || self.any_ip_ours6(address)
    }

    /// Takes the learned Redirect out before the addresses or routes change,
    /// if its path still has at `now` the router it was taken in the place of.
    /// [`Host::keep_redirect4`] puts it back after the change.
    #[cold]
    #[inline(never)]
    pub fn take_redirect4(&mut self, now: u64) -> Option<Redirect4> {
        if !self.redirect4_set {
            return None;
        }
        self.redirect4_set = false;
        if !self.routes4_by(self.redirect4_router, self.redirect4_dst, now) {
            return None;
        }
        Some(Redirect4 {
            source: self.redirect4_src,
            destination: self.redirect4_dst,
            tos: self.redirect4_tos,
            gateway: self.redirect4_gw,
            router: self.redirect4_router,
        })
    }

    /// Puts the Redirect `learned` back after the addresses or routes
    /// changed, if it still stands: the host may send from its source, its
    /// path is off the link and has the same router without it before and
    /// after (RFC 1122 section 3.2.2.2: a Redirect counts only from "the
    /// current first-hop gateway for the specified destination"; Linux drops
    /// it with the route's next hop, `free_nh_exceptions`), and its gateway
    /// is another host on a connected network. Otherwise the path goes by its
    /// route again.
    #[cold]
    #[inline(never)]
    pub fn keep_redirect4(&mut self, now: u64, learned: Option<Redirect4>) {
        let Some(r) = learned else {
            return;
        };
        if !self.sends_from4(r.source)
            || !v4::on_arrival_net(self, r.gateway)
            || v4::broadcast_hop4(self, r.gateway)
            || self.sends_from4(r.gateway)
        {
            return;
        }
        if self.routes4_by(r.router, r.destination, now)
            && !self.is_direct4(r.source, r.destination)
        {
            self.redirect4_src = r.source;
            self.redirect4_dst = r.destination;
            self.redirect4_tos = r.tos;
            self.redirect4_gw = r.gateway;
            self.redirect4_router = r.router;
            self.redirect4_set = true;
        }
    }

    /// Advances the clock to `now` while a learned path MTU may expire by
    /// it, so the path is back at the link's MTU from its expiry on.
    #[inline]
    pub const fn path_mtu_clock(&mut self, now: u64) {
        if self.has_pmtu4 | self.has_pmtu6 {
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
    /// permanently joined and never dynamically added). It is not while the
    /// reports of the groups left need the places.
    #[cold]
    #[inline(never)]
    pub const fn join_group4(&mut self, group: u32) -> bool {
        if !self.has_group4(group) && self.groups4_len + self.reports.left4(group) >= REPORTED {
            return false;
        }
        join_group4(&mut self.groups4, &mut self.groups4_len, group)
    }

    /// Leaves a dynamically joined IPv4 multicast group (RFC 2236 sections 3
    /// and 6). Returns `true` if removed.
    #[cold]
    #[inline(never)]
    pub const fn leave_group4(&mut self, group: u32) -> bool {
        leave_group4(&mut self.groups4, &mut self.groups4_len, group)
    }

    /// Whether `group` is in the dynamic IPv4 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub const fn has_group4(&self, group: u32) -> bool {
        has_group4(&self.groups4, self.groups4_len, group)
    }

    /// Joins an IPv6 multicast group (RFC 3810 sections 3 and 6). Returns
    /// `true` if `group` is now joined (excluding `ff02::1` and scopes 0/1).
    /// It is not while the reports of the groups left need the places.
    /// None is on a link IPv6 does not run on (an MTU below 1280, RFC 8200
    /// section 5), as Linux refuses it (`__ipv6_dev_mc_inc`).
    #[cold]
    #[inline(never)]
    pub const fn join_group6(&mut self, group: u128) -> bool {
        if self.config.mtu < v6::MTU_MIN {
            return false;
        }
        if !self.has_group6(group) && self.groups6_len + self.reports.left6(group) >= REPORTED {
            return false;
        }
        join_group6(&mut self.groups6, &mut self.groups6_len, group)
    }

    /// Leaves a dynamically joined IPv6 multicast group (RFC 3810 sections 3
    /// and 6). Returns `true` if removed.
    #[cold]
    #[inline(never)]
    pub const fn leave_group6(&mut self, group: u128) -> bool {
        leave_group6(&mut self.groups6, &mut self.groups6_len, group)
    }

    /// Whether `group` is in the dynamic IPv6 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub const fn has_group6(&self, group: u128) -> bool {
        has_group6(&self.groups6, self.groups6_len, group)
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

    /// The length and next hop of the packet that goes next: the first report
    /// of a group, else the first ICMP message.
    #[inline]
    fn front(&self) -> Option<Header<Frame<u32>>> {
        match self.reports.first() {
            Some(report) => Some(report.header()),
            None => self.icmp.front(),
        }
    }

    /// Writes `report` into `out`, which is as long, from the addresses held
    /// now (RFC 2236 sections 2, 3 and 6, RFC 3810 sections 5.2 and 6.1).
    #[cold]
    #[inline(never)]
    fn write_report(&self, report: GroupReport, out: &mut [u8]) {
        let source4 = if self.v4_len > 0 {
            self.v4.as_ref()[0].address
        } else {
            0
        };
        let _ = match report {
            GroupReport::Join4(group) => {
                write_igmp_packet(source4, igmp::Kind::V2Report, group, out)
            }
            GroupReport::Leave4(group) => write_igmp_packet(source4, igmp::Kind::Leave, group, out),
            GroupReport::Join6(group) => write_mld_report_packet(
                self.mld_report_source(),
                group,
                mld::RecordType::ChangeToExclude,
                out,
            ),
            GroupReport::Leave6(group) => write_mld_report_packet(
                self.mld_report_source(),
                group,
                mld::RecordType::ChangeToInclude,
                out,
            ),
        };
    }

    /// Updates the host's clock used for route expiry checks, invalidating
    /// cached next hops if their expiry bound has been reached. The clock
    /// keeps the later of its time and the call's: a call at an older time
    /// does not move it back, so an expired route stays expired.
    #[cold]
    #[inline(never)]
    pub const fn set_now(&mut self, now: u64) {
        let at = call_time(now);
        if at > self.now {
            self.now = at;
        }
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

    /// Adds `cidr` to the IPv4 addresses if the table has room and a host
    /// may hold it beside the addresses held: the held addresses with
    /// `cidr` after them pass [`Ip::addrs_valid`], the rule `Ip::build`
    /// applies. The next hop kept for the last destination goes, which may
    /// be on the new network. Otherwise changes nothing and returns `false`.
    pub fn add4(&mut self, cidr: Cidr4) -> bool {
        let places = self.v4.as_mut();
        if (self.v4_len >= places.len()) | (self.v4_len >= self.address_limits.0) {
            return false;
        }
        let kept = places[self.v4_len];
        places[self.v4_len] = cidr;
        let after = self.v4_len + 1;
        if !Ip::<M>::addrs_valid(&places[..after], &[]) {
            places[self.v4_len] = kept;
            return false;
        }
        self.v4_len += 1;
        self.last4 = (0, None);
        self.last4_until = u64::MAX;
        true
    }

    /// Adds `cidr` to the IPv6 addresses if the table has room and a host
    /// may hold it ([`Ip::addrs_valid`], the rule `Ip::build` applies).
    /// Otherwise changes nothing and returns `false`.
    pub fn add6(&mut self, cidr: Cidr6) -> bool {
        if !Ip::<M>::addrs_valid(&[], &[cidr]) {
            return false;
        }
        let places = self.v6.as_mut();
        if (self.v6_len >= places.len()) | (self.v6_len >= self.address_limits.1) {
            return false;
        }
        places[self.v6_len] = cidr;
        self.v6_len += 1;
        true
    }

    /// Adds a static IPv4 route at `now` if the table has room. The clock
    /// moves to `now`: a host that held no route may not have kept the time
    /// of its last call, and a route that ended by `now` is not used.
    pub fn add_route4(&mut self, now: u64, route: Route4) -> bool {
        let places = self.routes4.as_mut();
        if (self.routes4_len >= places.len()) | (self.routes4_len >= self.route_limits.0) {
            return false;
        }
        places[self.routes4_len] = route;
        self.routes4_len += 1;
        self.last4 = (0, None);
        self.last4_until = u64::MAX;
        self.set_now(now);
        true
    }

    /// Removes all static IPv4 routes.
    pub const fn clear_routes4(&mut self) {
        self.routes4_len = 0;
        self.default4 = 0;
        self.last4 = (0, None);
        self.last4_until = u64::MAX;
    }

    /// Adds a static IPv6 route at `now` if the table has room. The clock
    /// moves to `now`: a host that held no route may not have kept the time
    /// of its last call, and a route that ended by `now` is not used.
    pub fn add_route6(&mut self, now: u64, route: Route6) -> bool {
        let places = self.routes6.as_mut();
        if (self.routes6_len >= places.len()) | (self.routes6_len >= self.route_limits.1) {
            return false;
        }
        places[self.routes6_len] = route;
        self.routes6_len += 1;
        self.last6 = (0, 0, None);
        self.last6_until = u64::MAX;
        self.set_now(now);
        true
    }

    /// Removes all static IPv6 routes.
    pub const fn clear_routes6(&mut self) {
        self.routes6_len = 0;
        self.default6 = 0;
        self.last6 = (0, 0, None);
        self.last6_until = u64::MAX;
    }

    /// Adds the configured IPv6 addresses the link found unique and
    /// `deprecated` or not, in the order configured.
    fn hold6(&mut self, deprecated: bool) {
        let mut at = 0;
        while at < self.six.len {
            if self.six.assigned[at] & (self.six.deprecated[at] == deprecated) {
                let _ = self.add6(self.six.addresses[at]);
            }
            at += 1;
        }
    }

    /// Selects the best IPv6 source address for `destination` under RFC 6724
    /// section 5 (Rules 1, 2, 3, 6, and 8): Rule 3 avoids the addresses the
    /// link reported deprecated (RFC 4862 section 5.5.4).
    #[must_use]
    pub fn source_for6(&self, destination: u128) -> Option<u128> {
        let six = &self.six;
        let mut deprecated = [0; CONFIGURED6];
        let mut at = 0;
        while at < six.len {
            if six.deprecated[at] {
                deprecated[at] = six.addresses[at].address;
            }
            at += 1;
        }
        select_source6_avoiding(self.v6.as_ref(), self.v6_len, &deprecated, destination)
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
    /// matching `source` under the mask of any entry of `source`; an address
    /// held with two masks has both. An address the host only takes in under
    /// `any_ip` has no mask: from it, itself and every address on a network
    /// of the host are on-link. An address the host holds is reached directly
    /// from any source, as in Linux, whose `local` table comes before any
    /// other.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn is_direct4(&self, source: u32, destination: u32) -> bool {
        self.is_direct4_at(source, destination, self.now)
    }

    /// `is_direct4` by the routes unexpired at `now`, which say what the host
    /// takes in under `any_ip`.
    fn is_direct4_at(&self, source: u32, destination: u32, now: u64) -> bool {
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
        let mut direct = false;
        while (at < self.v4_len) & !direct {
            let cidr = addresses[at];
            let mask = mask4(cidr.prefix);
            let bcast = (cidr.prefix < 31) & (((cidr.address & mask) | !mask) == destination);
            let net = (cidr.address == source) & ((cidr.address & mask) == (destination & mask));
            let own = cidr.address == destination;
            if bcast | net | own {
                direct = true;
            }
            at += 1;
        }
        direct
            || (self.any_ip_ours4_at(source, now)
                && !self.holds4(source)
                && ((source == destination) || v4::on_arrival_net(self, destination)))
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
            && self.routes4_by(self.redirect4_router, destination, now)
        {
            return self.gateway4_hop(self.redirect4_gw);
        }
        self.route4_at(destination, now)
    }

    /// Whether the host's routes give `router` for `destination`, which is
    /// off the link, at `now`.
    fn routes4_by(&self, router: u32, destination: u32, now: u64) -> bool {
        match self.route4_at(destination, now) {
            Some(hop) => hop == router,
            None => false,
        }
    }

    /// The router the host's routes give for `destination`, which is off the
    /// link, at `now`: the longest-prefix unexpired static route's, else the
    /// default gateway; `None` without one.
    fn route4_at(&self, destination: u32, now: u64) -> Option<u32> {
        if self.routes4_len > 0
            && let Some(gw) = lookup4(
                self.routes4.as_ref(),
                self.routes4_len,
                self.default4,
                destination,
                now,
            )
        {
            return self.gateway4_hop(gw);
        }
        if self.config.gateway4 == 0 {
            return None;
        }
        self.gateway4_hop(self.config.gateway4)
    }

    /// `gateway` as the next hop of a datagram off the link, unless it is a
    /// broadcast address: the link would send the datagram to
    /// its broadcast address, and RFC 1122 section 3.3.6 says "When a host
    /// sends a datagram to a link-layer broadcast address, the IP
    /// destination address MUST be a legal IP broadcast or IP multicast
    /// address".
    fn gateway4_hop(&self, gateway: u32) -> Option<u32> {
        if v4::broadcast_hop4(self, gateway) {
            return None;
        }
        Some(gateway)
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
        self.route4_at(destination, now)
    }

    /// Updates the cached IPv4 next hop and its expiry bound for `destination`
    /// at `self.now`. Only caches when a single non-link-local IPv4 address is
    /// configured and no Redirect is held, so the cache is exact for every
    /// valid source and TOS.
    #[cold]
    #[inline(never)]
    fn cache_hop4(&mut self, source: u32, destination: u32, tos: u8) {
        let simple = (self.v4_len == 1)
            & !self.redirect4_set
            & (self.routes4_len == 0)
            & ((source >> 24) != 0)
            & ((source >> 16) != 0xa9fe);
        if simple {
            self.last4 = (
                destination,
                self.next_hop4_for_at(source, destination, tos, self.now),
            );
        } else {
            self.last4 = (0, None);
        }
        self.last4_until = u64::MAX;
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
    /// it is link-local, multicast or on the network of an address held or
    /// configured (`Configured6::on_link`), else the longest-prefix unexpired
    /// static route, else the default router; `None` without one (RFC 4861
    /// section 5.2).
    #[must_use]
    pub fn next_hop6_at(&self, destination: u128, now: u64) -> Option<Address> {
        if destination >> 120 == 0xff {
            return Some(Address::v6(destination));
        }
        if destination >> 118 == 0x3fa {
            return Some(Address::v6(destination));
        }
        if self.six.on_link(destination) {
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
            && let Some(gw) = lookup6(
                self.routes6.as_ref(),
                self.routes6_len,
                self.default6,
                destination,
                now,
            )
        {
            return Some(Address::v6(gw));
        }
        if self.config.gateway6 == 0 {
            return None;
        }
        Some(Address::v6(self.config.gateway6))
    }

    /// Whether a datagram from `source` to `destination` has an IPv4 next hop
    /// at `now`: it is direct, or a route leads there. A Redirect changes the
    /// router of a route and makes no way of its own.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn reaches4(&self, source: u32, destination: u32, now: u64) -> bool {
        self.is_direct4_at(source, destination, now) || self.route4_at(destination, now).is_some()
    }

    /// Whether the last IPv4 datagram went to `destination`, and its next hop
    /// is kept. From every address the host has, `destination` then has one.
    /// Under `any_ip` a datagram may name other sources, so the answer is no.
    #[must_use]
    #[inline]
    pub const fn went4(&self, destination: u32) -> bool {
        (self.last4.0 == destination) & self.last4.1.is_some() & !self.config.any_ip
    }

    /// Whether the last IPv6 datagram went to `destination`, and its next hop
    /// is kept and stands at `now`.
    #[must_use]
    #[inline]
    pub const fn went6(&self, destination: u128, now: u64) -> bool {
        (self.last6.1 == destination) & self.last6.2.is_some() & (now < self.last6_until)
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

    /// Whether `address` is configured and the link still tests it: no
    /// datagram goes from it yet (RFC 4862 section 5.4: a tentative address
    /// is not assigned to an interface).
    const fn testing6(&self, address: u128) -> bool {
        let six = &self.six;
        let mut at = 0;
        while (at < six.len) & (at < CONFIGURED6) {
            if six.addresses[at].address == address {
                return !six.assigned[at] & !six.refused[at];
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
            && (self.last6.0 == src) & (self.last6.1 == destination) & (self.now < self.last6_until)
        {
            return Some(Address::v6(hop));
        }
        if !self.holds6(src) {
            return None;
        }
        self.next_hop6(destination)
    }

    /// Applies the IPv6 path MTU limit to a chosen next hop.
    fn finish_hop6(
        &self,
        send: &Send,
        destination: u128,
        hop: Option<Address>,
    ) -> Result<Option<Address>, Sending<Frame<u32>, SendRefusal>> {
        let most = self.payload_max6(destination);
        if hop.is_some() && send.payload > most {
            return Err(Sending::Never(SendRefusal::TooLarge(most)));
        }
        Ok(hop)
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
        self.finish_hop6(send, destination, hop)
    }

    /// Checks IPv6 send rules shared by [`Self::route6_for`] and
    /// [`Self::header_local`]. Returns `Ok(Some(hop))` on a cached route hit
    /// when `use_cache` is true, `Ok(None)` when all checks pass and the
    /// caller chooses the hop, or `Err(answer)` on refusal/deferral.
    fn check_send6(
        &self,
        send: &Send,
        destination: u128,
        use_cache: bool,
    ) -> Result<Option<Address>, Sending<Frame<u32>, SendRefusal>> {
        let Address::V6(s) = send.source else {
            return Err(Sending::Never(SendRefusal::Arguments));
        };
        // The options of RFC 791 have no place in an IPv6 header.
        if send.options.octets() != 0
            || matches!(send.protocol, 0 | 43 | 44 | 46 | 50 | 51 | 59 | 60)
        {
            return Err(Sending::Never(SendRefusal::Arguments));
        }
        let scope = ((destination >> 112) as u8) & 0x0f;
        // RFC 4291 2.7: scope 0 is reserved, and an interface-local group "is
        // useful only for loopback transmission of multicast" (Linux
        // `ip6_finish_output2` frees a packet to one on another link).
        let nowhere = (scope == 0) | ((scope == 1) & !self.config.loopback);
        if (destination == 0) | (destination == 1) | ((destination >> 120 == 0xff) & nowhere) {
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
            if use_cache
                && let Some(hop) = self.last6.2
                && (self.last6.0 == source)
                    & (self.last6.1 == destination)
                    & (self.now < self.last6_until)
            {
                return Ok(Some(Address::v6(hop)));
            }
            if !self.holds6(source) && !self.any_ip_ours6(source) {
                if self.testing6(source) {
                    return Err(Sending::Later);
                }
                return Err(Sending::Never(SendRefusal::Arguments));
            }
        }
        Ok(None)
    }

    /// The IPv6 next hop for `send` to `destination`, or what `header_for`
    /// answers instead: never for a source of the other family, an
    /// extension-header or `IPsec` next-header value, the unspecified source
    /// outside address initialization, or a source the interface neither
    /// holds nor takes datagrams for under `any_ip` (RFC 1122 3.2.1.3);
    /// later for a configured one still tested (`testing6`).
    fn route6_for(
        &self,
        send: &Send,
        destination: u128,
    ) -> Result<Option<Address>, Sending<Frame<u32>, SendRefusal>> {
        match self.check_send6(send, destination, true) {
            Ok(Some(hop)) => Ok(Some(hop)),
            Ok(None) => Ok(self.next_hop6(destination)),
            Err(answer) => Err(answer),
        }
    }

    /// The first end of a static route after IP's clock, `u64::MAX` when none
    /// ends. A send that waits, for IP or for the link, can have another next
    /// hop from then on, or none.
    #[cold]
    #[inline(never)]
    fn route_end(&self) -> u64 {
        let end4 = routes::earliest_expiry4(self.routes4.as_ref(), self.routes4_len, self.now);
        let end6 = routes::earliest_expiry6(self.routes6.as_ref(), self.routes6_len, self.now);
        if end4 < end6 { end4 } else { end6 }
    }

    /// The IPv4 maximum datagram lifetime in milliseconds.
    pub(crate) const fn identification_lifetime(&self) -> u64 {
        if self.config.reassembly_timeout_ms > 120_000 {
            self.config.reassembly_timeout_ms
        } else {
            120_000
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn send_df4(&self, mode: DfMode, destination: u32) -> Df {
        if self.has_pmtu4 && matches!(mode, DfMode::Want) {
            self.df4(destination)
        } else if matches!(mode, DfMode::Dont) {
            Df::Clear
        } else {
            Df::Set
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header4(
        &self,
        send: &Send,
        destination: u32,
        hop: Option<Address>,
    ) -> Sending<Frame<u32>, SendRefusal> {
        header_to(send, v4::HEADER, self.payload_max4(destination), hop)
    }

    /// The IPv4 header for a send onto the link from `source`, an address of
    /// the host, or none yet when `init_src`. Its next hop is that of the last
    /// send when that went to `destination` too, else the route lookup's.
    #[allow(clippy::inline_always, reason = "part of decide_header (hot path)")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header4_out(
        &self,
        send: &Send,
        source: u32,
        destination: u32,
        init_src: bool,
    ) -> Sending<Frame<u32>, SendRefusal> {
        let hop = if init_src {
            self.next_hop4_for_at(source, destination, send.tos, self.now)
        } else if let Some(nh) = self.last4.1
            && self.last4.0 == destination
        {
            Some(nh)
        } else {
            self.next_hop4_for_at(source, destination, send.tos, self.now)
        };
        let hop = match hop {
            Some(nh) => Some(Address::v4(nh)),
            None => None,
        };
        self.header4(send, destination, hop)
    }

    /// The IPv4 header for a send from `source`, an address the host does
    /// not hold and takes datagrams for under `any_ip`, to `destination`.
    /// From a broadcast address of the host's networks nothing is sent
    /// (RFC 1122 section 3.2.1.3 (d) and (e): a directed broadcast "MUST NOT
    /// be used as a source address"). The next hop and the destination rules
    /// are `header_for`'s.
    #[cold]
    #[inline(never)]
    fn header_any_ip4(
        &self,
        send: &Send,
        source: u32,
        destination: u32,
    ) -> Sending<Frame<u32>, SendRefusal> {
        if (destination >> 24 == 0) | (destination >> 24 == 127) {
            return Sending::Never(SendRefusal::Arguments);
        }
        if v4::broadcast4(self, source) {
            return Sending::Never(SendRefusal::Arguments);
        }
        let hop = match self.next_hop4_for_at(source, destination, send.tos, self.now) {
            Some(nh) => Some(Address::v4(nh)),
            None => None,
        };
        self.header4(send, destination, hop)
    }

    /// Shared send header check for [`Self::header_for`] (`inside` is `None`)
    /// and [`Self::header_local`] (the most octets of payload that the host
    /// receives): runs one set of source, TTL, destination, protocol, and size
    /// checks and chooses the first hop (`Some(send.destination)` inside the
    /// host, else the route lookup).
    #[allow(
        clippy::inline_always,
        reason = "inlined into header_for (hot path) and header_local (cold wrapper)"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn decide_header(&self, send: &Send, inside: Option<u32>) -> Sending<Frame<u32>, SendRefusal> {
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
                let init_src = source >> 24 == 0;
                if init_src {
                    if !initialization4(send, source, destination) {
                        return Sending::Never(SendRefusal::Arguments);
                    }
                } else if inside.is_some() {
                    if !self.takes_local(&send.source) {
                        return Sending::Never(SendRefusal::Arguments);
                    }
                } else if !self.holds4(source) {
                    if self.any_ip_ours4(source) {
                        return self.header_any_ip4(send, source, destination);
                    }
                    return Sending::Never(SendRefusal::Arguments);
                }
                if (destination >> 24 == 0) | (destination >> 24 == 127) {
                    return Sending::Never(SendRefusal::Arguments);
                }
                if let Some(most) = inside {
                    return header_to(send, v4::HEADER, most, Some(send.destination));
                }
                self.header4_out(send, source, destination, init_src)
            }
            Address::V6(d) => {
                let destination = u128::from_be_bytes(d);
                let (most, found) = if let Some(most) = inside {
                    let found = match self.check_send6(send, destination, false) {
                        Ok(_) if !self.takes_local(&send.source) => {
                            Err(Sending::Never(SendRefusal::Arguments))
                        }
                        Ok(_) => Ok(Some(send.destination)),
                        Err(answer) => Err(answer),
                    };
                    (most, found)
                } else {
                    (self.payload_max.1, self.hop6_for(send, destination))
                };
                match found {
                    Ok(hop) => header_to(send, v6::HEADER, most, hop),
                    Err(answer) => answer,
                }
            }
        }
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
    /// permits. IPv4 uses the current path MTU, and no datagram waits for
    /// an Identification.
    /// Under `any_ip` a source the host takes datagrams for (its route
    /// points at one of the host's own addresses) counts as assigned to
    /// it, so the host answers from the address it was asked at.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked twice for every unit sent: out of line it costs a call and the answer's copies"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn header_for(&self, send: &Send) -> Sending<Frame<u32>, SendRefusal> {
        self.decide_header(send, None)
    }

    /// Whether `destination` is on the network of an IPv6 address held or
    /// configured (`Configured6::on_link`), and so on the link (RFC 4861
    /// section 5.2).
    fn on_prefix6(&self, destination: u128) -> bool {
        let addresses = self.v6.as_ref();
        let mut at = 0;
        let mut hit = self.six.on_link(destination);
        while (at < self.v6_len) & !hit {
            let cidr = addresses[at];
            let mask = mask6(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                hit = true;
            }
            at += 1;
        }
        hit
    }

    /// Whether `any_ip` takes in the off-link address `destination` at `now`:
    /// a route to one of the host's own addresses.
    #[cold]
    #[inline(never)]
    fn routed_here4(&self, destination: u32, now: u64) -> bool {
        !v4::on_arrival_net(self, destination)
            && (destination >> 16) != 0xa9fe
            && self.any_ip_ours4_at(destination, now)
    }

    /// Whether `address` is this host's, so that a datagram to it stays inside
    /// the host: one of its assigned addresses, or an off-link address it takes
    /// in under `any_ip` through a route to one of its own addresses.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked for every unit sent: a few compares when the address is not the host's"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn takes_local(&self, address: &Address) -> bool {
        self.takes_local_at(address, self.now)
    }

    /// `takes_local` by the routes unexpired at `now`.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked for every unit sent: a few compares when the address is not the host's"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn takes_local_at(&self, address: &Address, now: u64) -> bool {
        match *address {
            Address::V4(o) => {
                let dst = u32::from_be_bytes(o);
                self.holds4(dst) || (self.config.any_ip && self.routed_here4(dst, now))
            }
            Address::V6(o) => {
                let dst = u128::from_be_bytes(o);
                self.holds6(dst)
                    || (self.config.any_ip
                        && (dst >> 118) != 0x3fa
                        && !self.on_prefix6(dst)
                        && self.any_ip_ours6_at(dst, now))
            }
        }
    }

    /// The header for a transport unit addressed to this host itself (matching
    /// Linux's local routing table `RTN_LOCAL`): applies the same checks as
    /// [`Self::header_for`], using the destination itself as next hop even
    /// across local subnets without a default gateway. The source must be
    /// such an address too ([`Self::takes_local`]): "When a host sends any
    /// datagram, the IP source address MUST be one of its own IP addresses"
    /// (RFC 1122 section 3.2.1.3), and one on a connected network that the
    /// host does not hold is a neighbor's. Such a unit crosses no link, so no
    /// MTU bounds it: it carries at most `most` octets, what the host receives
    /// ([`Ip::header_inside`]).
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn header_local(&self, send: &Send, most: u32) -> Sending<Frame<u32>, SendRefusal> {
        self.decide_header(send, Some(most))
    }

    /// Writes the IP header of `request` into the front of `out`, whose rest
    /// is the transport's unit. The IP options that the unit begins with are
    /// taken into the header.
    ///
    /// Options that no datagram may carry (one is not whole, say) do not go:
    /// zeros, the End of Option List, stand in their place, and the datagram is
    /// sent without them. [`SendOptions::new`] tells beforehand which those are. A unit shorter
    /// than the options it is said to begin with has none, and goes as it is.
    #[allow(
        clippy::inline_always,
        reason = "`Ip::wrap` is this, for every unit sent"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn wrap(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        if request.options.octets() != 0 {
            self.wrap_and_take_in(now, request, out);
            return;
        }
        self.wrap_bare(now, request, out);
    }

    /// `wrap` where the unit begins with options: writes the header, then takes
    /// them into it. Few units have some, so this stays out of the way of the rest.
    #[cold]
    #[inline(never)]
    fn wrap_and_take_in(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        self.wrap_bare(now, request, out);
        options4::take_in(out, request.options.octets(), self.now);
    }

    /// `wrap` for a request without IP options, as each of TCP is.
    #[allow(
        clippy::inline_always,
        reason = "the header of every unit sent is written here"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn wrap_bare(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        let now = call_time(now);
        if now > self.now {
            self.now = now;
        }
        let hops = match request.hop_limit {
            Some(h) => h,
            None => self.config.hop_limit,
        };
        match (request.source, request.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let source = u32::from_be_bytes(s);
                let destination = u32::from_be_bytes(d);
                if self.last4.0 != destination {
                    self.cache_hop4(source, destination, request.tos);
                }
                let df = self.send_df4(request.df_mode, destination);
                let identification = match df {
                    Df::Set => 0,
                    Df::Clear => {
                        let tuple = id4::Tuple {
                            source,
                            destination,
                            protocol: request.protocol,
                        };
                        let lifetime = self.identification_lifetime();
                        self.ident4
                            .take(tuple, self.now, lifetime, self.icmp.len > 0)
                    }
                };
                let header = ipv4::Outgoing {
                    tos: request.tos,
                    identification,
                    dont_fragment: matches!(df, Df::Set),
                    ttl: hops,
                    protocol: request.protocol,
                    source,
                    destination,
                };
                let _ = ipv4::write(out, &header);
            }
            (Address::V6(s), Address::V6(d)) => {
                if self.routes6_len != 0 {
                    self.set_now(now);
                }
                wrap6(self, request.tos, request.protocol, hops, s, d, out);
            }
            _ => {}
        }
    }

    /// [`Self::wrap`] for a unit that stays inside the host. It crosses no
    /// link, so no estimate of a path clears Don't Fragment (as in Linux,
    /// where a local address has a route of its own).
    #[inline]
    pub fn wrap_inside(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        let df_mode = match request.df_mode {
            DfMode::Want | DfMode::Do => DfMode::Do,
            DfMode::Dont => DfMode::Dont,
        };
        self.wrap(
            now,
            &Send {
                df_mode,
                ..*request
            },
            out,
        );
    }

    /// Takes the `i`-th queued ICMP packet into `out`, advancing the clock.
    #[cold]
    #[inline(never)]
    pub fn emit_icmp_at(&mut self, now: u64, i: usize, out: &mut [u8]) {
        let _ = self.tick(now);
        let lifetime = self.identification_lifetime();
        self.ident4.left(self.now, lifetime);
        self.icmp.take_into(i, out);
    }

    /// Delivers a whole IPv4 or IPv6 packet turned back inside the host,
    /// borrowing only `Host`.
    #[cold]
    #[inline(never)]
    pub fn arrive_local<'a>(&mut self, now: u64, packet: &'a [u8]) -> Arrival<Above<'a>, Taken> {
        let now = call_time(now);
        if packet.is_empty() {
            return Arrival::Done;
        }
        let version = packet[0] >> 4;
        if version == 4 {
            if self.routes4_len != 0 {
                self.set_now(now);
            }
            v4::arrive_local(self, now, packet)
        } else if version == 6 {
            if self.routes6_len != 0 {
                self.set_now(now);
            }
            v6::arrive_local(self, now, packet)
        } else {
            Arrival::Done
        }
    }

    /// Answers a transport refusal of a locally turned-back packet, borrowing
    /// only `Host`.
    #[cold]
    #[inline(never)]
    pub fn refused_local(&mut self, now: u64, why: Refusal<'_>) {
        let Some((d, which)) = refusal_of(why) else {
            return;
        };
        let now = self.tick(now);
        let packet = d.packet;
        let version = if packet.is_empty() { 0 } else { packet[0] >> 4 };
        if version == 6 {
            v6::refused(self, now, d.link, packet, which);
        } else {
            v4::refused(self, now, d.link, true, packet, which);
        }
    }

    /// Applies a transport-validated Path MTU update, borrowing only `Host`.
    #[cold]
    #[inline(never)]
    pub fn path_too_big_local(&mut self, now: u64, t: TooBig) {
        let now = self.tick(now);
        match t.destination {
            Address::V4(d) => v4::lower_path(self, u32::from_be_bytes(d), t),
            Address::V6(d) => {
                if t.mtu as usize >= v6::MTU_MIN {
                    self.too_big6(now, u128::from_be_bytes(d), t.mtu);
                }
            }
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
        return Sending::Never(SendRefusal::TooLarge(most));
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

/// The smallest MTU a link may have (RFC 791 section 3.2: "Every internet
/// module must be able to forward a datagram of 68 octets without further
/// fragmentation").
pub const LINK_MTU_MIN: usize = 68;

/// Whether `timeout_ms` is an IPv4 reassembly timeout IP takes: positive
/// (RFC 1122 section 3.3.2: "There MUST be a reassembly timeout") and at
/// most `u64::MAX / 2`, so that a deadline fits.
const fn reassembly_timeout_valid(timeout_ms: u64) -> bool {
    (timeout_ms != 0) & (timeout_ms <= u64::MAX / 2)
}

/// Whether IP starts on `config`: the one check of the settings that
/// [`Ip::new`] and [`Ip::build`] make. `any_ip` starts off
/// ([`Ip::set_any_ip`]).
const fn config_valid(config: &Config) -> bool {
    (config.hop_limit != 0)
        & reassembly_timeout_valid(config.reassembly_timeout_ms)
        & (config.path_mtu_expiry_ms.0 >= PATH_MTU_EXPIRY_MS)
        & (config.path_mtu_expiry_ms.1 >= PATH_MTU_EXPIRY_MIN6_MS)
        & (config.mtu >= LINK_MTU_MIN)
        & !config.any_ip
}

/// The IP layer: the host's state, and the datagrams in reassembly, in
/// the arenas `M` names.
pub struct Ip<M: Memory> {
    /// The host's state.
    pub host: Host<M>,
    /// The datagrams in reassembly.
    pub reasm: Reasm<M>,
    /// The clock of the call at which the layer below last answered
    /// "later" for the message `prepare` offered: nothing is offered again
    /// at that clock. `u64::MAX` for none.
    pub deferred_at: u64,
    retry: Option<(Address, Retry)>,
    /// The IPv6 next hop whose resolution failed, for the transports; zero for
    /// none.
    failed_v6: u128,
}

impl<M: Memory> Clone for Ip<M>
where
    Host<M>: Clone,
    Reasm<M>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            host: self.host.clone(),
            reasm: self.reasm.clone(),
            deferred_at: self.deferred_at,
            retry: self.retry,
            failed_v6: self.failed_v6,
        }
    }
}

impl<M: Memory> Ip<M> {
    /// The layer on `config` for `limits`, on the arenas `arenas`, with no
    /// address; `None` when a setting is one no host may have (a hop limit
    /// or reassembly timeout of zero, a reassembly timeout above
    /// `u64::MAX / 2` milliseconds, a path MTU held for less than RFC 1191
    /// or RFC 8201 allows, an MTU below [`LINK_MTU_MIN`], `any_ip` on), when
    /// the limits do not suit the link's MTU ([`limits_valid`]), or when an
    /// arena is smaller than `layout(limits)` says. [`Self::build`] makes
    /// the same checks, and takes no MTU below 576, or below 1280 with an
    /// IPv6 address.
    #[must_use]
    pub fn new(config: Config, limits: &Limits, arenas: Arenas<M>) -> Option<Self> {
        if !config_valid(&config) || !limits_valid(limits, config.mtu) {
            return None;
        }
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
        } = arenas;
        let owed = Icmp::new(messages, message_bytes, &need);
        let mut host = Host::new(
            config,
            addresses4,
            addresses6,
            routes4,
            routes6,
            owed,
            (path_mtu4, path_mtu6),
        );
        host.path_mtu_entries = need.path_mtu_entries;
        host.address_limits = (need.addresses4, need.addresses6);
        host.route_limits = (need.routes4, need.routes6);
        Some(Self {
            host,
            reasm: Reasm::new(reassembly, slots, &need),
            deferred_at: u64::MAX,
            retry: None,
            failed_v6: 0,
        })
    }

    /// Whether a static route ends after IP's clock and by `now`: a call at
    /// `now` takes the clock past its end.
    #[must_use]
    #[inline]
    pub fn route_ends(&self, now: u64) -> bool {
        let now = call_time(now);
        (self.host.routes4_len | self.host.routes6_len) != 0
            && now > self.host.now
            && self.host.route_end() <= now
    }

    /// Whether a message is owed that waits for nothing, so `prepare` at
    /// `now` offers it: a wait for one next hop holds back only a message to
    /// that hop. After a `prepare` whose offer was dropped as `unsent`, this
    /// is whether another message is behind it.
    #[must_use]
    #[inline]
    pub fn ready(&self, now: u64) -> bool {
        let Some(unit) = self.host.front() else {
            return false;
        };
        let now = call_time(now).max(self.host.now);
        match self.retry {
            Some((hop, retry)) if icmp::same_hop(hop, unit.requested.next_hop) => {
                matches!(retry, Retry::At(at) if at <= now)
            }
            Some(_) => true,
            None => self.deferred_at != now,
        }
    }

    /// `wake` while a message is owed and the layer below deferred it at a
    /// clock IP's time has not passed: the earliest retry or IP timer.
    #[cold]
    #[inline(never)]
    const fn wake_deferred(&self, retry: Option<Retry>) -> u64 {
        let mut at = match retry {
            Some(Retry::At(at)) => at,
            Some(Retry::OnLowerProgress) => u64::MAX,
            None => call_time(self.deferred_at.saturating_add(1)),
        };
        let rw = self.reasm.wake();
        if rw < at {
            at = rw;
        }
        if self.host.want_wake < at {
            at = self.host.want_wake;
        }
        at
    }

    /// The earliest timer of IP's own: a message owed, a send put off, a
    /// reassembly.
    #[inline]
    fn wake_timers(&self) -> u64 {
        if self.host.reports.len | self.host.icmp.len != 0 {
            if let Some((hop, retry)) = self.retry {
                if let Some(unit) = self.host.front()
                    && icmp::same_hop(hop, unit.requested.next_hop)
                {
                    return self.wake_deferred(Some(retry));
                }
                return 0;
            }
            if (self.deferred_at == u64::MAX) | (self.deferred_at < self.host.now) {
                return 0;
            }
            return self.wake_deferred(None);
        }
        let rw = self.reasm.wake();
        if self.host.want_wake < rw {
            self.host.want_wake
        } else {
            rw
        }
    }

    /// Whether a host may hold the IPv4 and IPv6 address lists `addrs4` and
    /// `addrs6` (RFC 1122 section 3.2.1.3, RFC 4291 sections 2.5 and 2.7):
    /// no IPv4 address in 0/8, 127/8 or 224/4 or above, none a directed
    /// broadcast of the list or that of the link-local prefix (RFC 3927
    /// section 2.6.2), no prefix over 32 or subnet broadcast of
    /// 255.255.255.255; no IPv6 address multicast, `::` or `::1`, no prefix
    /// over 128. The one rule for `Ip::build`, [`Host::add4`],
    /// [`Host::add6`] and the stack's reconfiguration.
    #[must_use]
    pub const fn addrs_valid(addrs4: &[Cidr4], addrs6: &[Cidr6]) -> bool {
        let mut ok = true;
        let mut i = 0;
        while (i < addrs4.len()) & ok {
            let e = addrs4[i];
            let first = e.address >> 24;
            if (e.prefix > 32)
                | (first == 0)
                | (first == 127)
                | (first >= 224)
                | (e.address == LINK_LOCAL_BROADCAST)
            {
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

    /// The IPv4 reassembly timeout in milliseconds.
    #[must_use]
    pub const fn reassembly_timeout_ms(&self) -> u64 {
        self.host.config.reassembly_timeout_ms
    }

    /// Sets the IPv4 reassembly timeout for reassemblies that start from
    /// now on; a reassembly under way keeps its deadline, and an IPv4
    /// Identification already given keeps its lifetime. Refuses what
    /// [`Ip::build`] refuses: zero, and above `u64::MAX / 2` milliseconds.
    #[must_use]
    pub const fn set_reassembly_timeout_ms(&mut self, timeout_ms: u64) -> bool {
        if !reassembly_timeout_valid(timeout_ms) {
            return false;
        }
        self.host.config.reassembly_timeout_ms = timeout_ms;
        true
    }

    /// Whether the link loops the host's own transmissions back to it.
    #[must_use]
    pub const fn loopback(&self) -> bool {
        self.host.config.loopback
    }

    /// Sets whether the link loops the host's own transmissions back: with
    /// it on, one of the host's IPv4 addresses may be the source of an
    /// arriving datagram, and an IPv6 packet to an interface-local group
    /// (`ff01::/16`) may arrive and be sent; with it off, all are dropped.
    pub const fn set_loopback(&mut self, loopback: bool) {
        self.host.config.loopback = loopback;
    }

    /// Whether IP takes datagrams for addresses it does not hold whose
    /// static route points at one of its own ([`Ip::set_any_ip`]).
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.host.config.any_ip
    }

    /// Turns `any_ip` on or off at `now`. With it on, IP takes a unicast
    /// datagram for an address it does not hold when that address's
    /// longest-prefix static route points at one of the host's own
    /// addresses, and answers from that address. The owed messages are
    /// checked again: one from an address the host may no longer send from
    /// is dropped (RFC 1122 section 3.2.1.3: "When a host sends any
    /// datagram, the IP source address MUST be one of its own IP
    /// addresses"). The others are offered again at once: one that waited
    /// for its next hop may be for the host itself now.
    #[cold]
    #[inline(never)]
    pub fn set_any_ip(&mut self, now: u64, any_ip: bool) {
        self.host.config.any_ip = any_ip;
        self.host.revalidate_owed(now, Version::V4);
        self.host.revalidate_owed(now, Version::V6);
        self.unblocked();
    }

    /// The link's MTU: the longest datagram IP sends on it.
    #[must_use]
    pub const fn mtu(&self) -> usize {
        self.host.config.mtu
    }

    /// The IPv4 default gateway, or zero.
    #[must_use]
    pub const fn gateway4(&self) -> u32 {
        self.host.config.gateway4
    }

    /// The IPv6 default router IP uses, or zero: the configured one, else
    /// the one the link named.
    #[must_use]
    pub const fn gateway6(&self) -> u128 {
        self.host.config.gateway6
    }

    /// Sets the IPv4 default gateway (zero: none) at `now` (RFC 1122
    /// section 3.3.1.6: the list of default gateways is configurable).
    ///
    /// The host's own Redirect is taken out first. The one learned stays
    /// if its path has the same router without it as before
    /// ([`Host::keep_redirect4`]): the host's own, or `learned` when a
    /// caller hands one in. Each IPv4 message owed goes by its new next hop,
    /// and one left without a next hop is dropped
    /// ([`Host::revalidate_owed`]). A caller that has changed the addresses
    /// or static routes first passes the Redirect it took out before that
    /// change ([`Host::take_redirect4`]) as `learned`.
    #[cold]
    #[inline(never)]
    pub fn set_gateway4(&mut self, now: u64, gateway4: u32, learned: Option<Redirect4>) {
        let own = self.host.take_redirect4(now);
        let learned = match learned {
            Some(redirect) => Some(redirect),
            None => own,
        };
        self.host.config.gateway4 = gateway4;
        self.host.last4 = (0, None);
        self.host.last4_until = u64::MAX;
        self.host.keep_redirect4(now, learned);
        self.host.revalidate_owed(now, Version::V4);
    }

    /// Builds a validated IP layer with `config`, `limits`, `arenas`, initial
    /// IPv4/IPv6 addresses, and initial multicast groups; returns `None` if
    /// any arena does not fit, any configuration parameter breaks RFC host
    /// validity rules, or there are more IPv6 addresses than
    /// [`CONFIGURED6`].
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
        // `Self::new` checks the settings and the limits.
        let min_mtu = if addrs6.is_empty() { 576 } else { v6::MTU_MIN };
        if config.mtu < min_mtu || !Self::addrs_valid(addrs4, addrs6) {
            return None;
        }
        // Every IPv6 address the host is built with is configured
        // (`held6`), so no report of the link drops one it holds.
        if addrs6.len() > CONFIGURED6 {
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
        ip.host.six = held6(addrs6, ip.host.config.gateway6);
        ip.configured();
        Some(ip)
    }

    /// Answers RFC 1122 section 3.4 `GET_MAXSIZES(local, remote, TOS)` with
    /// `(MMS_R, MMS_S)` for the destination's IPv4 path.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn max_sizes4(&self, _now: u64, query: (u32, u32, u8)) -> (u32, u32) {
        // MMS_R is EMTU_R less the shortest header (RFC 1122 section 3.3.2):
        // the data a slot reassembles, or what the link carries whole when
        // that is more.
        let link = self.host.payload_max.0;
        let reassembly = length(self.reasm.data_max);
        let receive = if reassembly > link { reassembly } else { link };
        let receive = if receive > (LENGTH_MAX - v4::HEADER) as u32 {
            (LENGTH_MAX - v4::HEADER) as u32
        } else {
            receive
        };
        (receive, self.host.payload_max4(query.1))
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

    /// The header for a transport's unit to the host itself, no longer than
    /// the host receives ([`Host::header_local`]).
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn header_inside(&self, send: &Send) -> Sending<Frame<u32>, SendRefusal> {
        let (most, _) = match send.destination {
            Address::V4(d) => self.max_sizes4(self.host.now, (0, u32::from_be_bytes(d), send.tos)),
            Address::V6(d) => self.max_sizes6(u128::from_be_bytes(d)),
        };
        self.host.header_local(send, most)
    }

    /// Forgets the routes looked up and the Redirect learned, after a change
    /// to the configuration, and offers a message again that the layer below
    /// put off: its next hop may be a broadcast address now. A learned path
    /// MTU stays (RFC 1191 section 3: no larger datagram is tried less than
    /// five minutes after a Datagram Too Big), still bounded by the link's
    /// MTU; so does the Redirect when it is taken before the change and kept
    /// after ([`Host::keep_redirect4`]).
    pub fn configured(&mut self) {
        self.unblocked();
        self.host.last4 = (0, None);
        self.host.last4_until = u64::MAX;
        self.host.last6 = (0, 0, None);
        self.host.last6_until = u64::MAX;
        self.host.redirect4_set = false;
        self.host.redirect4_gw = 0;
        self.host.payload_max = (
            payload_limits(self.host.config.mtu).0,
            payload_limits(self.host.mtu6()).1,
        );
    }

    /// The interface's IPv6 addresses are `addresses` (the first
    /// [`CONFIGURED6`]) and its configured IPv6 default router `gateway`
    /// (zero: the one the link names). An address configured already keeps
    /// what the link reported of it; IP holds a new one once the link
    /// reports it unique (RFC 4862 section 5.4).
    #[cold]
    #[inline(never)]
    pub fn configure6(&mut self, now: u64, addresses: &[Cidr6], gateway: u128) {
        let old = self.host.six;
        let six = &mut self.host.six;
        let mut at = 0;
        while (at < addresses.len()) & (at < CONFIGURED6) {
            let cidr = addresses[at];
            let (assigned, deprecated, refused, duplicate) = old.reported(cidr.address);
            six.addresses[at] = cidr;
            six.assigned[at] = assigned;
            six.deprecated[at] = deprecated;
            six.refused[at] = refused;
            six.duplicate[at] = duplicate;
            at += 1;
        }
        six.len = at;
        six.gateway = gateway;
        self.apply6(now);
    }

    /// What became of a configured IPv6 address (`AddressReport`, RFC 4862
    /// section 5.4): IP holds it once unique, and not once a duplicate or
    /// invalid; a deprecated one it holds behind the preferred ones, until
    /// it is preferred again (5.5.4, 5.5.3 e)).
    #[cold]
    #[inline(never)]
    fn address6(&mut self, now: u64, report: AddressReport) {
        let (address, assigned, duplicate) = match report {
            AddressReport::Assigned(a) => (a, true, false),
            AddressReport::Duplicate { address, .. } => (address, false, true),
            AddressReport::Invalid(a) => (a, false, false),
            AddressReport::Deprecated(a) => {
                self.deprecate6(now, a, true);
                return;
            }
            AddressReport::Preferred(a) => {
                self.deprecate6(now, a, false);
                return;
            }
        };
        let six = &mut self.host.six;
        let mut changed = false;
        let mut at = 0;
        while at < six.len {
            if six.addresses[at].address == address {
                six.refused[at] = !assigned;
                if (six.assigned[at] != assigned) | (six.duplicate[at] != duplicate) {
                    six.assigned[at] = assigned;
                    six.duplicate[at] = duplicate;
                    changed = true;
                }
            }
            at += 1;
        }
        if changed {
            self.apply6(now);
        }
    }

    /// The configured IPv6 address `address` is deprecated (`deprecated`) or
    /// preferred again (RFC 4862 section 5.5.4).
    #[cold]
    #[inline(never)]
    fn deprecate6(&mut self, now: u64, address: u128, deprecated: bool) {
        let six = &mut self.host.six;
        let mut changed = false;
        let mut at = 0;
        while at < six.len {
            if (six.addresses[at].address == address) & (six.deprecated[at] != deprecated) {
                six.deprecated[at] = deprecated;
                changed = true;
            }
            at += 1;
        }
        if changed {
            self.apply6(now);
        }
    }

    /// The link names `router` the default router (RFC 4861 section 6.3.6).
    #[allow(
        clippy::inline_always,
        reason = "one compare when the router stays, as it does"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn router6(&mut self, now: u64, router: u128) {
        if self.host.six.router != router {
            self.host.six.router = router;
            self.apply6(now);
        }
    }

    /// IP's IPv6 addresses and default router from [`Configured6`]: the
    /// addresses the link found unique, the preferred ones before the
    /// deprecated ones, each in the order configured, and the configured
    /// router, else the link's. What IP kept of the old ones (the source it
    /// chose last, the ICMP messages it owes) is checked again.
    #[cold]
    #[inline(never)]
    fn apply6(&mut self, now: u64) {
        let host = &mut self.host;
        host.v6_len = 0;
        host.hold6(false);
        host.hold6(true);
        host.config.gateway6 = if host.six.gateway != 0 {
            host.six.gateway
        } else {
            host.six.router
        };
        host.last6 = (0, 0, None);
        host.last6_until = u64::MAX;
        if host.icmp.len != 0 {
            host.revalidate_owed(now, Version::V6);
        }
        host.six.changes = host.six.changes.wrapping_add(1);
    }

    /// A transport took an ICMP error IP handed up as about a packet it
    /// sent, and that error reported the path `t`: for TCP, one whose quoted
    /// sequence number lies in SND.UNA up to SND.MAX (Linux `tcp_v4_err`,
    /// `tcp_v6_err`); for UDP, one a socket of the host sent
    /// (`__udp4_lib_err`, `__udp6_lib_err`). The path MTU is lowered then,
    /// and only then (`tcp_v4_mtu_reduced`, `ipv4_sk_update_pmtu`,
    /// `ip6_sk_update_pmtu`). IP itself handles IPv6 Echo Reply reports.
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
    /// whose first fragment came. The message has a place also when the
    /// replies have taken all of theirs.
    #[cold]
    #[inline(never)]
    pub fn expire(&mut self, now: u64) {
        let now = call_time(now).max(self.host.now);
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
    /// behind them. A Redirect to `hop` ends (RFC 1122 section 3.3.1.4), so
    /// its path goes by its route again. A wait for that lookup is over too:
    /// the next message to `hop` is offered to the link at once.
    #[cold]
    #[inline(never)]
    fn unreachable(&mut self, hop: Address) {
        self.host.icmp.drop_to(hop);
        if let Some((waited, _)) = self.retry
            && icmp::same_hop(waited, hop)
        {
            self.unblocked();
        }
        match hop {
            Address::V4(router) => {
                if self.host.redirect4_gw == u32::from_be_bytes(router) {
                    self.host.redirect4_set = false;
                }
            }
            Address::V6(hop) => self.failed_v6 = u128::from_be_bytes(hop),
        }
    }

    /// The router `silent` did not answer: if it is that of the default route
    /// in use, the host takes another default route, if it has one (RFC 1122
    /// section 3.3.1.5). The routes stay as they were set.
    #[cold]
    #[inline(never)]
    fn pass_default(&mut self, silent: Address) {
        let host = &mut self.host;
        match silent {
            Address::V4(router) => {
                host.default4 = routes::pass_default4(
                    host.routes4.as_ref(),
                    host.routes4_len,
                    host.default4,
                    u32::from_be_bytes(router),
                    host.now,
                );
            }
            Address::V6(router) => {
                host.default6 = routes::pass_default6(
                    host.routes6.as_ref(),
                    host.routes6_len,
                    host.default6,
                    u128::from_be_bytes(router),
                    host.now,
                );
                host.last6 = (0, 0, None);
                host.last6_until = u64::MAX;
            }
        }
    }

    /// Ends the reassembly in slot `at`, whose deadline has come by `now`:
    /// Time Exceeded owed when its first fragment came, and the slot freed.
    fn end_slot(&mut self, at: usize, now: u64) {
        let now = call_time(now);
        if now > self.host.now {
            self.host.now = now;
        }
        let slot = self.reasm.slot(at);
        if matches!(slot.phase, Phase::Gathering) & (slot.head > 0) {
            match slot.key.version {
                Version::V4 => v4::timed_out(&mut self.host, &self.reasm, at),
                Version::V6 => v6::timed_out(&mut self.host, &self.reasm, at, now),
            }
        }
        self.reasm.free(at);
    }

    /// Ends the reassembly of `key` if its deadline has come by `now`, so a
    /// fragment that comes after the deadline starts a new datagram and
    /// never completes the old one (RFC 1122 section 3.3.2, RFC 8200
    /// section 4.5). When `key` has no reassembly, every one whose deadline
    /// has come ends first, with the Time Exceeded it owes, as at a pull, so
    /// its slot is free for the new datagram (Linux ends each at its
    /// deadline, `ip_expire`).
    pub(crate) fn expire_key(&mut self, key: &Key, now: u64) {
        let at = self.reasm.find(key);
        if at == self.reasm.count {
            self.expire(now);
        } else if self.reasm.expired(at, now) {
            self.end_slot(at, now);
        }
    }

    /// Whether a fragment of `key` finds no place: no other of its datagram is
    /// on hand, and the datagrams on hand and the Time Exceeded messages that
    /// wait past the places of the replies ([`Icmp::waiting`]) have every slot
    /// (`rfc/ip`'s DEVIATIONS, "Reassembly uses fixed storage").
    pub(crate) fn unplaced(&self, key: &Key) -> bool {
        let kept = self.host.icmp.waiting();
        (kept > 0) && !self.reasm.more_free_than(kept) && (self.reasm.find(key) == self.reasm.count)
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
            ToIp::Packet(IpInput::Ipv4 { bytes, link }) => {
                if self.host.routes4_len != 0 {
                    self.host.set_now(now);
                }
                v4::arrive(self, now, link, bytes)
            }
            ToIp::Packet(IpInput::Ipv6 { bytes, multicast }) => {
                if self.host.routes6_len != 0 {
                    self.host.set_now(now);
                }
                v6::arrive(self, now, cast6(multicast), bytes)
            }
            ToIp::Unreachable(u) => {
                self.unreachable(u.next_hop);
                if matches!(u.reason, UnreachableReason::NoAnswer) {
                    self.host.set_now(now);
                    self.pass_default(u.next_hop);
                }
                self.lower_progress();
                Arrival::Done
            }
            ToIp::Parameters(l) => {
                self.host.link_parameters(l);
                self.router6(now, l.router);
                self.lower_progress();
                Arrival::Done
            }
            ToIp::Address(report) => {
                self.address6(now, report);
                self.lower_progress();
                Arrival::Done
            }
            ToIp::Packet(IpInput::Failure(_)) => Arrival::Done,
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
            v4::refused(&mut self.host, now, d.link, false, packet, which);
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

/// IP learns nothing the link must be told.
impl<M: Memory> Learns for Ip<M> {
    type Lesson = NoLesson;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn learned(&mut self) -> Option<NoLesson> {
        None
    }
}

/// A transport took an ICMP Fragmentation Needed or Packet Too Big about a
/// packet it sent: IP lowers its estimate of the path's MTU
/// ([`Ip::path_too_big`]; RFC 1191 section 3, RFC 8201 section 4).
impl<M: Memory> Told<TooBig> for Ip<M> {
    #[cold]
    #[inline(never)]
    fn told(&mut self, now: u64, lesson: TooBig) {
        self.path_too_big(now, lesson);
    }
}

impl<M: Memory> Layer for Ip<M> {
    type Request = Send;
    type Requested = Frame<u32>;
    type Unsendable = SendRefusal;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header(&mut self, request: &Send) -> Sending<Frame<u32>, SendRefusal> {
        self.host.header_for(request)
    }

    #[inline]
    fn forward_prepared_refusal(&self, why: SendRefusal, header_len: usize) -> SendRefusal {
        match why {
            SendRefusal::TooLarge(packet) => {
                SendRefusal::TooLarge(packet.saturating_sub(length(header_len)))
            }
            other => other,
        }
    }

    fn want(&mut self, now: u64, request: &Send) {
        let now = call_time(now);
        let waits = matches!(self.host.header_for(request), Sending::Later)
            || (self.host.takes_local(&request.destination)
                && matches!(self.header_inside(request), Sending::Later));
        if waits {
            let eff = if now > self.host.now {
                now
            } else {
                self.host.now
            };
            self.host.want_wake = if eff < u64::MAX - 1000 { eff + 1000 } else { 0 };
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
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
        let Some(unit) = self.host.front() else {
            return None;
        };
        let eff = now.max(self.host.now);
        if let Some((hop, retry)) = self.retry {
            if icmp::same_hop(hop, unit.requested.next_hop) {
                match retry {
                    Retry::At(at) if eff >= at => {}
                    Retry::At(_) | Retry::OnLowerProgress => return None,
                }
            }
            self.unblocked();
        } else if self.deferred_at == eff {
            return None;
        }
        Some(unit)
    }

    #[cold]
    #[inline(never)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        let _ = self.host.tick(now);
        if let Some(report) = self.host.reports.first() {
            self.host.write_report(report, out);
            self.host.reports.drop_first();
            return;
        }
        let lifetime = self.host.identification_lifetime();
        self.host.ident4.left(self.host.now, lifetime);
        self.host.icmp.pop_into(out);
    }

    /// The message `prepare` answered can never go: it is dropped, as
    /// one lost on the way (no ICMP message answers an ICMP error, and an
    /// echo reply is not owed again, RFC 1122 3.2.2).
    fn unsent(&mut self, _now: u64, _why: SendRefusal) {
        if self.host.reports.len != 0 {
            self.host.reports.drop_first();
        } else {
            self.host.icmp.pop();
        }
    }

    /// The message `prepare` offered cannot go yet: nothing is offered
    /// again at this call's clock. The clock is not moved: IP's time is the
    /// latest time it acted at.
    #[cold]
    #[inline(never)]
    fn deferred(&mut self, now: u64) {
        let now = call_time(now);
        self.retry = None;
        self.deferred_at = if now > self.host.now {
            now
        } else {
            self.host.now
        };
    }

    #[cold]
    #[inline(never)]
    fn deferred_for(&mut self, now: u64, retry: Retry) {
        self.deferred(now);
        if let Some(unit) = self.host.front() {
            self.retry = Some((unit.requested.next_hop, retry));
        }
    }

    #[inline]
    fn lower_progress(&mut self) {
        if matches!(self.retry, Some((_, Retry::OnLowerProgress))) {
            self.unblocked();
        }
    }

    fn take_failed_v6(&mut self) -> Option<u128> {
        let hop = self.failed_v6;
        self.failed_v6 = 0;
        if hop == 0 { None } else { Some(hop) }
    }

    /// The layer below may now take what it deferred.
    #[inline]
    fn unblocked(&mut self) {
        self.deferred_at = u64::MAX;
        self.retry = None;
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap(&mut self, now: u64, request: &Send, out: &mut [u8]) {
        self.host.wrap(now, request, out);
    }

    #[inline]
    fn wake(&self) -> u64 {
        let at = self.wake_timers();
        if (self.host.routes4_len | self.host.routes6_len) == 0 {
            return at;
        }
        let end = self.host.route_end();
        if end < at { end } else { at }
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
                    Version::V4 => v4::refused(&mut self.host, now, slot.cast, false, unit, which),
                    Version::V6 => v6::refused(&mut self.host, now, slot.cast, unit, which),
                }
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
