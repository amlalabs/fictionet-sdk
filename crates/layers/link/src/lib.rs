#![cfg_attr(not(test), no_std)]
#![cfg_attr(fictionet_model, feature(allocator_api))]
//! The link as one layer of Fictionet's combined stack: Ethernet (RFC 894 for
//! IPv4, RFC 2464 for IPv6) with ARP (RFC 826, RFC 1122 section 2.3.2) and
//! a host's IPv6 Neighbor Discovery (RFC 4861) with duplicate address
//! detection (RFC 4862 section 5.4), or a bare IP link whose frames are IP
//! packets.
//!
//! A frame is read where it lies: its header checked and the range of its
//! payload handed up with its type and how it was addressed. ARP and
//! Neighbor Discovery are answered here: a Neighbor Discovery message is
//! read in place in its IPv6 packet, through the proved codec, and not
//! handed up. A packet from IP goes down behind the header for its next
//! hop, once that hop's address is resolved; until then IP's unit waits
//! where it is, in the layer above, and an ARP request or a Neighbor
//! Solicitation goes instead. A frame shorter than Ethernet's minimum is
//! padded with zero octets to 60 (RFC 894): the link's own here, the
//! others by core's join from the least length the header asks.

mod discovery;
mod memory;
pub mod nd;
pub mod ndwire;
pub mod unheld;

use fictionet_core::Address;
use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, NoLesson, Pulled, Sending, Takes, Told, call_time,
};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::{Device, Wire};
use fictionet_interface_packets::{
    Address4Request, AddressReport, AddressUnreachable, Frame, IpInput, LinkAnswer, LinkCall,
    LinkCast, LinkParameters, Taken, ToIp, UnreachableReason,
};

pub use memory::{Arenas, Config, Layout, Memory, OwnedLink, RouterLink, layout, owed_up_places};
pub use nd::{Nd, OwnState};
pub use ndwire::{LinkOption, NdOut};

/// Ethernet's header: two addresses and the type.
pub const HEADER: usize = 14;
/// The least Ethernet frame without its frame check sequence.
///
/// RFC 894: "the data field should be padded (with octets of zero) to meet
/// the Ethernet minimum frame size"; 64 octets with the four of the FCS
/// (IEEE 802.3 clause 4.4.2).
pub const MIN_FRAME: usize = 60;
/// The longest Ethernet frame without its frame check sequence at the
/// envelope capacity: 2000 octets with the four of the FCS (IEEE 802.3
/// clause 3.2.7).
pub const ENVELOPE: usize = 1996;
/// The default Ethernet IP MTU (RFC 894: "the
/// maximum length of an IP datagram sent over an Ethernet is 1500
/// octets").
pub const MTU: u32 = 1500;
/// The smallest device IP MTU accepted by the link (RFC 791 section 3.2).
pub const MIN_DEVICE_MTU: u32 = 68;

/// The largest device MTU this link accepts (the 16-bit IPv4 Total Length
/// ceiling, RFC 791 section 3.1; keeps Ethernet frame lengths within
/// `14 + 65535 = 65549` octets on every target).
pub const MAX_DEVICE_MTU: u32 = u16::MAX as u32;
/// IPv4's `EtherType`.
const IPV4: u16 = 0x0800;
/// ARP's `EtherType`.
const ARP: u16 = 0x0806;
/// IPv6's `EtherType`.
const IPV6: u16 = 0x86dd;
/// An ARP packet for IPv4 over Ethernet: 28 octets.
const ARP_LEN: usize = 28;
/// The broadcast address.
pub const BROADCAST: [u8; 6] = [0xff; 6];
/// 169.254.255.255, "the broadcast address for the Link-Local prefix" (RFC
/// 3927 section 2.6.2): a broadcast on every link, whatever its networks.
const LINK_LOCAL_BROADCAST: u32 = 0xa9fe_ffff;
/// How many IPv4 neighbours the ARP cache holds by default
/// (`Config::neighbours`).
pub const NEIGHBOURS: usize = 8;
/// How long a learned IPv4 address is kept by default, in milliseconds:
/// the timeout that flushes out-of-date entries, "on the order of a
/// minute" (RFC 1122 section 2.3.2.1). [`Link::keep_ms`] sets it.
pub const KEEP_MS: u64 = 60_000;
/// How long a held neighbour's link address is kept from being replaced by
/// another after its last change, in milliseconds (Linux
/// `neigh/default/locktime`, one second).
pub const LOCK_MS: u64 = 1_000;
/// The least time between two ARP requests for one address (RFC 1122
/// section 2.3.2.1: "The recommended maximum rate is 1 per second per
/// destination").
pub const RETRY_MS: u64 = 1_000;
const ARP_ATTEMPTS: u8 = 3;
const UNREACHABLE_DEFAULT_MS: u64 = 3_000;
/// How many IPv4 addresses the link answers ARP for by default
/// (`Config::addresses`).
pub const ADDRESSES: usize = 4;

/// What the link carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Medium {
    /// Ethernet frames.
    Ethernet,
    /// IP packets, no link header.
    Ip,
}

/// What an IPv4 neighbour place holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kept {
    /// No neighbour address mapping. A failed resolution may reserve its
    /// place until `until`.
    Empty,
    /// An address to resolve whose request is not written yet: no link
    /// address, and the place counts as free to a pair the host is taught.
    Wanted,
    /// An address being resolved, a request for it written: no link
    /// address yet.
    Unresolved,
    /// An address with its link address, kept until `until`.
    Resolved,
}

/// Who made an IPv4 neighbour place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// This host, resolving an address it sends to: kept from peers'
    /// traffic, taken back only by another lookup of this host's.
    Ours,
    /// A peer's ARP packet naming this host: given up, least recently
    /// updated first, for a lookup of this host's or another peer.
    Peer,
}

/// Whether an ARP request is to go for a place's address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Want {
    /// None is to go.
    No,
    /// One is to go, as soon as the spacing and the cache allow.
    Yes,
}

/// A timestamp that may not have happened yet, without reserving `u64::MAX`.
#[derive(Clone, Copy, Debug)]
pub enum When {
    /// Never happened.
    Never,
    /// Happened at this time.
    At(u64),
}

/// Whether at least `duration` milliseconds passed between `since` and `now`,
/// without `u64` addition overflow.
#[must_use]
pub const fn elapsed(now: u64, since: u64, duration: u64) -> bool {
    (now >= since) & (now.wrapping_sub(since) >= duration)
}

/// Whether `duration` milliseconds passed since `when` (true when `Never`).
#[must_use]
pub const fn when_elapsed(when: When, now: u64, duration: u64) -> bool {
    match when {
        When::Never => true,
        When::At(t) => elapsed(now, t, duration),
    }
}

/// Whether `when` is `now`.
#[must_use]
pub(crate) const fn when_is(when: When, now: u64) -> bool {
    match when {
        When::Never => false,
        When::At(t) => t == now,
    }
}

/// The later of two timestamps.
#[must_use]
pub const fn when_latest(a: When, b: When) -> When {
    match (a, b) {
        (When::Never, other) | (other, When::Never) => other,
        (When::At(x), When::At(y)) => {
            if x >= y {
                When::At(x)
            } else {
                When::At(y)
            }
        }
    }
}

/// Earliest time `duration` after `when` (zero for `Never`, saturating at `u64::MAX`).
#[must_use]
pub const fn when_ready_at(when: When, duration: u64) -> u64 {
    match when {
        When::Never => 0,
        When::At(t) => t.saturating_add(duration),
    }
}

/// A failed resolution: IP is refused sends to the address until its hold
/// ends.
#[derive(Clone, Copy, Debug)]
pub struct Failure {
    /// The IPv4 address nobody answered for.
    pub address: u32,
    /// When the hold ends; 0 when nothing failed.
    pub until: u64,
}

/// One IPv4 neighbour: its address, its link address and until when that
/// is kept, whether a request is to go for it and when one last went.
#[derive(Clone, Copy, Debug)]
pub struct Neighbour {
    /// What the place holds.
    pub kept: Kept,
    /// The IPv4 address, when the place holds one.
    pub address: u32,
    /// Its link address, when resolved.
    pub link: [u8; 6],
    /// When the resolved address expires.
    pub until: u64,
    /// When the link address was last learned or heard again: its timeout
    /// runs from then.
    pub updated: u64,
    /// When the link address last changed or was first confirmed: the start
    /// of its one-second lock ([`LOCK_MS`]).
    pub changed: u64,
    /// Whether a reply to this host gave the link address.
    pub confirmed: bool,
    /// Requests already made in this round of resolution.
    pub sent: u8,
    /// Whether an ARP request is to go for the address.
    pub want: Want,
    /// When an ARP request last went for it.
    pub asked: When,
    /// Who made the place.
    pub origin: Origin,
    /// The last resolution that failed in this place. It outlives what the
    /// place holds: the place is free at once, the failure is remembered
    /// until its hold ends.
    pub failed: Failure,
}

/// An ARP packet this host owes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArpOut {
    /// Request (1) or reply (2).
    pub operation: u16,
    /// The target's link address (zeros in a request) and the frame's
    /// destination.
    pub target_link: [u8; 6],
    /// The target's IPv4 address.
    pub target: u32,
    /// The sender's IPv4 address: this host's.
    pub sender: u32,
}

/// A frame of the link's own that it owes.
#[derive(Clone, Copy, Debug)]
pub enum Owed {
    /// An ARP packet.
    Arp(ArpOut),
    /// A Neighbor Discovery message in its IPv6 packet.
    Nd(NdOut),
}

/// How many frames of its own the link keeps owed at once by default
/// (`Config::owed`).
pub const OWED: usize = 8;

/// How many ordinary upward records can be queued at once by default
/// (`Config::upward_notices`).
pub const OWED_UP: usize = 16;

/// A record the link owes IP with no frame octets (RFC 4862 sections 5.4
/// and 5.4.5; RFC 4861 sections 6.3.4 and 7.2.2).
#[derive(Clone, Copy, Debug)]
pub enum OwedUp {
    /// What became of an IPv6 address IP installed.
    Address(AddressReport),
    /// The link MTU and `CurHopLimit`, after a Router Advertisement
    /// changed them.
    Parameters(LinkParameters),
    /// An IPv6 next hop whose address resolution failed.
    Unreachable(u128),
    /// An IPv6 next hop whose address resolution ended because no address on
    /// the interface could be the source of a solicitation.
    NoSource(u128),
    /// An IPv6 next hop whose address resolution the link gave up because it
    /// needed the place.
    GivenUp(u128),
    /// An IPv4 next hop whose address resolution failed.
    Unreachable4(u32),
}

/// An empty owed-up place.
pub const NOTHING_UP: OwedUp = OwedUp::Unreachable(0);

/// An empty byte slice for an unreachable next-hop report that carries no
/// queued packet (waiting packets stay in IP).
const EMPTY_PACKET: [u8; 0] = [];

/// The link's entropy sources, each moved into its one consumer.
#[derive(Debug)]
pub struct Sources {
    /// Neighbor Discovery's random times: the Router Solicitation delay and
    /// `ReachableTime` (RFC 4861 sections 6.3.2 and 6.3.7).
    pub nd: fictionet_core::NdSource,
    /// Duplicate address detection's nonces (RFC 7527 section 4.1).
    pub dad: fictionet_core::DadSource,
}

/// The link layer, its tables in the arenas `M` names.
pub struct Link<M: Memory> {
    /// What it carries.
    pub medium: Medium,
    /// The longest frame it takes, link header included and the Ethernet
    /// FCS left out; longer frames are dropped (IEEE 802.3 clause 4.2.4.2.1).
    receive_limit: usize,
    /// The longest IP datagram the device carries, the link header
    /// excluded.
    device_mtu: u32,
    /// This interface's Ethernet address.
    pub address: [u8; 6],
    /// The IPv4 addresses it answers ARP for, first `addresses_len`.
    pub addresses: M::Addresses,
    /// How many.
    pub addresses_len: usize,
    /// Subnet-directed IPv4 broadcasts, up to `broadcasts_len` active entries.
    ipv4_broadcasts: M::Addresses,
    /// Configured capacity for directed IPv4 broadcasts.
    broadcasts_capacity: usize,
    /// Active directed IPv4 broadcast count.
    broadcasts_len: usize,
    neighbours: M::Neighbours,
    neighbours_used: usize,
    neighbour_hint: NeighbourHint,
    /// How long a learned IPv4 address is kept, in milliseconds.
    pub keep_ms: u64,
    unreachable_ms: u64,
    /// IPv6 Neighbor Discovery.
    pub nd: Nd<M>,
    /// The frames owed, `owed_len` from `owed_start` round.
    pub owed: M::Owed,
    /// Where the first owed lies.
    pub owed_start: usize,
    /// How many.
    pub owed_len: usize,
    /// Records owed up to IP with no frame octets, `owed_up_len` from
    /// `owed_up_start` round.
    pub owed_up: M::OwedUp,
    /// Where the first owed-up record lies.
    pub owed_up_start: usize,
    /// How many.
    pub owed_up_len: usize,
    /// How many ordinary records may be owed up at once; the rest of the
    /// ring holds one failed resolution notice per neighbour cache entry.
    upward_notices: usize,
    /// The latest time the link was called at: the time its caches are
    /// read at when asked for a header.
    pub now: u64,
    /// The earliest time a timer of Neighbor Discovery runs out;
    /// `u64::MAX` for none.
    pub due: u64,
    /// The earliest time an ARP request may be ready to go; `u64::MAX`
    /// for none.
    pub arp_due: u64,
    /// When the layer below last answered "later" for the frame `prepare`
    /// offered: nothing is offered again until the link's time moves on.
    pub deferred: When,
    /// When the layer below last answered "later", kept through
    /// `unblocked`: a frame due by then is still owed at the next time
    /// (its deadline moves to the next time), so it is not expired then.
    pub last_deferral: When,
    /// The time of the "later" before `last_deferral`, at an earlier time:
    /// after "later" at two times in a row, a frame is still owed at the
    /// second.
    pub prior_deferral: When,
}

impl<M: Memory> Clone for Link<M>
where
    Nd<M>: Clone,
    M::Addresses: Clone,
    M::Neighbours: Clone,
    M::Owed: Clone,
    M::OwedUp: Clone,
{
    fn clone(&self) -> Self {
        Self {
            medium: self.medium,
            receive_limit: self.receive_limit,
            device_mtu: self.device_mtu,
            address: self.address,
            addresses: self.addresses.clone(),
            addresses_len: self.addresses_len,
            ipv4_broadcasts: self.ipv4_broadcasts.clone(),
            broadcasts_capacity: self.broadcasts_capacity,
            broadcasts_len: self.broadcasts_len,
            neighbours: self.neighbours.clone(),
            neighbours_used: self.neighbours_used,
            neighbour_hint: self.neighbour_hint.clone(),
            keep_ms: self.keep_ms,
            unreachable_ms: self.unreachable_ms,
            nd: self.nd.clone(),
            owed: self.owed.clone(),
            owed_start: self.owed_start,
            owed_len: self.owed_len,
            owed_up: self.owed_up.clone(),
            owed_up_start: self.owed_up_start,
            owed_up_len: self.owed_up_len,
            upward_notices: self.upward_notices,
            now: self.now,
            due: self.due,
            arp_due: self.arp_due,
            deferred: self.deferred,
            last_deferral: self.last_deferral,
            prior_deferral: self.prior_deferral,
        }
    }
}

#[derive(Clone)]
struct NeighbourHint {
    at: usize,
    address: u32,
    link: [u8; 6],
    until: u64,
}

impl NeighbourHint {
    const EMPTY: Self = Self {
        at: 0,
        address: 0,
        link: [0; 6],
        until: 0,
    };
}

#[inline]
const fn neighbour_matches(neighbour: Neighbour, address: u32) -> bool {
    !matches!(neighbour.kept, Kept::Empty) & (neighbour.address == address)
}

/// Whether an address is being resolved, its request written or not.
const fn pending(kept: Kept) -> bool {
    matches!(kept, Kept::Wanted | Kept::Unresolved)
}

/// Whether two origins are the same.
const fn same_origin(a: Origin, b: Origin) -> bool {
    matches!(
        (a, b),
        (Origin::Ours, Origin::Ours) | (Origin::Peer, Origin::Peer)
    )
}

/// Big-endian 32 bits at `at`.
const fn be32(b: &[u8], at: usize) -> u32 {
    ((b[at] as u32) << 24)
        | ((b[at + 1] as u32) << 16)
        | ((b[at + 2] as u32) << 8)
        | (b[at + 3] as u32)
}

/// The six octets at `at`.
const fn six(b: &[u8], at: usize) -> [u8; 6] {
    [b[at], b[at + 1], b[at + 2], b[at + 3], b[at + 4], b[at + 5]]
}

/// An empty neighbour place.
pub const NO_NEIGHBOUR: Neighbour = Neighbour {
    kept: Kept::Empty,
    address: 0,
    link: [0; 6],
    until: 0,
    updated: 0,
    changed: 0,
    confirmed: false,
    sent: 0,
    want: Want::No,
    asked: When::Never,
    origin: Origin::Peer,
    failed: Failure {
        address: 0,
        until: 0,
    },
};

/// The place of `neighbour` with nothing in it but the failure it remembers.
const fn emptied(neighbour: Neighbour) -> Neighbour {
    Neighbour {
        failed: neighbour.failed,
        ..NO_NEIGHBOUR
    }
}

/// When an ARP request may go again after one at `asked`: a second later;
/// at once when none went.
const fn spaced_from(asked: When) -> u64 {
    when_ready_at(asked, RETRY_MS)
}

/// Whether a request may go at `now` after one at `asked`.
const fn spaced(asked: When, now: u64) -> bool {
    when_elapsed(asked, now, RETRY_MS)
}

/// An empty owed place.
pub const NOTHING_OWED: Owed = Owed::Arp(ArpOut {
    operation: 0,
    target_link: [0; 6],
    target: 0,
    sender: 0,
});

/// The place after `at` in a ring of `size` places.
const fn after(at: usize, size: usize) -> usize {
    if at + 1 < size { at + 1 } else { 0 }
}

/// The place `offset` steps past `start` in a ring of `size` places
/// (`start < size`, `offset < size`). No sum in it passes `size`.
pub(crate) const fn ring_at(start: usize, offset: usize, size: usize) -> usize {
    let to_end = size - start;
    if offset >= to_end {
        offset - to_end
    } else {
        start + offset
    }
}

/// Whether `address` may be the hardware address of a link of `medium`: on
/// Ethernet one neither all-zero nor a group (its I/G bit set); on IP any,
/// as it is not read.
#[must_use]
pub const fn station_allowed(medium: Medium, address: [u8; 6]) -> bool {
    match medium {
        Medium::Ethernet => {
            ((address[0] & 1) == 0)
                & ((address[0] | address[1] | address[2] | address[3] | address[4] | address[5])
                    != 0)
        }
        Medium::Ip => true,
    }
}

impl<M: Memory> Link<M> {
    /// Sets the hardware address: on Ethernet `Some` of one neither
    /// all-zero nor a group, on IP `None`. `false`, with nothing changed,
    /// for any other.
    pub const fn set_hardware_addr(&mut self, address: Option<[u8; 6]>) -> bool {
        match (self.medium, address) {
            (Medium::Ethernet, Some(a)) => {
                if !station_allowed(Medium::Ethernet, a) {
                    return false;
                }
                self.address = a;
                true
            }
            (Medium::Ip, None) => true,
            _ => false,
        }
    }

    /// The hardware address: the link's on Ethernet, none on IP.
    #[must_use]
    pub const fn hardware_addr(&self) -> Option<[u8; 6]> {
        match self.medium {
            Medium::Ethernet => Some(self.address),
            Medium::Ip => None,
        }
    }
}

impl<M: Memory> Link<M> {
    /// A link for `config` of `medium` with the Ethernet address
    /// `address`, its random draws (Neighbor Discovery's delays and
    /// `ReachableTime`) and DAD nonces from `sources`, on the arenas `arenas`, every place of
    /// which it empties, for a device that carries IP datagrams of up to
    /// `device_mtu` octets (the link header excluded); `None` when an arena
    /// is smaller than `layout(config)` says, `config.unreachable_ms` is
    /// zero (a failed ARP lookup is held for some time), or `device_mtu` is outside
    /// [`MIN_DEVICE_MTU`] through [`MAX_DEVICE_MTU`]. Below the IPv6 minimum link
    /// MTU (1280 octets, RFC 8200 section 5), IPv4 stays active while IPv6
    /// is disabled on the link.
    #[must_use]
    pub fn new(
        config: &Config,
        arenas: Arenas<M>,
        medium: Medium,
        address: [u8; 6],
        sources: Sources,
        device_mtu: u32,
    ) -> Option<Self> {
        if !arenas.fit(&layout(config))
            | (config.unreachable_ms == 0)
            | (device_mtu < MIN_DEVICE_MTU)
            | (device_mtu > MAX_DEVICE_MTU)
        {
            return None;
        }
        if !station_allowed(medium, address) {
            return None;
        }
        let Arenas {
            addresses,
            broadcasts,
            neighbours,
            own,
            neighbours6,
            routers6,
            destinations6,
            owed,
            owed_up,
        } = arenas;
        let Sources { nd, dad } = sources;
        let mut link = Self {
            medium,
            receive_limit: usize::MAX,
            device_mtu,
            address,
            addresses,
            addresses_len: 0,
            ipv4_broadcasts: broadcasts,
            broadcasts_capacity: config.addresses,
            broadcasts_len: 0,
            neighbours,
            neighbours_used: 0,
            neighbour_hint: NeighbourHint::EMPTY,
            keep_ms: KEEP_MS,
            unreachable_ms: config.unreachable_ms,
            nd: Nd::new(
                nd,
                dad,
                own,
                neighbours6,
                routers6,
                destinations6,
                device_mtu,
            ),
            owed,
            owed_start: 0,
            owed_len: 0,
            owed_up,
            owed_up_start: 0,
            owed_up_len: 0,
            upward_notices: config.upward_notices,
            now: 0,
            due: u64::MAX,
            arp_due: u64::MAX,
            deferred: When::Never,
            last_deferral: When::Never,
            prior_deferral: When::Never,
        };
        link.neighbours.as_mut().fill(NO_NEIGHBOUR);
        link.owed_up.as_mut().fill(NOTHING_UP);
        Some(link)
    }

    /// The longest frame the link takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    #[inline]
    pub const fn receive_limit(&self) -> usize {
        self.receive_limit
    }

    /// Sets the longest frame the link takes, apart from the transmit MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.receive_limit = limit;
    }

    /// The longest Ethernet frame the link decodes, the FCS left out: the
    /// 1996-octet envelope (IEEE 802.3 clause 3.2.7), or on a jumbo link the
    /// header and a datagram of the device MTU, so the link takes what its
    /// MTU lets IP advertise (RFC 9293 section 3.7.1, RFC 1122 section
    /// 3.3.2). Frames longer are refused. [`Link::set_receive_limit`] sets a
    /// lower bound.
    // `rfc/link/DEVIATIONS.md`, jumbo Ethernet frames.
    #[must_use]
    #[inline]
    pub const fn longest_frame(&self) -> usize {
        self.longest(HEADER)
    }

    /// The longest frame taken behind `header` octets: [`Link::longest_frame`]
    /// for the Ethernet header, and four octets more for a frame with a VLAN
    /// tag, which Linux counts outside the MTU too (`VLAN_ETH_HLEN`).
    #[inline]
    const fn longest(&self, header: usize) -> usize {
        let jumbo = header + self.device_mtu as usize;
        if jumbo > ENVELOPE { jumbo } else { ENVELOPE }
    }

    /// The link MTU for the address family of the next hop.
    #[must_use]
    #[inline]
    pub const fn mtu_for(&self, next_hop: &Address) -> u32 {
        match next_hop {
            Address::V4(_) => self.device_mtu,
            Address::V6(_) => self.nd.link_mtu,
        }
    }

    /// Whether IPv6 is disabled on this link because `device_mtu` is below
    /// the IPv6 minimum link MTU of 1280 octets (RFC 8200 section 5).
    #[must_use]
    #[inline]
    pub const fn ipv6_disabled(&self) -> bool {
        self.device_mtu < nd::MIN_LINK_MTU
    }

    /// Whether the link supports datagrams of this address family.
    #[must_use]
    #[inline]
    pub const fn supports_family(&self, address: &Address) -> bool {
        match address {
            Address::V4(_) => true,
            Address::V6(_) => !self.ipv6_disabled(),
        }
    }

    /// Whether a datagram fits the link MTU for its next hop.
    #[must_use]
    #[inline]
    pub const fn fits_mtu(&self, request: &Frame<u32>) -> bool {
        request.bytes <= self.mtu_for(&request.next_hop)
    }

    /// Sets the IPv4 addresses the link answers ARP for to the first of
    /// `addresses` that fit its arena; answers how many it took.
    pub fn set_addresses(&mut self, addresses: &[u32]) -> usize {
        let places = self.addresses.as_mut();
        let mut at = 0;
        while (at < addresses.len()) & (at < places.len()) {
            places[at] = addresses[at];
            at += 1;
        }
        self.addresses_len = at;
        at
    }

    /// Replaces the attached subnets' directed broadcasts. Any prior cache
    /// or pending resolution of these addresses is discarded. A place whose
    /// ARP request went within the last second stays until the second ends,
    /// out of date, so an address that stops being a broadcast is not asked
    /// for again too soon (RFC 1122 section 2.3.2.1). The configured IPv4
    /// address count bounds the number of entries accepted.
    pub fn set_ipv4_broadcasts(&mut self, broadcasts: &[u32]) {
        let places = self.ipv4_broadcasts.as_mut();
        let mut at = 0;
        while (at < broadcasts.len()) & (at < self.broadcasts_capacity) & (at < places.len()) {
            places[at] = broadcasts[at];
            at += 1;
        }
        self.broadcasts_len = at;
        let mut at = 0;
        while at < self.neighbours_used {
            if self.broadcast_hop4(self.neighbours.as_ref()[at].failed.address) {
                self.neighbours.as_mut()[at].failed = NO_NEIGHBOUR.failed;
            }
            if self.broadcast_hop4(self.neighbours.as_ref()[at].address) {
                self.forget_neighbour_hint(at);
                let now = self.now;
                let n = &mut self.neighbours.as_mut()[at];
                if spaced(n.asked, now) {
                    *n = emptied(*n);
                } else {
                    n.kept = Kept::Resolved;
                    n.until = now;
                    n.want = Want::No;
                }
            }
            at += 1;
        }
        self.trim_neighbours();
        self.rearm_arp();
    }

    /// Whether the attached subnets' directed broadcasts are `broadcasts`, in
    /// the same order.
    #[must_use]
    pub fn has_ipv4_broadcasts(&self, broadcasts: &[u32]) -> bool {
        let held = self.ipv4_broadcasts.as_ref();
        let mut at = 0;
        while (at < broadcasts.len()) & (at < self.broadcasts_len) & (at < held.len()) {
            if held[at] != broadcasts[at] {
                return false;
            }
            at += 1;
        }
        (at == broadcasts.len()) & (at == self.broadcasts_len)
    }

    #[cold]
    #[inline(never)]
    fn broadcast4(&self, address: u32) -> bool {
        if address == u32::MAX {
            return true;
        }
        if address & 3 != 3 {
            return false;
        }
        let broadcasts = self.ipv4_broadcasts.as_ref();
        let mut at = 0;
        while (at < self.broadcasts_len) & (at < broadcasts.len()) {
            if broadcasts[at] == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether a datagram whose next hop is `address` goes to all stations:
    /// a broadcast address of [`Link::broadcast4`], or the one of the
    /// link-local prefix.
    fn broadcast_hop4(&self, address: u32) -> bool {
        address == LINK_LOCAL_BROADCAST || self.broadcast4(address)
    }

    fn arp_group4(&self, address: u32) -> bool {
        address >> 28 == 14 || self.broadcast4(address)
    }

    /// Where `address` is among this host's IPv4 addresses, or
    /// `addresses_len` when it is not.
    #[must_use]
    pub fn place4(&self, address: u32) -> usize {
        let addresses = self.addresses.as_ref();
        let mut at = 0;
        while at < self.addresses_len {
            if addresses[at] == address {
                return at;
            }
            at += 1;
        }
        self.addresses_len
    }

    /// Whether `address` is one of this host's IPv4 addresses.
    #[must_use]
    pub fn ours(&self, address: u32) -> bool {
        let addresses = self.addresses.as_ref();
        let mut at = 0;
        while at < self.addresses_len {
            if addresses[at] == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The link's own API: a call IP makes outside the datagrams it sends,
    /// at `now`, with its answer. Every change to the link's state other
    /// than the layer's calls goes through here.
    pub fn call(&mut self, now: u64, call: LinkCall) -> LinkAnswer {
        self.advance(now);
        let now = self.now;
        match call {
            LinkCall::Address4(request) => {
                self.address4(request);
                LinkAnswer::Done
            }
            LinkCall::Address(request) => {
                self.request(now, request);
                LinkAnswer::Done
            }
            LinkCall::Confirm(confirm) => {
                self.confirm6(now, confirm);
                LinkAnswer::Done
            }
            LinkCall::Report(address) => match self.report(address) {
                Some(report) => LinkAnswer::Reported(report),
                None => LinkAnswer::Unreported,
            },
            LinkCall::Parameters => LinkAnswer::Parameters(self.parameters()),
        }
    }

    /// IP installs or withdraws an IPv4 address the link answers ARP for
    /// (RFC 826, RFC 1122 3.3.4.1): a new one goes last, while there is
    /// room; one held already goes last again, with the replies queued for it;
    /// a withdrawn one leaves. The others keep their order. The first is the
    /// one ARP requests carry.
    pub fn address4(&mut self, request: Address4Request) {
        match request {
            Address4Request::Install(address) => {
                let held = self.place4(address);
                let places = self.addresses.as_mut();
                if held < self.addresses_len {
                    close_up(places, held, self.addresses_len);
                    places[self.addresses_len - 1] = address;
                    return;
                }
                if self.addresses_len < places.len() {
                    places[self.addresses_len] = address;
                    self.addresses_len += 1;
                    self.rearm_arp();
                }
            }
            Address4Request::Withdraw(address) => self.withdraw4(address),
        }
    }

    /// Withdraws the IPv4 address `address`, if held, and drops the ARP
    /// replies queued for it.
    fn withdraw4(&mut self, address: u32) {
        self.drop_owed_arp(address);
        let at = self.place4(address);
        if at == self.addresses_len {
            return;
        }
        let places = self.addresses.as_mut();
        close_up(places, at, self.addresses_len);
        self.addresses_len -= 1;
        places[self.addresses_len] = 0;
        self.rearm_arp();
    }

    /// Drops the queued ARP replies that say `address` is at this host.
    fn drop_owed_arp(&mut self, address: u32) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let place = ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[place];
            if matches!(item, Owed::Arp(out) if out.sender == address) {
                let _ = self.pop_owed(k);
            } else {
                k += 1;
            }
        }
    }

    /// The places of the ARP cache.
    #[must_use]
    #[inline]
    pub fn neighbours_len(&self) -> usize {
        self.neighbours.as_ref().len()
    }

    /// The places in the IPv4 neighbor table.
    #[must_use]
    pub fn neighbours(&self) -> &[Neighbour] {
        self.neighbours.as_ref()
    }

    /// Mutable access to the IPv4 neighbor table. All slots are considered
    /// in use until the unused tail can be checked again.
    pub fn neighbours_mut(&mut self) -> &mut [Neighbour] {
        self.neighbours_used = self.neighbours_len();
        self.neighbour_hint = NeighbourHint::EMPTY;
        self.neighbours.as_mut()
    }

    const fn forget_neighbour_hint(&mut self, at: usize) {
        if self.neighbour_hint.at == at {
            self.neighbour_hint.until = 0;
        }
    }

    fn remember_neighbour(&mut self, at: usize) {
        let neighbour = self.neighbours.as_ref()[at];
        self.neighbour_hint = NeighbourHint {
            at,
            address: neighbour.address,
            link: neighbour.link,
            until: neighbour.until,
        };
    }

    fn trim_neighbours(&mut self) {
        let neighbours = self.neighbours.as_ref();
        while self.neighbours_used != 0 {
            let last = &neighbours[self.neighbours_used - 1];
            if !matches!(last.kept, Kept::Empty) || last.failed.until != 0 {
                break;
            }
            self.neighbours_used -= 1;
        }
    }

    /// Where the neighbour `address` is kept, resolved or not, or
    /// `neighbours_len()` when it is not.
    #[must_use]
    #[inline]
    pub fn place_of(&self, address: u32) -> usize {
        let neighbours = self.neighbours.as_ref();
        let hint = &self.neighbour_hint;
        if hint.until != 0 && hint.address == address {
            return hint.at;
        }
        let mut at = 0;
        while at < self.neighbours_used {
            if neighbour_matches(neighbours[at], address) {
                return at;
            }
            at += 1;
        }
        neighbours.len()
    }

    /// Whether the place `at` holds a link address at `now`: resolved and
    /// not yet out of date (RFC 1122 section 2.3.2.1). No place past the
    /// last holds one.
    #[must_use]
    #[inline]
    pub fn held(&self, at: usize, now: u64) -> bool {
        let neighbours = self.neighbours.as_ref();
        if at >= neighbours.len() {
            return false;
        }
        let n = neighbours[at];
        let kept = n.kept;
        matches!(kept, Kept::Resolved) & (now < n.until)
    }

    /// Whether the place `at` may take another address at `now`: it holds
    /// no link address, and no ARP request went for its address within the
    /// last second, so forgetting the address breaks no spacing.
    #[must_use]
    pub fn free(&self, at: usize, now: u64) -> bool {
        if self.held(at, now) {
            return false;
        }
        let n = self.neighbours.as_ref()[at];
        match n.kept {
            Kept::Wanted | Kept::Unresolved => false,
            Kept::Empty => true,
            Kept::Resolved => spaced(n.asked, now),
        }
    }

    /// The place a new address takes at `now` without forgetting a held
    /// one: an empty one, else a free one; `neighbours_len()` when none is.
    #[must_use]
    pub fn free_place(&self, now: u64) -> usize {
        let empty = self.first_empty();
        if empty < self.neighbours_len() {
            return empty;
        }
        self.first_free(now)
    }

    /// The first unused place, or `neighbours_len()`.
    #[must_use]
    pub fn first_empty(&self) -> usize {
        let neighbours = self.neighbours.as_ref();
        let mut at = 0;
        while at < neighbours.len() {
            let n = neighbours[at];
            if matches!(n.kept, Kept::Empty) {
                return at;
            }
            at += 1;
        }
        neighbours.len()
    }

    /// The first place free at `now`, or `neighbours_len()`.
    #[must_use]
    pub fn first_free(&self, now: u64) -> usize {
        let count = self.neighbours_len();
        let mut at = 0;
        while at < count {
            if self.free(at, now) {
                return at;
            }
            at += 1;
        }
        count
    }

    /// The held place made by `origin` whose link address was updated
    /// longest ago, among those no ARP request went for within the last
    /// second (so forgetting the address breaks no spacing); the first of
    /// equals; `neighbours_len()` for none. An unresolved place is never one.
    #[must_use]
    pub fn oldest_of(&self, now: u64, origin: Origin) -> usize {
        let neighbours = self.neighbours.as_ref();
        let count = neighbours.len();
        let mut best = count;
        let mut best_until = u64::MAX;
        let mut at = 0;
        while at < count {
            let n = neighbours[at];
            let kept = n.kept;
            let made = n.origin;
            let fits =
                matches!(kept, Kept::Resolved) & same_origin(made, origin) & spaced(n.asked, now);
            if fits & ((best == count) | (n.until < best_until)) {
                best = at;
                best_until = n.until;
            }
            at += 1;
        }
        best
    }

    /// The place a new address made by `origin` takes at `now`: an empty or
    /// free one; else a peer's, the least recently updated first (as
    /// Linux's forced garbage collection, `neigh_forced_gc`, takes the
    /// oldest of its list); and, for a lookup of this host's, one of its
    /// own the same way. A peer's packet never takes this host's place.
    /// `neighbours_len()` when none is.
    #[must_use]
    pub fn place_for(&self, now: u64, origin: Origin) -> usize {
        let count = self.neighbours_len();
        let free = self.free_place(now);
        if free < count {
            return free;
        }
        let peer = self.oldest_of(now, Origin::Peer);
        if (peer < count) | matches!(origin, Origin::Peer) {
            return peer;
        }
        self.oldest_of(now, Origin::Ours)
    }

    /// Whether a lookup of `hop` would take the place of another neighbour whose
    /// link address is known.
    #[must_use]
    pub fn takes_known(&self, hop: &Address) -> bool {
        match *hop {
            Address::V4(a) => {
                (self.place_of(u32::from_be_bytes(a)) == self.neighbours_len())
                    && self.held(self.place_for(self.now, Origin::Ours), self.now)
            }
            Address::V6(a) => self.takes_known6(u128::from_be_bytes(a)),
        }
    }

    /// The first place whose address waits for its request and may be
    /// forgotten at `now`; `neighbours_len()` for none.
    #[must_use]
    pub fn first_wanted(&self, now: u64) -> usize {
        let neighbours = self.neighbours.as_ref();
        let mut at = 0;
        while at < neighbours.len() {
            let n = neighbours[at];
            if matches!(n.kept, Kept::Wanted) && spaced(n.asked, now) {
                return at;
            }
            at += 1;
        }
        neighbours.len()
    }

    /// The place a pair this host is taught takes at `now`: an empty or
    /// free one, else one whose request is not written yet, else a peer's
    /// ([`Link::place_for`]).
    #[must_use]
    pub fn place_to_teach(&self, now: u64) -> usize {
        let count = self.neighbours_len();
        if self.free_place(now) == count {
            let wanted = self.first_wanted(now);
            if wanted < count {
                return wanted;
            }
        }
        self.place_for(now, Origin::Peer)
    }

    /// The place the sender `address` of a peer's packet takes at `now`:
    /// none for zero, which an ARP probe has "to avoid polluting ARP caches"
    /// (RFC 5227 section 2.1.1), or for an address of this host's, else the
    /// one of [`Link::place_for`].
    #[must_use]
    pub fn place_to_add(&self, address: u32, now: u64) -> usize {
        if address == 0 || self.ours(address) {
            return self.neighbours_len();
        }
        self.place_for(now, Origin::Peer)
    }

    /// The earliest time a place frees for a lookup of this host's, when
    /// none is free now: a held place once spaced, an unresolved one once
    /// its lookup fails.
    #[must_use]
    pub fn freed_at(&self) -> u64 {
        let neighbours = self.neighbours.as_ref();
        let mut earliest = u64::MAX;
        let mut at = 0;
        while at < neighbours.len() {
            let n = neighbours[at];
            let kept = n.kept;
            let mut free_at = spaced_from(n.asked);
            if pending(kept) {
                let retry_ms = u64::from(ARP_ATTEMPTS.saturating_sub(n.sent)) * RETRY_MS;
                free_at = self.ready_at(at).saturating_add(retry_ms);
                if n.failed.until > free_at {
                    free_at = n.failed.until;
                }
            }
            if free_at < earliest {
                earliest = free_at;
            }
            at += 1;
        }
        earliest
    }

    /// The link address of the neighbour `address` at `now`, if known:
    /// an entry past its time is out of date and not used (RFC 1122
    /// section 2.3.2.1).
    #[must_use]
    #[inline]
    pub fn lookup(&self, address: u32, now: u64) -> Option<[u8; 6]> {
        if let Some(link) = self.cached_link(address, now) {
            return Some(link);
        }
        match self.lookup_slot(address, now) {
            Some((_, link)) => Some(link),
            None => None,
        }
    }

    #[inline]
    const fn cached_link(&self, address: u32, now: u64) -> Option<[u8; 6]> {
        let hint = &self.neighbour_hint;
        if hint.address == address && now < hint.until {
            Some(hint.link)
        } else {
            None
        }
    }

    #[inline]
    fn lookup_slot(&self, address: u32, now: u64) -> Option<(usize, [u8; 6])> {
        let at = self.place_of(address);
        if self.held(at, now) {
            Some((at, self.neighbours.as_ref()[at].link))
        } else {
            None
        }
    }

    /// Merges the IPv4 pair <`address`, `link`> at `now`, as the pair of an ARP
    /// packet is. Answers whether `address` was held.
    pub fn learn(
        &mut self,
        address: u32,
        link: [u8; 6],
        now: u64,
        insert: Insert,
        heard: Heard,
    ) -> bool {
        self.merge(address, link, call_time(now), insert, heard)
    }

    /// RFC 826's merge at `now`: when `address` is held, its link address
    /// becomes `link` and its timeout restarts (RFC 1122 section 2.3.2.1),
    /// unless `link` is another and the held one changed, or was first
    /// confirmed, less than [`LOCK_MS`] ago, and `heard` is not a claim (call
    /// 7, rfc/link DEVIATIONS.md); otherwise, when `insert`, the hold after a
    /// failed lookup of `address` ends, and the triplet is added, in the
    /// address's own place, a free one, for a pair this host is taught that
    /// of a lookup not asked yet ([`Link::place_to_teach`]), or a peer's
    /// least recently updated ([`Link::place_to_add`]). With no such place it
    /// is not kept: a peer's packet never takes the place of an address
    /// this host resolves. Answers whether it was held (the merge flag).
    fn merge(
        &mut self,
        address: u32,
        link: [u8; 6],
        now: u64,
        insert: Insert,
        heard: Heard,
    ) -> bool {
        if self.arp_group4(address) {
            return false;
        }
        let until = now.saturating_add(self.keep_ms);
        let confirms = heard.confirms();
        let count = self.neighbours_len();
        let mut at = self.place_of(address);
        if self.held(at, now) {
            let held = self.neighbours.as_ref()[at];
            // Within a second of its last change a held link address is not
            // replaced by another, except by a claim (Linux `arp_process`:
            // locktime, `is_garp` and `neigh_event_ns`; `neigh_add`).
            if !heard.claims() & (held.link != link) & (now < held.changed.saturating_add(LOCK_MS))
            {
                return true;
            }
            let n = &mut self.neighbours.as_mut()[at];
            // A pair that changes nothing does not start the second again
            // (Linux `__neigh_update`).
            let (changed, confirmed) = if (n.link != link) | (confirms & !n.confirmed) {
                (now, confirms)
            } else {
                (n.changed, n.confirmed)
            };
            n.link = link;
            n.until = until;
            n.updated = now;
            n.changed = changed;
            n.confirmed = confirmed;
            self.remember_neighbour(at);
            return true;
        }
        if matches!(insert, Insert::No) {
            return false;
        }
        let answers = matches!(insert, Insert::Peer) && self.just_failed(now, address);
        self.forget_failure(address);
        let (asked, origin) = if at < count {
            let before = self.neighbours.as_ref()[at];
            (before.asked, before.origin)
        } else if answers {
            (When::Never, Origin::Ours)
        } else {
            (When::Never, Origin::Peer)
        };
        if at == count {
            at = match insert {
                Insert::Yes => self.place_to_teach(now),
                _ => self.place_to_add(address, now),
            };
        }
        if at == count {
            return false;
        }
        if at + 1 > self.neighbours_used {
            self.neighbours_used = at + 1;
        }
        let n = &mut self.neighbours.as_mut()[at];
        *n = Neighbour {
            kept: Kept::Resolved,
            address,
            link,
            until,
            updated: now,
            changed: now,
            confirmed: confirms,
            sent: 0,
            want: Want::No,
            asked,
            origin,
            failed: n.failed,
        };
        self.remember_neighbour(at);
        false
    }

    /// Whether a lookup of `address` failed at `now` itself. A packet with its
    /// pair that is read then counts as the answer: it may have waited since
    /// before the failure.
    fn just_failed(&self, now: u64, address: u32) -> bool {
        let until = now.saturating_add(self.unreachable_ms);
        self.failed4(until.saturating_sub(1), address)
    }

    /// Ends the hold after a failed lookup of `address`, in whichever place
    /// it is remembered. A failure that waited there for that hold is due.
    fn forget_failure(&mut self, address: u32) {
        let neighbours = self.neighbours.as_mut();
        let mut at = 0;
        while at < neighbours.len() {
            if neighbours[at].failed.address == address {
                neighbours[at].failed = NO_NEIGHBOUR.failed;
            }
            at += 1;
        }
        let due = self.next_arp();
        if due < self.arp_due {
            self.arp_due = due;
        }
    }

    /// Queues a frame of the link's own, unless the queue is full; answers
    /// whether it was queued.
    pub fn owe(&mut self, owed: Owed) -> bool {
        let places = self.owed.as_mut();
        let size = places.len();
        if self.owed_len < size {
            let mut at = self.owed_start + self.owed_len;
            if at >= size {
                at -= size;
            }
            places[at] = owed;
            self.owed_len += 1;
            return true;
        }
        false
    }

    /// Removes and returns the queued frame at `offset` (`offset < owed_len`)
    /// from the `owed` ring, preserving the order of the remaining items.
    pub fn pop_owed(&mut self, offset: usize) -> Owed {
        let start = self.owed_start;
        let len = self.owed_len;
        let size = self.owed.as_ref().len();
        let idx = ring_at(start, offset, size);
        let item = self.owed.as_ref()[idx];
        if offset == 0 {
            self.owed_start = after(start, size);
        } else {
            shift_owed(self.owed.as_mut(), start, len, offset);
        }
        self.owed_len = len - 1;
        item
    }

    /// An ARP packet at `now` (RFC 826, "Packet Reception"), decoded through
    /// `fictionet_proto_link::arp::decode`: with an IPv4 address to speak it,
    /// the sender merged into the cache; when this host is the target, added
    /// if new, and a request answered with a reply to the sender's hardware
    /// address. The caller leaves room for the reply. Out of line, so the
    /// frame `arrive` reads for IP stays a few instructions.
    #[cold]
    #[inline(never)]
    pub fn arp(&mut self, now: u64, p: &[u8]) {
        let Ok(decoded) = fictionet_proto_link::arp::decode(p) else {
            return;
        };
        if (decoded.header.hardware.get() != 1)
            | (decoded.header.protocol.get() != IPV4)
            | (decoded.header.hardware_len != 6)
            | (decoded.header.protocol_len != 4)
        {
            return;
        }
        if self.addresses_len == 0 {
            return;
        }
        let sender_link = six(p, decoded.sender_hardware.start);
        // No neighbour answers at a group (broadcast included) or zero
        // address, and ARP from this link's own address is its own or a
        // spoof (Linux drops it): none is learned or answered (call 8,
        // rfc/link DEVIATIONS.md).
        if ((sender_link[0] & 1) != 0) | (sender_link == [0; 6]) | (sender_link == self.address) {
            return;
        }
        let sender = be32(p, decoded.sender_protocol.start);
        let target = be32(p, decoded.target_protocol.start);
        if self.arp_group4(sender) || self.arp_group4(target) {
            return;
        }
        let operation = decoded.header.operation.get();
        let for_us = self.ours(target);
        let same_link = six(p, decoded.target_hardware.start) == sender_link;
        let heard = arp_heard(operation, for_us, sender == target, same_link);
        let merged = self.merge(sender, sender_link, now, Insert::No, heard);
        if !for_us {
            return;
        }
        if !merged {
            let _ = self.merge(sender, sender_link, now, Insert::Peer, heard);
        }
        if operation == 1 {
            let _ = self.owe(Owed::Arp(ArpOut {
                operation: 2,
                target_link: sender_link,
                target: sender,
                sender: target,
            }));
        }
    }

    /// Resolves the IPv4 neighbour `address` at `now` (RFC 826, "Packet
    /// Generation"): an ARP request is to go, broadcast, once no request
    /// went for the same address within the last second (RFC 1122 section
    /// 2.3.2.1). The unit that waits for it stays in the layer above, so
    /// the latest packet for the address is kept (RFC 1122 section
    /// 2.3.2.2). The address takes a free place, a peer's, or one of this
    /// host's own least recently updated ([`Link::place_for`]); with none,
    /// the link wakes when one frees.
    #[cold]
    #[inline(never)]
    pub fn resolve4(&mut self, now: u64, address: u32) {
        if self.arp_group4(address) {
            return;
        }
        if now >= self.arp_due {
            self.fail_due_arp(now);
        }
        if self.failed4(now, address) || self.owes_failure(Address::V4(address.to_be_bytes())) {
            return;
        }
        if self.addresses_len == 0 {
            return;
        }
        let count = self.neighbours_len();
        let mut at = self.place_of(address);
        let fresh = at == count;
        if !fresh && self.held(at, now) {
            return;
        }
        if fresh {
            at = self.place_for(now, Origin::Ours);
            if at == count {
                let freed = self.freed_at();
                self.arp_due = self.next_arp();
                self.ask_at(freed);
                return;
            }
        }
        let before = self.neighbours.as_ref()[at];
        let asks = !fresh && pending(before.kept);
        if !asks && !self.has_resolution_credit(false) {
            return;
        }
        if at + 1 > self.neighbours_used {
            self.neighbours_used = at + 1;
        }
        self.forget_neighbour_hint(at);
        let n = &mut self.neighbours.as_mut()[at];
        if fresh {
            *n = emptied(*n);
            n.address = address;
        }
        if !asks {
            n.kept = Kept::Wanted;
            n.until = 0;
            n.sent = 0;
        }
        n.want = Want::Yes;
        n.origin = Origin::Ours;
        let ready = self.ready_at(at);
        self.ask_at(ready);
    }

    /// Makes `at` the earliest time an ARP request may be ready if it is
    /// earlier. `u64::MAX` means none, so a request ready only at the end
    /// of time is looked at just before it.
    pub const fn ask_at(&mut self, at: u64) {
        let at = if at == u64::MAX { u64::MAX - 1 } else { at };
        if at < self.arp_due {
            self.arp_due = at;
        }
    }

    /// When a request for the address of the place `at` may go: a second
    /// after the last (RFC 1122 section 2.3.2.1).
    #[must_use]
    pub fn ready_at(&self, at: usize) -> u64 {
        spaced_from(self.neighbours.as_ref()[at].asked)
    }

    /// The place whose ARP request goes at `now`: of those that want one and
    /// are ready, the one asked longest ago, so that each has its turn;
    /// `neighbours_len()` for none, or when the link has no IPv4 address to
    /// send one from.
    #[must_use]
    pub fn wanted(&self, now: u64) -> usize {
        let count = self.neighbours_len();
        if self.addresses_len == 0 {
            return count;
        }
        let mut next = count;
        let mut at = 0;
        while at < count {
            let n = self.neighbours.as_ref()[at];
            let kept = n.kept;
            let want = n.want;
            let ready = pending(kept)
                & matches!(want, Want::Yes)
                & (n.sent < ARP_ATTEMPTS)
                & spaced(n.asked, now);
            if ready && ((next == count) || (self.ready_at(at) < self.ready_at(next))) {
                next = at;
            }
            at += 1;
        }
        next
    }

    /// The earliest time a wanted request is ready; `u64::MAX` for none.
    #[must_use]
    pub fn next_arp(&self) -> u64 {
        if self.addresses_len == 0 {
            return u64::MAX;
        }
        let count = self.neighbours_len();
        let mut due = u64::MAX;
        let mut at = 0;
        while at < count {
            let n = self.neighbours.as_ref()[at];
            let kept = n.kept;
            let want = n.want;
            if pending(kept) & matches!(want, Want::Yes) {
                let mut ready = self.ready_at(at);
                if (n.sent == ARP_ATTEMPTS) & (n.failed.until > ready) {
                    ready = n.failed.until;
                }
                let ready = if ready == u64::MAX {
                    u64::MAX - 1
                } else {
                    ready
                };
                if ready < due {
                    due = ready;
                }
            }
            at += 1;
        }
        due
    }

    /// Sets the ARP wake anew: when a wanted request is ready or, for a
    /// lookup that found the table full, when a place frees. Whether such a
    /// lookup waits is not known here, so with a full table one wake may find
    /// nothing to do.
    fn rearm_arp(&mut self) {
        self.arp_due = self.next_arp();
        let freed = self.freed_at();
        if (self.addresses_len > 0) & (self.now < freed) {
            self.ask_at(freed);
        }
    }

    /// Whether packets to a next hop are refused after a failed address
    /// resolution: over IPv4 for `Config::unreachable_ms`, over IPv6 for the
    /// millisecond in which it failed, which refuses what waited for it. The
    /// next packet then starts anew (RFC 4861 sections 7.2.2 and 7.3.3).
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn resolution_failed(&self, hop: Address) -> bool {
        match hop {
            Address::V4(a) => self.failed4(self.now, u32::from_be_bytes(a)),
            Address::V6(a) => self
                .nd
                .cache
                .as_ref()
                .get(self.nd.place(u128::from_be_bytes(a)))
                .is_some_and(|n| n.failed && self.now < n.deadline),
        }
    }

    /// Whether address resolution for the next hop `hop` is under way: its
    /// ARP place is unresolved and wants a request (RFC 826, RFC 1122
    /// section 2.3.2.2), or its Neighbor Cache entry is INCOMPLETE (RFC
    /// 4861 section 7.2.2). The link's own timers then answer it: a reply,
    /// a retry, or the failure report.
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn resolving(&self, hop: Address) -> bool {
        match hop {
            Address::V4(a) => {
                let at = self.place_of(u32::from_be_bytes(a));
                if at >= self.neighbours_len() {
                    return false;
                }
                let n = self.neighbours.as_ref()[at];
                pending(n.kept) & matches!(n.want, Want::Yes)
            }
            Address::V6(a) => match self.nd.entry(u128::from_be_bytes(a)) {
                Some(en) => matches!(en.reach, nd::Reach::Incomplete),
                None => false,
            },
        }
    }

    /// Whether IP has yet to be told that a lookup of `hop` failed. No new one
    /// starts till then: the failure is that of the packets that waited for the
    /// old one (RFC 4861 section 7.2.2), as each of Linux's neighbours keeps
    /// its own queue.
    fn owes_failure(&self, hop: Address) -> bool {
        let owed = self.owed_up.as_ref();
        let mut k = 0;
        while k < self.owed_up_len {
            let at = ring_at(self.owed_up_start, k, owed.len());
            let same = match (owed[at], hop) {
                (
                    OwedUp::Unreachable(failed)
                    | OwedUp::NoSource(failed)
                    | OwedUp::GivenUp(failed),
                    Address::V6(a),
                ) => failed == u128::from_be_bytes(a),
                (OwedUp::Unreachable4(failed), Address::V4(a)) => failed == u32::from_be_bytes(a),
                _ => false,
            };
            if same {
                return true;
            }
            k += 1;
        }
        false
    }

    fn failed4(&self, now: u64, address: u32) -> bool {
        let neighbours = self.neighbours.as_ref();
        let mut at = 0;
        while at < neighbours.len() {
            let failed = &neighbours[at].failed;
            if failed.address == address && now < failed.until {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The link address an Ethernet frame to the next hop `hop` goes to, at
    /// the link's time: the broadcast address for an IPv4 broadcast,
    /// the group's address for a group (RFC 1112 6.4, RFC 2464 7), the
    /// resolved address of a neighbour (RFC 826, RFC 4861 7.2).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked for every frame sent, twice: part of the fused pass, not a call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn destination(&self, hop: &Address) -> Option<[u8; 6]> {
        self.destination_slot(hop).0
    }

    /// The destination of a frame about to be sent. Remembers the IPv4
    /// neighbor slot for subsequent frames.
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "keeps link resolution fused with send preparation"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn destination_for_send(&mut self, hop: &Address) -> Option<[u8; 6]> {
        let (destination, slot) = self.destination_slot(hop);
        if slot != usize::MAX {
            self.remember_neighbour(slot);
        }
        destination
    }

    #[allow(
        clippy::inline_always,
        reason = "keeps the cached address check in send preparation"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn destination_slot(&self, hop: &Address) -> (Option<[u8; 6]>, usize) {
        match *hop {
            Address::V4(a) => {
                let address = u32::from_be_bytes(a);
                // Before the table: ARP may have a pair for it.
                if address == LINK_LOCAL_BROADCAST {
                    return (Some(BROADCAST), usize::MAX);
                }
                if let Some(link) = self.cached_link(address, self.now) {
                    return (Some(link), usize::MAX);
                }
                if address == u32::MAX {
                    return (Some(BROADCAST), usize::MAX);
                }
                if a[0] >> 4 == 14 {
                    return (
                        Some([0x01, 0x00, 0x5e, a[1] & 0x7f, a[2], a[3]]),
                        usize::MAX,
                    );
                }
                if let Some((at, link)) = self.lookup_slot(address, self.now) {
                    return (Some(link), at);
                }
                if a[3] & 3 == 3 && self.broadcast4(address) {
                    return (Some(BROADCAST), usize::MAX);
                }
                (None, usize::MAX)
            }
            Address::V6(a) => {
                if self.ipv6_disabled() {
                    return (None, usize::MAX);
                }
                let link = if a[0] == 0xff {
                    Some([0x33, 0x33, a[12], a[13], a[14], a[15]])
                } else {
                    self.nd.resolved(u128::from_be_bytes(a))
                };
                (link, usize::MAX)
            }
        }
    }

    /// The link's decision for IP's datagram to its next hop, the one
    /// [`Layer::header`] answers and the fused stack's paths take through
    /// [`Link::send_to`]: under `Now` on Ethernet, the destination link
    /// address and the IPv4 neighbour place it was read from (`usize::MAX`
    /// for none); on a bare IP link, no address and no place.
    #[allow(
        clippy::inline_always,
        reason = "the decision of every frame sent: part of the fused pass, not a call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn decide(&self, request: &Frame<u32>) -> Sending<([u8; 6], usize), SendRefusal> {
        if !self.supports_family(&request.next_hop) {
            return Sending::Never(SendRefusal::LocalNetwork);
        }
        if !self.fits_mtu(request) {
            return Sending::Never(SendRefusal::TooLarge(self.mtu_for(&request.next_hop)));
        }
        if matches!(self.medium, Medium::Ip) {
            return Sending::Now(Header {
                len: 0,
                requested: ([0; 6], usize::MAX),
                least: 0,
            });
        }
        // RFC 4291 sections 2.5.2 and 2.5.3: the unspecified and loopback
        // addresses must never be sent on a link regardless of cache state.
        if let Address::V6(a) = request.next_hop {
            let addr = u128::from_be_bytes(a);
            if (addr == 0) | (addr == 1) {
                return Sending::Never(SendRefusal::LocalNetwork);
            }
        }
        let (destination, slot) = self.destination_slot(&request.next_hop);
        if let Some(to) = destination {
            return Sending::Now(Header {
                len: HEADER,
                requested: (to, slot),
                least: MIN_FRAME,
            });
        }
        self.unresolved(request.next_hop)
    }

    /// The decision for an Ethernet next hop `hop` with no link address yet:
    /// never once its resolution failed (RFC 1122 2.3.2.1, RFC 4861 7.2.2)
    /// or when there is no address to ask from (RFC 826, RFC 4861 7.2.2);
    /// later otherwise, while it is resolved.
    #[cold]
    #[inline(never)]
    fn unresolved(&self, hop: Address) -> Sending<([u8; 6], usize), SendRefusal> {
        if self.resolution_failed(hop) {
            return Sending::Never(SendRefusal::LocalNetwork);
        }
        match hop {
            Address::V4(_) => {
                if self.addresses_len == 0 {
                    return Sending::Never(SendRefusal::LocalNetwork);
                }
            }
            Address::V6(_) => {
                if (self.nd.assigned_source() == 0) & !self.nd.has_tentative() {
                    return Sending::Never(SendRefusal::LocalNetwork);
                }
            }
        }
        Sending::Later
    }

    fn resolving6(&self, address: u128) -> Option<u128> {
        let at = self.nd.place(address);
        if let Some(n) = self.nd.cache.as_ref().get(at)
            && !n.failed
            && matches!(n.entry.reach, nd::Reach::Incomplete)
            && address != 0
        {
            return Some(address);
        }
        None
    }

    /// Decides the header and remembers its resolved IPv4 neighbour.
    #[allow(
        clippy::inline_always,
        reason = "keeps the neighbor check in the send decision"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn prepare_header(&mut self, request: &Frame<u32>) -> Sending<[u8; 6], SendRefusal> {
        match self.decide(request) {
            Sending::Now(header) => {
                let (to, slot) = header.requested;
                if slot != usize::MAX {
                    self.remember_neighbour(slot);
                }
                Sending::Now(Header {
                    len: header.len,
                    requested: to,
                    least: header.least,
                })
            }
            Sending::Later => Sending::Later,
            Sending::Never(why) => Sending::Never(why),
        }
    }

    /// The link's decision (`Link::decide`, the one [`Layer::header`]
    /// answers) for an Ethernet frame carrying `request`, with the
    /// destination link address under `Now`: the fused stack plans the
    /// frame from it and writes it with [`Link::wrap_resolved`]. Remembers
    /// the IPv4 neighbour place, as [`Link::destination_for_send`] does.
    #[allow(
        clippy::inline_always,
        reason = "the decision of every frame sent: part of the fused pass, not a call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn send_to(&mut self, request: &Frame<u32>) -> SendTo {
        match self.prepare_header(request) {
            Sending::Now(header) => SendTo::Now(header.requested),
            Sending::Later => SendTo::Later,
            Sending::Never(why) => SendTo::Never(why),
        }
    }

    /// Moves the link's clock to `now`, never back.
    #[inline]
    pub const fn advance(&mut self, now: u64) {
        let now = call_time(now);
        if now > self.now {
            self.now = now;
        }
    }

    /// Whether the layer below last answered "later" at the time before
    /// `now`.
    #[inline]
    pub(crate) const fn deferred_before(&self, now: u64) -> bool {
        if now == 0 {
            return false;
        }
        let before = now - 1;
        let last = match self.last_deferral {
            When::At(at) => at == before,
            When::Never => false,
        };
        let prior = match self.prior_deferral {
            When::At(at) => at == before,
            When::Never => false,
        };
        last | prior
    }

    /// Whether the layer below deferred a frame at the link's time now.
    #[inline]
    const fn deferred_now(&self) -> bool {
        match self.deferred {
            When::At(at) => at == self.now,
            When::Never => false,
        }
    }

    /// `wake` while a frame is deferred at the link's time: at once for a
    /// record owed up; else, while a frame is owed now, the next time (it
    /// is offered again then); else the first timer still to come;
    /// else never. The next time stops at `u64::MAX - 1`, the last time a
    /// call runs at.
    #[cold]
    #[inline(never)]
    const fn wake_deferred(&self) -> u64 {
        if self.owed_up_len > 0 {
            return 0;
        }
        let owed_now = (self.owed_len > 0) | (self.arp_due <= self.now) | (self.due <= self.now);
        if owed_now {
            return if self.now < u64::MAX - 1 {
                self.now + 1
            } else {
                u64::MAX - 1
            };
        }
        if self.arp_due < self.due {
            self.arp_due
        } else {
            self.due
        }
    }

    /// Makes `at` the earliest timer if it is earlier.
    pub const fn schedule(&mut self, at: u64) {
        if at < self.due {
            self.due = at;
        }
    }

    /// The length of the frame `owed` makes.
    #[must_use]
    pub const fn owed_len_of(owed: &Owed) -> usize {
        match owed {
            Owed::Arp(_) => MIN_FRAME,
            Owed::Nd(out) => HEADER + ndwire::packet_len(out),
        }
    }

    /// Writes the Ethernet header for `request` using an already-resolved
    /// destination MAC `to`, updating IPv6 NUD state when needed.
    #[inline]
    pub fn wrap_resolved(&mut self, now: u64, request: &Frame<u32>, to: [u8; 6], out: &mut [u8]) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        match request.next_hop {
            Address::V4(_) => write_header(out, to, self.address, ether_type(&request.next_hop)),
            Address::V6(a) => {
                self.wrapping6(call_time(now), u128::from_be_bytes(a), out);
                write_header(out, to, self.address, ether_type(&request.next_hop));
            }
        }
    }

    /// Writes the ARP packet `arp` in its frame into `out` through
    /// `fictionet_proto_link::arp::encode`, padded with zero octets to the
    /// minimum frame (RFC 894, RFC 826).
    #[cold]
    #[inline(never)]
    fn write_arp(&self, arp: &ArpOut, out: &mut [u8]) {
        let to = if arp.operation == 1 {
            BROADCAST
        } else {
            arp.target_link
        };
        write_header(out, to, self.address, ARP);
        let spa = arp.sender.to_be_bytes();
        let tpa = arp.target.to_be_bytes();
        let req = fictionet_proto_link::arp::Request {
            hardware: 1,
            protocol: IPV4,
            operation: arp.operation,
            sender_hardware: &self.address,
            sender_protocol: &spa,
            target_hardware: &arp.target_link,
            target_protocol: &tpa,
        };
        if let Some(mut emitter) = fictionet_proto_link::arp::encode(&req) {
            let _ =
                fictionet_codec::emit::Emit::emit(&mut emitter, &mut out[HEADER..HEADER + ARP_LEN]);
        }
        out[HEADER + ARP_LEN..].fill(0);
    }

    /// A pending resolution needs one free notice slot until it completes.
    /// The ring of notices is the only bound: the tables bound the pending
    /// resolutions, and a router's that ends another for its place leaves as
    /// many pending and owes one notice more.
    /// Leave a credit for IPv6 while ARP waits for an IPv4 source address.
    /// An IPv6 timer still runs after its last source address is removed.
    fn has_resolution_credit(&self, ipv6: bool) -> bool {
        let neighbours = self.neighbours.as_ref();
        let mut ipv4_pending = 0;
        let mut at = 0;
        while at < neighbours.len() {
            if pending(neighbours[at].kept) {
                ipv4_pending += 1;
            }
            at += 1;
        }
        let cache = self.nd.cache.as_ref();
        let mut ipv6_pending = 0;
        let mut at = 0;
        while at < cache.len() {
            let row = cache[at];
            if (row.address != 0) & !row.failed & matches!(row.entry.reach, nd::Reach::Incomplete) {
                ipv6_pending += 1;
            }
            at += 1;
        }
        let pending = ipv4_pending + ipv6_pending;
        #[allow(
            clippy::bool_to_int_with_if,
            reason = "usize::from(bool) does not translate (Aeneas gives a Prop)"
        )]
        let reserve = if !ipv6 & (ipv6_pending == 0) { 1 } else { 0 };
        pending + reserve < self.up_capacity() - self.owed_up_len
    }

    /// The places of the ring of records owed up.
    fn up_capacity(&self) -> usize {
        self.owed_up.as_ref().len()
    }

    /// Queues a record owed up to IP while ordinary admission has space.
    pub fn owe_up(&mut self, item: OwedUp) -> bool {
        self.queue_up(item, self.upward_notices)
    }

    fn queue_up(&mut self, item: OwedUp, limit: usize) -> bool {
        if self.owed_up_len < limit {
            let at = ring_at(self.owed_up_start, self.owed_up_len, self.up_capacity());
            self.owed_up.as_mut()[at] = item;
            self.owed_up_len += 1;
            return true;
        }
        false
    }

    /// Runs timers due by `now` and pops the next record owed up to IP.
    #[cold]
    #[inline(never)]
    fn pull_owed<'a>(&mut self, now: u64) -> Pulled<ToIp<&'a [u8]>> {
        self.advance(now);
        let now = self.now;
        if now >= self.due {
            self.timers(now);
        }
        if now >= self.arp_due {
            self.fail_due_arp(now);
        }
        if self.owed_up_len == 0 {
            return Pulled::Nothing;
        }
        let item = self.owed_up.as_ref()[self.owed_up_start];
        let was_full = self.owed_up_len == self.upward_notices;
        self.owed_up_start = after(self.owed_up_start, self.up_capacity());
        self.owed_up_len -= 1;
        if was_full
            && matches!(self.medium, Medium::Ethernet)
            && self.nd.default_router() != self.nd.router_told
        {
            self.owe_parameters();
        }
        let record = match item {
            OwedUp::Address(report) => ToIp::Address(report),
            OwedUp::Parameters(params) => ToIp::Parameters(params),
            OwedUp::Unreachable(hop) => ToIp::Unreachable(AddressUnreachable {
                next_hop: Address::V6(hop.to_be_bytes()),
                reason: UnreachableReason::NoAnswer,
                packet: &EMPTY_PACKET[..],
            }),
            OwedUp::NoSource(hop) => ToIp::Unreachable(AddressUnreachable {
                next_hop: Address::V6(hop.to_be_bytes()),
                reason: UnreachableReason::NoSource,
                packet: &EMPTY_PACKET[..],
            }),
            OwedUp::GivenUp(hop) => ToIp::Unreachable(AddressUnreachable {
                next_hop: Address::V6(hop.to_be_bytes()),
                reason: UnreachableReason::PlaceNeeded,
                packet: &EMPTY_PACKET[..],
            }),
            OwedUp::Unreachable4(hop) => ToIp::Unreachable(AddressUnreachable {
                next_hop: Address::V4(hop.to_be_bytes()),
                reason: UnreachableReason::NoAnswer,
                packet: &EMPTY_PACKET[..],
            }),
        };
        Pulled::Up(record)
    }

    /// The MAC client data `data` of a frame of Length/Type `kind`
    /// addressed as `cast`: an IP packet goes up, unless it holds a
    /// Neighbor Discovery message, read here; an ARP packet is read here.
    #[inline]
    fn client<'b>(
        &mut self,
        from: [u8; 6],
        kind: u16,
        cast: LinkCast,
        data: &'b [u8],
    ) -> Arrival<ToIp<&'b [u8]>, Device> {
        if self.sent_here(from, kind, cast) {
            return Arrival::Done;
        }
        let Some(input) = input_of(kind, cast, data) else {
            if kind == ARP {
                self.arp_frame(data);
            }
            return Arrival::Done;
        };
        if kind == IPV6 {
            if self.ipv6_disabled() {
                return Arrival::Done;
            }
            let now = self.now;
            if self.discovery(now, from, data) {
                return Arrival::Done;
            }
        }
        Arrival::Up(ToIp::Packet(input))
    }

    /// Whether `octets`, within the receive limit, is an untagged Ethernet
    /// frame of at least the 60-octet minimum and at most the envelope that
    /// carries an IPv4 packet (type 0800, RFC 894) to this station's own
    /// unicast address: the decode takes such a frame whole and hands its
    /// packet up as received by unicast.
    #[allow(
        clippy::inline_always,
        reason = "the first decision of every frame received: part of the fused pass"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn unicast4_here(&self, octets: &[u8]) -> bool {
        let address = self.address;
        (octets.len() >= MIN_FRAME)
            && (octets.len() <= ENVELOPE)
            && ((octets[12] == 0x08)
                & (octets[13] == 0x00)
                & ((octets[0] & 1) == 0)
                & (octets[0] == address[0])
                & (octets[1] == address[1])
                & (octets[2] == address[2])
                & (octets[3] == address[3])
                & (octets[4] == address[4])
                & (octets[5] == address[5]))
    }

    /// A frame shorter than the 60-octet minimum (IEEE 802.3 clause
    /// 4.2.4.2.2 leaves a short frame to the receiving station): a virtual
    /// device (`virtio-net`, `veth`, `tap`) sends a frame without the
    /// padding a wire adds. One whole by the length its packet gives is
    /// taken as the padded frame would be, on no VLAN and addressed to this
    /// station; any other is dropped. Its packet's own length bounds what
    /// IP reads, so no padding is added.
    #[cold]
    #[inline(never)]
    fn arrive_short<'b>(&mut self, octets: &'b [u8]) -> Arrival<ToIp<&'b [u8]>, Device> {
        if !complete_short(octets) {
            return Arrival::Done;
        }
        let outer = (u16::from(octets[12]) << 8) | u16::from(octets[13]);
        let (kind, start) = if outer == 0x8100 {
            if on_a_vlan((u16::from(octets[14]) << 8) | u16::from(octets[15])) {
                return Arrival::Done;
            }
            ((u16::from(octets[16]) << 8) | u16::from(octets[17]), 18)
        } else {
            (outer, HEADER)
        };
        let destination = [
            octets[0], octets[1], octets[2], octets[3], octets[4], octets[5],
        ];
        let from = [
            octets[6], octets[7], octets[8], octets[9], octets[10], octets[11],
        ];
        let cast = cast_of(destination);
        if matches!(cast, LinkCast::Unicast) & (destination != self.address) {
            return Arrival::Done;
        }
        self.client(from, kind, cast, &octets[start..])
    }

    /// Whether a frame from `from` of type `kind` addressed as `cast` is a
    /// multicast IPv4 packet this link sent, which RFC 1112 section 7.3
    /// keeps from IP: "The local network module must not deliver up any
    /// multicast packets that were transmitted from that module".
    #[inline]
    fn sent_here(&self, from: [u8; 6], kind: u16, cast: LinkCast) -> bool {
        matches!(cast, LinkCast::Multicast) && (kind == IPV4) && (from == self.address)
    }

    /// IP's IPv6 packet in `out`, behind the header, goes to the neighbour
    /// `hop`: Neighbor Discovery notes it with the packet's Destination
    /// Address (RFC 8200 section 3).
    #[cold]
    #[inline(never)]
    fn wrapping6(&mut self, now: u64, hop: u128, out: &[u8]) {
        self.advance(now);
        let now = self.now;
        let mut destination = 0u128;
        let mut i = 0;
        while i < 16 {
            let at = HEADER + 24 + i;
            let byte = if at < out.len() { out[at] } else { 0 };
            destination = (destination << 8) | u128::from(byte);
            i += 1;
        }
        self.sending6(now, hop, destination);
    }

    /// An ARP packet from a frame, read at the link's time. While the queue
    /// of frames owed is full there is no room for a reply, and a request for
    /// this host is not read: it is lost as one lost on the wire.
    fn arp_frame(&mut self, p: &[u8]) {
        let now = self.now;
        if self.owed_len == self.owed.as_ref().len() {
            if now >= self.due {
                self.timers(now);
            }
            self.prune_owed(now);
        }
        if self.owed_len == self.owed.as_ref().len() && self.asked_by(p) {
            return;
        }
        self.arp(now, p);
    }

    /// Whether the ARP packet `p` asks for an address of this host's.
    fn asked_by(&self, p: &[u8]) -> bool {
        match fictionet_proto_link::arp::decode(p) {
            Ok(d) => {
                (d.header.operation.get() == 1)
                    && (d.header.protocol_len == 4)
                    && self.ours(be32(p, d.target_protocol.start))
            }
            Err(_) => false,
        }
    }

    /// The header of the frame that the host itself asks something with, if
    /// one is ready at the link's time: the test of an address, a solicitation
    /// or an ARP request. It goes before the answers owed to others, which the
    /// network can ask for at any rate; these have their own times.
    #[inline]
    fn prepare_ask(&mut self) -> Option<Header<Device>> {
        let now = self.now;
        if now >= self.due {
            let len = self.nd_ready_len(now);
            if len > 0 {
                if self.deferred_now() {
                    return None;
                }
                return Some(Header {
                    len,
                    requested: Device,
                    least: 0,
                });
            }
            self.due = self.next_due();
        }
        if (now < self.arp_due) || self.deferred_now() {
            return None;
        }
        self.request_header()
    }

    /// The header of the ARP request that goes next, if one is ready at the
    /// link's time.
    #[cold]
    #[inline(never)]
    fn request_header(&mut self) -> Option<Header<Device>> {
        let now = self.now;
        if now < self.arp_due {
            return None;
        }
        self.fail_due_arp(now);
        if self.wanted(now) == self.neighbours_len() {
            let mut due = self.next_arp();
            if (due == u64::MAX)
                & (now >= u64::MAX - 1)
                & (self.free_place(now) == self.neighbours_len())
            {
                due = u64::MAX - 1;
            }
            self.arp_due = due;
            return None;
        }
        Some(Header {
            len: MIN_FRAME,
            requested: Device,
            least: 0,
        })
    }

    /// Writes the ARP request that goes next into `out` (RFC 826, "Packet
    /// Generation"), broadcast and padded to the minimum frame, and notes
    /// when it went (RFC 1122 section 2.3.2.1); answers whether one was
    /// written.
    fn write_request(&mut self, out: &mut [u8]) -> bool {
        let now = self.now;
        let at = self.wanted(now);
        if at == self.neighbours_len() {
            return false;
        }
        let target = self.neighbours.as_ref()[at].address;
        let n = &mut self.neighbours.as_mut()[at];
        n.kept = Kept::Unresolved;
        n.sent += 1;
        n.asked = When::At(now);
        let request = ArpOut {
            operation: 1,
            target_link: [0; 6],
            target,
            sender: self.addresses.as_ref()[0],
        };
        self.write_arp(&request, out);
        self.rearm_arp();
        true
    }

    /// Tells IP of each lookup that had no answer for a second after its
    /// third request, and frees its place. A place remembers one failure,
    /// so the next one there waits for the hold of the last to end; a
    /// lookup takes three seconds, so with a hold no longer than that none
    /// ever waits.
    fn fail_due_arp(&mut self, now: u64) {
        let mut at = 0;
        while at < self.neighbours_len() {
            let n = self.neighbours.as_ref()[at];
            if pending(n.kept)
                && n.sent == ARP_ATTEMPTS
                && spaced(n.asked, now)
                && now >= n.failed.until
                && self.queue_up(OwedUp::Unreachable4(n.address), self.up_capacity())
            {
                let n = &mut self.neighbours.as_mut()[at];
                n.failed = Failure {
                    address: n.address,
                    until: now.saturating_add(self.unreachable_ms),
                };
                *n = emptied(*n);
            }
            at += 1;
        }
    }

    /// Drops the frame `prepare` offered: it is written to a scratch buffer
    /// as `emit` writes it, so its state moves on as if it went.
    fn drop_unsent(&mut self, now: u64) {
        let Some(offered) = self.prepare(now) else {
            return;
        };
        let mut scratch = [0u8; 96];
        if offered.len <= scratch.len() {
            self.emit(now, &mut scratch[..offered.len]);
        }
    }
}

/// The link's decision for an Ethernet frame to IP's next hop
/// ([`Link::send_to`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendTo {
    /// Send it now, to this link address.
    Now([u8; 6]),
    /// Send it later, once the next hop's link address is known (or the
    /// cache can keep it fresh).
    Later,
    /// Never send it, for this reason.
    Never(SendRefusal),
}

/// Whether `learn` may take a place for a new neighbour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Insert {
    /// Only refresh one it has.
    No,
    /// Take a place, but none this host uses for a lookup: a peer's packet.
    Peer,
    /// Take a place, that of a lookup whose request is not written yet
    /// included: a pair this host is taught.
    Yes,
}

/// What gives the pair [`Link::learn`] merges: how soon it replaces a held
/// link address ([`LOCK_MS`]), and whether it confirms one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heard {
    /// The program. Its pair replaces a held link address at once and is a
    /// confirmed one.
    Told,
    /// A reply to this host. It waits out the lock and confirms the pair.
    Answer,
    /// An announcement (a gratuitous ARP, RFC 5227 section 2.3), or a request
    /// for this host. It replaces a held link address at once.
    Claim,
    /// Any other packet. It waits out the lock.
    Aside,
}

impl Heard {
    /// Whether it confirms the pair.
    const fn confirms(self) -> bool {
        matches!(self, Self::Told | Self::Answer)
    }

    /// Whether it replaces a held link address at once.
    const fn claims(self) -> bool {
        matches!(self, Self::Told | Self::Claim)
    }
}

/// What an ARP packet is to this host: its operation, whether its target
/// protocol address is this host's, and whether its sender and target have
/// the same protocol address and the same link address (Linux `arp_process`
/// and `arp_is_garp`).
const fn arp_heard(operation: u16, for_us: bool, same_address: bool, same_link: bool) -> Heard {
    if same_address {
        if (operation != 2) | same_link {
            Heard::Claim
        } else {
            Heard::Aside
        }
    } else if for_us & (operation == 1) {
        Heard::Claim
    } else if for_us & (operation == 2) {
        Heard::Answer
    } else {
        Heard::Aside
    }
}

/// Shifts the elements after `at`, up to `len`, down by one.
const fn close_up(places: &mut [u32], mut at: usize, len: usize) {
    while at + 1 < len {
        places[at] = places[at + 1];
        at += 1;
    }
}

/// Shifts elements `offset + 1 .. len` down by one in a ring buffer of `places`.
const fn shift_owed(places: &mut [Owed], start: usize, len: usize, offset: usize) {
    let size = places.len();
    let mut k = offset;
    while k + 1 < len {
        let dst = ring_at(start, k, size);
        let src = ring_at(start, k + 1, size);
        let next = places[src];
        places[dst] = next;
        k += 1;
    }
}

/// The `EtherType` for a packet to the next hop `hop`: its family's (RFC
/// 894, RFC 2464 3).
const fn ether_type(hop: &Address) -> u16 {
    match hop {
        Address::V4(_) => IPV4,
        Address::V6(_) => IPV6,
    }
}

/// How a frame to `destination` was addressed (RFC 1812 3.2).
fn cast_of(destination: [u8; 6]) -> LinkCast {
    if destination == BROADCAST {
        return LinkCast::Broadcast;
    }
    if destination[0] & 1 == 1 {
        return LinkCast::Multicast;
    }
    LinkCast::Unicast
}

/// IP's input for a frame of type `kind` addressed as `cast`, whose data
/// is `bytes`, read in place: `None` for a type that is not IP's.
const fn input_of(kind: u16, cast: LinkCast, bytes: &[u8]) -> Option<IpInput<&[u8]>> {
    if kind == IPV4 {
        return Some(IpInput::Ipv4 { bytes, link: cast });
    }
    if kind == IPV6 {
        return Some(IpInput::Ipv6 {
            bytes,
            multicast: !matches!(cast, LinkCast::Unicast),
        });
    }
    None
}

/// Whether a tag of control information `control` puts its frame on a VLAN:
/// the number 0 says that the tag holds only a priority (IEEE 802.1Q table
/// 9-2).
const fn on_a_vlan(control: u16) -> bool {
    control & 0x0fff != 0
}

/// Whether `frame`, shorter than [`MIN_FRAME`], is a whole Ethernet II
/// frame by its inner protocol's length: an ARP packet with both
/// addresses, an IPv4 packet of its total length, or an IPv6 packet of its
/// payload length that is no jumbogram, behind one optional 802.1Q tag. A
/// cut or runt frame is never taken.
const fn complete_short(frame: &[u8]) -> bool {
    let len = frame.len();
    if (len < HEADER) | (len >= MIN_FRAME) {
        return false;
    }
    let outer = ((frame[12] as u16) << 8) | (frame[13] as u16);
    let (kind, start) = if outer == 0x8100 {
        if len < 18 {
            return false;
        }
        (((frame[16] as u16) << 8) | (frame[17] as u16), 18)
    } else {
        (outer, HEADER)
    };
    if kind == ARP {
        if len < start + 8 {
            return false;
        }
        let hlen = frame[start + 4] as usize;
        let plen = frame[start + 5] as usize;
        (hlen > 0) & (plen > 0) & (len >= start + 8 + 2 * hlen + 2 * plen)
    } else if kind == IPV4 {
        if len < start + 20 {
            return false;
        }
        let total = (((frame[start + 2] as u16) << 8) | (frame[start + 3] as u16)) as usize;
        (total >= 20) & (len >= start + total)
    } else if kind == IPV6 {
        if len < start + 40 {
            return false;
        }
        // Payload Length 0 is a jumbogram's only with a Hop-by-Hop Options
        // header next (RFC 2675 section 3), which a short frame cannot
        // hold whole; with any other Next Header the payload is empty.
        let payload = (((frame[start + 4] as u16) << 8) | (frame[start + 5] as u16)) as usize;
        ((payload > 0) | (frame[start + 6] != 0)) & (len >= start + 40 + payload)
    } else {
        false
    }
}

/// Writes an Ethernet header into the front of `out`.
fn write_header(out: &mut [u8], destination: [u8; 6], source: [u8; 6], kind: u16) {
    out[0..6].copy_from_slice(&destination);
    out[6..12].copy_from_slice(&source);
    out[12..14].copy_from_slice(&kind.to_be_bytes());
}

impl<'a, M: Memory> Takes<'a> for Link<M> {
    type Below = Wire<&'a [u8]>;
    type Above = ToIp<&'a [u8]>;
    type Refusal = Device;
    type UpperRefusal = Taken;

    #[inline]
    fn arrive(&mut self, now: u64, below: Wire<&'a [u8]>) -> Arrival<ToIp<&'a [u8]>, Device> {
        let now = call_time(now);
        let octets = below.bytes;
        // A frame longer than the receive limit is dropped (IEEE 802.3
        // clause 4.2.4.2.1 leaves the longest frame taken to the receiver).
        let over = octets.len() > self.receive_limit;
        if matches!(self.medium, Medium::Ip) {
            if over {
                return Arrival::Done;
            }
            return arrive_ip(octets, self.ipv6_disabled());
        }
        self.advance(now);
        if over {
            return Arrival::Done;
        }
        // The frame of almost every arrival, an IPv4 packet sent to this
        // station, is decided here, inline; it is what the decode below
        // answers for it.
        if self.unicast4_here(octets) {
            return Arrival::Up(ToIp::Packet(IpInput::Ipv4 {
                bytes: &octets[HEADER..],
                link: LinkCast::Unicast,
            }));
        }
        if octets.len() < MIN_FRAME {
            return self.arrive_short(octets);
        }
        // Decode through `fictionet_proto_link::ethernet::decode_up_to`
        // (IEEE 802.3 clauses 3.2 and 4.2.4, IEEE 802.1Q clauses 9.3 to 9.6),
        // up to `longest_frame`, and a tagged one up to its tag's four octets
        // more. A frame within the envelope is within it, so only a longer one
        // reads the device MTU.
        let longest = if octets.len() > ENVELOPE {
            let tagged = (octets[12] == 0x81) & (octets[13] == 0);
            self.longest(if tagged { HEADER + 4 } else { HEADER })
        } else {
            ENVELOPE
        };
        let Ok(frame) = fictionet_proto_link::ethernet::decode_up_to(octets, longest) else {
            return Arrival::Done;
        };
        // The station is one interface on no VLAN: a frame of a VLAN is not
        // for it, and one whose tag gives only a priority is taken as one with
        // no tag, as in Linux (__netif_receive_skb_core).
        if matches!(frame.tag, Some(control) if on_a_vlan(control)) {
            return Arrival::Done;
        }
        let destination = frame.destination;
        let cast = cast_of(destination);
        if matches!(cast, LinkCast::Unicast) & (destination != self.address) {
            return Arrival::Done;
        }
        let from = frame.source;
        match frame.payload {
            fictionet_proto_link::ethernet::Payload::Typed(kind, span) => {
                self.client(from, kind, cast, &octets[span.start..span.end])
            }
            fictionet_proto_link::ethernet::Payload::Llc(_) => Arrival::Done,
        }
    }

    fn refused(&mut self, _now: u64, _why: Taken) {}

    fn held(&'a self) -> Option<ToIp<&'a [u8]>> {
        None
    }

    fn held_refused(&self, _why: Taken) {}

    /// Hands up the next record the link owes IP with no frame octets
    /// (address reports, link parameters, an unreachable next hop).
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: fast check when nothing is owed up"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) -> Pulled<ToIp<&'a [u8]>> {
        if (self.owed_up_len == 0) & (now < self.due) & (now < self.arp_due) {
            return Pulled::Nothing;
        }
        self.pull_owed(now)
    }
}

/// IP tells the link nothing it learned.
impl<M: Memory> Told<NoLesson> for Link<M> {
    fn told(&mut self, _now: u64, lesson: NoLesson) {
        match lesson {}
    }
}

impl<M: Memory> Layer for Link<M> {
    type Request = Frame<u32>;
    type Requested = Device;
    type Unsendable = SendRefusal;

    /// The Ethernet header for IP's datagram to its next hop: now, once the
    /// hop's address is resolved; later, while it is being resolved; never
    /// for a datagram over the link MTU (RFC 894, RFC 2464 section 2), to
    /// an IPv4 hop ARP cannot resolve because the interface has no IPv4
    /// address to ask from (RFC 826), or to an IPv6 hop Neighbor Discovery
    /// cannot resolve (RFC 4291 section 2.5.2, RFC 4861 section 7.2.2).
    /// The same decision and neighbour readback as [`Link::send_to`].
    #[allow(
        clippy::inline_always,
        reason = "the decision of every frame sent: part of the fused pass, not a call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header(&mut self, request: &Frame<u32>) -> Sending<Device, SendRefusal> {
        match self.prepare_header(request) {
            Sending::Now(header) => Sending::Now(Header {
                len: header.len,
                requested: Device,
                least: header.least,
            }),
            Sending::Later => Sending::Later,
            Sending::Never(why) => Sending::Never(why),
        }
    }

    #[cold]
    #[inline(never)]
    fn want(&mut self, now: u64, request: &Frame<u32>) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        self.advance(now);
        let now = self.now;
        match request.next_hop {
            Address::V4(a) => self.resolve4(now, u32::from_be_bytes(a)),
            Address::V6(a) => self.resolve6(now, u128::from_be_bytes(a)),
        }
    }

    #[cold]
    #[inline(never)]
    fn want_retry(
        &mut self,
        now: u64,
        request: &Frame<u32>,
    ) -> Option<fictionet_core::layer::Retry> {
        use fictionet_core::layer::Retry;

        self.want(now, request);
        let wake = self.wake();
        if wake > self.now && wake != u64::MAX {
            Some(Retry::At(wake))
        } else {
            Some(Retry::OnLowerProgress)
        }
    }

    fn resolving_v6(&mut self, request: &Frame<u32>) -> Option<u128> {
        match request.next_hop {
            Address::V6(a) => self.resolving6(u128::from_be_bytes(a)),
            Address::V4(_) => None,
        }
    }

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Device>> {
        self.advance(now);
        let now = self.now;
        if now >= self.due {
            self.timers(now);
        }
        if self.owed_len > 0 {
            self.prune_owed(now);
        }
        let asks = self.prepare_ask();
        if asks.is_some() || self.owed_len == 0 || self.deferred_now() {
            return asks;
        }
        Some(Header {
            len: Self::owed_len_of(&self.owed.as_ref()[self.owed_start]),
            requested: Device,
            least: 0,
        })
    }

    #[cold]
    #[inline(never)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.advance(now);
        let now = self.now;
        if ((now >= self.due) && self.write_nd_ready(now, out))
            || ((now >= self.arp_due) && self.write_request(out))
            || (self.owed_len == 0)
        {
            return;
        }
        let owed = self.pop_owed(0);
        match owed {
            Owed::Arp(arp) => self.write_arp(&arp, out),
            Owed::Nd(message) => {
                write_header(out, message.to, self.address, IPV6);
                ndwire::write(&message, self.address, &mut out[HEADER..]);
            }
        }
    }

    /// Consumes the link-generated frame that `prepare` offered when the layer
    /// below refuses it (RFC 1122 section 3.4), so the link never spins on an
    /// unsendable frame. A refused DAD solicitation is not counted as sent:
    /// it is tried again `RetransTimer` later.
    #[cold]
    #[inline(never)]
    fn unsent(&mut self, now: u64, _why: SendRefusal) {
        self.advance(now);
        let now = self.now;
        if now >= self.due {
            let dad = self.ready_dad(now);
            if dad < self.nd.own_len {
                self.dad_refused(now, dad);
                return;
            }
        }
        self.drop_unsent(now);
    }

    #[allow(
        clippy::inline_always,
        reason = "the header of every frame sent: part of the fused pass, not a call"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap(&mut self, now: u64, request: &Frame<u32>, out: &mut [u8]) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        let Some(to) = self.destination_for_send(&request.next_hop) else {
            return;
        };
        self.wrap_resolved(now, request, to, out);
    }

    /// The frame `prepare` offered cannot go yet: nothing is offered again
    /// until the link's time moves on.
    #[cold]
    #[inline(never)]
    fn deferred(&mut self, now: u64) {
        self.advance(now);
        self.deferred = When::At(self.now);
        let again = match self.last_deferral {
            When::At(at) => at == self.now,
            When::Never => false,
        };
        if !again {
            self.prior_deferral = self.last_deferral;
            self.last_deferral = When::At(self.now);
        }
    }

    /// The layer below may now take what it deferred.
    #[inline]
    fn unblocked(&mut self) {
        self.deferred = When::Never;
    }

    #[inline]
    fn wake(&self) -> u64 {
        if (self.owed_len > 0) | (self.owed_up_len > 0) {
            if (self.owed_up_len == 0) && self.deferred_now() {
                return self.wake_deferred();
            }
            return 0;
        }
        let at = if self.arp_due < self.due {
            self.arp_due
        } else {
            self.due
        };
        if (at <= self.now) && self.deferred_now() {
            return self.wake_deferred();
        }
        at
    }
}

impl<M: Memory> Holds for Link<M> {
    /// The link holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

/// A packet on a bare IP link: IP's input by the version in its first
/// octet, addressed to this host alone. IPv6 packets are dropped when IPv6
/// is disabled on the link (RFC 8200 section 5).
const fn arrive_ip(octets: &[u8], ipv6_disabled: bool) -> Arrival<ToIp<&[u8]>, Device> {
    if octets.is_empty() {
        return Arrival::Done;
    }
    let kind = match octets[0] >> 4 {
        4 => IPV4,
        6 => {
            if ipv6_disabled {
                return Arrival::Done;
            }
            IPV6
        }
        _ => return Arrival::Done,
    };
    match input_of(kind, LinkCast::Unicast, octets) {
        Some(input) => Arrival::Up(ToIp::Packet(input)),
        None => Arrival::Done,
    }
}

#[cfg(test)]
extern crate self as fictionet_layer_link;

#[cfg(test)]
mod tests {
    mod instant;
    mod no_hangs;
    mod pulls_end;
    mod suite;
    mod work_counts;
}
