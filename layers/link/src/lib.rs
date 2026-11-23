#![no_std]
//! The link as one layer of Fictionet's fused stack: Ethernet (RFC 894 for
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

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Holds, Layer, Pulled, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::{Device, Wire};
use fictionet_interface_packets::{Frame, IpInput, LinkCast, Taken};

pub use memory::{Arenas, Arrays, Config, Layout, Memory, layout};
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
/// The longest IP datagram an Ethernet frame carries (RFC 894: "the
/// maximum length of an IP datagram sent over an Ethernet is 1500
/// octets").
pub const MTU: u32 = 1500;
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
/// How many IPv4 neighbours the ARP cache holds by default
/// (`Config::neighbours`).
pub const NEIGHBOURS: usize = 8;
/// How long a learned IPv4 address is kept by default, in milliseconds:
/// the timeout that flushes out-of-date entries, "on the order of a
/// minute" (RFC 1122 section 2.3.2.1). [`Link::keep_ms`] sets it.
pub const KEEP_MS: u64 = 60_000;
/// The least time between two ARP requests for one address (RFC 1122
/// section 2.3.2.1: "The recommended maximum rate is 1 per second per
/// destination").
pub const RETRY_MS: u64 = 1_000;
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

/// One IPv4 neighbour: its address, its link address and until when that
/// is kept, and when it was last asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Neighbour {
    /// The IPv4 address; zero for an empty place.
    pub address: u32,
    /// Its link address, while `until` is ahead.
    pub link: [u8; 6],
    /// The link address is kept until this time; zero while unresolved.
    pub until: u64,
    /// When an ARP request last went for it; `u64::MAX` for never.
    pub asked_at: u64,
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

/// The link layer, its tables in the arenas `M` names.
pub struct Link<M: Memory> {
    /// What it carries.
    pub medium: Medium,
    /// This interface's Ethernet address.
    pub address: [u8; 6],
    /// The IPv4 addresses it answers ARP for, first `addresses_len`.
    pub addresses: M::Addresses,
    /// How many.
    pub addresses_len: usize,
    /// The ARP cache.
    pub neighbours: M::Neighbours,
    /// How long a learned IPv4 address is kept, in milliseconds.
    pub keep_ms: u64,
    /// IPv6 Neighbor Discovery.
    pub nd: Nd<M>,
    /// The frames owed, `owed_len` from `owed_start` round.
    pub owed: M::Owed,
    /// Where the first owed lies.
    pub owed_start: usize,
    /// How many.
    pub owed_len: usize,
    /// The latest time the link was called at: the time its caches are
    /// read at when asked for a header.
    pub now: u64,
    /// The earliest time a timer of the link runs out; `u64::MAX` for
    /// none.
    pub due: u64,
}

/// Big-endian 16 bits at `at`.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((b[at] as u16) << 8) | (b[at + 1] as u16)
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
    address: 0,
    link: [0; 6],
    until: 0,
    asked_at: u64::MAX,
};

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

impl<M: Memory> Link<M> {
    /// A link for `config` of `medium` with the Ethernet address
    /// `address`, its random draws (Neighbor Discovery's delays and
    /// `ReachableTime`) from `seed`, on the arenas `arenas`, every place of
    /// which it empties; `None` when an arena is smaller than
    /// `layout(config)` says.
    #[must_use]
    pub fn new(
        config: &Config,
        arenas: Arenas<M>,
        medium: Medium,
        address: [u8; 6],
        seed: u64,
    ) -> Option<Self> {
        if !arenas.fit(&layout(config)) {
            return None;
        }
        let Arenas {
            addresses,
            neighbours,
            own,
            neighbours6,
            routers6,
            owed,
        } = arenas;
        let mut link = Self {
            medium,
            address,
            addresses,
            addresses_len: 0,
            neighbours,
            keep_ms: KEEP_MS,
            nd: Nd::new(seed, own, neighbours6, routers6),
            owed,
            owed_start: 0,
            owed_len: 0,
            now: 0,
            due: u64::MAX,
        };
        link.neighbours.as_mut().fill(NO_NEIGHBOUR);
        Some(link)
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

    /// The places of the ARP cache.
    #[must_use]
    pub fn neighbours_len(&self) -> usize {
        self.neighbours.as_ref().len()
    }

    /// Where the neighbour `address` is kept, or `neighbours_len()` when
    /// it is not. Zero, the mark of an empty place, is never kept.
    #[must_use]
    pub fn place_of(&self, address: u32) -> usize {
        let neighbours = self.neighbours.as_ref();
        if address == 0 {
            return neighbours.len();
        }
        let mut at = 0;
        while at < neighbours.len() {
            let kept = neighbours[at].address;
            if kept == address {
                return at;
            }
            at += 1;
        }
        neighbours.len()
    }

    /// The place a new neighbour takes: an empty one, else the one kept
    /// the shortest. The cache has at least one place (`layout`).
    #[must_use]
    pub fn oldest(&self) -> usize {
        let empty = self.place_of_empty();
        let neighbours = self.neighbours.as_ref();
        if empty < neighbours.len() {
            return empty;
        }
        let mut best = 0;
        let mut best_until = neighbours[0].until;
        let mut at = 1;
        while at < neighbours.len() {
            let until = neighbours[at].until;
            if until < best_until {
                best = at;
                best_until = until;
            }
            at += 1;
        }
        best
    }

    /// The first empty place, or `neighbours_len()`.
    #[must_use]
    pub fn place_of_empty(&self) -> usize {
        let neighbours = self.neighbours.as_ref();
        let mut at = 0;
        while at < neighbours.len() {
            if neighbours[at].address == 0 {
                return at;
            }
            at += 1;
        }
        neighbours.len()
    }

    /// The link address of the neighbour `address` at `now`, if known:
    /// an entry past its time is out of date and not used (RFC 1122
    /// section 2.3.2.1).
    #[must_use]
    pub fn lookup(&self, address: u32, now: u64) -> Option<[u8; 6]> {
        let at = self.place_of(address);
        let neighbours = self.neighbours.as_ref();
        if at == neighbours.len() {
            return None;
        }
        let n = neighbours[at];
        if now < n.until { Some(n.link) } else { None }
    }

    /// Learns or refreshes `address` at `link` (RFC 826's merge): in its
    /// place, or, when `insert`, in the place kept the shortest. Answers
    /// whether it was kept already. The sender zero (an ARP probe, RFC
    /// 5227) names no neighbour and is not kept.
    pub fn learn(&mut self, address: u32, link: [u8; 6], now: u64, insert: Insert) -> bool {
        if address == 0 {
            return false;
        }
        let until = now.saturating_add(self.keep_ms);
        let at = self.place_of(address);
        if at < self.neighbours_len() {
            let n = &mut self.neighbours.as_mut()[at];
            n.link = link;
            n.until = until;
            n.asked_at = u64::MAX;
            return true;
        }
        if matches!(insert, Insert::Yes) {
            let oldest = self.oldest();
            self.neighbours.as_mut()[oldest] = Neighbour {
                address,
                link,
                until,
                asked_at: u64::MAX,
            };
        }
        false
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

    /// An ARP packet (RFC 826, "Packet Reception"): the sender merged into
    /// the cache; when this host is the target, added if new, and a request
    /// answered with a reply to the sender's hardware address. Out of
    /// line, so the frame `arrive` reads for IP stays a few instructions.
    #[cold]
    #[inline(never)]
    pub fn arp(&mut self, now: u64, p: &[u8]) {
        if p.len() < ARP_LEN {
            return;
        }
        if (be16(p, 0) != 1) | (be16(p, 2) != IPV4) | (p[4] != 6) | (p[5] != 4) {
            return;
        }
        let sender_link = six(p, 8);
        let sender = be32(p, 14);
        let target = be32(p, 24);
        let merged = self.learn(sender, sender_link, now, Insert::No);
        if !self.ours(target) {
            return;
        }
        if !merged {
            let _ = self.learn(sender, sender_link, now, Insert::Yes);
        }
        if be16(p, 6) == 1 {
            let _ = self.owe(Owed::Arp(ArpOut {
                operation: 2,
                target_link: sender_link,
                target: sender,
                sender: target,
            }));
        }
    }

    /// Resolves the IPv4 neighbour `address` (RFC 826, "Packet
    /// Generation"): an ARP request, broadcast, unless one went for the
    /// same address within the last second (RFC 1122 section 2.3.2.1). The
    /// unit that waits for it stays in the layer above, so the latest
    /// packet for the address is kept (RFC 1122 section 2.3.2.2).
    #[cold]
    #[inline(never)]
    pub fn resolve4(&mut self, now: u64, address: u32) {
        if self.addresses_len == 0 {
            return;
        }
        if self.lookup(address, now).is_some() {
            return;
        }
        let mut at = self.place_of(address);
        if at < self.neighbours_len() {
            let asked = self.neighbours.as_ref()[at].asked_at;
            if (asked != u64::MAX) & (now.saturating_sub(asked) < RETRY_MS) {
                return;
            }
        } else {
            if address == 0 {
                return;
            }
            at = self.oldest();
            let mut fresh = NO_NEIGHBOUR;
            fresh.address = address;
            self.neighbours.as_mut()[at] = fresh;
        }
        let sender = self.addresses.as_ref()[0];
        if self.owe(Owed::Arp(ArpOut {
            operation: 1,
            target_link: [0; 6],
            target: address,
            sender,
        })) {
            self.neighbours.as_mut()[at].asked_at = now;
        }
    }

    /// The link address an Ethernet frame to the next hop `hop` goes to, at
    /// the link's time: the broadcast address for the limited broadcast,
    /// the group's address for a group (RFC 1112 6.4, RFC 2464 7), the
    /// resolved address of a neighbour (RFC 826, RFC 4861 7.2).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "asked for every frame sent, twice: part of the fused pass, not a call"
    )]
    #[inline(always)]
    pub fn destination(&self, hop: &Address) -> Option<[u8; 6]> {
        match *hop {
            Address::V4(a) => {
                if (a[0] == 255) & (a[1] == 255) & (a[2] == 255) & (a[3] == 255) {
                    return Some(BROADCAST);
                }
                if a[0] >> 4 == 14 {
                    return Some([0x01, 0x00, 0x5e, a[1] & 0x7f, a[2], a[3]]);
                }
                self.lookup(u32::from_be_bytes(a), self.now)
            }
            Address::V6(a) => {
                if a[0] == 0xff {
                    return Some([0x33, 0x33, a[12], a[13], a[14], a[15]]);
                }
                self.nd.resolved(u128::from_be_bytes(a))
            }
        }
    }

    /// Moves the link's clock to `now`, never back.
    pub const fn advance(&mut self, now: u64) {
        if now > self.now {
            self.now = now;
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
        let hop = request.next_hop;
        if let Address::V6(a) = hop {
            self.sending6(now, u128::from_be_bytes(a));
        }
        let address = self.address;
        write_header(out, to, address, ether_type(&hop));
    }

    /// Writes the ARP packet `arp` in its frame into `out`, padded with
    /// zero octets to the minimum frame (RFC 894, RFC 826).
    #[cold]
    #[inline(never)]
    fn write_arp(&self, arp: &ArpOut, out: &mut [u8]) {
        let to = if arp.operation == 1 {
            BROADCAST
        } else {
            arp.target_link
        };
        write_header(out, to, self.address, ARP);
        let p = &mut out[HEADER..HEADER + ARP_LEN];
        p[0..2].copy_from_slice(&1u16.to_be_bytes());
        p[2..4].copy_from_slice(&IPV4.to_be_bytes());
        p[4] = 6;
        p[5] = 4;
        p[6..8].copy_from_slice(&arp.operation.to_be_bytes());
        p[8..14].copy_from_slice(&self.address);
        p[14..18].copy_from_slice(&arp.sender.to_be_bytes());
        p[18..24].copy_from_slice(&arp.target_link);
        p[24..28].copy_from_slice(&arp.target.to_be_bytes());
        out[HEADER + ARP_LEN..].fill(0);
    }
}

/// Whether `learn` may take a place for a new neighbour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Insert {
    /// Only refresh one it has.
    No,
    /// Take a place.
    Yes,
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

/// Writes an Ethernet header into the front of `out`.
fn write_header(out: &mut [u8], destination: [u8; 6], source: [u8; 6], kind: u16) {
    out[0..6].copy_from_slice(&destination);
    out[6..12].copy_from_slice(&source);
    out[12..14].copy_from_slice(&kind.to_be_bytes());
}

impl<'a, M: Memory> Takes<'a> for Link<M> {
    type Below = Wire<&'a [u8]>;
    type Above = IpInput<&'a [u8]>;
    type Refusal = Device;
    type UpperRefusal = Taken;

    #[inline]
    fn arrive(&mut self, now: u64, below: Wire<&'a [u8]>) -> Arrival<IpInput<&'a [u8]>, Device> {
        let octets = below.bytes;
        if matches!(self.medium, Medium::Ip) {
            return arrive_ip(octets);
        }
        self.advance(now);
        if octets.len() < HEADER {
            return Arrival::Done;
        }
        let destination = six(octets, 0);
        let cast = cast_of(destination);
        if matches!(cast, LinkCast::Unicast) & (destination != self.address) {
            return Arrival::Done;
        }
        let kind = be16(octets, 12);
        let data = &octets[HEADER..];
        let Some(input) = input_of(kind, cast, data) else {
            if kind == ARP {
                self.arp(now, data);
            }
            return Arrival::Done;
        };
        let taken = if kind == IPV6 {
            self.discovery(now, data)
        } else {
            false
        };
        if taken {
            return Arrival::Done;
        }
        Arrival::Up(input)
    }

    fn refused(&mut self, _now: u64, _why: Taken) {}

    fn held(&'a self) -> Option<IpInput<&'a [u8]>> {
        None
    }

    fn held_refused(&self, _why: Taken) {}

    /// The link owes IP no record with no frame.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: it answers nothing and must cost nothing"
    )]
    #[inline(always)]
    fn pull(&mut self, _now: u64) -> Pulled<IpInput<&'a [u8]>> {
        Pulled::Nothing
    }
}

impl<M: Memory> Layer for Link<M> {
    type Request = Frame<u32>;
    type Requested = Device;
    type Unsendable = SendRefusal;

    /// The Ethernet header for IP's datagram to its next hop: now, once the
    /// hop's address is resolved; later, while it is being resolved; never
    /// for a datagram over 1500 octets (RFC 894), or to an IPv4 hop ARP
    /// cannot resolve because the interface has no IPv4 address to ask
    /// from (RFC 826: a request carries the sender's protocol address).
    #[inline]
    fn header(&self, request: &Frame<u32>) -> Sending<Device, SendRefusal> {
        if matches!(self.medium, Medium::Ip) {
            return Sending::Now(Header {
                len: 0,
                requested: Device,
                least: 0,
            });
        }
        if request.bytes > MTU {
            return Sending::Never(SendRefusal::TooLarge);
        }
        if self.destination(&request.next_hop).is_some() {
            return Sending::Now(Header {
                len: HEADER,
                requested: Device,
                least: MIN_FRAME,
            });
        }
        if matches!(request.next_hop, Address::V4(_)) & (self.addresses_len == 0) {
            return Sending::Never(SendRefusal::LocalNetwork);
        }
        Sending::Later
    }

    #[cold]
    #[inline(never)]
    fn want(&mut self, now: u64, request: &Frame<u32>) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        self.advance(now);
        match request.next_hop {
            Address::V4(a) => self.resolve4(now, u32::from_be_bytes(a)),
            Address::V6(a) => self.resolve6(now, u128::from_be_bytes(a)),
        }
    }

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Device>> {
        self.advance(now);
        if now >= self.due {
            self.timers(now);
        }
        if self.owed_len == 0 {
            return None;
        }
        Some(Header {
            len: Self::owed_len_of(&self.owed.as_ref()[self.owed_start]),
            requested: Device,
            least: 0,
        })
    }

    #[cold]
    #[inline(never)]
    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        if self.owed_len == 0 {
            return;
        }
        let places = self.owed.as_ref();
        let owed = places[self.owed_start];
        self.owed_start = after(self.owed_start, places.len());
        self.owed_len -= 1;
        match owed {
            Owed::Arp(arp) => self.write_arp(&arp, out),
            Owed::Nd(message) => {
                write_header(out, message.to, self.address, IPV6);
                ndwire::write(&message, self.address, &mut out[HEADER..]);
            }
        }
    }

    /// The link is the lowest layer: no layer below refuses its frames.
    fn unsent(&mut self, _now: u64, _why: SendRefusal) {}

    #[allow(
        clippy::inline_always,
        reason = "the header of every frame sent: part of the fused pass, not a call"
    )]
    #[inline(always)]
    fn wrap(&mut self, now: u64, request: &Frame<u32>, out: &mut [u8]) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        let Some(to) = self.destination(&request.next_hop) else {
            return;
        };
        self.wrap_resolved(now, request, to, out);
    }

    #[inline]
    fn wake(&self) -> u64 {
        if self.owed_len > 0 { 0 } else { self.due }
    }
}

impl<M: Memory> Holds for Link<M> {
    /// The link holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

/// A packet on a bare IP link: IP's input by the version in its first
/// octet, addressed to this host alone.
const fn arrive_ip(octets: &[u8]) -> Arrival<IpInput<&[u8]>, Device> {
    if octets.is_empty() {
        return Arrival::Done;
    }
    let kind = match octets[0] >> 4 {
        4 => IPV4,
        6 => IPV6,
        _ => return Arrival::Done,
    };
    match input_of(kind, LinkCast::Unicast, octets) {
        Some(input) => Arrival::Up(input),
        None => Arrival::Done,
    }
}
