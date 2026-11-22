#![no_std]
//! The link as one layer of Fictionet's fused stack: Ethernet (RFC 894 for
//! IPv4, RFC 2464 for IPv6) with ARP (RFC 826, RFC 1122 section 2.3.2), or
//! a bare IP link whose frames are IP packets.
//!
//! A frame is read where it lies: its header checked and the range of its
//! payload handed up with its type and how it was addressed. ARP is
//! answered here. A packet from IP goes down behind the header for its next
//! hop, once that hop's address is resolved; until then IP's unit waits
//! where it is, and an ARP request goes instead.

use fictionet_core::layer::{Arrival, Header, Layer, Range};
use fictionet_layer_boundary::{Blank, Cast, Frame, Hop, Version};

/// Ethernet's header: two addresses and the type.
pub const HEADER: usize = 14;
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
/// How many neighbours the cache holds.
pub const NEIGHBOURS: usize = 8;
/// How long a learned address is kept, in milliseconds.
pub const KEEP_MS: u64 = 60_000;
/// The least time between two ARP requests for one address (RFC 1122
/// section 2.3.2.1: "no more than one ARP request per second").
pub const RETRY_MS: u64 = 1_000;
/// The most IPv4 addresses the link answers ARP for.
pub const ADDRESSES: usize = 4;

/// What the link carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Medium {
    /// Ethernet frames.
    Ethernet,
    /// IP packets, no link header.
    Ip,
}

/// One neighbour: its IPv4 address, its link address, and until when it
/// is kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Neighbour {
    /// The IPv4 address; zero for an empty place.
    pub address: u32,
    /// Its link address.
    pub link: [u8; 6],
    /// Kept until this time.
    pub until: u64,
}

/// An ARP packet this host owes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owed {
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

/// How many ARP packets are kept owed at once. One more is not sent, as
/// one lost on the way.
pub const OWED_MAX: usize = 2;

/// The link layer.
pub struct Link {
    /// What it carries.
    pub medium: Medium,
    /// This interface's Ethernet address.
    pub address: [u8; 6],
    /// The IPv4 addresses it answers ARP for, first `addresses_len`.
    pub addresses: [u32; ADDRESSES],
    /// How many.
    pub addresses_len: usize,
    /// The neighbour cache.
    pub neighbours: [Neighbour; NEIGHBOURS],
    /// The address last asked for.
    pub asked: u32,
    /// When it was asked for; `u64::MAX` for never.
    pub asked_at: u64,
    /// The ARP packets owed, `owed_len` from `owed_start` round.
    pub owed: [Owed; OWED_MAX],
    /// Where the first owed lies.
    pub owed_start: usize,
    /// How many.
    pub owed_len: usize,
    /// The latest time the link was called at: the time its cache is read
    /// at when asked for a header.
    pub now: u64,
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
const NONE: Neighbour = Neighbour {
    address: 0,
    link: [0; 6],
    until: 0,
};

/// An empty owed place.
const NOTHING_OWED: Owed = Owed {
    operation: 0,
    target_link: [0; 6],
    target: 0,
    sender: 0,
};

impl Link {
    /// A link of `medium` with the Ethernet address `address`.
    #[must_use]
    pub const fn new(medium: Medium, address: [u8; 6]) -> Self {
        Self {
            medium,
            address,
            addresses: [0; ADDRESSES],
            addresses_len: 0,
            neighbours: [NONE; NEIGHBOURS],
            asked: 0,
            asked_at: u64::MAX,
            owed: [NOTHING_OWED; OWED_MAX],
            owed_start: 0,
            owed_len: 0,
            now: 0,
        }
    }

    /// Whether `address` is one of this host's IPv4 addresses.
    #[must_use]
    pub const fn ours(&self, address: u32) -> bool {
        let mut at = 0;
        while at < self.addresses_len {
            if self.addresses[at] == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Where the neighbour `address` is kept, or `NEIGHBOURS` when it is
    /// not.
    #[must_use]
    pub const fn place_of(&self, address: u32) -> usize {
        let mut at = 0;
        while at < NEIGHBOURS {
            let kept = self.neighbours[at].address;
            if kept == address {
                return at;
            }
            at += 1;
        }
        NEIGHBOURS
    }

    /// The place kept the shortest: the one a new neighbour takes.
    #[must_use]
    pub const fn oldest(&self) -> usize {
        let mut best = 0;
        let mut best_until = self.neighbours[0].until;
        let mut at = 1;
        while at < NEIGHBOURS {
            let until = self.neighbours[at].until;
            if until < best_until {
                best = at;
                best_until = until;
            }
            at += 1;
        }
        best
    }

    /// The link address of the neighbour `address` at `now`, if known.
    #[must_use]
    pub const fn lookup(&self, address: u32, now: u64) -> Option<[u8; 6]> {
        if address == 0 {
            return None;
        }
        let at = self.place_of(address);
        if at == NEIGHBOURS {
            return None;
        }
        let n = self.neighbours[at];
        if now < n.until { Some(n.link) } else { None }
    }

    /// Learns or refreshes `address` at `link` (RFC 826's merge): in its
    /// place, or, when `insert`, in the place kept the shortest. Answers
    /// whether it was kept already.
    pub const fn learn(&mut self, address: u32, link: [u8; 6], now: u64, insert: Insert) -> bool {
        let until = now.saturating_add(KEEP_MS);
        let at = self.place_of(address);
        if at < NEIGHBOURS {
            self.neighbours[at].link = link;
            self.neighbours[at].until = until;
            return true;
        }
        if matches!(insert, Insert::Yes) {
            let oldest = self.oldest();
            self.neighbours[oldest] = Neighbour {
                address,
                link,
                until,
            };
        }
        false
    }

    /// Queues an ARP packet, unless the queue is full.
    const fn owe(&mut self, owed: Owed) {
        if self.owed_len < OWED_MAX {
            self.owed[(self.owed_start + self.owed_len) % OWED_MAX] = owed;
            self.owed_len += 1;
        }
    }

    /// An ARP packet (RFC 826, "Packet Reception"): the sender merged into
    /// the cache; when this host is the target, added if new, and a request
    /// answered with a reply.
    pub const fn arp(&mut self, now: u64, p: &[u8]) {
        if p.len() < ARP_LEN {
            return;
        }
        if (be16(p, 0) != 1) | (be16(p, 2) != IPV4) || (p[4] != 6) || (p[5] != 4) {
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
            self.owe(Owed {
                operation: 2,
                target_link: sender_link,
                target: sender,
                sender: target,
            });
        }
    }

    /// The link address an Ethernet frame to `hop` goes to, at `now`.
    #[must_use]
    pub const fn destination(&self, hop: &Hop, now: u64) -> Option<[u8; 6]> {
        match *hop {
            Hop::Broadcast => Some(BROADCAST),
            Hop::Group4(group) => {
                let g = group.to_be_bytes();
                Some([0x01, 0x00, 0x5e, g[1] & 0x7f, g[2], g[3]])
            }
            Hop::Group6(group) => {
                let g = group.to_be_bytes();
                Some([0x33, 0x33, g[12], g[13], g[14], g[15]])
            }
            Hop::V4(address) => self.lookup(address, now),
            // Neighbour discovery is not yet in this layer: an IPv6
            // neighbour is reached through its multicast-mapped group.
            Hop::V6(address) => {
                let g = address.to_be_bytes();
                Some([0x33, 0x33, 0xff, g[13], g[14], g[15]])
            }
        }
    }

    /// Moves the link's clock to `now`, never back.
    pub const fn advance(&mut self, now: u64) {
        if now > self.now {
            self.now = now;
        }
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

/// The `EtherType` for a packet to `hop`.
const fn ether_type(hop: &Hop) -> u16 {
    match hop {
        Hop::V6(_) | Hop::Group6(_) => IPV6,
        _ => IPV4,
    }
}

/// How a frame to `destination` was addressed.
fn cast_of(destination: [u8; 6]) -> Cast {
    if destination == BROADCAST {
        return Cast::Broadcast;
    }
    if destination[0] & 1 == 1 {
        return Cast::Multicast;
    }
    Cast::Unicast
}

/// Writes an Ethernet header into the front of `out`.
fn write_header(out: &mut [u8], destination: [u8; 6], source: [u8; 6], kind: u16) {
    out[0..6].copy_from_slice(&destination);
    out[6..12].copy_from_slice(&source);
    out[12..14].copy_from_slice(&kind.to_be_bytes());
}

impl Layer for Link {
    type Below = Blank;
    type Above = Frame;
    type Request = Hop;
    type Requested = Blank;
    type Refusal = Blank;
    type UpperRefusal = Blank;

    #[inline]
    fn arrive(&mut self, now: u64, _below: &Blank, octets: &[u8]) -> Arrival<Frame, Blank> {
        if matches!(self.medium, Medium::Ip) {
            return arrive_ip(octets);
        }
        self.advance(now);
        if octets.len() < HEADER {
            return Arrival::Done;
        }
        let destination = six(octets, 0);
        let cast = cast_of(destination);
        if matches!(cast, Cast::Unicast) & (destination != self.address) {
            return Arrival::Done;
        }
        let kind = be16(octets, 12);
        let version = if kind == IPV4 {
            Version::V4
        } else if kind == IPV6 {
            Version::V6
        } else {
            if kind == ARP {
                self.arp(now, &octets[HEADER..]);
            }
            return Arrival::Done;
        };
        Arrival::Up(Range {
            start: HEADER,
            end: octets.len(),
            said: Frame { version, cast },
        })
    }

    fn refused(&mut self, _now: u64, _below: &Blank, _octets: &[u8], _why: Blank) {}

    fn held(&self) -> &[u8] {
        &[]
    }

    fn refused_held(&mut self, _now: u64, _why: Blank) {}

    fn release(&mut self) {}

    #[inline]
    fn header(&self, request: &Hop) -> Option<Header<Blank>> {
        if matches!(self.medium, Medium::Ip) {
            return Some(Header {
                len: 0,
                requested: Blank::Empty,
            });
        }
        self.destination(request, self.now).map(|_| Header {
            len: HEADER,
            requested: Blank::Empty,
        })
    }

    fn want(&mut self, now: u64, request: &Hop) {
        let Hop::V4(address) = *request else {
            return;
        };
        let recent = (self.asked_at != u64::MAX) & (now < self.asked_at.saturating_add(RETRY_MS));
        if (self.asked == address) & recent {
            return;
        }
        if self.addresses_len == 0 {
            return;
        }
        self.asked = address;
        self.asked_at = now;
        let sender = self.addresses[0];
        self.owe(Owed {
            operation: 1,
            target_link: [0; 6],
            target: address,
            sender,
        });
    }

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<Blank>> {
        self.advance(now);
        if self.owed_len == 0 {
            return None;
        }
        Some(Header {
            len: HEADER + ARP_LEN,
            requested: Blank::Empty,
        })
    }

    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        if self.owed_len == 0 {
            return;
        }
        let owed = self.owed[self.owed_start];
        self.owed_start = (self.owed_start + 1) % OWED_MAX;
        self.owed_len -= 1;
        let to = if owed.operation == 1 {
            BROADCAST
        } else {
            owed.target_link
        };
        write_header(out, to, self.address, ARP);
        let p = &mut out[HEADER..HEADER + ARP_LEN];
        p[0..2].copy_from_slice(&1u16.to_be_bytes());
        p[2..4].copy_from_slice(&IPV4.to_be_bytes());
        p[4] = 6;
        p[5] = 4;
        p[6..8].copy_from_slice(&owed.operation.to_be_bytes());
        p[8..14].copy_from_slice(&self.address);
        p[14..18].copy_from_slice(&owed.sender.to_be_bytes());
        p[18..24].copy_from_slice(&owed.target_link);
        p[24..28].copy_from_slice(&owed.target.to_be_bytes());
    }

    #[inline]
    fn wrap(&mut self, now: u64, request: &Hop, out: &mut [u8]) {
        if matches!(self.medium, Medium::Ip) {
            return;
        }
        let Some(to) = self.destination(request, now) else {
            return;
        };
        let address = self.address;
        write_header(out, to, address, ether_type(request));
    }

    #[inline]
    fn wake(&self) -> u64 {
        if self.owed_len > 0 { 0 } else { u64::MAX }
    }
}

/// A packet on a bare IP link: its version from its first octet.
const fn arrive_ip(octets: &[u8]) -> Arrival<Frame, Blank> {
    if octets.is_empty() {
        return Arrival::Done;
    }
    let version = match octets[0] >> 4 {
        4 => Version::V4,
        6 => Version::V6,
        _ => return Arrival::Done,
    };
    Arrival::Up(Range {
        start: 0,
        end: octets.len(),
        said: Frame {
            version,
            cast: Cast::Unicast,
        },
    })
}
