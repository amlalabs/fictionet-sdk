//! What the link keeps, one row of the caller's memory each (RFC 826's
//! translation table; RFC 4861 5.1's Neighbor Cache, Destination Cache,
//! Prefix List and Default Router List; RFC 4862 5.4's addresses), and the
//! packets and frames it holds on their way through.

use fictionet_core::pool::Id;
use fictionet_core::{Down, Up};
use fictionet_interface_frames::Frame;

use crate::ToIp;
use crate::setup::Mac;

/// One row of the caller's memory: a table entry, a waiting packet, or an
/// item on its way out. Make the memory with [`Row::slot`].
pub struct Row<P> {
    /// The next row of the row's hash bucket, when the row is keyed, or of
    /// its queue, when it is queued.
    pub(crate) chain: Option<Id>,
    /// When the row's timer fires, if it is armed.
    pub(crate) timer: Option<Armed>,
    pub(crate) body: Body<P>,
}

impl<P> Row<P> {
    /// A row with nothing in it, for the caller's memory.
    #[must_use]
    pub const fn slot() -> fictionet_core::pool::Slot<Self> {
        fictionet_core::pool::Slot::empty()
    }
}

/// A row's armed timer: its moment, and the number of the arming that set
/// it, which tells this arming's heap entry from earlier ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armed {
    pub(crate) due: u64,
    pub(crate) stamp: u64,
}

/// What a row holds.
pub enum Body<P> {
    /// An IPv6 neighbor (RFC 4861 5.1).
    Neighbor(Neighbor),
    /// An IPv4 translation (RFC 826).
    Arp(Arp),
    /// One of the station's own IPv4 addresses (RFC 826: "ar$spa ... the
    /// protocol address of itself").
    Own4(u32),
    /// A Destination Cache entry (RFC 4861 5.1).
    Destination(Destination),
    /// One of the interface's IPv6 addresses (RFC 4862 5.4).
    Address(Local),
    /// A Default Router List entry (RFC 4861 5.1).
    Router(Router),
    /// A Prefix List entry (RFC 4861 5.1).
    Prefix(Prefix),
    /// A multicast group IP asked the link to deliver (RFC 1112 7.3).
    Member(fictionet_core::net::Address),
    /// An Ethernet group address delivered, and how many of IP's groups map
    /// to it (RFC 1112 6.4; RFC 2464 section 7).
    Group(Mac, u32),
    /// A packet waiting for its next hop's address (RFC 1122 2.3.2.2; RFC
    /// 4861 7.2.2), in its neighbor's queue.
    Waiting(P),
    /// An answer for an anycast target, held for its delay (RFC 4861
    /// 7.2.7): an IPv6 packet.
    Delayed(P),
    /// A frame for the wire.
    Down(Down<Frame<P>>),
    /// An item for IP.
    Up(Up<ToIp<P>>),
}

/// A first-in, first-out list of rows, linked through their `chain`.
#[derive(Clone, Copy, Debug)]
pub struct Queue {
    pub(crate) head: Option<Id>,
    pub(crate) tail: Option<Id>,
    pub(crate) len: u16,
}

impl Queue {
    pub const EMPTY: Self = Self {
        head: None,
        tail: None,
        len: 0,
    };
}

/// The packets waiting for one address, oldest first, linked through their
/// rows' `chain`. At most `queue_packets_max`, so reaching the tail is a
/// short walk.
#[derive(Clone, Copy, Debug)]
pub struct Waiting {
    pub(crate) head: Option<Id>,
    pub(crate) len: u16,
}

impl Waiting {
    pub const EMPTY: Self = Self { head: None, len: 0 };
}

/// The reachability state of a Neighbor Cache entry (RFC 4861 7.3.2), and
/// `Gone`: the entry was deleted, and its row stays only until a new
/// solicitation to the neighbor may be sent (RFC 4861 7.2.2: "MUST NOT send
/// Neighbor Solicitations to the same neighbor more frequently than once
/// every `RetransTimer` milliseconds").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nud {
    Incomplete,
    Reachable,
    Stale,
    Delay,
    Probe,
    Gone,
}

/// A Neighbor Cache entry (RFC 4861 5.1).
#[derive(Clone, Copy, Debug)]
pub struct Neighbor {
    pub(crate) address: u128,
    /// The link-layer address, meaningful unless INCOMPLETE or gone.
    pub(crate) mac: Mac,
    pub(crate) state: Nud,
    /// `IsRouter`.
    pub(crate) router: bool,
    /// Solicitations sent in this INCOMPLETE or PROBE period.
    pub(crate) probes: u8,
    /// When DELAY ends, or the next solicitation is due.
    pub(crate) due: u64,
    /// When this host last sent through the entry, or learned it.
    pub(crate) used: u64,
    /// When reachability was last confirmed.
    pub(crate) confirmed: u64,
    /// The first moment another solicitation may go to the neighbor: one
    /// `RetransTimer` after the last.
    pub(crate) quiet_until: u64,
    /// The packets waiting for the address.
    pub(crate) queue: Waiting,
}

/// The state of an ARP entry: a translation, a resolution in progress, or
/// `Gone`, kept only until the next request for the address may be sent
/// (RFC 1122 2.3.2.1: "MUST also provide a mechanism to prevent ARP
/// flooding").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolution {
    Resolved,
    Resolving,
    Gone,
}

/// An entry of RFC 826's table, for IPv4 over Ethernet.
#[derive(Clone, Copy, Debug)]
pub struct Arp {
    pub(crate) address: u32,
    pub(crate) mac: Mac,
    pub(crate) state: Resolution,
    /// When the translation times out.
    pub(crate) expires: u64,
    /// Unanswered polls (`ArpAging::Poll`).
    pub(crate) polls: u8,
    /// The first moment another request for the address may be sent.
    pub(crate) quiet_until: u64,
    /// When the entry was last learned or used.
    pub(crate) used: u64,
    /// The packets waiting for the address.
    pub(crate) queue: Waiting,
}

/// A Destination Cache entry: the next hop last used for a destination.
#[derive(Clone, Copy, Debug)]
pub struct Destination {
    pub(crate) address: u128,
    pub(crate) hop: u128,
    pub(crate) used: u64,
}

/// An address's state under RFC 4862 (sections 2 and 5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Tentative,
    Preferred,
    Deprecated,
}

/// Where an address came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// IP installed it.
    Installed,
    /// The link formed it (RFC 4862 5.3, 5.5.3).
    Formed,
}

/// One of the interface's IPv6 addresses (RFC 4862 5.4, 5.5.3).
#[derive(Clone, Copy, Debug)]
pub struct Local {
    pub(crate) address: u128,
    pub(crate) status: Status,
    pub(crate) anycast: bool,
    pub(crate) origin: Origin,
    pub(crate) prefix_length: u8,
    /// The end of the valid lifetime; `None` is infinite.
    pub(crate) valid_until: Option<u64>,
    /// The end of the preferred lifetime; `None` is infinite.
    pub(crate) preferred_until: Option<u64>,
    /// DAD solicitations sent, and those received from others.
    pub(crate) dad_sent: u8,
    pub(crate) dad_heard: u8,
    /// When the next DAD step is due.
    pub(crate) dad_due: u64,
    /// The next address of the interface's list.
    pub(crate) next: Option<Id>,
}

/// A Default Router List entry (RFC 4861 6.3.4).
#[derive(Clone, Copy, Debug)]
pub struct Router {
    pub(crate) address: u128,
    pub(crate) expires: u64,
    pub(crate) next: Option<Id>,
}

/// A Prefix List entry (RFC 4861 6.3.4).
#[derive(Clone, Copy, Debug)]
pub struct Prefix {
    pub(crate) address: u128,
    pub(crate) length: u8,
    /// `None` is infinite.
    pub(crate) expires: Option<u64>,
    pub(crate) next: Option<Id>,
}
