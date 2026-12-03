//! The layer's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what its limits need with [`layout`], makes each
//! arena once, and hands them to [`Ip::new`](crate::Ip::new) as
//! [`Arenas`]. The layer allocates nothing after: the interface's addresses
//! (the prefixes its routes read), the reassembly slots and their octets,
//! and the ICMP messages it owes live in the caller's memory for the
//! layer's whole life. A datagram that arrives whole is read where it lies;
//! a fragment's octets are copied once, into its slot, because IP keeps
//! them until the datagram is whole; an ICMP message IP owes is written
//! once, into its place, because IP keeps it until it is sent.

use crate::icmp::{Message, Peer};
use crate::reasm::{DATA_MAX, PAGES_MAX, Slot, arena_bytes, pages_for};
use crate::routes::{ROUTES, Route4, Route6};
use crate::{Cidr4, Cidr6, PathMtu4, Pmtu6};

/// Every arena of the layer, named by one type.
pub trait Memory: Sized {
    /// The interface's IPv4 addresses with their prefixes: a table arena.
    /// The on-link routes are read from it (RFC 1122 section 3.3.1.1).
    type Addresses4: AsRef<[Cidr4]> + AsMut<[Cidr4]>;
    /// The interface's IPv6 addresses with their prefixes: a table arena
    /// (RFC 4861 section 5.2's on-link determination reads it).
    type Addresses6: AsRef<[Cidr6]> + AsMut<[Cidr6]>;
    /// Static IPv4 CIDR routes: a table arena.
    type Routes4: AsRef<[Route4]> + AsMut<[Route4]>;
    /// Static IPv6 CIDR routes: a table arena.
    type Routes6: AsRef<[Route6]> + AsMut<[Route6]>;
    /// The reassembly slots, one datagram each: a table arena.
    type Slots: AsRef<[Slot]> + AsMut<[Slot]>;
    /// The reassembly octets, the assembly area and the pages
    /// ([`arena_bytes`]): a byte arena.
    type Reassembly: AsRef<[u8]> + AsMut<[u8]>;
    /// The ICMP messages owed, as a ring: a table arena of each one's
    /// length and next hop.
    type Messages: AsRef<[Message]> + AsMut<[Message]>;
    /// The octets of the ICMP messages owed, one run per place of
    /// `Messages`: a byte arena.
    type MessageBytes: AsRef<[u8]> + AsMut<[u8]>;
    /// Storage for IPv4 path MTU estimates.
    type PathMtu4: AsRef<[PathMtu4]> + AsMut<[PathMtu4]>;
    /// Storage for IPv6 path MTU estimates.
    type PathMtu6: AsRef<[Pmtu6]> + AsMut<[Pmtu6]>;
    /// IPv4 dynamic multicast memberships.
    type Groups4: AsRef<[u32]> + AsMut<[u32]>;
    /// IPv6 dynamic multicast memberships.
    type Groups6: AsRef<[u128]> + AsMut<[u128]>;
    /// The hosts ICMP messages went to lately, each with its own limit
    /// (Linux `inet_peer` with `icmp_ratelimit`): a table arena.
    type Peers: AsRef<[Peer]> + AsMut<[Peer]>;
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// How many IPv4 addresses the interface holds.
    pub addresses4: usize,
    /// How many IPv6 addresses the interface holds.
    pub addresses6: usize,
    /// How many static IPv4 routes the interface holds.
    pub routes4: usize,
    /// How many static IPv6 routes the interface holds.
    pub routes6: usize,
    /// Places for learned IPv4 and IPv6 path MTUs.
    pub path_mtu_entries: (usize, usize),
    /// Dynamic multicast membership places for IPv4 and IPv6.
    pub multicast_groups: (usize, usize),
    /// How many datagrams are reassembled at once, at most.
    pub slots: usize,
    /// How many pages of [`PAGE`](crate::PAGE) data octets reassembly holds at once:
    /// the bound on the memory its fragments hold (Linux
    /// `ipfrag_high_thresh`).
    pub pages: usize,
    /// The most data octets of a datagram reassembled: at least 576 less
    /// its header for IPv4 (RFC 1122 section 3.3.2), 1500 for IPv6 (RFC
    /// 8200 section 5), at most [`DATA_MAX`].
    pub data_max: usize,
    /// How many ICMP messages are kept owed at once. One more is not sent,
    /// as an ICMP message lost on the way (RFC 1122 section 3.2.2 lets a
    /// host limit the errors it sends; an echo reply lost is a lost reply).
    pub messages: usize,
    /// The longest ICMP message kept, its IP header included: the link's
    /// MTU. A message longer is not sent.
    pub message_bytes: usize,
    /// How many hosts the per-destination ICMP limit tracks at once. A host
    /// whose limit has refilled frees its place; when no place is free, no
    /// limited message goes to a new host.
    pub peers: usize,
}

impl Limits {
    /// Four addresses and eight static routes of each family, pages for
    /// four datagrams of `data_max` data octets in reassembly and a slot
    /// for each page, [`QUEUE`](crate::QUEUE) ICMP messages of up to `mtu`
    /// octets owed, and [`PEERS`](crate::PEERS) hosts the ICMP limit
    /// tracks.
    #[must_use]
    pub const fn new(mtu: usize, data_max: usize) -> Self {
        Self {
            addresses4: crate::ADDRESSES,
            addresses6: crate::ADDRESSES,
            routes4: ROUTES,
            routes6: ROUTES,
            path_mtu_entries: (crate::PMTU4_SLOTS, crate::PMTU6_SLOTS),
            multicast_groups: (crate::GROUPS, crate::GROUPS),
            slots: pages_for(data_max),
            pages: pages_for(data_max),
            data_max,
            messages: crate::icmp::QUEUE,
            message_bytes: mtu,
            peers: crate::icmp::PEERS,
        }
    }
}

/// What the limits need: one count per arena, places for a table arena,
/// octets for a byte arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Places for IPv4 addresses.
    pub addresses4: usize,
    /// Places for IPv6 addresses.
    pub addresses6: usize,
    /// Places for static IPv4 routes.
    pub routes4: usize,
    /// Places for static IPv6 routes.
    pub routes6: usize,
    /// Places for learned IPv4 and IPv6 path MTUs.
    pub path_mtu_entries: (usize, usize),
    /// Places for IPv4 and IPv6 multicast memberships.
    pub multicast_groups: (usize, usize),
    /// Reassembly slots.
    pub slots: usize,
    /// Reassembly pages.
    pub pages: usize,
    /// The most data octets of a datagram reassembled, no more than
    /// [`DATA_MAX`].
    pub data_max: usize,
    /// Octets of the reassembly arena: [`arena_bytes`] of `data_max` and
    /// `pages`.
    pub reassembly_bytes: usize,
    /// Places for ICMP messages owed.
    pub messages: usize,
    /// Octets of each ICMP message's place.
    pub message_bytes: usize,
    /// Octets of the ICMP messages' arena: `message_bytes` for each place.
    pub messages_bytes: usize,
    /// Places for the hosts the per-destination ICMP limit tracks.
    pub peers: usize,
}

/// What `limits` need. The data of a slot is no more than [`DATA_MAX`].
#[must_use]
pub const fn layout(limits: &Limits) -> Layout {
    let capped = if limits.data_max > DATA_MAX {
        DATA_MAX
    } else {
        limits.data_max
    };
    // Every fragment but the last carries a multiple of eight octets (RFC
    // 791 section 3.2); the datagram need not.
    let data_max = capped;
    // A page is named by a `u16` below `NO_PAGE`: more than `PAGES_MAX`
    // could not be told apart.
    let pages = if limits.pages > PAGES_MAX {
        PAGES_MAX
    } else {
        limits.pages
    };
    // Not `saturating_mul`: Aeneas has no model of it.
    let messages_bytes =
        if (limits.message_bytes != 0) && (limits.messages > usize::MAX / limits.message_bytes) {
            usize::MAX
        } else {
            limits.messages * limits.message_bytes
        };
    Layout {
        addresses4: limits.addresses4,
        addresses6: limits.addresses6,
        routes4: limits.routes4,
        routes6: limits.routes6,
        path_mtu_entries: limits.path_mtu_entries,
        multicast_groups: limits.multicast_groups,
        slots: limits.slots,
        pages,
        data_max,
        reassembly_bytes: arena_bytes(data_max, pages),
        messages: limits.messages,
        message_bytes: limits.message_bytes,
        messages_bytes,
        peers: limits.peers,
    }
}

/// One value of each arena of `M`, handed to the layer once, when it is
/// made. What the places hold is not read: the layer empties each table.
pub struct Arenas<M: Memory> {
    /// The IPv4 addresses.
    pub addresses4: M::Addresses4,
    /// The IPv6 addresses.
    pub addresses6: M::Addresses6,
    /// The static IPv4 routes.
    pub routes4: M::Routes4,
    /// The static IPv6 routes.
    pub routes6: M::Routes6,
    /// The reassembly slots.
    pub slots: M::Slots,
    /// The reassembly octets.
    pub reassembly: M::Reassembly,
    /// The ICMP messages owed.
    pub messages: M::Messages,
    /// Their octets.
    pub message_bytes: M::MessageBytes,
    /// The IPv4 path MTU cache.
    pub path_mtu4: M::PathMtu4,
    /// The IPv6 path MTU cache.
    pub path_mtu6: M::PathMtu6,
    /// The IPv4 membership table.
    pub groups4: M::Groups4,
    /// The IPv6 membership table.
    pub groups6: M::Groups6,
    /// The per-destination ICMP limits.
    pub peers: M::Peers,
}

impl<M: Memory> Arenas<M> {
    /// Whether every arena has at least the places and octets `layout`
    /// says.
    #[must_use]
    pub fn fit(&self, layout: &Layout) -> bool {
        if self.path_mtu4.as_ref().len() < layout.path_mtu_entries.0
            || self.path_mtu6.as_ref().len() < layout.path_mtu_entries.1
            || self.groups4.as_ref().len() < layout.multicast_groups.0
            || self.groups6.as_ref().len() < layout.multicast_groups.1
        {
            return false;
        }
        if self.addresses4.as_ref().len() < layout.addresses4 {
            return false;
        }
        if self.addresses6.as_ref().len() < layout.addresses6 {
            return false;
        }
        if self.routes4.as_ref().len() < layout.routes4 {
            return false;
        }
        if self.routes6.as_ref().len() < layout.routes6 {
            return false;
        }
        if self.slots.as_ref().len() < layout.slots {
            return false;
        }
        if self.reassembly.as_ref().len() < layout.reassembly_bytes {
            return false;
        }
        if self.messages.as_ref().len() < layout.messages {
            return false;
        }
        if self.peers.as_ref().len() < layout.peers {
            return false;
        }
        self.message_bytes.as_ref().len() >= layout.messages_bytes
    }
}
