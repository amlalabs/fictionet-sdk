//! The layer's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what its limits need with [`layout`], makes each
//! arena once, and hands them to [`Ip::new`](crate::Ip::new) as
//! [`Arenas`]. The interface's addresses (the prefixes its routes read), the
//! reassembly slots and their octets, and the ICMP messages it owes live in
//! the caller's memory for the layer's whole life. The layer asks for more
//! only for the octets of those messages, and only from memory that may grow
//! ([`Memory::more_message_bytes`]). A datagram that arrives whole is read
//! where it lies; a fragment's octets are copied once, into its slot,
//! because IP keeps them until the datagram is whole; an ICMP message IP owes
//! is written once, into its place, because IP keeps it until it is sent.

use core::alloc::Allocator;
use core::marker::PhantomData;

use fictionet_block::{Block, Boxed};
use fictionet_core::sat_mul_usize;

use crate::icmp::Message;
use crate::reasm::{DATA_MAX, HEAD, SLOTS, Slot, slot_bytes};
use crate::routes::{ROUTES, Route4, Route6};
use crate::v4::ERROR_MAX;
use crate::v6::MTU_MIN;
use crate::{
    ADDRESSES, Cidr4, Cidr6, NO_CIDR4, NO_CIDR6, PMTU4_SLOTS, PMTU6_SLOTS, PathMtu4, Pmtu6,
};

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
    /// The reassembly octets, [`slot_bytes`] for each slot and for one packet
    /// that stays inside the host: a byte arena.
    type Reassembly: AsRef<[u8]> + AsMut<[u8]>;
    /// The ICMP messages owed, as a ring: a table arena of each one's
    /// length and next hop.
    type Messages: AsRef<[Message]> + AsMut<[Message]>;
    /// The octets of the ICMP messages owed, one behind the other: a byte
    /// arena.
    type MessageBytes: AsRef<[u8]> + AsMut<[u8]>;
    /// Storage for learned IPv4 path MTU estimates.
    type PathMtu4: AsRef<[PathMtu4]> + AsMut<[PathMtu4]>;
    /// Storage for learned IPv6 path MTU estimates.
    type PathMtu6: AsRef<[Pmtu6]> + AsMut<[Pmtu6]>;

    /// Whether the octets of the ICMP messages may be few at first and become
    /// more ([`more_message_bytes`](Self::more_message_bytes)). If not, all of
    /// them are there from the start.
    const MESSAGE_BYTES_GROW: bool = false;

    /// Makes `bytes` at least `len` octets long, or leaves them as they are when
    /// there is no memory for it. The octets that were there stay. By default
    /// there is none.
    ///
    /// What is proved of IP rests on this. If you write it for memory of your
    /// own, it is yours to keep when `len` is more than there are: the call
    /// returns and does not panic, and after it there are `len` octets or more,
    /// those that were there first and unchanged, or `bytes` reads as before.
    fn more_message_bytes(_bytes: &mut Self::MessageBytes, _len: usize) {}
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Limits {
    /// How many IPv4 addresses the interface holds.
    pub addresses4: usize,
    /// How many IPv6 addresses the interface holds.
    pub addresses6: usize,
    /// How many static IPv4 routes the interface holds.
    pub routes4: usize,
    /// How many static IPv6 routes the interface holds.
    pub routes6: usize,
    /// Places for learned IPv4 and IPv6 path MTUs, in that order.
    pub path_mtu_entries: (usize, usize),
    /// How many datagrams are reassembled at once.
    pub slots: usize,
    /// The most data octets of a datagram reassembled: at least 576 less
    /// its header for IPv4 (RFC 1122 section 3.3.2), 1500 for IPv6 (RFC
    /// 8200 section 5), at most 65,536.
    pub data_max: usize,
    /// Places for ICMP messages owed, more than `slots`. Replies, and errors
    /// about packets, take all but `slots` of them. One more is not sent, as
    /// an ICMP message lost on the way (RFC 1122 section 3.2.2 lets a host
    /// limit the errors it sends; an echo reply lost is a lost reply). The
    /// others are for the Time Exceeded of each slot. So one always has a place,
    /// and is lost only when the allocator refuses its octets.
    pub messages: usize,
}

/// Written out: the comparison of a pair has no translation.
impl PartialEq for Limits {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            addresses4,
            addresses6,
            routes4,
            routes6,
            path_mtu_entries,
            slots,
            data_max,
            messages,
        } = *other;
        self.addresses4 == addresses4
            && self.addresses6 == addresses6
            && self.routes4 == routes4
            && self.routes6 == routes6
            && self.path_mtu_entries.0 == path_mtu_entries.0
            && self.path_mtu_entries.1 == path_mtu_entries.1
            && self.slots == slots
            && self.data_max == data_max
            && self.messages == messages
    }
}

impl Limits {
    /// Four addresses and eight static routes of each family, four datagrams
    /// of `data_max` data octets reassembled at once, [`QUEUE`](crate::QUEUE)
    /// ICMP messages owed beside the Time Exceeded of each.
    #[must_use]
    pub const fn new(data_max: usize) -> Self {
        Self {
            addresses4: ADDRESSES,
            addresses6: ADDRESSES,
            routes4: ROUTES,
            routes6: ROUTES,
            path_mtu_entries: (PMTU4_SLOTS, PMTU6_SLOTS),
            slots: SLOTS,
            data_max,
            messages: crate::icmp::QUEUE + SLOTS,
        }
    }
}

/// What the limits need: one count per arena, places for a table arena,
/// octets for a byte arena.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Layout {
    /// Places for IPv4 addresses.
    pub addresses4: usize,
    /// Places for IPv6 addresses.
    pub addresses6: usize,
    /// Places for static IPv4 routes.
    pub routes4: usize,
    /// Places for static IPv6 routes.
    pub routes6: usize,
    /// Reassembly slots.
    pub slots: usize,
    /// The most data octets of a datagram reassembled, a multiple of eight
    /// no more than 65,536.
    pub data_max: usize,
    /// Octets of the reassembly arena: [`slot_bytes`] of `data_max` for
    /// each slot and for one packet that stays inside the host.
    pub reassembly_bytes: usize,
    /// Places for ICMP messages owed.
    pub messages: usize,
    /// Octets of the ICMP messages' arena that only Time Exceeded take: one of
    /// the longest for each slot.
    pub kept_bytes: usize,
    /// Octets of the ICMP messages' arena: `kept_bytes`, and the longest reply
    /// for each other place.
    pub messages_bytes: usize,
    /// Octets that arena has at first in a memory where it grows
    /// ([`Memory::MESSAGE_BYTES_GROW`]).
    pub first_messages_bytes: usize,
    /// Places for learned IPv4 and IPv6 path MTUs, in that order.
    pub path_mtu_entries: (usize, usize),
}

/// Written out: the comparison of a pair has no translation.
impl PartialEq for Layout {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            addresses4,
            addresses6,
            routes4,
            routes6,
            slots,
            data_max,
            reassembly_bytes,
            messages,
            kept_bytes,
            messages_bytes,
            first_messages_bytes,
            path_mtu_entries,
        } = *other;
        self.addresses4 == addresses4
            && self.addresses6 == addresses6
            && self.routes4 == routes4
            && self.routes6 == routes6
            && self.slots == slots
            && self.data_max == data_max
            && self.reassembly_bytes == reassembly_bytes
            && self.messages == messages
            && self.kept_bytes == kept_bytes
            && self.messages_bytes == messages_bytes
            && self.first_messages_bytes == first_messages_bytes
            && self.path_mtu_entries.0 == path_mtu_entries.0
            && self.path_mtu_entries.1 == path_mtu_entries.1
    }
}

/// What `limits` need.
///
/// The data of a slot is a whole number of eight-octet blocks (RFC 791
/// section 3.2), and no more than 65,536. The octets of an arena that
/// do not fit a `usize` are `usize::MAX`, which [`Arenas::fit`] refuses.
#[must_use]
pub const fn layout(limits: &Limits) -> Layout {
    let capped = if limits.data_max > DATA_MAX {
        DATA_MAX
    } else {
        limits.data_max
    };
    let data_max = capped / 8 * 8;
    Layout {
        addresses4: limits.addresses4,
        addresses6: limits.addresses6,
        routes4: limits.routes4,
        routes6: limits.routes6,
        slots: limits.slots,
        data_max,
        reassembly_bytes: sat_mul_usize(limits.slots.saturating_add(1), slot_bytes(data_max)),
        messages: limits.messages,
        kept_bytes: sat_mul_usize(limits.slots, error_bytes(data_max)),
        messages_bytes: messages_bytes(data_max, limits.slots, limits.messages),
        first_messages_bytes: first_messages_bytes(data_max, limits.slots),
        path_mtu_entries: limits.path_mtu_entries,
    }
}

/// The octets of the longest Time Exceeded about a datagram in a slot of
/// `data_max` data octets: the least IPv6 MTU, which no error passes (RFC 4443
/// section 2.4 (c)), and no more than the longest reply.
const fn error_bytes(data_max: usize) -> usize {
    let reply = reply_bytes(data_max);
    if reply < MTU_MIN { reply } else { MTU_MIN }
}

/// The octets that hold `messages` ICMP messages next to `slots` slots of
/// `data_max` data octets; `usize::MAX` when they do not fit a `usize`.
///
/// That is the longest Time Exceeded of each slot, and the longest reply
/// ([`reply_bytes`]) in each other place.
#[must_use]
pub const fn messages_bytes(data_max: usize, slots: usize, messages: usize) -> usize {
    let replies = sat_mul_usize(messages.saturating_sub(slots), reply_bytes(data_max));
    replies.saturating_add(sat_mul_usize(slots, error_bytes(data_max)))
}

/// The octets that ICMP messages have at first where they grow.
///
/// That is the longest Time Exceeded of each of the `slots`, and four of the
/// longest IPv4 errors. So the fewest messages that a network keeps, four, are there without more
/// memory for every IPv4 packet that no program takes.
#[must_use]
pub const fn first_messages_bytes(data_max: usize, slots: usize) -> usize {
    sat_mul_usize(slots, error_bytes(data_max)).saturating_add(4 * ERROR_MAX)
}

/// The longest datagram a slot of `data_max` data octets reassembles.
///
/// It has the IPv6 header before its data. An Echo Reply has all the data
/// of its request (RFC 4443 section 4.2), so none owed is longer.
/// `usize::MAX` when it does not fit a `usize`.
#[must_use]
pub const fn reply_bytes(data_max: usize) -> usize {
    if data_max > usize::MAX - crate::v6::HEADER {
        usize::MAX
    } else {
        data_max + crate::v6::HEADER
    }
}

/// `EMTU_R` on a link of `mtu` (RFC 1122 section 3.3.2).
///
/// The larger of 576 and `mtu`: "The IP layer MUST implement reassembly of
/// IP datagrams" of at least 576 octets, and a datagram the link carries
/// whole is received whole.
#[must_use]
pub const fn emtu_r(mtu: usize) -> usize {
    if mtu > 576 { mtu } else { 576 }
}

/// The IPv6 packet every link IPv6 runs on reassembles: "A node must be
/// able to accept a fragmented packet that, after reassembly, is as large
/// as 1500 octets" (RFC 8200 section 5).
pub const REASSEMBLED6: usize = 1500;

/// The data octets a slot needs for an IPv6 packet of `REASSEMBLED6`
/// octets after the fixed header, on a link of `mtu`: none when IPv6 does
/// not run on it (an MTU below 1280, RFC 8200 section 5).
const fn data6(mtu: usize) -> usize {
    if mtu < MTU_MIN {
        0
    } else {
        REASSEMBLED6 - crate::v6::HEADER
    }
}

/// The [`Limits::data_max`] that reassembles on a link of `mtu`.
///
/// The data octets of a datagram of `EMTU_R` octets with the shortest
/// header, and of an IPv6 packet of `REASSEMBLED6` octets where IPv6
/// runs, in whole eight-octet blocks (RFC 791 section 3.2).
#[must_use]
pub const fn reassembly_data(mtu: usize) -> usize {
    let four = emtu_r(mtu) - crate::v4::HEADER;
    let six = data6(mtu);
    let data = if six > four { six } else { four };
    data.div_ceil(8) * 8
}

/// The [`Limits::data_max`] that fits an arena of `bytes` octets.
///
/// Each of `slots` slots holds that many octets of data, in whole blocks of
/// eight, at most 65,536, beside one packet that stays inside the host.
#[must_use]
pub const fn data_in(bytes: usize, slots: usize) -> usize {
    if slots == 0 {
        return 0;
    }
    let slot = bytes / slots.saturating_add(1);
    if slot <= HEAD {
        return 0;
    }
    // A slot of `d` data octets, `d` a multiple of eight, takes
    // HEAD + d + d / 8 octets: nine for each eight of data.
    let data = (slot - HEAD) / 9 * 8;
    if data > DATA_MAX {
        DATA_MAX / 8 * 8
    } else {
        data
    }
}

/// Whether `limits` reassemble on a link of `mtu`.
///
/// At least one slot, and data room for a datagram of `EMTU_R` octets with
/// the shortest header (RFC 1122 section 3.3.2) and, where IPv6 runs, for
/// an IPv6 packet of `REASSEMBLED6` octets (RFC 8200 section 5).
/// [`limits_valid`] refuses limits that do not.
#[must_use]
pub const fn reassembles(limits: &Limits, mtu: usize) -> bool {
    let data = layout(limits).data_max;
    (limits.slots != 0) & (data + crate::v4::HEADER >= emtu_r(mtu)) & (data >= data6(mtu))
}

/// Whether `limits` suit a link of `mtu`: the one check of the limits
/// [`Ip::new`](crate::Ip::new) and [`Ip::build`](crate::Ip::build) make.
///
/// The MTU is at most [`LENGTH_MAX`](crate::LENGTH_MAX) octets, the 16-bit
/// Total Length of a datagram (RFC 791 section 3.1); there are more places
/// for ICMP messages than slots, and at most half of `usize::MAX`; and the limits
/// [`reassembles`] on the link (RFC 1122 section 3.3.2).
#[must_use]
pub const fn limits_valid(limits: &Limits, mtu: usize) -> bool {
    if mtu > crate::LENGTH_MAX {
        return false;
    }
    if (limits.messages <= limits.slots) | (limits.messages > usize::MAX / 2) {
        return false;
    }
    reassembles(limits, mtu)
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
}

impl<M: Memory> Arenas<M> {
    /// Whether every arena has at least the places and octets `layout`
    /// says. Octets of `usize::MAX` are refused: they stand for a product
    /// that does not fit a `usize`.
    #[must_use]
    pub fn fit(&self, layout: &Layout) -> bool {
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
        if (layout.reassembly_bytes == usize::MAX)
            | (self.reassembly.as_ref().len() < layout.reassembly_bytes)
        {
            return false;
        }
        if self.messages.as_ref().len() < layout.messages {
            return false;
        }
        let message_bytes = if M::MESSAGE_BYTES_GROW {
            layout.first_messages_bytes
        } else {
            layout.messages_bytes
        };
        if (layout.messages_bytes == usize::MAX)
            | (self.message_bytes.as_ref().len() < message_bytes)
        {
            return false;
        }
        if self.path_mtu4.as_ref().len() < layout.path_mtu_entries.0 {
            return false;
        }
        self.path_mtu6.as_ref().len() >= layout.path_mtu_entries.1
    }
}

impl<A: Allocator, B: MessageOctets> Arenas<OwnedIp<A, B>> {
    /// The memory of an interface: `reassembly` for the datagrams put back
    /// together, with their `slots`; `messages` with their `message_bytes` for
    /// the ICMP messages owed; and the tables of routes and of path MTUs.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "each is one thing only the caller has"
    )]
    pub const fn on(
        reassembly: Block<u8, A>,
        messages: Block<Message, A>,
        message_bytes: B,
        slots: Boxed<[Slot; SLOTS], A>,
        routes4: Boxed<[Route4; ROUTES], A>,
        routes6: Boxed<[Route6; ROUTES], A>,
        path_mtu4: Boxed<[PathMtu4; PMTU4_SLOTS], A>,
        path_mtu6: Boxed<[Pmtu6; PMTU6_SLOTS], A>,
    ) -> Self {
        Self {
            addresses4: [NO_CIDR4; ADDRESSES],
            addresses6: [NO_CIDR6; ADDRESSES],
            routes4,
            routes6,
            slots,
            reassembly,
            messages,
            message_bytes,
            path_mtu4,
            path_mtu6,
        }
    }
}

/// Room for the octets of ICMP messages, which may become more.
pub trait MessageOctets: AsRef<[u8]> + AsMut<[u8]> {
    /// [`Memory::MESSAGE_BYTES_GROW`] of an [`OwnedIp`] with this room.
    const GROW: bool;

    /// [`Memory::more_message_bytes`] of an [`OwnedIp`] with this room.
    fn more(&mut self, len: usize);
}

/// All of the octets are there from the start.
impl<A: Allocator> MessageOctets for Block<u8, A> {
    const GROW: bool = false;

    fn more(&mut self, _len: usize) {}
}

/// The memory of an interface's IP that owns its room.
///
/// The room for datagrams and for the ICMP messages owed is blocks from the
/// allocator `A`, and so is each of its larger tables; `B` is that of the octets
/// of the messages.
pub struct OwnedIp<A, B = Block<u8, A>>(PhantomData<(A, B)>);

impl<A, B> Clone for OwnedIp<A, B> {
    fn clone(&self) -> Self {
        Self(PhantomData)
    }
}

impl<A: Allocator, B: MessageOctets> Memory for OwnedIp<A, B> {
    type Addresses4 = [Cidr4; ADDRESSES];
    type Addresses6 = [Cidr6; ADDRESSES];
    type Routes4 = Boxed<[Route4; ROUTES], A>;
    type Routes6 = Boxed<[Route6; ROUTES], A>;
    type Slots = Boxed<[Slot; SLOTS], A>;
    type Reassembly = Block<u8, A>;
    type Messages = Block<Message, A>;
    type MessageBytes = B;
    type PathMtu4 = Boxed<[PathMtu4; PMTU4_SLOTS], A>;
    type PathMtu6 = Boxed<[Pmtu6; PMTU6_SLOTS], A>;

    const MESSAGE_BYTES_GROW: bool = B::GROW;

    fn more_message_bytes(bytes: &mut B, len: usize) {
        bytes.more(len);
    }
}
