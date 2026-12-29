//! The link's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what a configuration needs with [`layout`], makes
//! each arena once, and hands them to [`Link::new`](crate::Link::new) as
//! [`Arenas`]. The link allocates nothing after: its addresses, its two
//! neighbour caches, the Default Router List, the frames it owes and the
//! notices it owes the layer above live in
//! the caller's memory for the link's whole life. No packet waits here for
//! an address to be resolved: the layer above keeps its unit until the link
//! can frame it, so the link has no arena of waiting packets.
//!
//! A host's link takes its places for neighbours from the program
//! ([`OwnedLink`]); a router's port has [`RouterLink`]. There are no other
//! memories.

use core::alloc::Allocator;
use core::marker::PhantomData;

use fictionet_block::Block;

use crate::nd::{
    ADDRESSES6, DESTS6, Dest6, NEIGHBOURS6, NO_DEST6, NO_NEIGHBOUR6, NO_OWN, NO_ROUTER6,
    Neighbour6, Own, ROUTERS6, Router6,
};
use crate::{
    ADDRESSES, NEIGHBOURS, NO_NEIGHBOUR, NOTHING_OWED, NOTHING_UP, Neighbour, OWED, OWED_UP, Owed,
    OwedUp,
};

/// Keeps [`Memory`] to the memories of this module, which are the ones the
/// proofs know.
pub mod closed {
    pub trait Closed {}
}

/// Every arena of one link, named by one type.
pub trait Memory: closed::Closed + Sized {
    /// The IPv4 addresses the link answers ARP for: a table arena.
    type Addresses: AsRef<[u32]> + AsMut<[u32]>;
    /// The ARP cache: a table arena of IPv4 neighbours.
    type Neighbours: AsRef<[Neighbour]> + AsMut<[Neighbour]>;
    /// The interface's IPv6 addresses, each with its duplicate address
    /// test: a table arena.
    type Own: AsRef<[Own]> + AsMut<[Own]>;
    /// The Neighbor Cache (RFC 4861 section 5.1): a table arena of IPv6
    /// neighbours.
    type Neighbours6: AsRef<[Neighbour6]> + AsMut<[Neighbour6]>;
    /// The Default Router List (RFC 4861 section 5.1): a table arena.
    type Routers6: AsRef<[Router6]> + AsMut<[Router6]>;
    /// The IPv6 Destination Cache.
    type Destinations6: AsRef<[Dest6]> + AsMut<[Dest6]>;
    /// The frames of the link's own it owes (ARP and Neighbor Discovery
    /// messages): a table arena, a ring.
    type Owed: AsRef<[Owed]> + AsMut<[Owed]>;
    /// Upward address, parameter, and resolution-failure notices: a table
    /// arena, a ring.
    type OwedUp: AsRef<[OwedUp]> + AsMut<[OwedUp]>;
    /// Whether the link is a router's. It then says so in its Neighbor
    /// Advertisements (RFC 4861 section 7.2.4), solicits no routers (section
    /// 6.3.7), and learns from no Router Advertisement (section 6.3.4) and no
    /// Redirect (section 8.2). It sends no Router Advertisements, and so
    /// answers no Router Solicitation (section 6.2.6).
    const IS_ROUTER: bool = false;
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// How many IPv4 addresses the link answers ARP for.
    pub addresses: usize,
    /// How many IPv4 neighbours the ARP cache holds.
    pub neighbours: usize,
    /// How many IPv6 addresses the interface holds.
    pub addresses6: usize,
    /// How many IPv6 neighbours the Neighbor Cache holds.
    pub neighbours6: usize,
    /// How many default routers are kept; at least two are (RFC 4861
    /// section 6.3.4).
    pub routers6: usize,
    /// How many IPv6 destinations have cached next hops.
    pub destinations6: usize,
    /// How many frames of its own the link keeps owed at once. One more
    /// is not sent, as one lost on the way.
    pub owed: usize,
    /// How long after a failed ARP lookup the address is not looked up
    /// again, in milliseconds; at least one (`Link::new` refuses zero).
    pub unreachable_ms: u64,
    /// How many ordinary notices (address and parameter reports) the link
    /// keeps owed to the layer above at once.
    pub upward_notices: usize,
}

impl Config {
    /// Four addresses of each family, eight neighbours of each, two
    /// default routers ("A host MUST retain at least two router
    /// addresses", RFC 4861 section 6.3.4), eight cached IPv6 destinations,
    /// and eight frames owed.
    pub const DEFAULT: Self = Self {
        addresses: ADDRESSES,
        neighbours: NEIGHBOURS,
        addresses6: ADDRESSES6,
        neighbours6: NEIGHBOURS6,
        routers6: ROUTERS6,
        destinations6: DESTS6,
        owed: OWED,
        unreachable_ms: crate::UNREACHABLE_DEFAULT_MS,
        upward_notices: OWED_UP,
    };
}

/// What a configuration needs: one count per arena, each a number of
/// places.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Places for IPv4 addresses.
    pub addresses: usize,
    /// Places in the ARP cache.
    pub neighbours: usize,
    /// Places for IPv6 addresses.
    pub addresses6: usize,
    /// Places in the Neighbor Cache.
    pub neighbours6: usize,
    /// Places in the Default Router List.
    pub routers6: usize,
    /// Places in the IPv6 Destination Cache.
    pub destinations6: usize,
    /// Places for frames owed.
    pub owed: usize,
    /// How many ordinary notices may be owed up at once.
    pub upward_notices: usize,
    /// Places for notices owed up: the ordinary ones and one failure
    /// notice per neighbour cache entry.
    pub owed_up: usize,
}

/// `n`, or one when it is zero.
const fn at_least_one(n: usize) -> usize {
    if n == 0 { 1 } else { n }
}

/// `n`, or two when it is less.
const fn at_least_two(n: usize) -> usize {
    if n < 2 { 2 } else { n }
}

/// `neighbours6`, or one more than the places of `routers6` routers when it is
/// less.
const fn at_least_one_beside(neighbours6: usize, routers6: usize) -> usize {
    let fewest = routers6.saturating_add(1);
    if neighbours6 < fewest {
        fewest
    } else {
        neighbours6
    }
}

/// Places for `upward_notices` ordinary notices owed up and one failed
/// resolution notice for each of `neighbours` ARP and `neighbours6`
/// Neighbor Cache entries.
#[must_use]
pub const fn owed_up_places(upward_notices: usize, neighbours: usize, neighbours6: usize) -> usize {
    upward_notices
        .saturating_add(neighbours)
        .saturating_add(neighbours6)
}

/// What `config` needs.
///
/// A cache and the owed ring have at least one place: the neighbour being
/// resolved, the frame that resolves it. The Default Router List has at
/// least two ("A host MUST retain at least two router addresses",
/// RFC 4861 section 6.3.4). The entry of a router on that list keeps its
/// place in the Neighbor Cache, so the cache has one place more than the list:
/// without it no other neighbour could be resolved.
#[must_use]
pub const fn layout(config: &Config) -> Layout {
    let neighbours = at_least_one(config.neighbours);
    let routers6 = at_least_two(config.routers6);
    let neighbours6 = at_least_one_beside(config.neighbours6, routers6);
    Layout {
        addresses: config.addresses,
        neighbours,
        addresses6: config.addresses6,
        neighbours6,
        routers6,
        destinations6: config.destinations6,
        owed: at_least_one(config.owed),
        upward_notices: config.upward_notices,
        owed_up: owed_up_places(config.upward_notices, neighbours, neighbours6),
    }
}

/// One value of each arena of `M`, handed to the link once, when it is
/// made. What the places hold is not read: the link empties each.
pub struct Arenas<M: Memory> {
    /// The IPv4 addresses.
    pub addresses: M::Addresses,
    /// One directed broadcast place for every configured IPv4 address.
    pub broadcasts: M::Addresses,
    /// The ARP cache.
    pub neighbours: M::Neighbours,
    /// The IPv6 addresses.
    pub own: M::Own,
    /// The Neighbor Cache.
    pub neighbours6: M::Neighbours6,
    /// The Default Router List.
    pub routers6: M::Routers6,
    /// The IPv6 Destination Cache.
    pub destinations6: M::Destinations6,
    /// The frames owed.
    pub owed: M::Owed,
    /// The notices owed up.
    pub owed_up: M::OwedUp,
}

impl<M: Memory> Arenas<M> {
    /// Whether every arena has at least the places `layout` says.
    #[must_use]
    pub fn fit(&self, layout: &Layout) -> bool {
        if (self.addresses.as_ref().len() < layout.addresses)
            | (self.broadcasts.as_ref().len() < layout.addresses)
        {
            return false;
        }
        let neighbours = self.neighbours.as_ref().len();
        if neighbours < layout.neighbours {
            return false;
        }
        if self.own.as_ref().len() < layout.addresses6 {
            return false;
        }
        let neighbours6 = self.neighbours6.as_ref().len();
        if neighbours6 < layout.neighbours6 {
            return false;
        }
        if self.routers6.as_ref().len() < layout.routers6 {
            return false;
        }
        if self.destinations6.as_ref().len() < layout.destinations6 {
            return false;
        }
        if self.owed.as_ref().len() < layout.owed {
            return false;
        }
        let Some(failures) = neighbours.checked_add(neighbours6) else {
            return false;
        };
        let Some(needed) = failures.checked_add(layout.upward_notices) else {
            return false;
        };
        let places = self.owed_up.as_ref().len();
        (places >= layout.owed_up) & (places >= needed)
    }
}

/// The memory of a host's link that owns its places for neighbours, blocks from
/// the allocator `A`.
pub struct OwnedLink<A>(PhantomData<A>);

impl<A> Clone for OwnedLink<A> {
    fn clone(&self) -> Self {
        Self(PhantomData)
    }
}

impl<A: Allocator> closed::Closed for OwnedLink<A> {}

impl<A: Allocator> Memory for OwnedLink<A> {
    type Addresses = [u32; ADDRESSES];
    type Neighbours = Block<Neighbour, A>;
    type Own = [Own; ADDRESSES6];
    type Neighbours6 = Block<Neighbour6, A>;
    type Routers6 = [Router6; ROUTERS6];
    type Destinations6 = [Dest6; DESTS6];
    type Owed = [Owed; OWED];
    type OwedUp = Block<OwedUp, A>;
}

/// The memory of the link of a router's port, with room for the anycast
/// address of each of its IPv6 networks.
///
/// The statements that a link meets the RFCs are about [`OwnedLink`], a
/// host's. There is none about a router's link yet.
#[derive(Clone)]
pub struct RouterLink;

impl closed::Closed for RouterLink {}

impl Memory for RouterLink {
    type Addresses = [u32; ADDRESSES];
    type Neighbours = [Neighbour; NEIGHBOURS];
    type Own = [Own; 2 * ADDRESSES6];
    type Neighbours6 = [Neighbour6; NEIGHBOURS6];
    type Routers6 = [Router6; ROUTERS6];
    type Destinations6 = [Dest6; DESTS6];
    type Owed = [Owed; OWED];
    type OwedUp = [OwedUp; layout(&Config::DEFAULT).owed_up];
    const IS_ROUTER: bool = true;
}

impl<M> Arenas<M>
where
    M: Memory<
            Addresses = [u32; ADDRESSES],
            Own = [Own; ADDRESSES6],
            Routers6 = [Router6; ROUTERS6],
            Destinations6 = [Dest6; DESTS6],
            Owed = [Owed; OWED],
        >,
{
    /// The arenas of a host's link on these places for neighbours and
    /// notices.
    pub const fn on(
        neighbours: M::Neighbours,
        neighbours6: M::Neighbours6,
        owed_up: M::OwedUp,
    ) -> Self {
        Self {
            addresses: [0; ADDRESSES],
            broadcasts: [0; ADDRESSES],
            neighbours,
            own: [NO_OWN; ADDRESSES6],
            neighbours6,
            routers6: [NO_ROUTER6; ROUTERS6],
            destinations6: [NO_DEST6; DESTS6],
            owed: [NOTHING_OWED; OWED],
            owed_up,
        }
    }
}

impl Arenas<RouterLink> {
    /// The arenas of a router's link.
    #[must_use]
    pub const fn router() -> Self {
        Self {
            addresses: [0; ADDRESSES],
            broadcasts: [0; ADDRESSES],
            neighbours: [NO_NEIGHBOUR; NEIGHBOURS],
            own: [NO_OWN; 2 * ADDRESSES6],
            neighbours6: [NO_NEIGHBOUR6; NEIGHBOURS6],
            routers6: [NO_ROUTER6; ROUTERS6],
            destinations6: [NO_DEST6; DESTS6],
            owed: [NOTHING_OWED; OWED],
            owed_up: [NOTHING_UP; layout(&Config::DEFAULT).owed_up],
        }
    }
}
