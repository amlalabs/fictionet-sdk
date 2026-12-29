//! What a network is made from: links, routes, and the memory to look the
//! routes up. The world's own code hands it over once; no packet changes it.

use crate::Memory;
use crate::rank::Rank;
use core::fmt;
use fictionet_core::{Address, Cidr};

/// The cable of one host, with room for the packets on their way to it.
#[derive(Clone)]
pub struct Link<R> {
    pub(crate) delay: u64,
    pub(crate) gateway: bool,
    /// The packets, a heap in the first `scheduled` places.
    pub(crate) rows: R,
    pub(crate) scheduled: usize,
    pub(crate) rank: Rank,
}

impl<R> Link<R> {
    /// A link that adds `delay`, in the unit of your clock. A packet takes the delay of the
    /// sender's link and then of the receiver's.
    ///
    /// It holds as many packets for its host as `rows` has places. Each takes up a place from when
    /// it is sent until the host takes it, and one more is dropped as
    /// [`Reason::Full`](crate::Reason::Full). Packets that the host sends don't count here. Fill
    /// `rows` with `None`.
    pub const fn new(delay: u64, rows: R) -> Self {
        Self {
            delay,
            gateway: false,
            rows,
            scheduled: 0,
            rank: Rank::NONE,
        }
    }

    /// The same link, marked as one that leads out of the simulated network. The network treats it
    /// like any other: the mark is for your program to read with [`is_gateway`](Self::is_gateway).
    #[must_use]
    pub fn gateway(self) -> Self {
        Self {
            gateway: true,
            ..self
        }
    }

    /// The delay it adds.
    #[must_use]
    pub const fn delay(&self) -> u64 {
        self.delay
    }

    /// Whether it is marked as a gateway.
    #[must_use]
    pub const fn is_gateway(&self) -> bool {
        self.gateway
    }
}

/// Shows how many packets are on it, and none of them.
impl<R> fmt::Debug for Link<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Link")
            .field("delay", &self.delay)
            .field("gateway", &self.gateway)
            .field("packets", &self.scheduled)
            .finish_non_exhaustive()
    }
}

/// What a [`Network`](crate::Network) is made from.
#[derive(Debug)]
pub struct Setup<M: Memory> {
    /// The links, one for each host. The port of a host is the place of its link here, from 0.
    pub links: M::Links,
    /// The routes: which addresses are at which port. Of several routes to an address, the most
    /// specific one counts, and of equal ones the first.
    pub routes: M::Routes,
    /// For looking up IPv4 routes. [`Size`] tells how many places it needs.
    pub v4: M::V4Nodes,
    /// For looking up IPv6 routes. [`Size`] tells how many places it needs.
    pub v6: M::V6Nodes,
}

/// How many places looking up the routes needs, for [`Setup`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size {
    /// For [`Setup::v4`].
    pub v4_nodes: usize,
    /// For [`Setup::v6`].
    pub v6_nodes: usize,
}

impl Size {
    /// The size for these routes, whatever their prefixes. `None` when that is more than a `usize`
    /// can count.
    #[must_use]
    pub const fn of(routes: &[(Cidr, usize)]) -> Option<Self> {
        let mut v4 = 0;
        let mut v6 = 0;
        let mut at = 0;
        while at < routes.len() {
            let (prefix, _) = routes[at];
            match prefix.address() {
                Address::V4(_) => v4 += 1,
                Address::V6(_) => v6 += 1,
            }
            at += 1;
        }
        if v4 > (usize::MAX - 1) / 32 {
            return None;
        }
        if v6 > (usize::MAX - 1) / 128 {
            return None;
        }
        Some(Self {
            v4_nodes: 1 + 32 * v4,
            v6_nodes: 1 + 128 * v6,
        })
    }
}

/// Why [`Network::new`](crate::Network::new) made no network. `route` is the place of a route in
/// [`Setup::routes`], from 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetupError {
    /// This route leads to a port that has no link.
    NoLink {
        /// The first such route.
        route: usize,
    },
    /// [`Setup::v4`] or [`Setup::v6`], that of the route's family, has too few places for it.
    Nodes {
        /// The first route they have no room for.
        route: usize,
    },
    /// [`Setup::v4`] or [`Setup::v6`] has no place at all. Each needs one, even with no route.
    NoNodes,
}

impl fmt::Display for SetupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoLink { route } => write!(f, "route {route} leads to a port with no link"),
            Self::Nodes { route } => write!(f, "too few nodes to look up route {route}"),
            Self::NoNodes => f.write_str("no node at all to look up routes of one IP version"),
        }
    }
}

impl core::error::Error for SetupError {}
