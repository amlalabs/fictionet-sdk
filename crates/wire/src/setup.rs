//! What a network is made of: links, routes and gateways. The world's own
//! code builds it, in memory it hands over once; it is fixed once the
//! network is made from it.

use crate::Memory;
use crate::lookup::Routing;
use fictionet_core::{Address, Cidr};

/// The cable of one host: how long packets take on it, and how many it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// The delay it adds, in the unit of your clock. A packet takes the delay of the sender's
    /// link and then of the receiver's.
    pub delay: u64,
    /// How many packets for this host it holds. Each counts from when it is sent until this host
    /// takes it. One more is dropped as [`Reason::Full`](crate::Reason::Full). Packets that this
    /// host sends don't count here.
    pub holds: usize,
}

/// How many places each part of the memory needs, for [`Setup`] and [`Tables`](crate::Tables).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size {
    /// For all that has a place for each port.
    pub ports: usize,
    /// For [`Setup::routes`].
    pub routes: usize,
    /// For [`Setup::v4`].
    pub v4_nodes: usize,
    /// For [`Setup::v6`].
    pub v6_nodes: usize,
}

impl Size {
    /// The size for this many ports, IPv4 routes and IPv6 routes. `None` when that is more than a
    /// `usize` can count.
    #[must_use]
    pub const fn of(ports: usize, v4: usize, v6: usize) -> Option<Self> {
        if v4 > (usize::MAX - 1) / 32 {
            return None;
        }
        if v6 > (usize::MAX - 1) / 128 {
            return None;
        }
        if v4 > usize::MAX - v6 {
            return None;
        }
        Some(Self {
            ports,
            routes: v4 + v6,
            v4_nodes: 1 + 32 * v4,
            v6_nodes: 1 + 128 * v6,
        })
    }
}

/// The memory for the links and routes, for [`Config::new`]. [`Size`] tells how many places each
/// part needs. What you fill them with does not matter.
#[derive(Debug)]
pub struct Setup<M: Memory> {
    /// The link of each port.
    pub links: M::Links,
    /// Whether each port is a gateway.
    pub gateways: M::Gateways,
    /// The routes.
    pub routes: M::Routes,
    /// For looking up IPv4 routes.
    pub v4: M::Nodes,
    /// For looking up IPv6 routes.
    pub v6: M::Nodes,
}

/// The links and routes of a network. Fill it, then give it to
/// [`Network::new`](crate::Network::new).
#[derive(Clone)]
pub struct Config<M: Memory> {
    links: M::Links,
    ports: usize,
    gateways: M::Gateways,
    routing: Routing<M::Routes, M::Nodes>,
}

/// Shows how many ports have a link.
impl<M: Memory> core::fmt::Debug for Config<M> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Config")
            .field("ports", &self.ports)
            .finish_non_exhaustive()
    }
}

impl<M: Memory> Config<M> {
    /// An empty configuration in `memory`. `None` when [`Setup::v4`] or [`Setup::v6`] has no place at
    /// all.
    pub fn new(memory: Setup<M>) -> Option<Self> {
        let Some(routing) = Routing::new(memory.routes, memory.v4, memory.v6) else {
            return None;
        };
        Some(Self {
            links: memory.links,
            ports: 0,
            gateways: memory.gateways,
            routing,
        })
    }

    /// Adds a host on `link` and returns its port. `None` when there is no memory for another port.
    pub fn attach(&mut self, link: Link) -> Option<usize> {
        let port = self.ports;
        let links: &mut [Link] = self.links.as_mut();
        if port >= links.len() {
            return None;
        }
        let gateways: &mut [bool] = self.gateways.as_mut();
        if port >= gateways.len() {
            return None;
        }
        gateways[port] = false;
        let links: &mut [Link] = self.links.as_mut();
        links[port] = link;
        self.ports = port + 1;
        Some(port)
    }

    /// Sends packets for the addresses in `prefix` to `port`. Of several routes to an address, the
    /// most specific one counts, and of equal ones the first.
    ///
    /// `false`, with nothing changed, when no link is at `port` or there is no memory for the
    /// route.
    pub fn route(&mut self, prefix: Cidr, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        self.routing.add(prefix, port)
    }

    /// Marks a port as one that leads out of the simulated network. The network treats it like any
    /// other: the mark is for your program to read with [`is_gateway`](Self::is_gateway).
    ///
    /// `false` when no link is at `port`.
    pub fn mark_gateway(&mut self, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        let gateways: &mut [bool] = self.gateways.as_mut();
        gateways[port] = true;
        true
    }

    /// Whether a link is at `port`.
    #[must_use]
    pub const fn attached(&self, port: usize) -> bool {
        port < self.ports
    }

    /// The link at `port`.
    #[must_use]
    pub fn link(&self, port: usize) -> Option<Link> {
        if port >= self.ports {
            return None;
        }
        let links: &[Link] = self.links.as_ref();
        Some(links[port])
    }

    /// Whether `port` is marked as a gateway.
    #[must_use]
    pub fn is_gateway(&self, port: usize) -> bool {
        if port >= self.ports {
            return false;
        }
        let gateways: &[bool] = self.gateways.as_ref();
        gateways[port]
    }

    /// How many links there are.
    #[must_use]
    pub const fn ports(&self) -> usize {
        self.ports
    }

    /// The port that packets for this address go to, or `None` without a route.
    #[must_use]
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        self.routing.port_for(wanted)
    }
}
