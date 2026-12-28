//! What a network is made of: links, routes and gateways. The world's own
//! code builds it, in memory it hands over once; it is fixed once the
//! network is made from it.

use crate::Memory;
use crate::lookup::Routing;
use fictionet_core::{Address, Cidr};

/// A host's link: the delay a packet spends on it, and how many packets it
/// holds on the way to its host, until the host pulls them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// The time a packet spends on the link, in ticks of the world's clock.
    pub delay: u64,
    /// The most packets it holds at once; a packet past that is dropped as
    /// `Full`.
    pub holds: usize,
}

/// The rows of memory a configuration needs: in a [`Setup`] for
/// [`Config::new`], and in [`Tables`](crate::Tables) for
/// [`Network::new`](crate::Network::new), where each port's lane also has
/// as many rows as its link holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size {
    /// Rows per port: links, gateways, lanes, and the wake order's.
    pub ports: usize,
    /// Rows for routes.
    pub routes: usize,
    /// Rows of the IPv4 route tree.
    pub v4_nodes: usize,
    /// Rows of the IPv6 route tree.
    pub v6_nodes: usize,
}

impl Size {
    /// The memory for `ports` ports, `v4` IPv4 routes and `v6` IPv6 routes,
    /// or `None` when it is more rows than a `usize` counts.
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

/// The memory a configuration is kept in, given once to [`Config::new`].
///
/// `links` and `gateways` have a row per port, `routes` a row per route,
/// and the trees `v4` and `v6` a row per node: [`Size`] gives how many.
#[derive(Debug)]
pub struct Setup<M: Memory> {
    /// The link of each port.
    pub links: M::Links,
    /// Whether each port leads outside the world.
    pub gateways: M::Gateways,
    /// The routes in the order added.
    pub routes: M::Routes,
    /// The tree of IPv4 routes.
    pub v4: M::Nodes,
    /// The tree of IPv6 routes.
    pub v6: M::Nodes,
}

/// Links, routes and gateways, each kept in the order it was added.
///
/// A port is the position of its link. Routes and gateways name only ports
/// already attached, so every configuration is valid.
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
    /// No links, routes or gateways, over the caller's memory, or `None`
    /// when a route tree has no row for its root.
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

    /// Attaches a link and gives its port, or `None` when the memory has
    /// no row for another port.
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

    /// Sends packets for `prefix` to `port`. The longest prefix that covers
    /// a destination wins, the first added among equals. Refused when the
    /// port is not attached or the memory has no row for the route.
    pub fn route(&mut self, prefix: Cidr, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        self.routing.add(prefix, port)
    }

    /// Marks `port` as leading outside the world. It changes nothing the
    /// network does: it names the ports a world's claims are about. The
    /// gateways are a set, so marking a port again changes nothing. Refused
    /// when the port is not attached.
    pub fn mark_gateway(&mut self, port: usize) -> bool {
        if !self.attached(port) {
            return false;
        }
        let gateways: &mut [bool] = self.gateways.as_mut();
        gateways[port] = true;
        true
    }

    /// Whether a link is attached at `port`.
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

    /// Whether `port` is marked as leading outside.
    #[must_use]
    pub fn is_gateway(&self, port: usize) -> bool {
        if port >= self.ports {
            return false;
        }
        let gateways: &[bool] = self.gateways.as_ref();
        gateways[port]
    }

    /// How many links are attached.
    #[must_use]
    pub const fn ports(&self) -> usize {
        self.ports
    }

    /// The port the routes send `wanted` to.
    #[must_use]
    pub fn port_for(&self, wanted: Address) -> Option<usize> {
        self.routing.port_for(wanted)
    }
}
