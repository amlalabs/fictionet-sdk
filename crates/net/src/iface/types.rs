//! The interface's settings, addresses and routes (`Config`,
//! `Route`, `RouteList`).

#![deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]

use fictionet_core::{Address, Cidr, Ipv4IdKey, PortSource};
use fictionet_layer_link::Sources;

use crate::address::{HardwareAddress, Ipv4Address, Ipv6Address};
use crate::time::Instant;

/// How many addresses a network can have: half of them IPv4, half IPv6.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// An interface's settings, from a [`Builder`](crate::Builder).
#[derive(Debug)]
pub struct Config {
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out; longer frames are dropped.
    pub receive_limit: usize,
    /// The longest IP packet the interface sends or takes, where the device
    /// takes as much.
    pub packet_bytes: usize,
    /// The source of TCP's ephemeral ports (RFC 6056).
    pub ports: PortSource,
    /// The sources of Neighbor Discovery's random times (RFC 4861) and of
    /// duplicate address detection's nonces (RFC 7527).
    pub link_sources: Sources,
    /// The key of IPv4's Identifications (RFC 6864).
    pub ipv4_ids: Ipv4IdKey,
}

/// How many routes a network can have.
pub const IFACE_MAX_ROUTE_COUNT: usize = fictionet_stack::IFACE_MAX_ROUTE_COUNT;

/// Which router leads to addresses outside the network's own cable.
///
/// Most networks have one route, to everything:
/// [`new_ipv4_gateway`](Self::new_ipv4_gateway) or
/// [`new_ipv6_gateway`](Self::new_ipv6_gateway). Give it to
/// [`Net::set_routes`](crate::Net::set_routes). When several routes lead to an
/// address, the one with the longest prefix counts.
///
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// use fictionet_net::Route;
/// use std::net::Ipv4Addr;
///
/// # fn main() -> Result<(), fictionet_net::Error> {
/// # let (mut net, _) = network()?;
/// net.set_routes(&[Route::new_ipv4_gateway(Ipv4Addr::new(10, 0, 0, 254))])?;
/// # Ok(())
/// # }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Route {
    /// The addresses it leads to.
    pub cidr: Cidr,
    /// The router: an address on the network's own cable.
    pub via_router: Address,
    /// Has no effect.
    pub preferred_until: Option<Instant>,
    /// From when the route no longer counts. `None`: never.
    pub expires_at: Option<Instant>,
}

impl Route {
    /// The route to all other IPv4 addresses, through the router `gateway`.
    #[must_use]
    pub const fn new_ipv4_gateway(gateway: Ipv4Address) -> Self {
        Self {
            cidr: Cidr::ANY_V4,
            via_router: Address::V4(gateway.octets()),
            preferred_until: None,
            expires_at: None,
        }
    }

    /// The route to all other IPv6 addresses, through the router `gateway`.
    #[must_use]
    pub const fn new_ipv6_gateway(gateway: Ipv6Address) -> Self {
        Self {
            cidr: Cidr::ANY_V6,
            via_router: Address::V6(gateway.octets()),
            preferred_until: None,
            expires_at: None,
        }
    }

    /// Whether the route leads to all IPv4 addresses.
    #[must_use]
    pub fn is_ipv4_gateway(&self) -> bool {
        self.cidr == Cidr::ANY_V4
    }

    /// Whether the route leads to all IPv6 addresses.
    #[must_use]
    pub fn is_ipv6_gateway(&self) -> bool {
        self.cidr == Cidr::ANY_V6
    }
}

/// The routes of a network, as [`Net::routes`](crate::Net::routes) gives them.
/// Read it as a slice.
#[derive(Debug, Clone, Copy)]
pub struct RouteList {
    len: usize,
    view: [Route; IFACE_MAX_ROUTE_COUNT],
}

impl RouteList {
    pub(crate) const fn new() -> Self {
        Self {
            len: 0,
            view: [Route::new_ipv4_gateway(Ipv4Address::UNSPECIFIED); IFACE_MAX_ROUTE_COUNT],
        }
    }

    /// Adds `route` at the end.
    ///
    /// # Errors
    ///
    /// `route` back when the list is full.
    #[allow(clippy::indexing_slicing)]
    pub(crate) const fn push(&mut self, route: Route) -> Result<(), Route> {
        if self.len >= IFACE_MAX_ROUTE_COUNT {
            return Err(route);
        }
        self.view[self.len] = route;
        self.len = self.len.saturating_add(1);
        Ok(())
    }
}

impl core::ops::Deref for RouteList {
    type Target = [Route];
    #[inline]
    fn deref(&self) -> &[Route] {
        let len = self.len.min(self.view.len());
        self.view.get(..len).unwrap_or(&[])
    }
}

/// There are more routes than [`IFACE_MAX_ROUTE_COUNT`](crate::IFACE_MAX_ROUTE_COUNT), or a
/// router's address is a loopback, multicast or IPv6 unspecified one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RouteTableFull;
