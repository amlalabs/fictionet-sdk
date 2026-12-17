//! The interface's settings, addresses and routes (`Config`, `IpAddrs`,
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

use fictionet_core::{CookieKey, IsnKey, PortSource};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6, Route4, Route6};
use fictionet_layer_link::Sources;
use fictionet_stack::Routing;
use fictionet_stack::facade::micros_to_ms;

use crate::time::Instant;
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// An interface's settings, from [`Config`](crate::Config).
#[derive(Debug)]
pub struct Config {
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out; longer frames are dropped.
    pub receive_limit: usize,
    /// The key of TCP's initial sequence numbers (RFC 6528).
    pub isn_key: IsnKey,
    /// The secret key of TCP's SYN cookies (RFC 4987 section 3.6). `None`:
    /// no cookies.
    pub cookie_key: Option<CookieKey>,
    /// The source of TCP's ephemeral ports (RFC 6056).
    pub ports: PortSource,
    /// The sources of Neighbor Discovery's random times (RFC 4861) and of
    /// duplicate address detection's nonces (RFC 7527).
    pub link_sources: Sources,
}

/// The interface's addresses: a fixed list, as smoltcp's `heapless::Vec`.
#[derive(Debug, Clone, Copy)]
pub struct IpAddrs {
    len: usize,
    view: [IpCidr; IFACE_MAX_ADDR_COUNT],
}

impl IpAddrs {
    pub(crate) const fn new() -> Self {
        let none = IpCidr::IPV4_DEFAULT;
        Self {
            len: 0,
            view: [none; IFACE_MAX_ADDR_COUNT],
        }
    }

    /// Adds `cidr` at the end.
    ///
    /// # Errors
    ///
    /// `cidr` back when the list is full.
    #[allow(clippy::indexing_slicing)]
    pub const fn push(&mut self, cidr: IpCidr) -> Result<(), IpCidr> {
        if self.len >= IFACE_MAX_ADDR_COUNT {
            return Err(cidr);
        }
        self.view[self.len] = cidr;
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    /// Packs configured IPv4 and IPv6 addresses into fixed CIDR arrays for
    /// [`fictionet_stack`].
    pub(crate) fn split_cidrs(
        &self,
    ) -> (
        [Cidr4; IFACE_MAX_ADDR_COUNT],
        usize,
        [Cidr6; IFACE_MAX_ADDR_COUNT],
        usize,
    ) {
        let mut v4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        let mut n4 = 0usize;
        let mut v6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        let mut n6 = 0usize;
        for &cidr in self.view.iter().take(self.len) {
            match cidr.address() {
                IpAddress::Ipv4(a) => {
                    if let Some(slot) = v4.get_mut(n4) {
                        *slot = Cidr4 {
                            address: a.to_bits(),
                            prefix: cidr.prefix_len(),
                        };
                        n4 = n4.saturating_add(1);
                    }
                }
                IpAddress::Ipv6(a) => {
                    if let Some(slot) = v6.get_mut(n6) {
                        *slot = Cidr6 {
                            address: a.to_bits(),
                            prefix: cidr.prefix_len(),
                        };
                        n6 = n6.saturating_add(1);
                    }
                }
            }
        }
        (v4, n4, v6, n6)
    }
}

impl core::ops::Deref for IpAddrs {
    type Target = [IpCidr];
    #[inline]
    fn deref(&self) -> &[IpCidr] {
        let len = self.len.min(self.view.len());
        self.view.get(..len).unwrap_or(&[])
    }
}

/// The most routes an interface holds: as many as IP's table of static
/// routes of one family.
pub const IFACE_MAX_ROUTE_COUNT: usize = fictionet_stack::IFACE_MAX_ROUTE_COUNT;

/// A prefix of addresses reached through a router, as smoltcp's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Route {
    /// The prefix.
    pub cidr: IpCidr,
    /// The router it is reached through.
    pub via_router: IpAddress,
    /// Until when the route is preferred; `None` means forever. Kept for
    /// smoltcp's shape: IP prefers no route over another.
    pub preferred_until: Option<Instant>,
    /// When the route expires; `None` means forever.
    pub expires_at: Option<Instant>,
}

/// `0.0.0.0/0`.
const IPV4_DEFAULT: IpCidr = IpCidr::IPV4_DEFAULT;
/// `::/0`.
const IPV6_DEFAULT: IpCidr = IpCidr::IPV6_DEFAULT;

impl Route {
    /// A route to `0.0.0.0/0` through `gateway` that never expires.
    #[must_use]
    pub const fn new_ipv4_gateway(gateway: Ipv4Address) -> Self {
        Self {
            cidr: IPV4_DEFAULT,
            via_router: IpAddress::Ipv4(gateway),
            preferred_until: None,
            expires_at: None,
        }
    }

    /// A route to `::/0` through `gateway` that never expires.
    #[must_use]
    pub const fn new_ipv6_gateway(gateway: Ipv6Address) -> Self {
        Self {
            cidr: IPV6_DEFAULT,
            via_router: IpAddress::Ipv6(gateway),
            preferred_until: None,
            expires_at: None,
        }
    }

    /// Whether the route is the IPv4 default route.
    #[must_use]
    pub fn is_ipv4_gateway(&self) -> bool {
        self.cidr == IPV4_DEFAULT
    }

    /// Whether the route is the IPv6 default route.
    #[must_use]
    pub fn is_ipv6_gateway(&self) -> bool {
        self.cidr == IPV6_DEFAULT
    }
}

/// The interface's routes: a fixed list, as smoltcp's `heapless::Vec`.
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
    pub const fn push(&mut self, route: Route) -> Result<(), Route> {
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

/// The route table is full.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RouteTableFull;

impl RouteList {
    /// The routes as [`Stack::configure`] takes them. A default route that
    /// never expires and goes through a router other than one of `own`'s
    /// addresses is IP's default gateway (the first of each family); every
    /// other route goes in IP's table of static routes, which IP searches
    /// by longest prefix, and which `any_ip` reads for routes that point at
    /// the host's own addresses. Expiry is IP's, in whole milliseconds: a
    /// route that smoltcp keeps through the microsecond `expires_at` is kept
    /// through its millisecond.
    ///
    /// [`Stack::configure`]: fictionet_stack::Stack::configure
    pub(crate) fn routing(&self, own: &[IpCidr]) -> Routing {
        let mut routing = Routing::NONE;
        for route in self.iter() {
            let held = own.iter().any(|c| c.address() == route.via_router);
            let expires_at = match route.expires_at {
                Some(t) => micros_to_ms(t.total_micros()).saturating_add(1),
                None => u64::MAX,
            };
            let gateway = !held & route.expires_at.is_none();
            match (route.cidr.address(), route.via_router) {
                (IpAddress::Ipv4(prefix), IpAddress::Ipv4(via)) => {
                    if gateway & (route.cidr.prefix_len() == 0) & (routing.gateway4 == 0) {
                        routing.gateway4 = via.to_bits();
                    } else if let Some(slot) = routing.routes4.get_mut(routing.routes4_len) {
                        *slot = Route4 {
                            prefix: prefix.to_bits(),
                            prefix_len: route.cidr.prefix_len(),
                            gateway: via.to_bits(),
                            expires_at,
                        };
                        routing.routes4_len = routing.routes4_len.saturating_add(1);
                    }
                }
                (IpAddress::Ipv6(prefix), IpAddress::Ipv6(via)) => {
                    if gateway & (route.cidr.prefix_len() == 0) & (routing.gateway6 == 0) {
                        routing.gateway6 = via.to_bits();
                    } else if let Some(slot) = routing.routes6.get_mut(routing.routes6_len) {
                        *slot = Route6 {
                            prefix: prefix.to_bits(),
                            prefix_len: route.cidr.prefix_len(),
                            gateway: via.to_bits(),
                            expires_at,
                        };
                        routing.routes6_len = routing.routes6_len.saturating_add(1);
                    }
                }
                _ => {}
            }
        }
        routing
    }
}
