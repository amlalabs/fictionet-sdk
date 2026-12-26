//! The addresses and routes an interface is given, kept as given, and what
//! IP takes from them: its addresses of each family and its routing.

use fictionet_core::{Address, micros_to_ms};

use crate::routes::is_unicast6;
use crate::{
    ADDRESSES, Cidr4, Cidr6, NO_CIDR4, NO_CIDR6, NO_ROUTE4, NO_ROUTE6, ROUTES, Route4, Route6,
};

/// The most addresses an interface is given: as many of each family as IP
/// holds.
pub const IFACE_MAX_ADDR_COUNT: usize = 2 * ADDRESSES;

/// The most routes an interface is given: as many as IP's table of static
/// routes of one family.
pub const IFACE_MAX_ROUTE_COUNT: usize = ROUTES;

/// An address and the length of its network prefix, as given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GivenCidr {
    /// The address.
    pub address: Address,
    /// The prefix length.
    pub prefix_len: u8,
}

/// An empty place in a list of addresses.
pub const NO_GIVEN_CIDR: GivenCidr = GivenCidr {
    address: Address::V4([0; 4]),
    prefix_len: 0,
};

/// A prefix reached through a router, as given. The times are in
/// microseconds of the interface's clock.
#[derive(Clone, Copy, Debug)]
pub struct GivenRoute {
    /// The prefix.
    pub cidr: GivenCidr,
    /// The router it is reached through.
    pub via_router: Address,
    /// Until when the route is preferred; `None` for ever. Kept, never
    /// read: IP prefers no route over another.
    pub preferred_until: Option<i64>,
    /// When the route expires; `None` for never.
    pub expires_at: Option<i64>,
}

/// An empty place in a list of routes.
pub const NO_GIVEN_ROUTE: GivenRoute = GivenRoute {
    cidr: NO_GIVEN_CIDR,
    via_router: Address::V4([0; 4]),
    preferred_until: None,
    expires_at: None,
};

/// What IP routes by.
///
/// The IPv4 and IPv6 default gateways (`0` for none), and the static
/// routes IP searches before them, longest prefix first and only until
/// each expires. Under `any_ip` a static route whose gateway is one of the
/// host's own addresses makes IP take datagrams for its prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Routing {
    /// The IPv4 default gateway, or `0`.
    pub gateway4: u32,
    /// The IPv6 default router, or `0` for the one Router Discovery finds.
    pub gateway6: u128,
    /// The static IPv4 routes, the first `routes4_len` of them.
    pub routes4: [Route4; IFACE_MAX_ROUTE_COUNT],
    /// How many of `routes4` are routes.
    pub routes4_len: usize,
    /// The static IPv6 routes, the first `routes6_len` of them.
    pub routes6: [Route6; IFACE_MAX_ROUTE_COUNT],
    /// How many of `routes6` are routes.
    pub routes6_len: usize,
}

impl Routing {
    /// No gateway and no static route.
    pub const NONE: Self = Self {
        gateway4: 0,
        gateway6: 0,
        routes4: [NO_ROUTE4; IFACE_MAX_ROUTE_COUNT],
        routes4_len: 0,
        routes6: [NO_ROUTE6; IFACE_MAX_ROUTE_COUNT],
        routes6_len: 0,
    };
}

/// Whether `a` and `b` are the same address.
const fn same_address(a: Address, b: Address) -> bool {
    match (a, b) {
        (Address::V4(x), Address::V4(y)) => u32::from_be_bytes(x) == u32::from_be_bytes(y),
        (Address::V6(x), Address::V6(y)) => u128::from_be_bytes(x) == u128::from_be_bytes(y),
        _ => false,
    }
}

/// Whether the address can be used as a configured gateway.
pub(crate) const fn gateway_valid(address: Address, local: bool) -> bool {
    match address {
        Address::V4(a) => {
            let address = u32::from_be_bytes(a);
            (address >> 24 != 127) & (address >> 28 != 14)
        }
        Address::V6(a) => is_unicast6(u128::from_be_bytes(a)) & !local,
    }
}

/// The addresses an interface was given, in the order given.
#[derive(Clone, Copy, Debug)]
pub struct GivenAddrs {
    len: usize,
    view: [GivenCidr; IFACE_MAX_ADDR_COUNT],
}

impl GivenAddrs {
    /// No address.
    pub const NONE: Self = Self {
        len: 0,
        view: [NO_GIVEN_CIDR; IFACE_MAX_ADDR_COUNT],
    };

    /// `cidrs` as one list; `None` for more than [`IFACE_MAX_ADDR_COUNT`].
    #[must_use]
    pub const fn of(cidrs: &[GivenCidr]) -> Option<Self> {
        if cidrs.len() > IFACE_MAX_ADDR_COUNT {
            return None;
        }
        let mut list = Self::NONE;
        let mut i = 0;
        while i < cidrs.len() {
            list.view[i] = cidrs[i];
            i += 1;
        }
        list.len = cidrs.len();
        Some(list)
    }

    /// The addresses, in the order given.
    #[must_use]
    pub fn as_slice(&self) -> &[GivenCidr] {
        let len = if self.len < IFACE_MAX_ADDR_COUNT {
            self.len
        } else {
            IFACE_MAX_ADDR_COUNT
        };
        &self.view[..len]
    }

    /// Whether one of the addresses is `address`.
    #[must_use]
    pub fn holds(&self, address: Address) -> bool {
        let own = self.as_slice();
        let mut i = 0;
        while i < own.len() {
            if same_address(own[i].address, address) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The IPv4 and the IPv6 addresses, each family in the order given:
    /// the first `n4` of `v4` and the first `n6` of `v6`.
    #[must_use]
    pub fn split(
        &self,
    ) -> (
        [Cidr4; IFACE_MAX_ADDR_COUNT],
        usize,
        [Cidr6; IFACE_MAX_ADDR_COUNT],
        usize,
    ) {
        let mut v4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        let mut n4 = 0;
        let mut v6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        let mut n6 = 0;
        let own = self.as_slice();
        let mut i = 0;
        while i < own.len() {
            let cidr = own[i];
            match cidr.address {
                Address::V4(a) => {
                    if n4 < IFACE_MAX_ADDR_COUNT {
                        v4[n4] = Cidr4 {
                            address: u32::from_be_bytes(a),
                            prefix: cidr.prefix_len,
                        };
                        n4 += 1;
                    }
                }
                Address::V6(a) => {
                    if n6 < IFACE_MAX_ADDR_COUNT {
                        v6[n6] = Cidr6 {
                            address: u128::from_be_bytes(a),
                            prefix: cidr.prefix_len,
                        };
                        n6 += 1;
                    }
                }
            }
            i += 1;
        }
        (v4, n4, v6, n6)
    }
}

/// The routes an interface was given, in the order given.
#[derive(Clone, Copy, Debug)]
pub struct GivenRoutes {
    len: usize,
    view: [GivenRoute; IFACE_MAX_ROUTE_COUNT],
}

impl GivenRoutes {
    /// No route.
    pub const NONE: Self = Self {
        len: 0,
        view: [NO_GIVEN_ROUTE; IFACE_MAX_ROUTE_COUNT],
    };

    /// `routes` as one list; `None` for more than [`IFACE_MAX_ROUTE_COUNT`]
    /// or for a loopback, multicast or unspecified IPv6 gateway.
    #[must_use]
    pub const fn of(routes: &[GivenRoute]) -> Option<Self> {
        if routes.len() > IFACE_MAX_ROUTE_COUNT {
            return None;
        }
        let mut list = Self::NONE;
        let mut i = 0;
        while i < routes.len() {
            if !gateway_valid(routes[i].via_router, false) {
                return None;
            }
            list.view[i] = routes[i];
            i += 1;
        }
        list.len = routes.len();
        Some(list)
    }

    /// The routes, in the order given.
    #[must_use]
    pub fn as_slice(&self) -> &[GivenRoute] {
        let len = if self.len < IFACE_MAX_ROUTE_COUNT {
            self.len
        } else {
            IFACE_MAX_ROUTE_COUNT
        };
        &self.view[..len]
    }

    /// Whether the gateways are valid with these interface addresses.
    /// A more specific route through an address held here can name a
    /// local prefix for `any_ip`.
    #[must_use]
    pub fn gateways_valid(&self, own: &GivenAddrs) -> bool {
        let routes = self.as_slice();
        let mut at = 0;
        while at < routes.len() {
            let route = routes[at];
            let local_default = route.cidr.prefix_len == 0 && own.holds(route.via_router);
            if !gateway_valid(route.via_router, local_default) {
                return false;
            }
            at += 1;
        }
        true
    }

    /// What IP routes by, for a host holding `own`. A default route that
    /// never expires and goes through a router other than one of `own`'s
    /// addresses is IP's default gateway (the first of each family); every
    /// other route goes in IP's table of static routes, which IP searches
    /// by longest prefix, and which `any_ip` reads for routes that point at
    /// the host's own addresses. A route of one family through a router of
    /// the other is left out. Expiry is IP's, in whole milliseconds: a
    /// route kept through the microsecond `expires_at` is kept through its
    /// millisecond.
    #[must_use]
    pub fn routing(&self, own: &GivenAddrs) -> Routing {
        let mut routing = Routing::NONE;
        let list = self.as_slice();
        let mut i = 0;
        while i < list.len() {
            let route = list[i];
            let held = own.holds(route.via_router);
            let expires_at = match route.expires_at {
                Some(t) => micros_to_ms(t).saturating_add(1),
                None => u64::MAX,
            };
            let gateway = !held & route.expires_at.is_none();
            match (route.cidr.address, route.via_router) {
                (Address::V4(prefix), Address::V4(via)) => {
                    if gateway & (route.cidr.prefix_len == 0) & (routing.gateway4 == 0) {
                        routing.gateway4 = u32::from_be_bytes(via);
                    } else if routing.routes4_len < IFACE_MAX_ROUTE_COUNT {
                        routing.routes4[routing.routes4_len] = Route4 {
                            prefix: u32::from_be_bytes(prefix),
                            prefix_len: route.cidr.prefix_len,
                            gateway: u32::from_be_bytes(via),
                            expires_at,
                        };
                        routing.routes4_len += 1;
                    }
                }
                (Address::V6(prefix), Address::V6(via)) => {
                    if gateway & (route.cidr.prefix_len == 0) & (routing.gateway6 == 0) {
                        routing.gateway6 = u128::from_be_bytes(via);
                    } else if routing.routes6_len < IFACE_MAX_ROUTE_COUNT {
                        routing.routes6[routing.routes6_len] = Route6 {
                            prefix: u128::from_be_bytes(prefix),
                            prefix_len: route.cidr.prefix_len,
                            gateway: u128::from_be_bytes(via),
                            expires_at,
                        };
                        routing.routes6_len += 1;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        routing
    }
}
