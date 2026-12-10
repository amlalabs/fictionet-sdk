//! Pure smoltcp-compatible interface container types (`Config`, `IpAddrs`,
//! `Route`, `RouteList`, `Routes`, `Context`, `PollResult`, `PollIngressSingleResult`,
//! `SocketStorage`, `SocketHandle`).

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

use fictionet_core::{CookieKey, DhcpSource, DnsSource, IsnKey, PortSource, Stream};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6, Route4, Route6};
use fictionet_layer_link::Sources;
use fictionet_stack::Routing;
use fictionet_stack::facade::micros_to_ms;

use crate::socket::Socket;
use crate::time::Instant;
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// An interface's settings.
///
/// Each consumer of randomness has its own entropy source, moved into it
/// alone: TCP's ISN key, TCP's ephemeral ports, Neighbor Discovery's
/// times, duplicate address detection's nonces, the `DHCPv4` client and DNS.
/// No secret is a function of a value another consumer publishes. Each host
/// needs its own sources, kept secret. A simulation stays reproducible by
/// giving each its own seed.
#[derive(Debug)]
#[non_exhaustive]
pub struct Config {
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out; longer frames are dropped. Defaults to no
    /// limit beyond the protocol's own.
    pub receive_limit: usize,
    /// The key of TCP's initial sequence numbers (RFC 6528).
    pub isn_key: IsnKey,
    /// The secret key of TCP's SYN cookies (RFC 4987 section 3.6), separate
    /// from [`Config::isn_key`]. `None` (the default): no cookies, and a SYN
    /// to a port with no socket in LISTEN is reset. See
    /// [`Config::with_cookie_key`].
    pub cookie_key: Option<CookieKey>,
    /// The source of TCP's ephemeral ports (RFC 6056).
    pub ports: PortSource,
    /// The sources of Neighbor Discovery's random times (RFC 4861) and of
    /// duplicate address detection's nonces (RFC 7527).
    pub link_sources: Sources,
    /// The source of the `DHCPv4` client's transaction ids and jitter
    /// (RFC 2131).
    pub dhcp: DhcpSource,
    /// The source of DNS query ids and source ports (RFC 5452 section 9.2).
    pub dns: DnsSource,
}

impl Config {
    /// Settings with `hardware_addr` and the entropy sources given. The
    /// caller draws each one separately from its platform's randomness
    /// (32 secret random octets each); none may be derived from another.
    /// The stack reads no randomness of its own: the caller gives it all.
    ///
    /// # Examples
    ///
    /// ```
    /// use fictionet_net::iface::{
    ///     Config, DadSource, DhcpSource, DnsSource, IsnKey, LinkSources, NdSource, PortSource,
    /// };
    /// use fictionet_net::wire::HardwareAddress;
    ///
    /// // Each source is 32 secret octets the caller draws from its
    /// // platform's randomness, separately for each. Fixed here, so the
    /// // example repeats.
    /// let config = Config::new(
    ///     HardwareAddress::Ip,
    ///     IsnKey::new([1; 32]),
    ///     PortSource::new([2; 32]),
    ///     LinkSources {
    ///         nd: NdSource::new([3; 32]),
    ///         dad: DadSource::new([6; 32]),
    ///     },
    ///     DhcpSource::new([4; 32]),
    ///     DnsSource::new([5; 32]),
    /// );
    /// assert_eq!(config.hardware_addr, HardwareAddress::Ip);
    /// ```
    #[must_use]
    pub const fn new(
        hardware_addr: HardwareAddress,
        isn_key: IsnKey,
        ports: PortSource,
        link_sources: Sources,
        dhcp: DhcpSource,
        dns: DnsSource,
    ) -> Self {
        Self {
            hardware_addr,
            receive_limit: usize::MAX,
            isn_key,
            cookie_key: None,
            ports,
            link_sources,
            dhcp,
            dns,
        }
    }

    /// Turns on TCP SYN cookies with `key`, drawn from the platform's
    /// randomness separately from every other source.
    ///
    /// A port then stays open between `listen` calls: a SYN that finds no
    /// socket in LISTEN, on a port and address where a connection a socket
    /// accepted is still open (TIME-WAIT included), gets a SYN,ACK with a
    /// cookie, window 0 and only an MSS option, and takes no socket. The
    /// client's next segment after a socket listens is seated in it; until
    /// then the client's segments are dropped without a reply. A cookie is
    /// good for 60 to 120 s. A SYN for a pair in TIME-WAIT gets no cookie.
    /// A client that waits for the server to speak first is seated only if
    /// a socket is in LISTEN when its ACK arrives. The module docs of
    /// [`crate::iface`] list every limit.
    #[must_use]
    pub const fn with_cookie_key(mut self, key: CookieKey) -> Self {
        self.cookie_key = Some(key);
        self
    }
}

#[cfg(test)]
#[allow(clippy::indexing_slicing, clippy::arithmetic_side_effects)]
impl Config {
    /// Settings with `hardware_addr` and every source seeded from the test
    /// number `seed` and its place, so a test run repeats.
    pub(crate) const fn for_test(hardware_addr: HardwareAddress, seed: u64) -> Self {
        const fn of(seed: u64, place: u8) -> [u8; 32] {
            let mut bytes = [place; 32];
            let octets = seed.to_le_bytes();
            let mut at = 0;
            while at < 8 {
                bytes[at] = octets[at];
                at += 1;
            }
            bytes
        }
        Self::new(
            hardware_addr,
            IsnKey::new(of(seed, 1)),
            PortSource::new(of(seed, 2)),
            Sources {
                nd: fictionet_core::NdSource::new(of(seed, 3)),
                dad: fictionet_core::DadSource::new(of(seed, 6)),
            },
            DhcpSource::new(of(seed, 4)),
            DnsSource::new(of(seed, 5)),
        )
    }
}

/// The interface's addresses: a fixed list, as smoltcp's `heapless::Vec`.
#[derive(Debug, Clone, Copy)]
pub struct IpAddrs {
    len: usize,
    view: [IpCidr; IFACE_MAX_ADDR_COUNT],
}

impl IpAddrs {
    pub(crate) const fn new() -> Self {
        let none = IpCidr::new(IpAddress::v4(0, 0, 0, 0), 0);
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

    /// Removes every address.
    pub const fn clear(&mut self) {
        *self = Self::new();
    }

    /// Removes and gives the last address.
    #[allow(clippy::indexing_slicing)]
    pub const fn pop(&mut self) -> Option<IpCidr> {
        if self.len == 0 || self.len > IFACE_MAX_ADDR_COUNT {
            return None;
        }
        self.len = self.len.saturating_sub(1);
        Some(self.view[self.len])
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

impl core::ops::DerefMut for IpAddrs {
    #[inline]
    fn deref_mut(&mut self) -> &mut [IpCidr] {
        let len = self.len.min(self.view.len());
        self.view.get_mut(..len).unwrap_or(&mut [])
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
const IPV4_DEFAULT: IpCidr = IpCidr::new(IpAddress::v4(0, 0, 0, 0), 0);
/// `::/0`.
const IPV6_DEFAULT: IpCidr = IpCidr::new(IpAddress::Ipv6(Ipv6Address::UNSPECIFIED), 0);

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
    const fn new() -> Self {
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

    /// Removes and gives the route at `at`, moving the ones after it down.
    ///
    /// # Panics
    ///
    /// When `at` is past the end.
    #[allow(clippy::panic)]
    pub fn remove(&mut self, at: usize) -> Route {
        assert!(at < self.len, "no route at {at}");
        let Some(&route) = self.view.get(at) else {
            panic!("no route at {at}");
        };
        let end = self.len.min(self.view.len());
        crate::storage::shift_left(&mut self.view, at.saturating_add(1), end, at);
        self.len = self.len.saturating_sub(1);
        route
    }

    /// Removes every route.
    pub const fn clear(&mut self) {
        self.len = 0;
    }

    /// Removes and gives the last route.
    #[allow(clippy::indexing_slicing)]
    pub const fn pop(&mut self) -> Option<Route> {
        if self.len == 0 || self.len > IFACE_MAX_ROUTE_COUNT {
            return None;
        }
        self.len = self.len.saturating_sub(1);
        Some(self.view[self.len])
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

impl core::ops::DerefMut for RouteList {
    #[inline]
    fn deref_mut(&mut self) -> &mut [Route] {
        let len = self.len.min(self.view.len());
        self.view.get_mut(..len).unwrap_or(&mut [])
    }
}

/// The routing table, as smoltcp's: the default routes and the routes to
/// other prefixes, searched by longest prefix and only until each expires.
#[derive(Debug, Clone, Copy)]
pub struct Routes {
    pub(crate) storage: RouteList,
    pub(crate) changed: bool,
}

impl Default for Routes {
    fn default() -> Self {
        Self::new()
    }
}

/// The route table is full.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RouteTableFull;

impl core::fmt::Display for RouteTableFull {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("route table is full")
    }
}

impl core::error::Error for RouteTableFull {}

impl Routes {
    /// An empty table.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            storage: RouteList::new(),
            changed: false,
        }
    }

    /// Changes the routes with `f`.
    pub fn update<F: FnOnce(&mut RouteList)>(&mut self, f: F) {
        f(&mut self.storage);
        self.changed = true;
    }

    /// Sets the IPv4 default route through `gateway`; gives the one it
    /// replaces.
    ///
    /// # Errors
    ///
    /// When the table is full.
    pub fn add_default_ipv4_route(
        &mut self,
        gateway: Ipv4Address,
    ) -> Result<Option<Route>, RouteTableFull> {
        let old = self.remove_default_ipv4_route();
        self.changed = true;
        match self.storage.push(Route::new_ipv4_gateway(gateway)) {
            Ok(()) => Ok(old),
            Err(_) => Err(RouteTableFull),
        }
    }

    /// Sets the IPv6 default route through `gateway`; gives the one it
    /// replaces.
    ///
    /// # Errors
    ///
    /// When the table is full.
    pub fn add_default_ipv6_route(
        &mut self,
        gateway: Ipv6Address,
    ) -> Result<Option<Route>, RouteTableFull> {
        let old = self.remove_default_ipv6_route();
        self.changed = true;
        match self.storage.push(Route::new_ipv6_gateway(gateway)) {
            Ok(()) => Ok(old),
            Err(_) => Err(RouteTableFull),
        }
    }

    /// The IPv4 default route, if any.
    #[must_use]
    pub fn get_default_ipv4_route(&self) -> Option<Route> {
        self.storage.iter().find(|r| r.is_ipv4_gateway()).copied()
    }

    /// The IPv6 default route, if any.
    #[must_use]
    pub fn get_default_ipv6_route(&self) -> Option<Route> {
        self.storage.iter().find(|r| r.is_ipv6_gateway()).copied()
    }

    /// Removes the IPv4 default route; gives it.
    pub fn remove_default_ipv4_route(&mut self) -> Option<Route> {
        let at = self.storage.iter().position(Route::is_ipv4_gateway)?;
        self.changed = true;
        Some(self.storage.remove(at))
    }

    /// Removes the IPv6 default route; gives it.
    pub fn remove_default_ipv6_route(&mut self) -> Option<Route> {
        let at = self.storage.iter().position(Route::is_ipv6_gateway)?;
        self.changed = true;
        Some(self.storage.remove(at))
    }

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
        for route in self.storage.iter() {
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

/// What the sockets read of the interface: its time, addresses and
/// secrets. smoltcp names it `InterfaceInner`.
pub struct Context {
    pub(crate) now: Instant,
    pub(crate) device_ip_mtu: u32,
    pub(crate) addrs: IpAddrs,
    pub(crate) routes: Routes,
    /// The secret key of TCP's ISNs (RFC 6528 section 3), from
    /// [`Config::isn_key`].
    pub(crate) tcp_key: [u8; 32],
    /// The secret key of TCP's SYN cookies, from [`Config::cookie_key`].
    pub(crate) cookie_key: Option<[u8; 32]>,
    /// The `ChaCha20` keystream of ephemeral ports (RFC 6056), from
    /// [`Config::ports`].
    pub(crate) ports: Stream,
    /// Whether the next poll has work before its frames: routes handed
    /// out to change (`routes_mut`), an active open (`connect`), or an
    /// ephemeral port a `connect` drew, to check against the connections in
    /// the set (RFC 6056 section 3.3.1).
    pub(crate) due: bool,
    /// The `ChaCha20` keystream DNS query IDs and source ports are drawn
    /// from (RFC 5452 section 9.2), from [`Config::dns`].
    #[cfg(feature = "socket-dns")]
    pub(crate) dns_stream: Stream,
    /// The `ChaCha20` keystream the `DHCPv4` sockets draw their keys from
    /// (RFC 2131 section 4.1), from [`Config::dhcp`].
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    pub(crate) dhcp_stream: Stream,
}

/// Debug output omits the secret keys and keystreams.
impl core::fmt::Debug for Context {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Context")
            .field("now", &self.now)
            .field("addrs", &self.addrs)
            .field("routes", &self.routes)
            .field("due", &self.due)
            .finish_non_exhaustive()
    }
}

impl Context {
    /// The time of the last poll.
    #[inline]
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The time of the last poll in milliseconds.
    #[inline]
    pub(crate) const fn now_ms(&self) -> u64 {
        micros_to_ms(self.now.total_micros())
    }

    /// The interface's addresses.
    #[inline]
    #[must_use]
    pub fn ip_addrs(&self) -> &[IpCidr] {
        &self.addrs
    }

    /// The first IPv4 address.
    #[inline]
    #[must_use]
    pub fn ipv4_addr(&self) -> Option<Ipv4Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv4(a) => Some(a),
            IpAddress::Ipv6(_) => None,
        })
    }

    /// The first IPv6 address.
    #[inline]
    #[must_use]
    pub fn ipv6_addr(&self) -> Option<Ipv6Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv6(a) => Some(a),
            IpAddress::Ipv4(_) => None,
        })
    }

    /// The IPv4 source address for `dst_addr`: the first configured IPv4
    /// address in the same subnet, else the first IPv4 address.
    #[inline]
    #[must_use]
    #[allow(clippy::indexing_slicing)]
    pub const fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
        let dst = dst_addr.to_bits();
        let mut first = None;
        let limit = if self.addrs.len < IFACE_MAX_ADDR_COUNT {
            self.addrs.len
        } else {
            IFACE_MAX_ADDR_COUNT
        };
        let mut i = 0usize;
        while i < limit {
            let cidr = self.addrs.view[i];
            if let IpAddress::Ipv4(a) = cidr.address() {
                if first.is_none() {
                    first = Some(a);
                }
                let mask = crate::wire::mask4(cidr.prefix_len());
                if (a.to_bits() & mask) == (dst & mask) {
                    return Some(a);
                }
            }
            i = i.saturating_add(1);
        }
        first
    }

    /// Selects an IPv6 source address for `dst_addr` using RFC 6724 Rules 1,
    /// 2, and 8, returning `::1` when `dst_addr` is loopback or the interface
    /// has no configured IPv6 address (matching smoltcp).
    ///
    /// # Panics
    ///
    /// Panics if `dst_addr` is the unspecified address `::`.
    #[must_use]
    #[allow(clippy::panic)]
    pub fn get_source_address_ipv6(&self, dst_addr: &Ipv6Address) -> Ipv6Address {
        assert!(!dst_addr.is_unspecified());
        if dst_addr.is_loopback() {
            return Ipv6Address::LOCALHOST;
        }
        self.select_source_address_ipv6(dst_addr)
            .unwrap_or(Ipv6Address::LOCALHOST)
    }

    /// Internal RFC 6724 IPv6 source selection returning `None` when the
    /// interface has no eligible IPv6 address.
    fn select_source_address_ipv6(&self, dst_addr: &Ipv6Address) -> Option<Ipv6Address> {
        let (_, _, v6, n6) = self.addrs.split_cidrs();
        fictionet_stack::select_source6(&v6, n6, dst_addr.to_bits()).map(Ipv6Address::from_bits)
    }

    /// The source for `destination`: an address on its network, else the
    /// best matching address of its family (RFC 6724 for IPv6).
    #[inline]
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        match destination {
            IpAddress::Ipv4(d) => self.get_source_address_ipv4(d).map(IpAddress::Ipv4),
            IpAddress::Ipv6(d) => {
                if d.is_unspecified() {
                    return self.ipv6_addr().map(IpAddress::Ipv6);
                }
                self.select_source_address_ipv6(d).map(IpAddress::Ipv6)
            }
        }
    }

    /// An ephemeral port for an active open that names none (RFC 6056
    /// section 3.3.1).
    #[inline]
    pub(crate) fn ephemeral_port(&mut self) -> u16 {
        fictionet_stack::ephemeral_port(&mut self.ports)
    }

    /// A DNS query ID, uniform over 0 to 65535, a source port, uniform
    /// over 1024 to 65535 (RFC 5452 section 9.2: "Use an unpredictable
    /// query ID for outgoing queries, utilizing the full range available
    /// (0-65535)", "Use an unpredictable source port"), and 256 uniform
    /// bits for the case of the query name's letters
    /// (draft-vixie-dnsext-dns0x20), from the `ChaCha20` keystream of
    /// [`Config::dns`]. None when the keystream has ended.
    #[cfg(feature = "socket-dns")]
    pub(crate) fn dns_draw(&mut self) -> Option<fictionet_engine_dns::Draw> {
        if !self.dns_stream.can_draw(96) {
            return None;
        }
        let id = self.dns_stream.random_below(0x1_0000) as u16;
        let port = 1024u16.saturating_add(self.dns_stream.random_below(64512) as u16);
        let mut case = [0; 32];
        self.dns_stream.fill(&mut case);
        Some(fictionet_engine_dns::Draw { id, port, case })
    }
}

/// What a poll did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PollResult {
    /// Nothing a socket can see.
    None,
    /// A socket may have changed.
    SocketStateChanged,
}

/// What `Interface::poll_ingress_single` did, matching smoltcp 0.14.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PollIngressSingleResult {
    /// No packet was waiting in the device.
    None,
    /// One packet was processed, with no socket state change.
    PacketProcessed,
    /// One packet was processed and at least one socket may have changed.
    SocketStateChanged,
}

/// A place for one socket in a `SocketSet`: holds a socket in place with
/// zero heap allocation, matching smoltcp's `SocketStorage`.
#[derive(Debug, Default)]
pub struct SocketStorage<'a> {
    pub(crate) socket: Option<Socket<'a>>,
}

impl SocketStorage<'_> {
    /// An empty place.
    pub const EMPTY: Self = Self { socket: None };
}

/// A socket's handle in its `SocketSet`. A removed socket's handle may be
/// reused by the next socket added.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct SocketHandle(pub(crate) usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}
