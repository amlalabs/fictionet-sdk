//! Pure smoltcp-compatible interface container types (`Config`, `IpAddrs`,
//! `Route`, `RouteList`, `Routes`, `Context`, `PollResult`, `PollIngressSingleResult`,
//! `SocketStorage`, `SocketHandle`).

#[cfg(feature = "socket-dns")]
use fictionet_core::Stream;
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6, Route4, Route6};
use fictionet_stack::Routing;
use fictionet_stack::facade::micros_to_ms;

use crate::socket::Socket;
use crate::time::Instant;
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// An interface's settings.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct Config {
    /// The seed of the interface's secrets: IP's identification stream,
    /// the keys of TCP's initial sequence numbers and ephemeral ports (RFC
    /// 6528, RFC 6056), and the key of DNS query IDs and source ports (RFC
    /// 5452 section 9.2). Each host needs its own, kept secret: two hosts
    /// with one seed send the same IDs and ports.
    pub random_seed: u64,
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
}

impl Config {
    /// Settings with `hardware_addr` and a seed from the operating system's
    /// randomness, so no two hosts share one by default (RFC 5452 section
    /// 9.2: "Use an unpredictable source port", "Use an unpredictable query
    /// ID"). Without `std` there is no such source: use
    /// [`Config::with_seed`].
    #[cfg(feature = "std")]
    #[must_use]
    pub fn new(hardware_addr: HardwareAddress) -> Self {
        Self::with_seed(hardware_addr, os_seed())
    }

    /// Settings with `hardware_addr` and the seed `random_seed`, which the
    /// caller draws from its platform's randomness.
    #[must_use]
    pub const fn with_seed(hardware_addr: HardwareAddress, random_seed: u64) -> Self {
        Self {
            random_seed,
            hardware_addr,
        }
    }
}

/// 64 bits from the operating system's randomness: a hash under the keys
/// `std` draws from the operating system for each thread, moved on for each
/// call.
#[cfg(feature = "std")]
fn os_seed() -> u64 {
    use core::hash::{BuildHasher, Hasher};
    std::collections::hash_map::RandomState::new()
        .build_hasher()
        .finish()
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
    pub const fn push(&mut self, cidr: IpCidr) -> Result<(), IpCidr> {
        if self.len == IFACE_MAX_ADDR_COUNT {
            return Err(cidr);
        }
        self.view[self.len] = cidr;
        self.len += 1;
        Ok(())
    }

    /// Removes every address.
    pub const fn clear(&mut self) {
        *self = Self::new();
    }

    /// Removes and gives the last address.
    pub const fn pop(&mut self) -> Option<IpCidr> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.view[self.len])
    }

    /// Packs configured IPv4 and IPv6 addresses into fixed CIDR arrays for
    /// [`fictionet_stack`].
    pub(crate) const fn split_cidrs(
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
        let mut i = 0;
        while i < self.len {
            let cidr = self.view[i];
            match cidr.address() {
                IpAddress::Ipv4(a) => {
                    v4[n4] = Cidr4 {
                        address: a.to_bits(),
                        prefix: cidr.prefix_len(),
                    };
                    n4 += 1;
                }
                IpAddress::Ipv6(a) => {
                    v6[n6] = Cidr6 {
                        address: a.to_bits(),
                        prefix: cidr.prefix_len(),
                    };
                    n6 += 1;
                }
            }
            i += 1;
        }
        (v4, n4, v6, n6)
    }
}

impl core::ops::Deref for IpAddrs {
    type Target = [IpCidr];
    #[inline]
    fn deref(&self) -> &[IpCidr] {
        &self.view[..self.len]
    }
}

impl core::ops::DerefMut for IpAddrs {
    #[inline]
    fn deref_mut(&mut self) -> &mut [IpCidr] {
        &mut self.view[..self.len]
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
    pub const fn push(&mut self, route: Route) -> Result<(), Route> {
        if self.len == IFACE_MAX_ROUTE_COUNT {
            return Err(route);
        }
        self.view[self.len] = route;
        self.len += 1;
        Ok(())
    }

    /// Removes and gives the route at `at`, moving the ones after it down.
    ///
    /// # Panics
    ///
    /// When `at` is past the end.
    pub fn remove(&mut self, at: usize) -> Route {
        assert!(at < self.len, "no route at {at}");
        let route = self.view[at];
        self.view.copy_within(at + 1..self.len, at);
        self.len -= 1;
        route
    }

    /// Removes every route.
    pub const fn clear(&mut self) {
        self.len = 0;
    }

    /// Removes and gives the last route.
    pub const fn pop(&mut self) -> Option<Route> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.view[self.len])
    }
}

impl core::ops::Deref for RouteList {
    type Target = [Route];
    #[inline]
    fn deref(&self) -> &[Route] {
        &self.view[..self.len]
    }
}

impl core::ops::DerefMut for RouteList {
    #[inline]
    fn deref_mut(&mut self) -> &mut [Route] {
        &mut self.view[..self.len]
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
                    } else if routing.routes4_len < IFACE_MAX_ROUTE_COUNT {
                        routing.routes4[routing.routes4_len] = Route4 {
                            prefix: prefix.to_bits(),
                            prefix_len: route.cidr.prefix_len(),
                            gateway: via.to_bits(),
                            expires_at,
                        };
                        routing.routes4_len += 1;
                    }
                }
                (IpAddress::Ipv6(prefix), IpAddress::Ipv6(via)) => {
                    if gateway & (route.cidr.prefix_len() == 0) & (routing.gateway6 == 0) {
                        routing.gateway6 = via.to_bits();
                    } else if routing.routes6_len < IFACE_MAX_ROUTE_COUNT {
                        routing.routes6[routing.routes6_len] = Route6 {
                            prefix: prefix.to_bits(),
                            prefix_len: route.cidr.prefix_len(),
                            gateway: via.to_bits(),
                            expires_at,
                        };
                        routing.routes6_len += 1;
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
#[derive(Debug)]
pub struct Context {
    pub(crate) now: Instant,
    pub(crate) addrs: IpAddrs,
    pub(crate) routes: Routes,
    /// The secret key of TCP's ISNs (RFC 6528 section 3): the
    /// interface's seed.
    pub(crate) tcp_key: [u8; 32],
    /// The state of the random stream of ephemeral ports (RFC 6056).
    pub(crate) draw: u64,
    /// Whether the next poll has work before its frames: routes handed
    /// out to change (`routes_mut`), an active open (`connect`), or an
    /// ephemeral port a `connect` drew, to check against the connections in
    /// the set (RFC 6056 section 3.3.1).
    pub(crate) due: bool,
    /// The `ChaCha20` keystream DNS query IDs and source ports are drawn
    /// from (RFC 5452 section 9.2), keyed by [`dns_key`].
    #[cfg(feature = "socket-dns")]
    pub(crate) dns_stream: Stream,
}

/// The key of the DNS keystream: the seed's octets, then a label that sets
/// it apart from TCP's key of the same seed.
#[cfg(feature = "socket-dns")]
pub const fn dns_key(seed: u64) -> [u8; 32] {
    let label = *b"dns query id and port.";
    let mut key = [0; 32];
    let octets = seed.to_le_bytes();
    let mut at = 0;
    while at < 8 {
        key[at] = octets[at];
        at += 1;
    }
    let mut at = 0;
    while at < label.len() {
        key[8 + at] = label[at];
        at += 1;
    }
    key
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
    pub const fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
        let dst = dst_addr.to_bits();
        let mut first = None;
        let mut i = 0;
        while i < self.addrs.len {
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
            i += 1;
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
    pub(crate) const fn ephemeral_port(&mut self) -> u16 {
        fictionet_stack::ephemeral_port(&mut self.draw)
    }

    /// A DNS query ID, uniform over 0 to 65535, and a source port, uniform
    /// over 1024 to 65535 (RFC 5452 section 9.2: "Use an unpredictable
    /// query ID for outgoing queries, utilizing the full range available
    /// (0-65535)", "Use an unpredictable source port"), from the `ChaCha20`
    /// keystream of the interface's seed. None when the keystream has
    /// ended.
    #[cfg(feature = "socket-dns")]
    pub(crate) fn dns_draw(&mut self) -> Option<(u16, u16)> {
        if !self.dns_stream.can_draw(64) {
            return None;
        }
        let id = self.dns_stream.random_below(0x1_0000) as u16;
        let port = 1024 + self.dns_stream.random_below(64512) as u16;
        Some((id, port))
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
