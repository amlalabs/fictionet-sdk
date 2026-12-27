//! What a [`Net`](crate::Net) is made from and answers with: the entropy
//! sources, routes, the element types of the arenas
//! [`net_storage!`](crate::net_storage) declares, the arenas' sizes for a
//! link MTU, and what a poll did.
//!
//! The interface itself is the network's own. [`Net`](crate::Net) has the
//! calls on it, and lends neither it nor its sockets.
//!
//! - An IPv6 address on Ethernet is tested for duplicates before it is used
//!   (RFC 4862 section 5.4); frames shorter than Ethernet's minimum are
//!   padded to 60 octets (RFC 894).
//! - The IP reassembly and ICMP message arenas are sized for a link MTU
//!   chosen at compile time
//!   ([`Builder::ip_arenas`](crate::net::Builder::ip_arenas)); the standard
//!   ones are for 1500 octets.
//! - There is no `random_seed`: each use of randomness has its own secret
//!   source in [`Config`](crate::Config), drawn by the caller.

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

mod arenas;
mod build;
mod fixed;
#[cfg(feature = "alloc")]
mod owned;
mod types;

use fictionet_core::Address;
use fictionet_stack::sockets::SocketSet;

pub(crate) use arenas::InitError;
pub use arenas::{Arena, BorrowTcp, BorrowUdp, Buf, Runs, TcpRow, UdpRow};
pub(crate) use build::SetKeys;
/// The element types of the TCP run and reset arenas, and the empty reset.
pub use fictionet_layer_tcp::{NO_RESET, Owed as TcpOwed, Run as TcpRun};
/// Why a UDP socket could not acquire the interface's IPv4 address.
pub use fictionet_layer_udp::BootstrapRefusal;
/// The element type of the UDP queue entry arena.
pub use fictionet_layer_udp::Meta as UdpMeta;
/// What a poll did.
pub use fictionet_stack::iface::{PollIngressSingleResult, PollResult};
/// The ends of a socket, the arenas' lengths and element types, and errors.
pub use fictionet_stack::sockets::{
    Endpoint, Full, InvalidHandle, LayoutError, ListenEndpoint, SocketLayout, TcpEntry, UdpEntry,
};
/// What a [`Net`](crate::Net)'s two memory types are, for code over any of them.
pub use fictionet_stack::sockets::{TcpMemory, UdpMemory};
/// What an interface's arenas take: the octets of IP's reassembly and ICMP
/// message arenas for a link MTU, the standard ones (for a 1500-octet link),
/// and the largest MTU a pair of them takes.
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, arena_mtu, message_arena, reassembly_arena,
};
pub(crate) use fixed::set_on;
pub use fixed::{SocketArenas, tcp_row, udp_row};
#[cfg(feature = "alloc")]
pub(crate) use owned::owned_on;
#[cfg(feature = "alloc")]
pub use owned::{OwnedTcp, OwnedTcpRow, OwnedUdp, OwnedUdpRow};

use crate::phy::Device;
use crate::time::{Duration, Instant};
use crate::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};
use fictionet_stack::{GivenCidr, GivenRoute};

/// The entropy sources, one per consumer of randomness.
pub use fictionet_core::{
    CookieKey, DadSource, DhcpSource, DnsSource, Ipv4IdKey, IsnKey, NdSource, PortSource,
    UdpPortSource,
};
pub use fictionet_layer_link::Sources as LinkSources;
pub(crate) use types::{Config, RouteTableFull};
pub use types::{IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, IpAddrs, Route, RouteList};

/// The stack refused the device [`InterfaceOf::new`] was given: its IP MTU
/// is below 68 octets or past what the link takes, or on Ethernet the
/// hardware address is all-zero or multicast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DeviceRefused;

/// [`InterfaceOf::set_hardware_addr`] refused the address: it is not of the
/// interface's medium, or on Ethernet it is all-zero or multicast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct HardwareAddrRefused;

/// [`InterfaceOf::set_ip_addrs`] refused the addresses: one is an address
/// a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291 sections 2.5
/// and 2.7), an IPv6 address was given on a link whose IP MTU is under
/// 1280 octets (RFC 8200 section 5), or there are more than four addresses
/// of one family (at most [`IFACE_MAX_ADDR_COUNT`] in all).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AddressRefused;

/// A network interface on the stack.
///
/// Its IP reassembly arena holds `R` octets and its ICMP message arena
/// `MB`: the largest link MTU it uses is
/// [`arena_mtu(R, MB)`][arena_mtu]. For a link of `mtu`, `R` is
/// [`reassembly_arena(mtu)`][reassembly_arena] and `MB` is
/// [`message_arena(mtu)`][message_arena].
#[derive(Clone)]
pub(crate) struct InterfaceOf<const R: usize, const MB: usize> {
    core: fictionet_stack::iface::InterfaceOf<R, MB>,
}

impl<const R: usize, const MB: usize> core::fmt::Debug for InterfaceOf<R, MB> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("hardware", &self.hardware_addr())
            .field("addrs", &self.ip_addrs())
            .finish_non_exhaustive()
    }
}

/// The stack's address of a wire address.
#[must_use]
pub const fn address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

/// An address as the stack keeps it.
const fn given_of(cidr: IpCidr) -> GivenCidr {
    GivenCidr {
        address: address_of(cidr.address()),
        prefix_len: cidr.prefix_len(),
    }
}

/// An address the stack keeps, on the wire.
const fn cidr_of(cidr: GivenCidr) -> IpCidr {
    IpCidr::of_parts(ip_of(cidr.address), cidr.prefix_len)
}

/// The microseconds of an optional instant.
const fn micros_of(t: Option<Instant>) -> Option<i64> {
    match t {
        Some(t) => Some(t.total_micros()),
        None => None,
    }
}

/// The instant of optional microseconds.
const fn instant_of(micros: Option<i64>) -> Option<Instant> {
    match micros {
        Some(m) => Some(Instant::from_micros(m)),
        None => None,
    }
}

/// A route as the stack keeps it.
const fn given_route_of(route: Route) -> GivenRoute {
    GivenRoute {
        cidr: given_of(route.cidr),
        via_router: address_of(route.via_router),
        preferred_until: micros_of(route.preferred_until),
        expires_at: micros_of(route.expires_at),
    }
}

/// A route the stack keeps, as the caller gave it.
const fn route_of(route: GivenRoute) -> Route {
    Route {
        cidr: cidr_of(route.cidr),
        via_router: ip_of(route.via_router),
        preferred_until: instant_of(route.preferred_until),
        expires_at: instant_of(route.expires_at),
    }
}

/// The wire address of a stack address.
#[must_use]
pub const fn ip_of(a: Address) -> IpAddress {
    match a {
        Address::V4(o) => IpAddress::Ipv4(Ipv4Address::from_octets(o)),
        Address::V6(o) => IpAddress::Ipv6(Ipv6Address::from_octets(o)),
    }
}

impl<const R: usize, const MB: usize> InterfaceOf<R, MB> {
    /// An interface on `device`, with no addresses.
    ///
    /// # Errors
    ///
    /// `DeviceRefused` when the device IP MTU is below 68 octets or past
    /// what the link takes, or on Ethernet the hardware address is
    /// all-zero or multicast.
    pub fn new<D: Device + ?Sized>(
        config: Config,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, DeviceRefused> {
        let address = match config.hardware_addr {
            HardwareAddress::Ethernet(a) => Some(a.0),
            HardwareAddress::Ip => None,
        };
        let Some(mut below) = fictionet_stack::iface::InterfaceOf::new(
            address,
            config.link_sources,
            config.ports,
            config.ipv4_ids,
            device,
            now,
        ) else {
            return Err(DeviceRefused);
        };
        below.stack_mut().set_receive_limit(config.receive_limit);
        Ok(Self { core: below })
    }

    /// Brings the interface and `sockets` to `timestamp`: runs maintenance,
    /// drains every frame the device received, and sends every frame the
    /// layers owe. The stack's poll, over the set.
    #[inline]
    pub fn poll<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll(timestamp, device, sockets)
    }

    /// Takes at most one frame the device received.
    pub fn poll_ingress_single<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        self.core.poll_ingress_single(timestamp, device, sockets)
    }

    /// Pulls what the layers owe up and sends the frames the interface and
    /// `sockets` owe, receiving none.
    pub fn poll_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll_egress(timestamp, device, sockets)
    }

    /// Runs bounded interface maintenance at `timestamp`: clamps time (the
    /// clock of `sockets` moves with it), applies pending route updates, and
    /// pulls what the layers owe up.
    pub fn poll_maintenance<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        sockets: &mut SocketSet<TM, UM>,
    ) {
        self.core.poll_maintenance(timestamp, sockets);
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        sockets: &SocketSet<TM, UM>,
    ) -> Option<Instant> {
        self.core.poll_at(timestamp, sockets)
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        sockets: &SocketSet<TM, UM>,
    ) -> Option<Duration> {
        self.core.poll_delay(timestamp, sockets)
    }

    /// What a TCP `connect` takes: what the sockets read of the interface,
    /// and the stack, which chooses the source.
    pub const fn context_and_stack(
        &mut self,
    ) -> (
        &mut fictionet_stack::iface::Context,
        &fictionet_stack::Stack<R, MB>,
    ) {
        self.core.context_and_stack()
    }

    /// The stack's interface.
    #[must_use]
    pub const fn core(&self) -> &fictionet_stack::iface::InterfaceOf<R, MB> {
        &self.core
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        match self.core.stack().hardware_addr() {
            Some(address) => HardwareAddress::Ethernet(EthernetAddress(address)),
            None => HardwareAddress::Ip,
        }
    }

    /// Updates the interface's hardware address.
    ///
    /// # Errors
    ///
    /// `HardwareAddrRefused`, with nothing changed, when `addr` does not
    /// match the interface's medium, or on Ethernet is all-zero or
    /// multicast.
    pub const fn set_hardware_addr(
        &mut self,
        addr: HardwareAddress,
    ) -> Result<(), HardwareAddrRefused> {
        let address = match addr {
            HardwareAddress::Ethernet(eth) => Some(eth.0),
            HardwareAddress::Ip => None,
        };
        if self.core.stack_mut().set_hardware_addr(address) {
            Ok(())
        } else {
            Err(HardwareAddrRefused)
        }
    }

    /// Learns that the neighbour `address` is at `link` (RFC 826's merge,
    /// as for an ARP packet from it): a DHCP server's reply to the address
    /// it gives a client that cannot answer ARP for it yet (RFC 2131
    /// section 4.1). What in `sockets` waited for a link address may go
    /// again.
    pub fn learn_neighbour4<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        address: Ipv4Address,
        link: EthernetAddress,
        sockets: &mut SocketSet<TM, UM>,
    ) {
        self.core
            .stack_mut()
            .learn_neighbour4(sockets, address.to_bits(), link.0);
    }

    /// The interface's addresses.
    #[must_use]
    pub fn ip_addrs(&self) -> IpAddrs {
        let mut list = IpAddrs::new();
        for &given in self.core.ip_addrs() {
            let _ = list.push(cidr_of(given));
        }
        list
    }

    /// The source for `destination`, of the addresses the host holds now:
    /// one on its network, else the best of its family (RFC 6724 for IPv6).
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        self.core
            .stack()
            .source_for(address_of(*destination))
            .map(ip_of)
    }

    /// Replaces the addresses with `cidrs`, and tells the sockets.
    ///
    /// On its own this call does not pull the link's address notices into IP:
    /// a new IPv6 address on a link with no address test reaches IP at the
    /// next [`Self::poll_maintenance`] or [`Self::poll`].
    /// [`crate::Net::set_ip_addrs`] runs that maintenance itself.
    ///
    /// # Errors
    ///
    /// `AddressRefused`, with the addresses as they were, for more than
    /// half of [`IFACE_MAX_ADDR_COUNT`] in one family, an address a host may
    /// not hold, or an IPv6 address on a link whose IP MTU is under 1280.
    #[allow(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "`at` is below both lengths; Aeneas translates no zip"
    )]
    pub fn set_ip_addrs<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        cidrs: &[IpCidr],
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Result<(), AddressRefused> {
        // One more place than the stack holds, so a longer list reaches its check.
        let mut list = [fictionet_stack::NO_GIVEN_CIDR; IFACE_MAX_ADDR_COUNT + 1];
        let count = cidrs.len().min(list.len());
        let mut at = 0;
        while at < count {
            list[at] = given_of(cidrs[at]);
            at += 1;
        }
        if self
            .core
            .set_ip_addrs(list.get(..count).unwrap_or(&[]), socket_set)
        {
            Ok(())
        } else {
            Err(AddressRefused)
        }
    }

    /// The routes.
    #[must_use]
    pub fn routes(&self) -> RouteList {
        let mut list = RouteList::new();
        for &given in self.core.routes() {
            let _ = list.push(route_of(given));
        }
        list
    }

    /// Replaces the routes with `routes`, from the next poll on.
    ///
    /// # Errors
    ///
    /// `RouteTableFull`, with the routes as they were, for more than
    /// [`IFACE_MAX_ROUTE_COUNT`], or a route with an invalid gateway.
    #[allow(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "`at` is below both lengths; Aeneas translates no zip"
    )]
    pub fn set_routes(&mut self, routes: &[Route]) -> Result<(), RouteTableFull> {
        // One more place than the stack holds, so a longer list reaches its check.
        let mut list = [fictionet_stack::NO_GIVEN_ROUTE; IFACE_MAX_ROUTE_COUNT + 1];
        let count = routes.len().min(list.len());
        let mut at = 0;
        while at < count {
            list[at] = given_route_of(routes[at]);
            at += 1;
        }
        if self.core.set_routes(list.get(..count).unwrap_or(&[])) {
            Ok(())
        } else {
            Err(RouteTableFull)
        }
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.core.stack().receive_limit()
    }

    /// Sets the longest frame the interface takes.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.core.stack_mut().set_receive_limit(limit);
    }

    /// The packet reassembly timeout.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        self.core.stack().reassembly_timeout()
    }

    /// Sets the packet reassembly timeout. IP refuses zero and timeouts
    /// above `u64::MAX / 2` milliseconds; then the timeout stays as it was.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        let _ = self.core.stack_mut().set_reassembly_timeout(timeout);
    }

    /// Turns `any_ip` on or off: with it on, the interface takes a unicast
    /// packet for an address it does not hold when the longest-prefix route
    /// to that address goes through one of its own addresses. It is
    /// outside the RFC host model (RFC 1122 section 3.2.1.3). The sockets
    /// are told.
    pub fn set_any_ip<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        any_ip: bool,
        socket_set: &mut SocketSet<TM, UM>,
    ) {
        self.core.set_any_ip(any_ip, socket_set);
    }

    /// Whether `any_ip` is on.
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.core.stack().any_ip()
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the membership report; whether it is joined. An IPv6
    /// group is not on a link whose MTU is under 1280 (RFC 8200 section 5).
    pub fn join_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.core.stack_mut().join_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.core.stack_mut().join_group6(a.to_bits()),
        }
    }

    /// Leaves a multicast group the interface joined.
    pub fn leave_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.core.stack_mut().leave_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.core.stack_mut().leave_group6(a.to_bits()),
        }
    }

    /// Whether the interface joined the multicast group `addr`.
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.core.stack().has_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.core.stack().has_group6(a.to_bits()),
        }
    }

    /// The receive and send message size limits IP gives a UDP datagram
    /// between `local` and `remote`, UDP header included.
    #[must_use]
    pub fn udp_max_sizes(&self, local: IpAddress, remote: IpAddress, tos: u8) -> (usize, usize) {
        self.core
            .stack()
            .udp_max_sizes(address_of(local), address_of(remote), tos)
    }
}
