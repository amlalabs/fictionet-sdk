//! The interface under a [`Net`](crate::Net): its settings, addresses and
//! routes, and the poll over the stack. The network has the calls on it, and
//! lends neither it nor its sockets.
//!
//! - An IPv6 address on Ethernet is tested for duplicates before it is used
//!   (RFC 4862 section 5.4); frames shorter than Ethernet's minimum are
//!   padded to 60 octets (RFC 894).
//! - The IP reassembly and ICMP message arenas are sized for a link MTU
//!   chosen at compile time ([`Builder::ip_arenas`](crate::Builder::ip_arenas));
//!   the standard ones are for 1500 octets.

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

pub mod borrowed;
mod build;
pub mod heap;
pub mod owned;
pub mod types;

use fictionet_core::{Address, Cidr};
use fictionet_layer_link::{Arenas as LinkArenas, Link, Memory as LinkMemory};
use fictionet_stack::sockets::{SocketSet, TcpMemory, UdpMemory};

pub use build::{SetKeys, SetMemory, set_of};
pub use heap::{Heap, HeapOf, NoHeap};
pub use owned::owned_on;
pub use types::{Config, RouteTableFull};

use crate::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use crate::phy::Device;
use crate::time::{Duration, Instant};
use crate::{IFACE_MAX_ROUTE_COUNT, PollIngressSingleResult, PollResult, Route, RouteList};
use fictionet_stack::GivenRoute;

/// The stack refused the device [`InterfaceOf::new`] was given: its IP MTU
/// is below 68 octets or past what the link takes, or on Ethernet the
/// hardware address is all-zero or multicast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceRefused;

/// The hardware address is of the other kind than the device, or on Ethernet it is all zeros or
/// a multicast one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HardwareAddrRefused;

/// One of the addresses is not one a machine can have, there are more than four of one family, or
/// it is an IPv6 address and the device takes less than 1280 bytes.
///
/// [`Net::set_ip_addrs`](crate::Net::set_ip_addrs) gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddressRefused;

/// A network interface on the stack.
///
/// Its IP reassembly arena holds `R` octets and its ICMP message arena
/// `MB`, and its link's neighbors live in the memory `LM` names: the largest link MTU it uses is
/// [`arena_mtu(R, MB)`][fictionet_stack::arena_mtu]. For a link of `mtu`, `R` is
/// [`reassembly_arena(mtu)`][reassembly_arena] and `MB` is
/// [`message_arena(mtu, messages)`][message_arena], which keeps `messages`
/// ICMP messages.
pub struct InterfaceOf<LM: LinkMemory, const R: usize, const MB: usize> {
    core: fictionet_stack::iface::InterfaceOf<LM, R, MB>,
}

impl<LM: LinkMemory, const R: usize, const MB: usize> Clone for InterfaceOf<LM, R, MB>
where
    Link<LM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            core: self.core.clone(),
        }
    }
}

impl<LM: LinkMemory, const R: usize, const MB: usize> core::fmt::Debug for InterfaceOf<LM, R, MB> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("hardware", &self.hardware_addr())
            .field("addrs", &self.ip_addrs())
            .finish_non_exhaustive()
    }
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
        cidr: route.cidr,
        via_router: route.via_router,
        preferred_until: micros_of(route.preferred_until),
        expires_at: micros_of(route.expires_at),
    }
}

/// A route the stack keeps, as the caller gave it.
const fn route_of(route: GivenRoute) -> Route {
    Route {
        cidr: route.cidr,
        via_router: route.via_router,
        preferred_until: instant_of(route.preferred_until),
        expires_at: instant_of(route.expires_at),
    }
}

/// The octets of an Ethernet interface's address.
const fn station(hardware: HardwareAddress) -> Option<[u8; 6]> {
    match hardware {
        HardwareAddress::Ethernet(a) => Some(a.0),
        HardwareAddress::Ip => None,
    }
}

/// Refuses the device [`InterfaceOf::new`] would refuse, before there is
/// memory for the interface.
///
/// # Errors
///
/// As [`InterfaceOf::new`].
pub fn check_device<const R: usize, const MB: usize, D: Device + ?Sized>(
    hardware: HardwareAddress,
    device: &D,
) -> Result<(), DeviceRefused> {
    if fictionet_stack::iface::takes_device::<R, MB>(device.capabilities(), station(hardware)) {
        Ok(())
    } else {
        Err(DeviceRefused)
    }
}

impl<LM: LinkMemory, const R: usize, const MB: usize> InterfaceOf<LM, R, MB> {
    /// An interface on `device` and `link_arenas`, with no addresses.
    ///
    /// # Errors
    ///
    /// `DeviceRefused` when the device IP MTU is below 68 octets or past
    /// what the link takes, or on Ethernet the hardware address is
    /// all-zero or multicast.
    pub fn new<D: Device + ?Sized>(
        link_arenas: LinkArenas<LM>,
        config: Config,
        device: &mut D,
        now: Instant,
    ) -> Result<Self, DeviceRefused> {
        let Some(mut below) = fictionet_stack::iface::InterfaceOf::new(
            link_arenas,
            station(config.hardware_addr),
            config.link_sources,
            config.ports,
            config.ipv4_ids,
            device,
            now,
        ) else {
            return Err(DeviceRefused);
        };
        below.set_receive_limit(config.receive_limit);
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

    /// The stack's interface.
    #[must_use]
    pub const fn core(&self) -> &fictionet_stack::iface::InterfaceOf<LM, R, MB> {
        &self.core
    }

    /// The stack's interface, to change.
    pub const fn core_mut(&mut self) -> &mut fictionet_stack::iface::InterfaceOf<LM, R, MB> {
        &mut self.core
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        match self.core.hardware_addr() {
            Some(card) => HardwareAddress::Ethernet(EthernetAddress(card)),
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
        if self.core.set_hardware_addr(address) {
            Ok(())
        } else {
            Err(HardwareAddrRefused)
        }
    }

    /// Learns that `neighbor` is at `link` (RFC 826's merge,
    /// as for an ARP packet from it): a DHCP server's reply to the address
    /// it gives a client that cannot answer ARP for it yet (RFC 2131
    /// section 4.1). What in `sockets` waited for a link address may go
    /// again.
    pub fn learn_neighbor<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        neighbor: Ipv4Address,
        link: EthernetAddress,
        sockets: &mut SocketSet<TM, UM>,
    ) {
        self.core
            .learn_neighbour4(sockets, neighbor.to_bits(), link.0);
    }

    /// The interface's addresses.
    #[must_use]
    pub fn ip_addrs(&self) -> &[Cidr] {
        self.core.ip_addrs()
    }

    /// The source for `destination`, of the addresses the host holds now:
    /// one on its network, else the best of its family (RFC 6724 for IPv6).
    #[must_use]
    pub fn get_source_address(&self, destination: &Address) -> Option<Address> {
        self.core.source_for(*destination)
    }

    /// Replaces the addresses with `cidrs`, and tells the sockets.
    ///
    /// # Errors
    ///
    /// `AddressRefused`, with the addresses as they were, for more than
    /// half of [`crate::IFACE_MAX_ADDR_COUNT`] in one family, an address a host may
    /// not hold, or an IPv6 address on a link whose IP MTU is under 1280.
    pub fn set_ip_addrs<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        cidrs: &[Cidr],
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Result<(), AddressRefused> {
        if self.core.set_ip_addrs(cidrs, socket_set) {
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

    /// Replaces the routes with `routes`, now, and tells the sockets: what
    /// waited may go now.
    ///
    /// Of several default routes the first is used, and the next when its
    /// router does not answer.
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
    pub fn set_routes<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        routes: &[Route],
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Result<(), RouteTableFull> {
        // One more place than the stack holds, so a longer list reaches its check.
        let mut list = [fictionet_stack::NO_GIVEN_ROUTE; IFACE_MAX_ROUTE_COUNT + 1];
        let count = routes.len().min(list.len());
        let mut at = 0;
        while at < count {
            list[at] = given_route_of(routes[at]);
            at += 1;
        }
        if self.core.set_routes(list.get(..count).unwrap_or(&[])) {
            self.core.apply_routes(socket_set);
            Ok(())
        } else {
            Err(RouteTableFull)
        }
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.core.receive_limit()
    }

    /// Sets the longest frame the interface takes.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.core.set_receive_limit(limit);
    }

    /// The packet reassembly timeout.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        self.core.reassembly_timeout()
    }

    /// Sets the packet reassembly timeout. IP refuses zero and timeouts
    /// above `u64::MAX / 2` milliseconds; then the timeout stays as it was.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        let _ = self.core.set_reassembly_timeout(timeout);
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
        self.core.any_ip()
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the membership report; whether it is joined. An IPv6
    /// group is not on a link whose MTU is under 1280 (RFC 8200 section 5).
    pub fn join_multicast_group(&mut self, addr: impl Into<Address>) -> bool {
        match addr.into() {
            Address::V4(a) => self.core.join_group4(u32::from_be_bytes(a)),
            Address::V6(a) => self.core.join_group6(u128::from_be_bytes(a)),
        }
    }

    /// Leaves a multicast group the interface joined.
    pub fn leave_multicast_group(&mut self, addr: impl Into<Address>) -> bool {
        match addr.into() {
            Address::V4(a) => self.core.leave_group4(u32::from_be_bytes(a)),
            Address::V6(a) => self.core.leave_group6(u128::from_be_bytes(a)),
        }
    }

    /// Whether the interface joined the multicast group `addr`.
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<Address>) -> bool {
        match addr.into() {
            Address::V4(a) => self.core.has_group4(u32::from_be_bytes(a)),
            Address::V6(a) => self.core.has_group6(u128::from_be_bytes(a)),
        }
    }

    /// The receive and send message size limits IP gives a UDP datagram
    /// between `local` and `remote`, UDP header included.
    #[must_use]
    pub fn udp_max_sizes(&self, local: Address, remote: Address, tos: u8) -> (usize, usize) {
        self.core.udp_max_sizes(local, remote, tos)
    }
}
