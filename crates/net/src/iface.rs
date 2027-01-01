//! The interface under a [`Net`](crate::Net): its settings, addresses and
//! routes, and the poll over the stack. The network has the calls on it, and
//! lends neither it nor its sockets.
//!
//! - An IPv6 address on Ethernet is tested for duplicates before it is used
//!   (RFC 4862 section 5.4); frames shorter than Ethernet's minimum are
//!   padded to 60 octets (RFC 894).
//! - The memory for reassembly and for ICMP messages follows from
//!   [`Limits::packet_bytes`](crate::Limits::packet_bytes) and
//!   [`Limits::icmp_messages`](crate::Limits::icmp_messages).

mod borrowed;
mod build;
mod heap;
mod owned;
mod types;

use fictionet_core::{Address, Cidr, Time};
use fictionet_layer_ip::Memory as IpMemory;
use fictionet_layer_link::{Arenas as LinkArenas, Memory as LinkMemory};
use fictionet_stack::sockets::{SocketSet, TcpMemory, UdpMemory};

pub use borrowed::octets;
pub use build::{SetKeys, SetMemory, set_of};
pub use heap::{Heap, HeapOf, NoHeap, OnHeap};
pub use owned::{OwnedTcp, OwnedUdp, owned_on};
pub use types::{
    Config, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Route, RouteList, RoutesRefused,
};

use crate::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use crate::phy::Device;
use crate::{PollIngressSingleResult, PollResult};
use core::time::Duration;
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

/// The time to wait for the rest of a cut packet is zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReassemblyTimeoutRefused;

/// One of the addresses is not one a machine can have, there are more than four of one family, or
/// it is an IPv6 address and the device takes less than 1280 bytes.
///
/// [`Net::set_ip_addrs`](crate::Net::set_ip_addrs) gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddressRefused;

/// A network interface on the stack.
///
/// Its link's neighbors live in the memory `LM` names, and the datagrams IP
/// puts back together and the ICMP messages it owes in the memory `IM` names.
pub struct InterfaceOf<LM: LinkMemory, IM: IpMemory> {
    core: fictionet_stack::iface::InterfaceOf<LM, IM>,
}

impl<LM: LinkMemory, IM: IpMemory> Clone for InterfaceOf<LM, IM>
where
    fictionet_stack::iface::InterfaceOf<LM, IM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            core: self.core.clone(),
        }
    }
}

impl<LM: LinkMemory, IM: IpMemory> core::fmt::Debug for InterfaceOf<LM, IM> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("hardware", &self.hardware_addr())
            .field("addrs", &self.ip_addrs())
            .finish_non_exhaustive()
    }
}

/// A route as the stack keeps it.
const fn given_route_of(route: Route) -> GivenRoute {
    GivenRoute {
        cidr: route.cidr,
        via_router: route.via_router,
        expires_at: route.expires_at,
    }
}

/// A route the stack keeps, as the caller gave it.
const fn route_of(route: GivenRoute) -> Route {
    Route {
        cidr: route.cidr,
        via_router: route.via_router,
        expires_at: route.expires_at,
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
pub fn check_device<D: Device + ?Sized>(
    hardware: HardwareAddress,
    device: &D,
) -> Result<(), DeviceRefused> {
    if fictionet_stack::iface::takes_device(device.capabilities(), station(hardware)) {
        Ok(())
    } else {
        Err(DeviceRefused)
    }
}

impl<LM: LinkMemory, IM: IpMemory> InterfaceOf<LM, IM> {
    /// An interface on `device` and `link_arenas`, with no addresses.
    ///
    /// # Errors
    ///
    /// `DeviceRefused` when the device IP MTU is below 68 octets or past
    /// what the link takes, or on Ethernet the hardware address is
    /// all-zero or multicast.
    pub fn new<D: Device + ?Sized>(
        link_arenas: LinkArenas<LM>,
        ip_arenas: fictionet_layer_ip::Arenas<IM>,
        config: Config,
        device: &mut D,
        now: Time,
    ) -> Result<Self, DeviceRefused> {
        let Some(mut below) = fictionet_stack::iface::InterfaceOf::new(
            link_arenas,
            ip_arenas,
            station(config.hardware_addr),
            config.link_sources,
            config.ports,
            config.ipv4_ids,
            config.packet_bytes,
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
        timestamp: Time,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll(timestamp, device, sockets)
    }

    /// Takes at most one frame the device received.
    pub fn poll_ingress_single<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Time,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        self.core.poll_ingress_single(timestamp, device, sockets)
    }

    /// Pulls what the layers owe up and sends the frames the interface and
    /// `sockets` owe, receiving none.
    pub fn poll_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Time,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll_egress(timestamp, device, sockets)
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at<TM: TcpMemory, UM: UdpMemory>(
        &self,
        timestamp: Time,
        sockets: &SocketSet<TM, UM>,
    ) -> Option<Time> {
        self.core.poll_at(timestamp, sockets)
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay<TM: TcpMemory, UM: UdpMemory>(
        &self,
        timestamp: Time,
        sockets: &SocketSet<TM, UM>,
    ) -> Option<Duration> {
        self.core.poll_delay(timestamp, sockets)
    }

    /// The stack's interface.
    #[must_use]
    pub const fn core(&self) -> &fictionet_stack::iface::InterfaceOf<LM, IM> {
        &self.core
    }

    /// The stack's interface, to change.
    pub const fn core_mut(&mut self) -> &mut fictionet_stack::iface::InterfaceOf<LM, IM> {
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

    /// Learns that `neighbor` is at `link`, in place of another
    /// one at once (as in Linux): a DHCP server's reply to the address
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
    /// [`RoutesRefused`], with the routes as they were.
    #[allow(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "`at` is below both lengths; Aeneas translates no zip"
    )]
    pub fn set_routes<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        routes: &[Route],
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Result<(), RoutesRefused> {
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
            Err(if routes.len() > IFACE_MAX_ROUTE_COUNT {
                RoutesRefused::TooMany
            } else {
                RoutesRefused::Router
            })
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

    /// Sets the packet reassembly timeout, in whole milliseconds: a part of
    /// one counts as a whole one.
    ///
    /// # Errors
    ///
    /// `ReassemblyTimeoutRefused`, with the timeout as it was, for zero.
    pub const fn set_reassembly_timeout(
        &mut self,
        timeout: Duration,
    ) -> Result<(), ReassemblyTimeoutRefused> {
        if self.core.set_reassembly_timeout(timeout) {
            Ok(())
        } else {
            Err(ReassemblyTimeoutRefused)
        }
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
    /// 3810), whose membership report goes at the next poll; whether it is
    /// joined. An IPv6 group is not on a link whose MTU is under 1280 (RFC 8200
    /// section 5). No group is while the interface is in 8 of its family, or
    /// that many are left and joined that their reports have no more room.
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
