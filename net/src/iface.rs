//! The interface and its socket set.
//!
//! [`Interface`] holds the stack's interface ([`fictionet_stack::iface`])
//! and its configuration in this crate's wire types; its `poll` is the
//! stack's, which joins link, IP, TCP and UDP over the [`SocketSet`].
//!
//! What a program sees:
//! - The device lends frame bytes in place ([`Device`]): no tokens and no
//!   closures.
//! - A socket set holds a TCP table and a UDP table. Each socket is named by
//!   a typed handle ([`TcpHandle`], [`UdpHandle`]) that carries the set's
//!   identity and the row's generation, so a handle of a removed socket or
//!   of another set is refused, never taken for another socket.
//! - Every row, buffer and queue lives in memory the caller hands to
//!   [`socket_set`] once, as typed arenas whose lengths
//!   [`socket_layout`] computes from the limits the caller sets at run
//!   time. The set allocates nothing after, and needs no `unsafe`.
//! - An IPv6 address on Ethernet is tested for duplicates before it is used
//!   (RFC 4862 section 5.4); frames shorter than Ethernet's minimum are
//!   padded to 60 octets (RFC 894).
//! - The IP reassembly and ICMP message arenas are sized for a link MTU
//!   chosen at compile time ([`InterfaceOf`]; [`Interface`] is the one for
//!   1500 octets).
//! - There is no `random_seed`: each use of randomness has its own secret
//!   source in [`Config`], drawn by the caller.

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
#[cfg(feature = "alloc")]
mod owned;
pub(crate) mod types;

use fictionet_core::Address;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

pub(crate) use arenas::set_on;
pub use arenas::{
    AcquiringSocketSet, Arena, BorrowTcp, BorrowUdp, Buf, InitError, Runs, SetOn, SocketArenas,
    SocketSet, TcpRow, UdpRow, acquiring_socket_set, socket_set, tcp_row, udp_row,
};
/// The element types of the TCP run and reset arenas, and the empty reset.
pub use fictionet_layer_tcp::{NO_RESET, Owed as TcpOwed, Run as TcpRun};
/// Why a UDP socket could not acquire the interface's IPv4 address.
pub use fictionet_layer_udp::BootstrapRefusal;
/// The element type of the UDP queue entry arena.
pub use fictionet_layer_udp::Meta as UdpMeta;
/// The interface's poll results and what the sockets read of it.
pub use fictionet_stack::iface::{Context, PollIngressSingleResult, PollResult};
/// The socket set's layout, handles and errors.
pub use fictionet_stack::sockets::{
    Endpoint, Full, InvalidHandle, LayoutError, ListenEndpoint, SocketConfig, SocketLayout,
    TcpEntry, TcpHandle, UdpEntry, UdpHandle, socket_layout,
};
/// What an interface's arenas take: the octets of IP's reassembly and ICMP
/// message arenas for a link MTU, the standard ones (for a 1500-octet link),
/// and the largest MTU a pair of them takes.
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, arena_mtu, message_arena, reassembly_arena,
};
#[cfg(feature = "alloc")]
pub(crate) use owned::owned_on;
#[cfg(feature = "alloc")]
pub use owned::{
    AcquiringOwnedSocketSet, OwnedSetOn, OwnedSocketSet, OwnedTcp, OwnedTcpRow, OwnedUdp,
    OwnedUdpRow, acquiring_owned_socket_set, owned_socket_set,
};

use crate::phy::Device;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The entropy sources [`Config::new`] takes, one per consumer of
/// randomness.
pub use fictionet_core::{
    CookieKey, DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource, UdpPortSource,
};
pub use fictionet_layer_link::Sources as LinkSources;
pub use types::{
    Config, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, IpAddrs, Route, RouteList, RouteTableFull,
    Routes,
};

/// The stack refused the device [`InterfaceOf::new`] was given: its IP MTU
/// is below 68 octets or past what the link takes, or on Ethernet the
/// hardware address is all-zero or multicast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceRefused;

impl core::fmt::Display for DeviceRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("the stack refused the device")
    }
}

impl core::error::Error for DeviceRefused {}

/// [`InterfaceOf::set_hardware_addr`] refused the address: it is not of the
/// interface's medium, or on Ethernet it is all-zero or multicast.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HardwareAddrRefused;

impl core::fmt::Display for HardwareAddrRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("hardware address refused")
    }
}

impl core::error::Error for HardwareAddrRefused {}

/// [`InterfaceOf::update_ip_addrs`] refused the addresses: one is an
/// address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
/// sections 2.5 and 2.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddressRefused;

impl core::fmt::Display for AddressRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("an address a host may not hold")
    }
}

impl core::error::Error for AddressRefused {}

/// A network interface on the stack.
///
/// Its IP reassembly arena holds `R` octets and its ICMP message arena
/// `MB`: the largest link MTU it uses is
/// [`arena_mtu(R, MB)`][arena_mtu]. For a link of `mtu`, `R` is
/// [`reassembly_arena(mtu)`][reassembly_arena] and `MB` is
/// [`message_arena(mtu)`][message_arena].
pub struct InterfaceOf<const R: usize, const MB: usize> {
    core: fictionet_stack::iface::InterfaceOf<R, MB>,
    hardware: HardwareAddress,
    addrs: IpAddrs,
    routes: Routes,
    /// The secret key of TCP's ISNs (RFC 6528 section 3), for the sets.
    pub(crate) tcp_key: [u8; 32],
    /// The secret key of TCP's SYN cookies, for the sets.
    pub(crate) cookie_key: Option<[u8; 32]>,
}

/// An interface for a 1500-octet link.
pub type Interface = InterfaceOf<STANDARD_REASSEMBLY, STANDARD_MESSAGES>;

impl<const R: usize, const MB: usize> core::fmt::Debug for InterfaceOf<R, MB> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("hardware", &self.hardware)
            .field("addrs", &self.addrs)
            .finish_non_exhaustive()
    }
}

/// The stack's address of a wire address.
pub(crate) const fn address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

/// The wire address of a stack address.
pub(crate) const fn ip_of(a: Address) -> IpAddress {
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
        let Some(mut core) = fictionet_stack::iface::InterfaceOf::new(
            address,
            config.link_sources,
            config.ports,
            device,
            now,
        ) else {
            return Err(DeviceRefused);
        };
        core.stack_mut().set_receive_limit(config.receive_limit);
        Ok(Self {
            core,
            hardware: config.hardware_addr,
            addrs: IpAddrs::new(),
            routes: Routes::new(),
            tcp_key: config.isn_key.into_key(),
            cookie_key: match config.cookie_key {
                Some(k) => Some(k.into_key()),
                None => None,
            },
        })
    }

    /// Brings the interface and `sockets` to `timestamp`: runs maintenance,
    /// drains every frame the device received, and sends every frame the
    /// layers owe. The stack's poll, over the set.
    #[inline]
    pub fn poll<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut fictionet_stack::sockets::SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll(timestamp, device, sockets)
    }

    /// Takes at most one frame the device received.
    pub fn poll_ingress_single<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut fictionet_stack::sockets::SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        self.core.poll_ingress_single(timestamp, device, sockets)
    }

    /// Pulls what the layers owe up and sends the frames the interface and
    /// `sockets` owe, receiving none.
    pub fn poll_egress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut fictionet_stack::sockets::SocketSet<TM, UM>,
    ) -> PollResult {
        self.core.poll_egress(timestamp, device, sockets)
    }

    /// Runs bounded interface maintenance at `timestamp`: clamps time,
    /// applies pending route updates, and pulls what the link owes IP.
    pub fn poll_maintenance(&mut self, timestamp: Instant) {
        self.core.poll_maintenance(timestamp);
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        sockets: &fictionet_stack::sockets::SocketSet<TM, UM>,
    ) -> Option<Instant> {
        self.core.poll_at(timestamp, sockets)
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        sockets: &fictionet_stack::sockets::SocketSet<TM, UM>,
    ) -> Option<Duration> {
        self.core.poll_delay(timestamp, sockets)
    }

    /// What the sockets read of the interface: a TCP `connect` takes it.
    pub const fn context(&mut self) -> &mut Context {
        self.core.context()
    }

    /// The stack's interface.
    #[must_use]
    pub const fn core(&self) -> &fictionet_stack::iface::InterfaceOf<R, MB> {
        &self.core
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.hardware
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
        let stack = self.core.stack_mut();
        match (stack.medium(), addr) {
            (fictionet_layer_link::Medium::Ethernet, HardwareAddress::Ethernet(eth)) => {
                let a = eth.0;
                let zero = (a[0] | a[1] | a[2] | a[3] | a[4] | a[5]) == 0;
                if zero | ((a[0] & 1) != 0) || !stack.set_ethernet_addr(a) {
                    return Err(HardwareAddrRefused);
                }
                self.hardware = addr;
                Ok(())
            }
            (fictionet_layer_link::Medium::Ip, HardwareAddress::Ip) => {
                self.hardware = addr;
                Ok(())
            }
            _ => Err(HardwareAddrRefused),
        }
    }

    /// Learns that the neighbour `address` is at `link` (RFC 826's merge,
    /// as for an ARP packet from it): a DHCP server's reply to the address
    /// it gives a client that cannot answer ARP for it yet (RFC 2131
    /// section 4.1).
    pub fn learn_neighbour4(&mut self, address: Ipv4Address, link: crate::wire::EthernetAddress) {
        self.core
            .stack_mut()
            .learn_neighbour4(address.to_bits(), link.0);
    }

    /// The interface's addresses.
    #[must_use]
    pub fn ip_addrs(&self) -> &[IpCidr] {
        &self.addrs
    }

    /// The first IPv4 address.
    #[must_use]
    pub fn ipv4_addr(&self) -> Option<Ipv4Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv4(a) => Some(a),
            IpAddress::Ipv6(_) => None,
        })
    }

    /// The first IPv6 address.
    #[must_use]
    pub fn ipv6_addr(&self) -> Option<Ipv6Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv6(a) => Some(a),
            IpAddress::Ipv4(_) => None,
        })
    }

    /// Whether `addr` is one of the interface's addresses.
    #[must_use]
    pub fn has_ip_addr<T: Into<IpAddress>>(&self, addr: T) -> bool {
        let addr = addr.into();
        self.addrs.iter().any(|c| c.address() == addr)
    }

    /// The source for `destination`: an address on its network, else the
    /// best of its family (RFC 6724 for IPv6).
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        self.core
            .context_ref()
            .source_for(address_of(*destination))
            .map(ip_of)
    }

    /// Changes the addresses with `f`.
    ///
    /// # Errors
    ///
    /// `AddressRefused`, with the addresses as they were, when `f` leaves an
    /// address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7): an IPv4 address in 0/8, 127/8 or 224/4 and
    /// above, or a directed broadcast of the list; an IPv6 multicast, `::`
    /// or `::1` address.
    pub fn update_ip_addrs<F: FnOnce(&mut IpAddrs)>(&mut self, f: F) -> Result<(), AddressRefused> {
        let before = self.addrs;
        f(&mut self.addrs);
        let addressing = self.addressing();
        if self.core.configure(&addressing) {
            Ok(())
        } else {
            self.addrs = before;
            Err(AddressRefused)
        }
    }

    /// The routes.
    #[must_use]
    pub const fn routes(&self) -> &Routes {
        &self.routes
    }

    /// Changes the routes with `f`; the change takes effect at the next
    /// poll.
    pub fn update_routes<F: FnOnce(&mut Routes)>(&mut self, f: F) {
        f(&mut self.routes);
        let addressing = self.addressing();
        self.core.set_addressing(addressing);
    }

    /// The addresses and routes as the stack takes them.
    fn addressing(&self) -> fictionet_stack::iface::Addressing {
        let (v4, n4, v6, n6) = self.addrs.split_cidrs();
        fictionet_stack::iface::Addressing {
            v4,
            n4,
            v6,
            n6,
            routing: self.routes.routing(&self.addrs),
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
        Duration::from_millis(self.core.stack().reassembly_timeout_ms())
    }

    /// Sets the packet reassembly timeout.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.core
            .stack_mut()
            .set_reassembly_timeout_ms(timeout.total_millis());
    }

    /// Turns `any_ip` on or off: with it on, the interface takes a unicast
    /// packet for an address it does not hold when the longest-prefix route
    /// to that address goes through one of its own addresses. It is
    /// outside the RFC host model (RFC 1122 section 3.2.1.3).
    pub fn set_any_ip(&mut self, any_ip: bool) {
        self.core.stack_mut().set_any_ip(any_ip);
    }

    /// Whether `any_ip` is on.
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.core.stack().any_ip()
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the membership report.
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
