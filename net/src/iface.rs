//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! Thin smoltcp-compatible facade over [`fictionet_stack::Stack`] and
//! [`fictionet_stack::facade`]: translates smoltcp's configuration, device
//! tokens, time types, and caller-provided [`SocketStorage`] into calls on
//! the Aeneas-translated stack core.
//!
//! What differs from smoltcp:
//! - An IPv6 address on Ethernet is tested for duplicates before it is
//!   used (RFC 4862 section 5.4): IP holds only the addresses the link
//!   found unique, and the link's Router Advertisements give the default
//!   router when no IPv6 route is set.
//! - Frames shorter than Ethernet's minimum are padded to 60 octets (RFC
//!   894).
//! - IPv4 and IPv6 fragment reassembly has configurable capacity
//!   ([`Config::reassembly_limit`]) and timeout
//!   ([`Interface::reassembly_timeout`],
//!   [`Interface::set_reassembly_timeout`]).
//! - The layers count whole milliseconds, clamped monotonically inside
//!   [`fictionet_stack::Stack`] and [`fictionet_stack::facade`].

pub(crate) mod types;

use fictionet_core::Address;
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
use fictionet_core::Stream;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Pulled, Routed, Rows, Takes};
use fictionet_interface_datagrams::{SendRefusal, TooBig, too_big_of};
use fictionet_interface_datagrams_with_ports::FromUdp;
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Built, Conn, Cookies, Memory as TcpMemory, NO_RESET, Owed as TcpOwed, Prepared, RESETS, Tcp,
};
use fictionet_layer_udp::{Addresses, Memory as UdpMemory, Meta, Socket as UdpRow, Udp};
use fictionet_stack::facade::{
    ScanBounds, SlotBounds, UdpLayout, aux_gen_set, clamp_micros, effective_micros, has_aux_flag,
    micros_to_ms, ms_to_micros, needs_config_sync, poll_at_micros, poll_delay_micros,
    select_transport_wake,
};
use fictionet_stack::{IpStep, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep, Upper};

use crate::phy::{Device, Medium, RxToken, TxToken};
#[cfg(feature = "socket-dns")]
use crate::socket::dns::{DnsRuntime, DnsTimers};
use crate::socket::tcp::RunTable;
use crate::socket::{AnySocket, Socket};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

pub use fictionet_layer_ip::{ErrorRate as IcmpErrorRate, Limits as IpLimits};
pub use fictionet_layer_link::Config as LinkLimits;
pub use fictionet_layer_link::Sources as LinkSources;

#[cfg(feature = "alloc")]
type UdpAddresses<'a> = Addresses<alloc::vec::Vec<u32>, alloc::vec::Vec<u128>>;
#[cfg(not(feature = "alloc"))]
type UdpAddresses<'a> = Addresses<
    Table<'a, u32, { fictionet_layer_udp::ADDRESSES }>,
    Table<'a, u128, { fictionet_layer_udp::ADDRESSES }>,
>;

pub use types::{
    Config, Context, IFACE_MAX_ADDR_COUNT, IpAddrs, PollIngressSingleResult, PollResult,
    RouteTableFull, Routes, SocketHandle, SocketStorage,
};

/// The default inline reassembly capacity, in data octets per datagram.
pub const REASSEMBLY_DATA: usize = fictionet_stack::REASSEMBLY_DATA;

type Stack<I = InterfaceIpArena, L = InterfaceLinkArena> = fictionet_stack::Stack<I, L>;

/// Storage used by the default interface and socket set.
#[doc(hidden)]
pub struct Arena<T, const INLINE: usize> {
    #[cfg(feature = "alloc")]
    values: alloc::boxed::Box<[T]>,
    #[cfg(not(feature = "alloc"))]
    values: [T; INLINE],
    #[cfg(not(feature = "alloc"))]
    len: usize,
}

impl<T: Copy, const INLINE: usize> Arena<T, INLINE> {
    #[cfg(feature = "alloc")]
    fn filled(value: T, len: usize) -> Option<Self> {
        let mut values = alloc::vec::Vec::new();
        values.try_reserve_exact(len).ok()?;
        values.resize(len, value);
        Some(Self {
            values: values.into_boxed_slice(),
        })
    }

    #[cfg(not(feature = "alloc"))]
    const fn filled(value: T, len: usize) -> Option<Self> {
        if len > INLINE {
            return None;
        }
        Some(Self {
            values: [value; INLINE],
            len,
        })
    }
}

impl<T, const INLINE: usize> AsRef<[T]> for Arena<T, INLINE> {
    fn as_ref(&self) -> &[T] {
        #[cfg(feature = "alloc")]
        {
            &self.values
        }
        #[cfg(not(feature = "alloc"))]
        {
            &self.values[..self.len]
        }
    }
}

impl<T, const INLINE: usize> AsMut<[T]> for Arena<T, INLINE> {
    fn as_mut(&mut self) -> &mut [T] {
        #[cfg(feature = "alloc")]
        {
            &mut self.values
        }
        #[cfg(not(feature = "alloc"))]
        {
            &mut self.values[..self.len]
        }
    }
}

use fictionet_stack::INLINE_IP_LAYOUT;
const INLINE_LINK_LAYOUT: fictionet_layer_link::Layout =
    fictionet_layer_link::layout(&LinkLimits::DEFAULT);

/// Storage for the default interface IP layer.
#[doc(hidden)]
pub struct InterfaceIpArena;

impl fictionet_layer_ip::Memory for InterfaceIpArena {
    type Addresses4 = Arena<fictionet_layer_ip::Cidr4, { INLINE_IP_LAYOUT.addresses4 }>;
    type Addresses6 = Arena<fictionet_layer_ip::Cidr6, { INLINE_IP_LAYOUT.addresses6 }>;
    type Routes4 = Arena<fictionet_layer_ip::Route4, { INLINE_IP_LAYOUT.routes4 }>;
    type Routes6 = Arena<fictionet_layer_ip::Route6, { INLINE_IP_LAYOUT.routes6 }>;
    type Slots = Arena<fictionet_layer_ip::Slot, { fictionet_stack::REASSEMBLY_SLOTS }>;
    type Reassembly = Arena<u8, { fictionet_stack::REASSEMBLY_BYTES }>;
    type Messages = Arena<fictionet_layer_ip::Message, { INLINE_IP_LAYOUT.messages }>;
    type MessageBytes = Arena<u8, { fictionet_stack::MESSAGE_BYTES }>;
    type PathMtu4 = Arena<fictionet_layer_ip::PathMtu4, { INLINE_IP_LAYOUT.path_mtu_entries.0 }>;
    type PathMtu6 = Arena<fictionet_layer_ip::Pmtu6, { INLINE_IP_LAYOUT.path_mtu_entries.1 }>;
    type Groups4 = Arena<u32, { INLINE_IP_LAYOUT.multicast_groups.0 }>;
    type Groups6 = Arena<u128, { INLINE_IP_LAYOUT.multicast_groups.1 }>;
    type Peers = Arena<fictionet_layer_ip::Peer, { INLINE_IP_LAYOUT.peers }>;
}

/// Storage for the default interface link layer.
#[doc(hidden)]
pub struct InterfaceLinkArena;

impl fictionet_layer_link::Memory for InterfaceLinkArena {
    type Addresses = Arena<u32, { INLINE_LINK_LAYOUT.addresses }>;
    type Neighbours = Arena<fictionet_layer_link::Neighbour, { INLINE_LINK_LAYOUT.neighbours }>;
    type Own = Arena<fictionet_layer_link::nd::Own, { INLINE_LINK_LAYOUT.addresses6 }>;
    type Neighbours6 =
        Arena<fictionet_layer_link::nd::Neighbour6, { INLINE_LINK_LAYOUT.neighbours6 }>;
    type Routers6 = Arena<fictionet_layer_link::nd::Router6, { INLINE_LINK_LAYOUT.routers6 }>;
    type Destinations6 =
        Arena<fictionet_layer_link::nd::Dest6, { INLINE_LINK_LAYOUT.destinations6 }>;
    type Owed = Arena<fictionet_layer_link::Owed, { INLINE_LINK_LAYOUT.owed }>;
    type OwedUp = Arena<fictionet_layer_link::OwedUp, { INLINE_LINK_LAYOUT.owed_up }>;
}

fn interface_ip(
    config: fictionet_layer_ip::Config,
    limits: &IpLimits,
) -> Option<fictionet_layer_ip::Ip<InterfaceIpArena>> {
    use fictionet_layer_ip as ip;

    limits.messages.checked_mul(limits.message_bytes)?;
    limits
        .pages
        .checked_mul(ip::PAGE_BYTES)?
        .checked_add(ip::HEAD + limits.data_max.min(ip::DATA_MAX))?;
    let need = ip::layout(limits);
    let arenas = ip::Arenas {
        addresses4: Arena::filled(ip::NO_CIDR4, need.addresses4)?,
        addresses6: Arena::filled(ip::NO_CIDR6, need.addresses6)?,
        routes4: Arena::filled(ip::NO_ROUTE4, need.routes4)?,
        routes6: Arena::filled(ip::NO_ROUTE6, need.routes6)?,
        slots: Arena::filled(ip::FREE, need.slots)?,
        reassembly: Arena::filled(0, need.reassembly_bytes)?,
        messages: Arena::filled(ip::NO_MESSAGE, need.messages)?,
        message_bytes: Arena::filled(0, need.messages_bytes)?,
        path_mtu4: Arena::filled(ip::NO_PMTU4, need.path_mtu_entries.0)?,
        path_mtu6: Arena::filled(ip::NO_PMTU6, need.path_mtu_entries.1)?,
        groups4: Arena::filled(ip::NO_GROUP4, need.multicast_groups.0)?,
        groups6: Arena::filled(ip::NO_GROUP6, need.multicast_groups.1)?,
        peers: Arena::filled(ip::NO_PEER, need.peers)?,
    };
    ip::Ip::new(config, limits, arenas)
}

fn interface_stack(
    medium: LinkMedium,
    address: [u8; 6],
    ip_config: fictionet_layer_ip::Config,
    nd: fictionet_layer_link::Sources,
    now: u64,
    limits: &IpLimits,
    link_limits: &LinkLimits,
) -> Option<Stack> {
    use fictionet_layer_link as link;

    let need = link::layout(link_limits);
    let arenas = link::Arenas {
        addresses: Arena::filled(0, need.addresses)?,
        broadcasts: Arena::filled(0, need.addresses)?,
        neighbours: Arena::filled(link::NO_NEIGHBOUR, need.neighbours)?,
        own: Arena::filled(link::nd::NO_OWN, need.addresses6)?,
        neighbours6: Arena::filled(link::nd::NO_NEIGHBOUR6, need.neighbours6)?,
        routers6: Arena::filled(link::nd::NO_ROUTER6, need.routers6)?,
        destinations6: Arena::filled(link::nd::NO_DEST6, need.destinations6)?,
        owed: Arena::filled(link::NOTHING_OWED, need.owed)?,
        owed_up: Arena::filled(link::NOTHING_UP, need.owed_up)?,
    };
    let link = link::Link::new_with_mtu(
        link_limits,
        arenas,
        medium,
        address,
        nd,
        u32::try_from(ip_config.mtu).ok()?,
    )?;
    let ip = interface_ip(ip_config, limits)?;
    let pending6 = Arena::filled(
        fictionet_layer_ip::NO_CIDR6,
        limits.addresses6.min(need.addresses6),
    )?;
    Stack::with_layers(link, ip, pending6, now)
}

fn interface_configs(
    config: &Config,
    caps: &crate::phy::DeviceCapabilities,
) -> (LinkMedium, [u8; 6], fictionet_layer_ip::Config, IpLimits) {
    let (medium, address, mtu) = match (caps.medium, config.hardware_addr) {
        (Medium::Ethernet, HardwareAddress::Ethernet(a)) => (
            LinkMedium::Ethernet,
            a.0,
            caps.max_transmission_unit
                .saturating_sub(fictionet_layer_link::HEADER),
        ),
        _ => (LinkMedium::Ip, [0; 6], caps.max_transmission_unit),
    };
    let limits = config
        .ip_limits
        .unwrap_or_else(|| config.default_ip_limits(mtu));
    let mut ip_config = fictionet_layer_ip::Config::new(mtu);
    ip_config.ipv4_path_mtu_floor = config.ipv4_path_mtu_floor;
    (medium, address, ip_config, limits)
}

/// Converts an `Instant` to whole non-negative milliseconds via
/// [`fictionet_stack::facade::micros_to_ms`].
#[inline]
const fn instant_to_ms(timestamp: Instant) -> u64 {
    micros_to_ms(timestamp.total_micros())
}

/// Converts a millisecond timestamp from the stack into an `Instant` via
/// [`fictionet_stack::facade::ms_to_micros`].
#[inline]
const fn ms_to_instant(ms: u64) -> Instant {
    Instant::from_micros_const(ms_to_micros(ms))
}

/// The most frames one poll takes from the device.
///
/// It is Linux's NAPI budget (`NAPI_POLL_WEIGHT`, 64). A poll that takes
/// this many stops reading and sends what the sockets owe, so frames that
/// keep arriving never stop the interface sending; [`Interface::poll_at`]
/// then asks for the next poll now.
pub const RECEIVE_BUDGET: usize = 64;

/// A network interface backed by [`fictionet_stack::Stack`].
pub struct Interface<
    I: fictionet_layer_ip::Memory = InterfaceIpArena,
    L: fictionet_layer_link::Memory = InterfaceLinkArena,
    const ADDRESSES: usize = IFACE_MAX_ADDR_COUNT,
> {
    inner: Context<ADDRESSES>,
    hardware: HardwareAddress,
    stack: Stack<I, L>,
    /// The most frames one poll takes from the device.
    receive_budget: usize,
    /// Whether the last poll stopped reading at its budget, so the device
    /// may hold more.
    receive_more: bool,
}

impl<I: fictionet_layer_ip::Memory, L: fictionet_layer_link::Memory, const ADDRESSES: usize>
    core::fmt::Debug for Interface<I, L, ADDRESSES>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("inner", &self.inner)
            .finish_non_exhaustive()
    }
}

impl Interface {
    /// An interface on `device`, with no addresses.
    ///
    /// # Panics
    ///
    /// Panics if the requested settings do not fit the stack arenas.
    pub fn new<D: Device + ?Sized>(config: Config, device: &mut D, now: Instant) -> Self {
        let caps = device.capabilities();
        let (medium, address, ip_config, limits) = interface_configs(&config, &caps);
        let link_limits = config.link_limits;
        Self::with_stack(config, now, caps.loopback, &limits, ip_config.mtu, |nd| {
            interface_stack(
                medium,
                address,
                ip_config,
                nd,
                instant_to_ms(now),
                &limits,
                &link_limits,
            )
        })
        .expect("interface configuration fits the stack arenas")
    }
}

impl<I: fictionet_layer_ip::Memory, L: fictionet_layer_link::Memory, const ADDRESSES: usize>
    Interface<I, L, ADDRESSES>
{
    /// Constructs an interface directly on caller-provided IP and link arenas.
    /// With no heap, `ADDRESSES` is the combined size of the address list.
    /// Returns `None` if the configured limits and arenas do not fit.
    #[must_use]
    pub fn with_arenas<D: Device + ?Sized>(
        config: Config,
        device: &mut D,
        now: Instant,
        ip_arenas: fictionet_layer_ip::Arenas<I>,
        link_arenas: fictionet_layer_link::Arenas<L>,
        pending_ipv6: I::Addresses6,
    ) -> Option<Self> {
        let caps = device.capabilities();
        let (medium, address, ip_config, limits) = interface_configs(&config, &caps);
        let link_limits = config.link_limits;
        Self::with_stack(config, now, caps.loopback, &limits, ip_config.mtu, |nd| {
            let link = fictionet_layer_link::Link::new_with_mtu(
                &link_limits,
                link_arenas,
                medium,
                address,
                nd,
                u32::try_from(ip_config.mtu).ok()?,
            )?;
            let ip = fictionet_layer_ip::Ip::new(ip_config, &limits, ip_arenas)?;
            Stack::with_layers(link, ip, pending_ipv6, instant_to_ms(now))
        })
    }

    fn with_stack(
        config: Config,
        now: Instant,
        loopback: bool,
        limits: &IpLimits,
        mtu: usize,
        build: impl FnOnce(fictionet_layer_link::Sources) -> Option<Stack<I, L>>,
    ) -> Option<Self> {
        let addresses4 = limits.addresses4.min(config.link_limits.addresses);
        let addresses6 = limits.addresses6.min(config.link_limits.addresses6);
        #[cfg(not(feature = "alloc"))]
        if addresses4.checked_add(addresses6)? > ADDRESSES {
            return None;
        }
        let mut stack = build(config.nd)?;
        stack.set_loopback(loopback);
        stack.set_receive_limit(config.receive_limit);
        stack.set_icmp_error_rate(config.icmp_error_rate);
        if let Some(source) = config.icmp {
            stack.set_icmp_source(source);
        }
        Some(Self {
            inner: Context {
                now,
                device_ip_mtu: mtu as u32,
                addrs: IpAddrs::with_limits(addresses4, addresses6),
                routes: Routes::default(),
                tcp_key: config.isn_key.into_key(),
                cookie_key: config.cookie_key.into_key(),
                ports: config.ports.into_stream(),
                due: false,
                #[cfg(feature = "socket-dns")]
                dns_stream: config.dns.into_stream(),
                #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
                dhcp_stream: config.dhcp.into_stream(),
            },
            hardware: config.hardware_addr,
            stack,
            receive_budget: RECEIVE_BUDGET,
            receive_more: false,
        })
    }

    /// The maximum receive length including any link header and excluding
    /// the Ethernet FCS.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.stack.receive_limit()
    }

    /// Sets the maximum receive length independently of the transmit MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.stack.set_receive_limit(limit);
    }

    /// The most frames one poll takes from the device.
    #[must_use]
    pub const fn receive_budget(&self) -> usize {
        self.receive_budget
    }

    /// Sets the most frames one poll takes from the device; at least one.
    pub const fn set_receive_budget(&mut self, budget: usize) {
        self.receive_budget = if budget == 0 { 1 } else { budget };
    }

    /// What the sockets read of the interface.
    pub const fn context(&mut self) -> &mut Context<ADDRESSES> {
        &mut self.inner
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.hardware
    }

    /// Learns that the neighbour `address` is at `link` (RFC 826's merge,
    /// as for an ARP packet from it): a DHCP server's reply to the address
    /// it gives a client that cannot answer ARP for it yet (RFC 2131
    /// section 4.1).
    #[cfg(feature = "socket-dhcpv4")]
    pub(crate) fn learn_neighbour4(
        &mut self,
        address: Ipv4Address,
        link: crate::wire::EthernetAddress,
    ) {
        self.stack.learn_neighbour4(address.to_bits(), link.0);
    }

    /// Updates the interface's hardware address.
    ///
    /// # Panics
    ///
    /// Panics if `addr` does not match the interface's medium.
    pub fn set_hardware_addr(&mut self, addr: HardwareAddress) {
        match (self.stack.medium(), addr) {
            (LinkMedium::Ethernet, HardwareAddress::Ethernet(eth)) => {
                assert!(self.stack.set_ethernet_addr(eth.0));
                self.hardware = addr;
            }
            (LinkMedium::Ip, HardwareAddress::Ip) => self.hardware = addr,
            _ => panic!("hardware address does not match interface medium"),
        }
    }

    /// The interface's addresses.
    #[must_use]
    pub fn ip_addrs(&self) -> &[IpCidr] {
        &self.inner.addrs
    }

    /// The first IPv4 address.
    #[must_use]
    pub fn ipv4_addr(&self) -> Option<Ipv4Address> {
        self.inner.ipv4_addr()
    }

    /// The first IPv6 address.
    #[must_use]
    pub fn ipv6_addr(&self) -> Option<Ipv6Address> {
        self.inner.ipv6_addr()
    }

    /// Whether `addr` is one of the interface's addresses.
    #[must_use]
    pub fn has_ip_addr<T: Into<IpAddress>>(&self, addr: T) -> bool {
        let addr = addr.into();
        self.inner.addrs.iter().any(|c| c.address() == addr)
    }

    /// The source for `destination`.
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        self.inner.get_source_address(destination)
    }

    /// The IPv4 source address for `dst_addr`.
    #[must_use]
    pub const fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
        self.inner.get_source_address_ipv4(dst_addr)
    }

    /// The IPv6 source address for `dst_addr` (RFC 6724).
    ///
    /// # Panics
    ///
    /// Panics if `dst_addr` is unspecified (`::`).
    #[must_use]
    pub fn get_source_address_ipv6(&self, dst_addr: &Ipv6Address) -> Ipv6Address {
        self.inner.get_source_address_ipv6(dst_addr)
    }

    /// The packet reassembly timeout.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        Duration::from_millis(self.stack.reassembly_timeout_ms())
    }

    /// Sets the packet reassembly timeout.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.stack.set_reassembly_timeout_ms(timeout.total_millis());
    }

    /// Changes the addresses with `f`.
    pub fn update_ip_addrs<F: FnOnce(&mut IpAddrs<ADDRESSES>)>(&mut self, f: F) {
        f(&mut self.inner.addrs);
        self.configure();
    }

    /// The routes.
    #[must_use]
    pub const fn routes(&self) -> &Routes {
        &self.inner.routes
    }

    /// The routes, to change; the change takes effect at the next poll.
    pub const fn routes_mut(&mut self) -> &mut Routes {
        self.inner.due = true;
        &mut self.inner.routes
    }

    /// Single facade time entry point: clamps `timestamp` against both
    /// `self.inner.now` and `self.stack.last_now()` via
    /// [`fictionet_stack::facade::clamp_micros`].
    #[allow(
        clippy::inline_always,
        reason = "single-point clock clamp stays inline in poll entry points"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn advance_time<const IS_IP: bool>(&mut self, timestamp: Instant) -> Instant {
        if timestamp.total_micros() == self.inner.now.total_micros() {
            return timestamp;
        }
        let clamped = clamp_micros(
            self.inner.now.total_micros(),
            self.stack.last_now(),
            timestamp.total_micros(),
        );
        if clamped.ms_advanced {
            let _ = self.stack.advance_clock(clamped.ms);
            if !IS_IP {
                self.stack.advance_link_now();
            }
        }
        let eff = Instant::from_micros_const(clamped.micros);
        self.inner.now = eff;
        eff
    }

    /// Non-mutating clamped instant for `poll_at` / `poll_delay`.
    #[inline]
    const fn effective_timestamp(&self, timestamp: Instant) -> Instant {
        Instant::from_micros_const(effective_micros(
            self.stack.last_now(),
            timestamp.total_micros(),
        ))
    }

    /// Applies the facade's address and route lists to [`Stack`].
    #[cold]
    #[inline(never)]
    fn configure(&mut self) {
        let (v4, n4, v6, n6) = self.inner.addrs.split_cidrs();
        let gw4 = self.inner.routes.ipv4.map_or(0, Ipv4Address::to_bits);
        let gw6 = self.inner.routes.ipv6.map_or(0, Ipv6Address::to_bits);
        self.stack.configure(&v4, n4, &v6, n6, gw4, gw6);
        self.inner.routes.changed = false;
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the corresponding unsolicited membership report.
    #[cold]
    #[inline(never)]
    pub fn join_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.stack.join_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.stack.join_group6(a.to_bits()),
        }
    }

    /// Leaves a dynamically joined IPv4 or IPv6 multicast group (`IGMPv2`
    /// Leave / `MLDv2` `CHANGE_TO_INCLUDE_MODE` Report).
    #[cold]
    #[inline(never)]
    pub fn leave_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.stack.leave_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.stack.leave_group6(a.to_bits()),
        }
    }

    /// Whether `addr` is in this interface's dynamic multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<IpAddress>) -> bool {
        match addr.into() {
            IpAddress::Ipv4(a) => self.stack.has_group4(a.to_bits()),
            IpAddress::Ipv6(a) => self.stack.has_group6(a.to_bits()),
        }
    }

    /// Synchronizes interface-owned parameters into `sockets` on the auxiliary
    /// path (masking out [`AUX_GEN_BIT`]).
    #[inline]
    fn prepare_sockets_aux(&self, sockets: &mut SocketSet<'_>) {
        if needs_config_sync(sockets.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(sockets);
        }
    }

    #[cold]
    #[inline(never)]
    fn sync_sockets_slow(&self, sockets: &mut SocketSet<'_>) {
        let (v4, v6) = self.stack.sources();
        let (s4, s6) = self.stack.sizes();
        sockets.udp.source4 = v4;
        sockets.udp.source6 = v6;
        #[cfg(feature = "alloc")]
        {
            sockets.udp_addresses.v4.clear();
            sockets
                .udp_addresses
                .v4
                .extend(self.stack.addresses4().iter().map(|cidr| cidr.address));
            sockets.udp_addresses.v6.clear();
            sockets
                .udp_addresses
                .v6
                .extend(self.stack.addresses6().iter().map(|cidr| cidr.address));
        }
        #[cfg(not(feature = "alloc"))]
        {
            let v4 = sockets.udp_addresses.v4.as_mut();
            v4.fill(0);
            for (at, cidr) in v4.iter_mut().zip(self.stack.addresses4()) {
                *at = cidr.address;
            }
            let v6 = sockets.udp_addresses.v6.as_mut();
            v6.fill(0);
            for (at, cidr) in v6.iter_mut().zip(self.stack.addresses6()) {
                *at = cidr.address;
            }
        }
        sockets.set_udp_sizes(s4, s6, self.stack.last_now());
        let mtu = self.inner.device_ip_mtu;
        sockets.tcp.link_mtu = (mtu, mtu);
        sockets.sync_udp_sockets();
        if !sockets.seeded {
            sockets.tcp.key = self.inner.tcp_key;
            sockets.tcp.cookies = Cookies::On {
                key: self.inner.cookie_key,
                sent_at: fictionet_layer_tcp::FAR,
            };
            sockets.seeded = true;
        }
        sockets.config_gen = aux_gen_set(self.stack.config_gen(), sockets.has_aux());
        sockets.link_resolved_cold();
    }

    /// Runs bounded interface maintenance at `timestamp`: clamps time, applies
    /// pending route updates, expires timed-out IP reassembly slots, and syncs
    /// link-layer IPv6 changes.
    pub fn poll_maintenance(&mut self, timestamp: Instant) {
        let _ = self.advance_time::<false>(timestamp);
        if self.inner.routes.changed {
            self.configure();
        }
        self.stack.poll_maintenance_now();
    }

    /// Fast single-packet ingress when no auxiliary sockets are registered.
    #[inline]
    fn socket_ingress_direct<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        let Some((rx, _)) = device.receive(timestamp) else {
            return PollIngressSingleResult::None;
        };
        sockets.clear_tcp_changed();
        let udp_before = sockets.udp_rx_total();
        sockets.arrived_changed = false;
        let stack = &mut self.stack;
        let mut direct = DirectSockets(sockets);
        rx.consume(|frame| stack.deliver_frame(&mut direct, frame));
        if self.stack.sync6() {
            self.sync_sockets_slow(sockets);
        }
        let changed = sockets.arrived_changed
            | sockets.finish_poll()
            | (sockets.udp_rx_total() != udp_before);
        if changed {
            PollIngressSingleResult::SocketStateChanged
        } else {
            PollIngressSingleResult::PacketProcessed
        }
    }

    /// Out-of-line single-packet ingress path when at least one `DHCPv4` or
    /// DNS socket is present in `sockets`.
    #[cold]
    #[inline(never)]
    fn poll_ingress_single_with_aux<D: Device + ?Sized>(
        &mut self,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        let timestamp = self.inner.now;
        self.prepare_sockets_aux(sockets);
        let Some((rx, _)) = device.receive(timestamp) else {
            return PollIngressSingleResult::None;
        };
        sockets.clear_tcp_changed();
        let udp_before = sockets.udp_rx_total();
        sockets.arrived_changed = false;
        let stack = &mut self.stack;
        rx.consume(|frame| stack.deliver_frame(sockets, frame));
        #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
        {
            sockets.arrived_changed |= sockets.aux_replies(
                timestamp,
                self.hardware,
                &mut self.inner.dhcp_stream,
                self.stack.last_now(),
            );
        }
        if self.stack.sync6() {
            self.sync_sockets_slow(sockets);
        }
        let changed = sockets.arrived_changed
            | sockets.finish_poll()
            | (sockets.udp_rx_total() != udp_before);
        if changed {
            PollIngressSingleResult::SocketStateChanged
        } else {
            PollIngressSingleResult::PacketProcessed
        }
    }

    /// Processes at most one incoming packet queued in `device`.
    pub fn poll_ingress_single<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        let eff_ts = self.advance_time::<false>(timestamp);
        if self.inner.routes.changed {
            self.configure();
        }
        self.stack.poll_maintenance_now();
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_aux() {
                return self.poll_ingress_single_with_aux(device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        self.socket_ingress_direct(eff_ts, device, sockets)
    }

    /// Emits any frames owed by the link layer (ARP / Neighbor Discovery).
    #[cold]
    #[inline(never)]
    fn drain_link<D: Device + ?Sized>(
        stack: &mut Stack<I, L>,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while let Some(plan) = stack.prepare_link() {
            let Some(tx) = device.transmit(timestamp) else {
                break;
            };
            tx.consume(plan.frame_len, |buf| stack.emit_link(&plan, buf));
            sent = true;
        }
        sent
    }

    /// Emits any packets owed by the IP layer (ICMP echo / errors).
    #[cold]
    #[inline(never)]
    fn drain_ip<D: Device + ?Sized>(
        stack: &mut Stack<I, L>,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while let Some(step) = stack.prepare_ip() {
            match step {
                IpStep::DrainLink => {
                    sent |= Self::drain_link(stack, timestamp, device);
                    break;
                }
                IpStep::Emit(plan) => {
                    let Some(tx) = device.transmit(timestamp) else {
                        break;
                    };
                    tx.consume(plan.frame_len, |buf| stack.emit_ip(&plan, buf));
                    sent = true;
                }
            }
        }
        sent
    }

    /// Specialized UDP TX drain body (inlined into `drain_udp_tx` for forward
    /// layout and `drain_udp_tx_rev` for reverse layout).
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "eliminates wrapper frame between drain_udp_tx and the medium loop; both media's loops stay in this one body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn drain_udp_tx_body<
        D: Device + ?Sized,
        const IS_IP: bool,
        const REV: bool,
        const AUX: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
    ) -> bool {
        if (sockets.udp.deferred_at != u64::MAX)
            | sockets.udp.send_error.is_some()
            | (!IS_IP && self.stack.link_failed())
        {
            return self
                .drain_udp_tx_cold::<D, IS_IP, REV>(timestamp, device, sockets, start_at, false);
        }
        let slice = &mut sockets.tcp.rows.storage.as_mut()
            [sockets.bounds.udp_start..sockets.bounds.udp_end];
        let mut udp = sockets.udp.make_tx_view::<REV, AUX>(
            slice,
            &mut sockets.kept[..],
            &sockets.udp_addresses,
            start_at,
        );
        let mut sent = false;
        if IS_IP {
            while (udp.deferred_at == u64::MAX) & udp.send_error.is_none() {
                match self.stack.prepare_udp_ip(&mut udp) {
                    UdpIpStep::None => {
                        sockets.udp.save_tx_view(&udp);
                        return sent || sockets.refuse_unsendable_udp(self.stack.last_now());
                    }
                    UdpIpStep::Retry => sent = true,
                    UdpIpStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            sockets.udp.save_tx_view(&udp);
                            return sent;
                        };
                        tx.consume(plan.total, |buf| {
                            self.stack.emit_udp_ip(&mut udp, &plan, buf);
                        });
                        sent = true;
                        if udp.rows.0.len() == 1 && (!AUX || udp.rows.1.is_empty()) {
                            udp.turn = 0;
                            if matches!(
                                udp.rows.0[0].socket,
                                Some(Socket::Udp(ref s)) if s.row.tx.len == 0
                            ) {
                                sockets.udp.save_tx_view(&udp);
                                return sent;
                            }
                        }
                    }
                }
            }
        } else {
            while (udp.deferred_at == u64::MAX) & udp.send_error.is_none() {
                match self.stack.prepare_udp_eth(&mut udp) {
                    UdpEthStep::None => {
                        sockets.udp.save_tx_view(&udp);
                        return sent || sockets.refuse_unsendable_udp(self.stack.last_now());
                    }
                    UdpEthStep::Retry => sent = true,
                    UdpEthStep::DrainLink => {
                        let turn = udp.turn;
                        sockets.udp.save_tx_view(&udp);
                        if Self::drain_link(&mut self.stack, timestamp, device) {
                            sent = true;
                        }
                        if self.stack.has_link_owed() {
                            return sent;
                        }
                        return self.drain_udp_tx_cold::<D, IS_IP, REV>(
                            timestamp, device, sockets, turn, sent,
                        );
                    }
                    UdpEthStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            sockets.udp.save_tx_view(&udp);
                            return sent;
                        };
                        tx.consume(plan.frame_len, |buf| {
                            self.stack.emit_udp_eth(&mut udp, &plan, buf);
                        });
                        sent = true;
                        if udp.rows.0.len() == 1 && (!AUX || udp.rows.1.is_empty()) {
                            udp.turn = 0;
                            if matches!(
                                udp.rows.0[0].socket,
                                Some(Socket::Udp(ref s)) if s.row.tx.len == 0
                            ) {
                                sockets.udp.save_tx_view(&udp);
                                return sent;
                            }
                        }
                    }
                }
            }
        }
        let turn = udp.turn;
        sockets.udp.save_tx_view(&udp);
        self.drain_udp_tx_cold::<D, IS_IP, REV>(timestamp, device, sockets, turn, sent)
    }

    #[allow(
        clippy::too_many_lines,
        reason = "cold deferred and link-drain fallback for both IP and Ethernet media"
    )]
    #[cold]
    #[inline(never)]
    fn drain_udp_tx_cold<D: Device + ?Sized, const IS_IP: bool, const REV: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
        mut sent: bool,
    ) -> bool {
        let slice = &mut sockets.tcp.rows.storage.as_mut()
            [sockets.bounds.udp_start..sockets.bounds.udp_end];
        let mut udp = sockets.udp.make_tx_view::<REV, true>(
            slice,
            &mut sockets.kept[..],
            &sockets.udp_addresses,
            start_at,
        );
        if IS_IP {
            loop {
                match self.stack.prepare_udp_ip(&mut udp) {
                    UdpIpStep::None => {
                        sockets.udp.save_tx_view(&udp);
                        return sent || sockets.refuse_unsendable_udp(self.stack.last_now());
                    }
                    UdpIpStep::Retry => sent = true,
                    UdpIpStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            break;
                        };
                        tx.consume(plan.total, |buf| {
                            self.stack.emit_udp_ip(&mut udp, &plan, buf);
                        });
                        sent = true;
                        if udp.rows.0.len() == 1
                            && udp.rows.1.is_empty()
                            && matches!(
                                udp.rows.0[0].socket,
                                Some(Socket::Udp(ref s)) if s.row.tx.len == 0
                            )
                        {
                            break;
                        }
                    }
                }
            }
        } else {
            loop {
                match self.stack.prepare_udp_eth(&mut udp) {
                    UdpEthStep::None => {
                        sockets.udp.save_tx_view(&udp);
                        return sent || sockets.refuse_unsendable_udp(self.stack.last_now());
                    }
                    UdpEthStep::Retry => sent = true,
                    UdpEthStep::DrainLink => {
                        if Self::drain_link(&mut self.stack, timestamp, device) {
                            sent = true;
                        }
                        if self.stack.has_link_owed() {
                            break;
                        }
                    }
                    UdpEthStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            break;
                        };
                        tx.consume(plan.frame_len, |buf| {
                            self.stack.emit_udp_eth(&mut udp, &plan, buf);
                        });
                        sent = true;
                        if udp.rows.0.len() == 1
                            && udp.rows.1.is_empty()
                            && matches!(
                                udp.rows.0[0].socket,
                                Some(Socket::Udp(ref s)) if s.row.tx.len == 0
                            )
                        {
                            break;
                        }
                    }
                }
            }
        }
        sockets.udp.save_tx_view(&udp);
        sent
    }

    /// Emits queued outbound UDP datagrams in a dedicated right-associated
    /// loop so UDP TX stays fused without bloating TCP's `Interface::poll`.
    #[inline(never)]
    fn drain_udp_tx_fwd<D: Device + ?Sized, const IS_IP: bool, const AUX: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
    ) -> bool {
        self.drain_udp_tx_body::<D, IS_IP, false, AUX>(timestamp, device, sockets, start_at)
    }

    #[cold]
    #[inline(never)]
    fn drain_udp_tx_rev<D: Device + ?Sized, const IS_IP: bool, const AUX: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
    ) -> bool {
        self.drain_udp_tx_body::<D, IS_IP, true, AUX>(timestamp, device, sockets, start_at)
    }

    /// UDP's turn ahead of TCP's, after the device ran out of tokens while
    /// TCP still had segments (`SocketSet::udp_first`): the queued datagrams
    /// go first this time, and TCP's turn follows with the tokens left.
    #[cold]
    #[inline(never)]
    fn udp_turn_first<D: Device + ?Sized, const IS_IP: bool, const AUX: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> bool {
        sockets.udp_first = false;
        if !sockets.udp_waiting::<AUX>() {
            return false;
        }
        let turn = sockets.udp.turn;
        if udp_reverse(&sockets.bounds) {
            self.drain_udp_tx_rev::<D, IS_IP, AUX>(timestamp, device, sockets, turn)
        } else {
            self.drain_udp_tx_fwd::<D, IS_IP, AUX>(timestamp, device, sockets, turn)
        }
    }

    /// Out-of-line link TX/timer drain and IPv6 generation sync when
    /// `needs_link_drain()` triggers inside `egress_loop`. Returns
    /// `(changed, should_break)`.
    #[cold]
    #[inline(never)]
    fn drain_link_cold<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> (bool, bool) {
        let changed = Self::drain_link(&mut self.stack, timestamp, device);
        if self.stack.sync6() {
            self.sync_sockets_slow(sockets);
        }
        (changed, self.stack.has_link_owed())
    }

    /// Right-associated TX loop shared by `poll_egress` and `poll`: delegates
    /// planning and framing to [`Stack`] so LLVM fuses layers without spills.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "right-associated TX loop stays in one body so LLVM fuses layers without Pending spills"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_loop<D: Device + ?Sized, const IS_IP: bool, const AUX: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
    ) -> bool {
        let mut changed = already_changed;
        loop {
            if sockets.udp.send_error.is_some() {
                sockets.drain_udp_send_errors(self.stack.last_now());
                changed = true;
            }
            if !IS_IP && self.stack.needs_link_drain() {
                let (drained, still_owed) = self.drain_link_cold(timestamp, device, sockets);
                changed |= drained;
                if still_owed {
                    break;
                }
            }
            if self.stack.needs_ip_drain() {
                if Self::drain_ip(&mut self.stack, timestamp, device) {
                    changed = true;
                }
                if self.stack.has_ip_owed() {
                    if IS_IP || !self.stack.sync6() {
                        break;
                    }
                    self.sync_sockets_slow(sockets);
                    continue;
                }
            }
            // The DHCPv4 and DNS sockets take what their UDP sockets
            // received and queue what they send on them, before UDP sends.
            #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
            if AUX && sockets.has_aux() {
                changed |= self.serve_aux(timestamp, sockets);
            }
            let udp_went_first = sockets.udp_first;
            if udp_went_first {
                changed |= self.udp_turn_first::<D, IS_IP, AUX>(timestamp, device, sockets);
            }
            if (sockets.tcp.rows.tcp_end > 0) | (sockets.tcp.owed_len > 0) {
                if IS_IP {
                    loop {
                        match self.stack.prepare_tcp_ip(&mut sockets.tcp) {
                            TcpIpStep::None => break,
                            TcpIpStep::Retry => changed = true,
                            TcpIpStep::Emit(plan) => {
                                let Some(tx) = device.transmit(timestamp) else {
                                    sockets.udp_first =
                                        !udp_went_first & (sockets.bounds.udp_count > 0);
                                    break;
                                };
                                tx.consume(plan.total, |buf| {
                                    self.stack.emit_tcp_ip(&mut sockets.tcp, &plan, buf);
                                });
                                changed = true;
                            }
                        }
                    }
                } else {
                    loop {
                        match self.stack.prepare_tcp_eth(&mut sockets.tcp) {
                            TcpEthStep::None => break,
                            TcpEthStep::Retry => changed = true,
                            TcpEthStep::DrainLink => {
                                if Self::drain_link(&mut self.stack, timestamp, device) {
                                    changed = true;
                                }
                                if self.stack.has_link_owed() {
                                    break;
                                }
                            }
                            TcpEthStep::Emit(plan) => {
                                let Some(tx) = device.transmit(timestamp) else {
                                    sockets.udp_first =
                                        !udp_went_first & (sockets.bounds.udp_count > 0);
                                    break;
                                };
                                tx.consume(plan.frame_len, |buf| {
                                    self.stack.emit_tcp_eth(&mut sockets.tcp, &plan, buf);
                                });
                                changed = true;
                                if (sockets.tcp.rows.tcp_end == 1)
                                    & (sockets.tcp.owed_len == 0)
                                    & !matches!(
                                        sockets.tcp.rows.storage.first(),
                                        Some(SocketStorage {
                                            socket: Some(Socket::Tcp(s)),
                                        }) if s.conn.owes
                                    )
                                {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if sockets.udp_waiting::<AUX>() {
                // The round goes on from the turn the last egress left,
                // so a socket that always has a datagram holds up no
                // other socket's when the device takes few frames.
                let turn = sockets.udp.turn;
                let sent = if udp_reverse(&sockets.bounds) {
                    self.drain_udp_tx_rev::<D, IS_IP, AUX>(timestamp, device, sockets, turn)
                } else {
                    self.drain_udp_tx_fwd::<D, IS_IP, AUX>(timestamp, device, sockets, turn)
                };
                if sent {
                    changed = true;
                }
            }
            if IS_IP || !self.stack.sync6() {
                break;
            }
            self.sync_sockets_slow(sockets);
        }
        changed
    }

    /// Runs the `DHCPv4` and DNS sockets on their UDP sockets: each takes
    /// what its UDP socket received and queues what it sends there, for UDP
    /// to send as any other datagram.
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    #[cfg_attr(
        not(feature = "socket-dhcpv4"),
        expect(
            unused_variables,
            reason = "only the DHCPv4 sockets read the poll's instant"
        )
    )]
    #[cold]
    #[inline(never)]
    fn serve_aux(&mut self, timestamp: Instant, sockets: &mut SocketSet<'_>) -> bool {
        let mut changed = false;
        #[cfg(feature = "socket-dns")]
        if sockets.dns_count > 0 {
            changed |= sockets.drive_dns(&mut self.inner, self.stack.last_now());
        }
        #[cfg(feature = "socket-dhcpv4")]
        if sockets.dhcp_count > 0 {
            changed |= sockets.serve_dhcp(
                &mut self.stack,
                timestamp,
                self.hardware,
                &mut self.inner.dhcp_stream,
            );
        }
        changed
    }

    /// Out-of-line `poll_egress` path when `DHCPv4` or DNS sockets are present.
    #[cold]
    #[inline(never)]
    fn poll_egress_with_aux<D: Device + ?Sized>(
        &mut self,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let timestamp = self.inner.now;
        self.prepare_sockets_aux(sockets);
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, true>(timestamp, device, sockets, false)
        } else {
            self.egress_loop::<D, false, true>(timestamp, device, sockets, false)
        } | sockets.finish_poll();
        poll_result_of(changed)
    }

    /// Pulls upward notices and transmits frames owed by the interface and
    /// `sockets` through `device`.
    pub fn poll_egress<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let eff_ts = self.advance_time::<false>(timestamp);
        if self.inner.due {
            self.routes_or_ports_due(sockets);
        }
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_aux() {
                return self.poll_egress_with_aux(device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, false>(eff_ts, device, sockets, false)
        } else {
            self.egress_loop::<D, false, false>(eff_ts, device, sockets, false)
        } | sockets.finish_poll();
        poll_result_of(changed)
    }

    /// Out-of-line `poll` path when at least one `DHCPv4` or DNS socket is
    /// registered in `sockets`.
    #[cold]
    #[inline(never)]
    fn poll_with_aux<D: Device + ?Sized>(
        &mut self,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let timestamp = self.inner.now;
        self.prepare_sockets_aux(sockets);
        let mut received = false;
        let mut taken = 0;
        self.receive_more = false;
        while let Some((rx, _)) = device.receive(timestamp) {
            let stack = &mut self.stack;
            rx.consume(|frame| stack.deliver_frame(sockets, frame));
            received = true;
            // The DHCPv4 and DNS sockets take each datagram as it comes,
            // so what else arrives in the poll never fills their queues
            // before a reply they wait for.
            #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
            if sockets.has_aux() {
                received |= sockets.aux_replies(
                    timestamp,
                    self.hardware,
                    &mut self.inner.dhcp_stream,
                    self.stack.last_now(),
                );
            }
            taken += 1;
            if taken >= self.receive_budget {
                self.receive_more = true;
                break;
            }
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, true>(timestamp, device, sockets, received)
        } else {
            self.egress_loop::<D, false, true>(timestamp, device, sockets, received)
        } | sockets.finish_poll();
        poll_result_of(changed)
    }

    /// The poll's work before its frames (`Context::due`): applies changed
    /// routes, and settles the ephemeral ports `connect` drew against the
    /// connections in `sockets` (`SocketSet::settle_drawn_ports`), before
    /// any SYN goes.
    #[cold]
    #[inline(never)]
    fn routes_or_ports_due(&mut self, sockets: &mut SocketSet<'_>) {
        self.inner.due = false;
        sockets.tcp.rows.tcp_end = sockets.bounds.tcp_end;
        if self.inner.routes.changed {
            self.configure();
        }
        sockets.settle_drawn_ports();
    }

    /// Medium-specialized poll body so IP and Ethernet each keep their own
    /// compact register allocation and stack frame.
    #[inline(never)]
    fn poll_medium<D: Device + ?Sized, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let eff_ts = self.advance_time::<IS_IP>(timestamp);
        if self.inner.due {
            self.routes_or_ports_due(sockets);
        }
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_aux() {
                return self.poll_with_aux(device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let mut received = false;
        let mut taken = 0;
        self.receive_more = false;
        while let Some((rx, _)) = device.receive(eff_ts) {
            let stack = &mut self.stack;
            let mut direct = DirectSockets(sockets);
            rx.consume(|frame| {
                if IS_IP {
                    stack.deliver_frame_ip(&mut direct, frame);
                } else {
                    stack.deliver_frame_eth(&mut direct, frame);
                }
            });
            received = true;
            taken += 1;
            if taken >= self.receive_budget {
                self.receive_more = true;
                break;
            }
        }
        let changed = self.egress_loop::<D, IS_IP, false>(eff_ts, device, sockets, received)
            | sockets.finish_poll();
        poll_result_of(changed)
    }

    /// Brings the interface and `sockets` to `timestamp`: runs maintenance,
    /// drains every frame the device received, and emits every frame the
    /// layers owe.
    #[inline]
    pub fn poll<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        if self.stack.is_ip_medium() {
            self.poll_medium::<D, true>(timestamp, device, sockets)
        } else {
            self.poll_medium::<D, false>(timestamp, device, sockets)
        }
    }

    /// Asks IP for the receive and send message size limits for a UDP destination.
    /// Both counts include the UDP header.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn udp_max_sizes(&self, local: IpAddress, remote: IpAddress, tos: u8) -> (usize, usize) {
        self.stack
            .udp_max_sizes(core_address_of(local), core_address_of(remote), tos)
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        let base = self.effective_timestamp(timestamp);
        if self.receive_more {
            return Some(base);
        }
        let raw_ms = instant_to_ms(timestamp);
        let wake = if sockets.udp.deferred_at != u64::MAX && self.stack.link_failed() {
            0
        } else {
            sockets.wake()
        };
        let next_ms = self.stack.next_poll_ms(raw_ms, wake);
        let mut wake = poll_at_micros(base.total_micros(), next_ms).map(Instant::from_micros_const);
        if sockets.has_aux() {
            wake = sockets.aux_poll_at(base, wake);
        }
        wake
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Duration> {
        let base = self.effective_timestamp(timestamp);
        self.poll_at(timestamp, sockets).map(|at| {
            Duration::from_micros(poll_delay_micros(base.total_micros(), at.total_micros()))
        })
    }
}

#[inline]
const fn poll_result_of(changed: bool) -> PollResult {
    if changed {
        PollResult::SocketStateChanged
    } else {
        PollResult::None
    }
}

/// The TCP layer's rows backed directly by the set's [`SocketStorage`] slice.
/// `tcp_end` tracks one past the highest occupied TCP slot so scans skip
/// trailing UDP and empty slots.
pub(crate) struct SocketRows<'a> {
    storage: ManagedSlice<'a, SocketStorage<'a>>,
    tcp_end: usize,
}

impl<'a> Rows<Conn<ManagedSlice<'a, u8>, RunTable<'a>>> for SocketRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.tcp_end
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&Conn<ManagedSlice<'a, u8>, RunTable<'a>>> {
        match self.storage.as_ref().get(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => Some(&s.conn),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut Conn<ManagedSlice<'a, u8>, RunTable<'a>>> {
        match self.storage.as_mut().get_mut(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => Some(&mut s.conn),
            _ => None,
        }
    }
}

#[allow(
    clippy::large_enum_variant,
    reason = "default socket sets keep TCP tables inline"
)]
pub(crate) enum Table<'a, T, const INLINE: usize> {
    Inline {
        values: [T; INLINE],
        len: usize,
    },
    #[cfg(feature = "alloc")]
    Heap(
        alloc::boxed::Box<[T]>,
        core::marker::PhantomData<&'a mut [T]>,
    ),
    #[cfg(not(feature = "alloc"))]
    Borrowed(&'a mut [T]),
}

impl<T: Copy, const INLINE: usize> Table<'_, T, INLINE> {
    const fn inline(value: T) -> Self {
        Self::Inline {
            values: [value; INLINE],
            len: INLINE,
        }
    }

    const fn try_inline(value: T, len: usize) -> Option<Self> {
        if len > INLINE {
            return None;
        }
        Some(Self::Inline {
            values: [value; INLINE],
            len,
        })
    }

    #[cfg(feature = "alloc")]
    fn filled(value: T, len: usize) -> Option<Self> {
        Self::try_inline(value, len).or_else(|| {
            Some(Self::Heap(
                Arena::<T, INLINE>::filled(value, len)?.values,
                core::marker::PhantomData,
            ))
        })
    }

    #[cfg(not(feature = "alloc"))]
    const fn filled(value: T, len: usize) -> Option<Self> {
        Self::try_inline(value, len)
    }
}

impl<T: Copy + Default, const INLINE: usize> Default for Table<'_, T, INLINE> {
    fn default() -> Self {
        Self::inline(T::default())
    }
}

impl<T, const INLINE: usize> AsRef<[T]> for Table<'_, T, INLINE> {
    fn as_ref(&self) -> &[T] {
        match self {
            Self::Inline { values, len } => &values[..*len],
            #[cfg(feature = "alloc")]
            Self::Heap(values, _) => values.as_ref(),
            #[cfg(not(feature = "alloc"))]
            Self::Borrowed(values) => values,
        }
    }
}

impl<T, const INLINE: usize> AsMut<[T]> for Table<'_, T, INLINE> {
    fn as_mut(&mut self) -> &mut [T] {
        match self {
            Self::Inline { values, len } => &mut values[..*len],
            #[cfg(feature = "alloc")]
            Self::Heap(values, _) => values.as_mut(),
            #[cfg(not(feature = "alloc"))]
            Self::Borrowed(values) => values,
        }
    }
}

const DEFAULT_RESET_CAPACITY: usize = RESETS;
const DEFAULT_LISTENER_CAPACITY: usize = fictionet_layer_tcp::LISTENERS;

#[cfg(feature = "alloc")]
type TcpResets<'a> = Arena<TcpOwed, DEFAULT_RESET_CAPACITY>;
#[cfg(not(feature = "alloc"))]
type TcpResets<'a> = Table<'a, TcpOwed, DEFAULT_RESET_CAPACITY>;
type TcpListeners<'a> = Table<'a, fictionet_layer_tcp::Listener, DEFAULT_LISTENER_CAPACITY>;

/// The TCP layer's memory in a [`SocketSet`]: in-place storage over the
/// caller's [`SocketStorage`] slice and its reset ring. Each socket's two
/// run tables are made once, when the socket is.
pub(crate) struct TcpArena<'a>(core::marker::PhantomData<&'a ()>);

impl<'a> TcpMemory for TcpArena<'a> {
    type Buffer = ManagedSlice<'a, u8>;
    type Runs = RunTable<'a>;
    type Rows = SocketRows<'a>;
    type Owed = TcpResets<'a>;
    type Listeners = TcpListeners<'a>;
}

/// A UDP row of the set.
type UdpQueues<'a> = UdpRow<ManagedSlice<'a, Meta>, ManagedSlice<'a, u8>>;

/// What a UDP socket the set keeps for itself serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    not(any(feature = "socket-dhcpv4", feature = "socket-dns")),
    expect(dead_code, reason = "with no DHCPv4 or DNS sockets the set keeps none")
)]
pub(crate) enum Service {
    /// Nothing: the socket is closed and may be taken again.
    Free,
    /// The DNS resolver's queries.
    #[cfg(feature = "socket-dns")]
    Dns,
    /// The `DHCPv4` socket in this slot of the set.
    #[cfg(feature = "socket-dhcpv4")]
    Dhcp(usize),
}

/// An ordinary UDP socket the set keeps for one of its `DHCPv4` or DNS
/// sockets, which smoltcp's API gives no UDP socket of their own. It is a
/// row of the same UDP table as the caller's sockets, after them.
#[cfg_attr(
    not(any(feature = "socket-dhcpv4", feature = "socket-dns")),
    expect(dead_code, reason = "with no DHCPv4 or DNS sockets the set keeps none")
)]
pub(crate) struct ServiceSocket<'a> {
    /// The socket.
    pub(crate) socket: crate::socket::udp::Socket<'a>,
    /// What it serves.
    pub(crate) service: Service,
}

/// The UDP sockets a set keeps for its `DHCPv4` and DNS sockets.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
pub(crate) type ServiceSockets<'a> = alloc::vec::Vec<ServiceSocket<'a>>;
/// With no `DHCPv4` or DNS sockets a set keeps none.
#[cfg(not(any(feature = "socket-dhcpv4", feature = "socket-dns")))]
pub(crate) type ServiceSockets<'a> = [ServiceSocket<'a>; 0];

/// The queues of the UDP socket a `DHCPv4` socket goes on: room for one
/// message out, the latest of its exchange (RFC 2131 section 4.1: a client
/// retransmits it, and a newer one replaces it), and for four replies of
/// the longest the client takes.
#[cfg(feature = "socket-dhcpv4")]
const DHCP_SOCKET: Queues = Queues {
    rx_entries: 4,
    rx_octets: 4 * crate::socket::dhcpv4::MAX_PACKET_SIZE,
    tx_entries: 1,
    tx_octets: crate::socket::dhcpv4::MAX_OUTGOING_SIZE,
};

/// How large a kept UDP socket's queues are: entries and octets of each.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
#[derive(Clone, Copy)]
pub(crate) struct Queues {
    /// Datagrams the receive queue holds.
    pub(crate) rx_entries: usize,
    /// Octets the receive queue holds.
    pub(crate) rx_octets: usize,
    /// Datagrams the send queue holds.
    pub(crate) tx_entries: usize,
    /// Octets the send queue holds.
    pub(crate) tx_octets: usize,
}

/// Binds a UDP socket the set keeps to `endpoint` for `service`: a free one
/// whose queues are at least `queues`, or a new one. Answers its place, or
/// `None` when the bind is refused (port zero).
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
pub(crate) fn open_kept<'a>(
    kept: &mut ServiceSockets<'a>,
    service: Service,
    endpoint: crate::wire::IpListenEndpoint,
    queues: Queues,
) -> Option<usize> {
    use crate::socket::udp::{PacketBuffer, Socket as UdpSocket};
    let fits = |k: &ServiceSocket<'a>| {
        (k.service == Service::Free)
            & (k.socket.packet_recv_capacity() >= queues.rx_entries)
            & (k.socket.payload_recv_capacity() >= queues.rx_octets)
            & (k.socket.packet_send_capacity() >= queues.tx_entries)
            & (k.socket.payload_send_capacity() >= queues.tx_octets)
    };
    let at = if let Some(at) = kept.iter().position(fits) {
        at
    } else {
        let socket = UdpSocket::new(
            PacketBuffer::new(
                alloc::vec![Meta::EMPTY; queues.rx_entries],
                alloc::vec![0u8; queues.rx_octets],
            ),
            PacketBuffer::new(
                alloc::vec![Meta::EMPTY; queues.tx_entries],
                alloc::vec![0u8; queues.tx_octets],
            ),
        );
        kept.push(ServiceSocket {
            socket,
            service: Service::Free,
        });
        kept.len() - 1
    };
    let slot = &mut kept[at];
    if slot.socket.bind(endpoint).is_err() {
        return None;
    }
    slot.service = service;
    Some(at)
}

/// Mutable view of the UDP sockets inside a [`SocketSet`]'s storage slice,
/// then, with `AUX`, the UDP sockets the set keeps ([`ServiceSocket`]).
/// A set keeps them only for its `DHCPv4` and DNS sockets: the paths that
/// run with none of those (`!SocketSet::has_aux`) take the view without.
pub(crate) struct UdpRowsMut<'b, 'a, const REV: bool, const AUX: bool>(
    &'b mut [SocketStorage<'a>],
    &'b mut [ServiceSocket<'a>],
);

impl<'a, const REV: bool, const AUX: bool> Rows<UdpQueues<'a>> for UdpRowsMut<'_, 'a, REV, AUX> {
    #[inline]
    fn count(&self) -> usize {
        if AUX {
            self.0.len() + self.1.len()
        } else {
            self.0.len()
        }
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if AUX && at >= slots {
            return match self.1.get(at - slots) {
                Some(kept) => Some(&kept.socket.row),
                None => None,
            };
        }
        let idx = if REV { slots - 1 - at } else { at };
        match self.0.get(idx) {
            Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) => Some(&s.row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut UdpQueues<'a>> {
        let slots = self.0.len();
        if AUX && at >= slots {
            return match self.1.get_mut(at - slots) {
                Some(kept) => Some(&mut kept.socket.row),
                None => None,
            };
        }
        let idx = if REV { slots - 1 - at } else { at };
        match self.0.get_mut(idx) {
            Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) => Some(&mut s.row),
            _ => None,
        }
    }
}

/// Read-only view of the UDP sockets inside a [`SocketSet`]'s storage
/// slice, then, with `AUX`, the UDP sockets the set keeps.
pub(crate) struct UdpRowsRef<'b, 'a, const REV: bool, const AUX: bool>(
    &'b [SocketStorage<'a>],
    &'b [ServiceSocket<'a>],
);

impl<'a, const REV: bool, const AUX: bool> Rows<UdpQueues<'a>> for UdpRowsRef<'_, 'a, REV, AUX> {
    #[inline]
    fn count(&self) -> usize {
        if AUX {
            self.0.len() + self.1.len()
        } else {
            self.0.len()
        }
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if AUX && at >= slots {
            return match self.1.get(at - slots) {
                Some(kept) => Some(&kept.socket.row),
                None => None,
            };
        }
        let idx = if REV { slots - 1 - at } else { at };
        match self.0.get(idx) {
            Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) => Some(&s.row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, _at: usize) -> Option<&mut UdpQueues<'a>> {
        None
    }
}

/// Mutable UDP memory view borrowing the set's storage slice.
pub(crate) struct UdpView<'b, 'a, const REV: bool, const AUX: bool>(
    core::marker::PhantomData<&'b mut &'a ()>,
);

impl<'b, 'a, const REV: bool, const AUX: bool> UdpMemory for UdpView<'b, 'a, REV, AUX> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsMut<'b, 'a, REV, AUX>;
    type Addresses = &'b UdpAddresses<'a>;
    const BOOTSTRAP: fictionet_layer_udp::Bootstrap = bootstrap_of(AUX);
}

/// Read-only UDP memory view for `&self` wake queries.
pub(crate) struct UdpRefView<'b, 'a, const REV: bool, const AUX: bool>(
    core::marker::PhantomData<&'b &'a ()>,
);

impl<'b, 'a, const REV: bool, const AUX: bool> UdpMemory for UdpRefView<'b, 'a, REV, AUX> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsRef<'b, 'a, REV, AUX>;
    type Addresses = &'b UdpAddresses<'a>;
    const BOOTSTRAP: fictionet_layer_udp::Bootstrap = bootstrap_of(AUX);
}

/// The most a UDP view's sockets may hold of the permission to send from
/// the unspecified address: only a socket the set keeps for a `DHCPv4`
/// socket holds it (`SocketSet::permit_kept`), so only a view with those
/// (`AUX`) may.
const fn bootstrap_of(aux: bool) -> fictionet_layer_udp::Bootstrap {
    if aux {
        fictionet_layer_udp::Bootstrap::Acquiring
    } else {
        fictionet_layer_udp::Bootstrap::Off
    }
}

/// Persistent host-level UDP state stored alongside the socket slice.
struct UdpState {
    turn: usize,
    chosen: usize,
    source4: u32,
    source6: u128,
    size4_max: usize,
    size6_max: usize,
    send_error: Option<SendRefusal>,
    send_error_at: usize,
    ephemeral_binds: u64,
    deferred_at: u64,
}

/// The most data octets a UDP datagram carries under IP's `MMS_S`
/// `size` and the Length field's limit `length_max` (RFC 768; RFC 1122
/// section 3.3.3); `usize::MAX` while `size` is zero, before the set meets
/// an interface.
const fn udp_payload_max(size: usize, length_max: usize) -> usize {
    if size == 0 {
        return usize::MAX;
    }
    let most = if size < length_max { size } else { length_max };
    most.saturating_sub(fictionet_layer_udp::HEADER)
}

impl UdpState {
    /// Gives `socket` the most data octets a datagram carries under the
    /// interface's MTU, and checks its bound address and the sources of
    /// the datagrams it queued against the host's `addresses` (RFC 1122
    /// section 3.3.4.2), so a send never looks them up.
    fn sync_socket(
        &self,
        socket: &mut crate::socket::udp::Socket<'_>,
        addresses: &UdpAddresses<'_>,
    ) {
        socket.payload4_max = udp_payload_max(self.size4_max, fictionet_layer_udp::LENGTH4_MAX);
        socket.payload6_max = udp_payload_max(self.size6_max, fictionet_layer_udp::LENGTH6_MAX);
        socket
            .row
            .check_source(self.source4, self.source6, addresses);
    }

    const fn new() -> Self {
        Self {
            turn: 0,
            chosen: 0,
            source4: 0,
            source6: 0,
            size4_max: 0,
            size6_max: 0,
            send_error: None,
            send_error_at: 0,
            ephemeral_binds: 0,
            deferred_at: u64::MAX,
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies on hot TX/RX paths"
    )]
    const fn make_tx_view<'b, 'a, const REV: bool, const AUX: bool>(
        &self,
        slice: &'b mut [SocketStorage<'a>],
        kept: &'b mut [ServiceSocket<'a>],
        addresses: &'b UdpAddresses<'a>,
        turn: usize,
    ) -> Udp<UdpView<'b, 'a, REV, AUX>> {
        Udp {
            rows: UdpRowsMut(slice, kept),
            addresses,
            turn,
            chosen: usize::MAX,
            source4: self.source4,
            source6: self.source6,
            size4_max: self.size4_max,
            size6_max: self.size6_max,
            send_error: None,
            send_error_at: 0,
            ephemeral_key: [0; 32],
            ephemeral_binds: 0,
            deferred_at: self.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies on hot TX/RX paths"
    )]
    const fn save_tx_view<const REV: bool, const AUX: bool>(
        &mut self,
        udp: &Udp<UdpView<'_, '_, REV, AUX>>,
    ) {
        self.turn = udp.turn;
        self.send_error = udp.send_error;
        self.send_error_at = udp.send_error_at;
        self.deferred_at = udp.deferred_at;
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies on hot RX/pull paths"
    )]
    const fn make_full_view<'b, 'a, const REV: bool>(
        &self,
        slice: &'b mut [SocketStorage<'a>],
        kept: &'b mut [ServiceSocket<'a>],
        addresses: &'b UdpAddresses<'a>,
    ) -> Udp<UdpView<'b, 'a, REV, true>> {
        Udp {
            rows: UdpRowsMut(slice, kept),
            addresses,
            turn: self.turn,
            chosen: self.chosen,
            source4: self.source4,
            source6: self.source6,
            size4_max: self.size4_max,
            size6_max: self.size6_max,
            send_error: self.send_error,
            send_error_at: self.send_error_at,
            // The facade binds no ephemeral UDP port: smoltcp's `bind`
            // refuses port zero, and DNS draws its own from its source.
            ephemeral_key: [0; 32],
            ephemeral_binds: self.ephemeral_binds,
            deferred_at: self.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies on hot RX/pull paths"
    )]
    const fn save_full_view<const REV: bool>(&mut self, udp: &Udp<UdpView<'_, '_, REV, true>>) {
        self.turn = udp.turn;
        self.chosen = udp.chosen;
        self.send_error = udp.send_error;
        self.send_error_at = udp.send_error_at;
        self.ephemeral_binds = udp.ephemeral_binds;
        self.deferred_at = udp.deferred_at;
    }

    #[inline]
    const fn make_ref_view<'b, 'a, const REV: bool>(
        &self,
        slice: &'b [SocketStorage<'a>],
        kept: &'b [ServiceSocket<'a>],
        addresses: &'b UdpAddresses<'a>,
    ) -> Udp<UdpRefView<'b, 'a, REV, true>> {
        Udp {
            rows: UdpRowsRef(slice, kept),
            addresses,
            turn: self.turn,
            chosen: self.chosen,
            source4: self.source4,
            source6: self.source6,
            size4_max: self.size4_max,
            size6_max: self.size6_max,
            send_error: self.send_error,
            send_error_at: self.send_error_at,
            // The facade binds no ephemeral UDP port: smoltcp's `bind`
            // refuses port zero, and DNS draws its own from its source.
            ephemeral_key: [0; 32],
            ephemeral_binds: self.ephemeral_binds,
            deferred_at: self.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
        }
    }
}

const fn core_address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

/// Whether the UDP sockets sit at the end of the storage and count down.
/// Without `alloc` the storage is always a borrowed slice, which is laid out
/// that way, so the other layout's code is never built.
#[inline]
const fn udp_reverse(bounds: &SlotBounds) -> bool {
    !cfg!(feature = "alloc") || bounds.is_udp_reverse()
}

/// Kind of socket added to a [`SocketSet`].
#[derive(Clone, Copy)]
enum AddedKind {
    Tcp,
    Udp,
    #[cfg(feature = "socket-dhcpv4")]
    Dhcpv4,
    #[cfg(feature = "socket-dns")]
    Dns,
}

/// A set of sockets backed by caller-provided [`SocketStorage`] (borrowed
/// slice in `no_std`, or growable `Vec` with the `alloc` feature).
pub struct SocketSet<'a> {
    tcp: Tcp<TcpArena<'a>>,
    udp: UdpState,
    /// The host's addresses UDP may send from (RFC 1122 section 3.3.4.2).
    udp_addresses: UdpAddresses<'a>,
    /// The UDP sockets the set keeps for its `DHCPv4` and DNS sockets, rows
    /// of the UDP table after the caller's.
    kept: ServiceSockets<'a>,
    bounds: SlotBounds,
    released_tcp: usize,
    seeded: bool,
    config_gen: u64,
    arrived_changed: bool,
    /// What the last ICMP error UDP took reports of a path: a Fragmentation
    /// Needed or Packet Too Big about a datagram one of its sockets sent
    /// (Linux `__udp4_lib_err` finds the socket before
    /// `ipv4_sk_update_pmtu`).
    udp_too_big: Option<TooBig>,
    /// The device ran out of transmit tokens while TCP, which goes first,
    /// still had segments and UDP had sockets: UDP goes first at the next
    /// egress, so a bulk TCP sender does not hold UDP's datagrams back.
    udp_first: bool,
    #[cfg(feature = "socket-dhcpv4")]
    dhcp_count: usize,
    #[cfg(feature = "socket-dns")]
    dns_count: usize,
    #[cfg(feature = "socket-dns")]
    dns_runtime: Option<alloc::boxed::Box<DnsRuntime>>,
    /// The DNS engine's timers, none until [`Self::set_dns_timers`].
    #[cfg(feature = "socket-dns")]
    dns_timers: Option<DnsTimers>,
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let count = self
            .tcp
            .rows
            .storage
            .iter()
            .filter(|slot| slot.socket.is_some() && slot.application_owned())
            .count();
        f.debug_struct("SocketSet")
            .field("sockets", &count)
            .field("capacity", &self.tcp.rows.storage.len())
            .finish_non_exhaustive()
    }
}

impl<'a> SocketSet<'a> {
    /// Creates a socket set backed by `sockets`.
    ///
    /// Pass `&mut [SocketStorage::EMPTY; N]` for fixed socket storage, or a
    /// `Vec<SocketStorage<'_>>` (when `alloc` is enabled) for growable
    /// storage. The reset queue is inline when built without `alloc`.
    ///
    /// # Panics
    ///
    /// With `alloc` enabled, panics if the default reset queue cannot be allocated.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        Self::with_tcp_tables(
            sockets.into(),
            TcpResets::filled(NO_RESET, DEFAULT_RESET_CAPACITY).expect("default TCP reset queue"),
            TcpListeners::inline(fictionet_layer_tcp::NO_LISTENER),
        )
    }

    /// Creates a socket set with room for `resets` outstanding TCP resets.
    /// The queue uses one allocation when built with `alloc`. Otherwise
    /// it is inline and cannot exceed the default capacity.
    ///
    /// Returns `None` for zero or a capacity the available storage cannot hold.
    #[must_use]
    pub fn with_reset_capacity<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(
        sockets: S,
        resets: usize,
    ) -> Option<Self> {
        Self::with_tcp_capacities(sockets, resets, DEFAULT_LISTENER_CAPACITY)
    }

    /// Creates a set with the requested TCP reset and listener capacities.
    /// Each listener record holds one passive bind, even when its connection
    /// slots are busy. With allocation, the reset queue is allocated once.
    /// Heap-free callers can use `with_tcp_storage` for larger capacities.
    ///
    /// Returns `None` if the reset capacity is zero or the requested storage
    /// cannot be provisioned.
    #[must_use]
    pub fn with_tcp_capacities<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(
        sockets: S,
        resets: usize,
        listeners: usize,
    ) -> Option<Self> {
        if resets == 0 || resets > fictionet_layer_tcp::MAX_HALF {
            return None;
        }
        let owed = TcpResets::filled(NO_RESET, resets)?;
        let listeners = TcpListeners::filled(fictionet_layer_tcp::NO_LISTENER, listeners)?;
        Some(Self::with_tcp_tables(sockets.into(), owed, listeners))
    }

    /// A heap-free socket set with caller-provided reset and listener storage.
    /// Returns `None` if the reset queue is empty or too large for ring indexing.
    #[cfg(not(feature = "alloc"))]
    #[must_use]
    pub fn with_tcp_storage<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(
        sockets: S,
        resets: &'a mut [TcpOwed],
        listeners: &'a mut [fictionet_layer_tcp::Listener],
    ) -> Option<Self> {
        if resets.is_empty() || resets.len() > fictionet_layer_tcp::MAX_HALF {
            return None;
        }
        resets.fill(NO_RESET);
        listeners.fill(fictionet_layer_tcp::NO_LISTENER);
        Some(Self::with_tcp_tables(
            sockets.into(),
            TcpResets::Borrowed(resets),
            TcpListeners::Borrowed(listeners),
        ))
    }

    /// Uses caller storage for the addresses to which UDP sockets may bind.
    /// Supply at least one entry per configured address in each family.
    #[cfg(not(feature = "alloc"))]
    #[must_use]
    pub fn with_udp_address_storage(mut self, ipv4: &'a mut [u32], ipv6: &'a mut [u128]) -> Self {
        ipv4.fill(0);
        ipv6.fill(0);
        self.udp_addresses = UdpAddresses {
            v4: Table::Borrowed(ipv4),
            v6: Table::Borrowed(ipv6),
        };
        self.config_gen = 0;
        self
    }

    fn with_tcp_tables(
        storage: ManagedSlice<'a, SocketStorage<'a>>,
        owed: TcpResets<'a>,
        listeners: TcpListeners<'a>,
    ) -> Self {
        let udp_layout = match &storage {
            ManagedSlice::Borrowed(_) => UdpLayout::Reverse,
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(_) => UdpLayout::Forward,
        };
        let bounds = SlotBounds::new(storage.len(), udp_layout);
        Self {
            tcp: Tcp {
                rows: SocketRows {
                    storage,
                    tcp_end: 0,
                },
                owed,
                owed_start: 0,
                owed_len: 0,
                key: [0; 32],
                cookies: Cookies::Off,
                listeners,
                turn: 0,
                prepared: Prepared::Nothing,
                built: Built::NONE,
                reports_owed: false,
                advice_owed: false,
                too_big: None,
                deferred_mask: 0,
                deferred_at: u64::MAX,
                clock: 0,
                link_mtu: (0, 0),
                flows: [fictionet_layer_tcp::FLOW_END; fictionet_layer_tcp::FLOWS],
                #[cfg(feature = "trace")]
                trace: fictionet_layer_tcp::trace::HostTrace::net(),
            },
            udp: UdpState::new(),
            #[cfg(feature = "alloc")]
            udp_addresses: UdpAddresses {
                v4: alloc::vec::Vec::new(),
                v6: alloc::vec::Vec::new(),
            },
            #[cfg(not(feature = "alloc"))]
            udp_addresses: UdpAddresses {
                v4: Table::inline(0),
                v6: Table::inline(0),
            },
            bounds,
            released_tcp: 0,
            seeded: false,
            config_gen: 0,
            arrived_changed: false,
            udp_too_big: None,
            udp_first: false,
            #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
            kept: alloc::vec::Vec::new(),
            #[cfg(not(any(feature = "socket-dhcpv4", feature = "socket-dns")))]
            kept: [],
            #[cfg(feature = "socket-dhcpv4")]
            dhcp_count: 0,
            #[cfg(feature = "socket-dns")]
            dns_count: 0,
            #[cfg(feature = "socket-dns")]
            dns_runtime: None,
            #[cfg(feature = "socket-dns")]
            dns_timers: None,
        }
    }

    /// Sets the DNS engine's timers. Pending queries restart at the next
    /// poll and retain their original deadlines. A DNS query needs them:
    /// until they are set, every query fails at the next poll.
    ///
    /// Returns false if the requested values are outside the DNS engine's
    /// supported ranges.
    #[cfg(feature = "socket-dns")]
    pub fn set_dns_timers(&mut self, timers: DnsTimers) -> bool {
        if !timers.valid() {
            return false;
        }
        if self.dns_timers != Some(timers) {
            self.dns_timers = Some(timers);
            if let Some(runtime) = self.dns_runtime.as_deref_mut() {
                runtime.set_timers(timers);
            }
        }
        true
    }

    /// Whether any auxiliary (`DHCPv4` or DNS) socket is present in the set.
    #[inline]
    const fn has_aux(&self) -> bool {
        cfg!(any(feature = "socket-dhcpv4", feature = "socket-dns"))
            && has_aux_flag(self.config_gen)
    }

    /// Recomputes [`AUX_GEN_BIT`] on `config_gen` from the auxiliary socket counts.
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    const fn update_has_aux(&mut self) {
        #[cfg(feature = "socket-dhcpv4")]
        #[cfg(feature = "socket-dns")]
        let any = (self.dhcp_count | self.dns_count) != 0;
        #[cfg(feature = "socket-dhcpv4")]
        #[cfg(not(feature = "socket-dns"))]
        let any = self.dhcp_count != 0;
        #[cfg(not(feature = "socket-dhcpv4"))]
        #[cfg(feature = "socket-dns")]
        let any = self.dns_count != 0;
        self.config_gen = aux_gen_set(self.config_gen, any);
    }

    /// Settles the ephemeral port of every TCP socket whose `connect` drew
    /// one and whose SYN has not gone (RFC 6056 section 3.3.1, Algorithm
    /// 1): when another connection holds the same four-tuple, the socket
    /// steps to the next ephemeral port whose four-tuple is free, and
    /// closes when there is none. Its port is final from here. Then each
    /// socket a `connect` gave ends the host did not see goes in the host's
    /// flow index (`Tcp::file`).
    #[cold]
    #[inline(never)]
    fn settle_drawn_ports(&mut self) {
        let count = self.tcp.rows.tcp_end;
        for at in 0..count {
            let Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) = self.tcp.rows.storage.get(at)
            else {
                continue;
            };
            if s.port_drawn {
                self.settle_drawn_port(at);
            }
            if let Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) = self.tcp.rows.storage.get(at)
                && fictionet_layer_tcp::flow_chain(&s.conn) != s.conn.flow_filed
            {
                self.tcp.file(at);
            }
        }
    }

    /// [`settle_drawn_ports`](Self::settle_drawn_ports) for the socket at
    /// `at`.
    #[inline(never)]
    fn settle_drawn_port(&mut self, at: usize) {
        let Some(SocketStorage {
            socket: Some(Socket::Tcp(s)),
        }) = self.tcp.rows.storage.get_mut(at)
        else {
            return;
        };
        s.port_drawn = false;
        if !(s.conn.syn_unsent()
            & matches!(
                s.conn.incarnation.state,
                fictionet_layer_tcp::State::SynSent
            ))
        {
            return;
        }
        let mut ends = s.conn.incarnation.ends;
        if !self.tcp.connect_conflicts(at, &ends) {
            return;
        }
        let range = 0x1_0000 - u32::from(fictionet_layer_tcp::EPHEMERAL_FIRST);
        let first = u32::from(ends.local_port) - u32::from(fictionet_layer_tcp::EPHEMERAL_FIRST);
        let mut free = None;
        for step in 1..range {
            ends.local_port =
                fictionet_layer_tcp::EPHEMERAL_FIRST + ((first + step) % range) as u16;
            if !self.tcp.connect_conflicts(at, &ends) {
                free = Some(ends);
                break;
            }
        }
        if let Some(Socket::Tcp(s)) = &mut self.tcp.rows.storage[at].socket {
            s.take_ends(free);
        }
    }

    /// Gives every UDP socket the most data octets a datagram carries under
    /// the interface's MTU, for `send_slice` to refuse a larger one, and
    /// checks its bound address against the host's addresses.
    #[cold]
    #[inline(never)]
    fn sync_udp_sockets(&mut self) {
        for slot in &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end]
        {
            if let Some(Socket::Udp(s)) = &mut slot.socket {
                self.udp.sync_socket(s, &self.udp_addresses);
            }
        }
        for kept in &mut self.kept[..] {
            self.udp.sync_socket(&mut kept.socket, &self.udp_addresses);
        }
    }

    /// Updates cached socket counts and TCP/UDP index bounds via [`SlotBounds`].
    #[allow(
        clippy::missing_const_for_fn,
        reason = "allocates Box<DnsRuntime> when the alloc feature is enabled"
    )]
    fn note_added(&mut self, index: usize, kind: AddedKind) {
        match kind {
            AddedKind::Tcp => {
                self.bounds.note_add_tcp(index);
                self.tcp.rows.tcp_end = self.bounds.tcp_end;
                if let Some(Socket::Tcp(s)) = &mut self.tcp.rows.storage[index].socket {
                    s.conn.flow_next = fictionet_layer_tcp::FLOW_END;
                    s.conn.flow_filed = fictionet_layer_tcp::FLOW_END;
                }
                self.tcp.file(index);
            }
            AddedKind::Udp => {
                if self
                    .bounds
                    .note_add_udp(index, self.udp.send_error.is_some())
                {
                    self.udp.turn = 0;
                }
                if let Some(Socket::Udp(s)) = &mut self.tcp.rows.storage[index].socket {
                    self.udp.sync_socket(s, &self.udp_addresses);
                }
            }
            #[cfg(feature = "socket-dhcpv4")]
            AddedKind::Dhcpv4 => {
                self.dhcp_count += 1;
                self.config_gen = aux_gen_set(self.config_gen, true);
            }
            #[cfg(feature = "socket-dns")]
            AddedKind::Dns => {
                self.dns_count += 1;
                self.config_gen = aux_gen_set(self.config_gen, true);
                if self.dns_runtime.is_none() {
                    self.dns_runtime = Some(alloc::boxed::Box::new(DnsRuntime::with_timers(
                        self.dns_timers,
                    )));
                }
            }
        }
    }

    /// Recomputes cached TCP/UDP index bounds via [`SlotBounds::apply_recomputed`].
    fn recompute_bounds(&mut self) {
        let capacity = self.tcp.rows.storage.len();
        let mut tcp_end = 0;
        let mut min_udp = capacity;
        let mut max_udp_end = 0;
        for (i, slot) in self.tcp.rows.storage.iter().enumerate() {
            match &slot.socket {
                Some(Socket::Tcp(_)) => tcp_end = i + 1,
                Some(Socket::Udp(_)) => {
                    if i < min_udp {
                        min_udp = i;
                    }
                    max_udp_end = i + 1;
                }
                #[cfg(feature = "socket-dhcpv4")]
                Some(Socket::Dhcpv4(_)) => {}
                #[cfg(feature = "socket-dns")]
                Some(Socket::Dns(_)) => {}
                None => {}
            }
        }
        let turns = self.bounds.apply_recomputed(
            ScanBounds {
                tcp_end,
                min_udp,
                max_udp_end,
                capacity,
                has_send_error: self.udp.send_error.is_some(),
            },
            self.tcp.turn,
            self.udp.turn,
        );
        self.tcp.rows.tcp_end = self.bounds.tcp_end;
        self.tcp.turn = turns.tcp_turn;
        self.udp.turn = turns.udp_turn;
    }

    /// Adds `socket` to the set and returns its handle.
    ///
    /// TCP and auxiliary sockets take the lowest empty slot; UDP sockets grow
    /// top-down on fixed `Borrowed` slices and at slots `>= udp_start` on
    /// growable `Owned` storage so existing UDP relative row indices never move.
    ///
    /// # Panics
    ///
    /// Panics if the set is backed by a fixed-size borrowed slice and has no
    /// empty slot left.
    pub fn add<T: AnySocket<'a>>(&mut self, socket: T) -> SocketHandle {
        let socket = socket.upcast();
        let kind = match &socket {
            Socket::Tcp(_) => AddedKind::Tcp,
            Socket::Udp(_) => AddedKind::Udp,
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => AddedKind::Dhcpv4,
            #[cfg(feature = "socket-dns")]
            Socket::Dns(_) => AddedKind::Dns,
        };
        let drawn = matches!(&socket, Socket::Tcp(s) if s.port_drawn);
        let listens = matches!(&socket, Socket::Tcp(s) if s.is_listening());
        let index = if matches!(kind, AddedKind::Udp) {
            self.insert_udp_slot(socket)
        } else {
            self.insert_front_slot(socket)
        };
        self.note_added(index, kind);
        if drawn {
            self.settle_drawn_ports();
        }
        if listens {
            self.admit_listen(index);
        }
        SocketHandle(index)
    }

    /// The checked part of the passive OPEN of the TCP socket at `at`, in
    /// LISTEN: it joins the listener the set keeps for its port and bound,
    /// or starts one, which keeps the port listening while the connections
    /// it makes are open. A socket whose listener conflicts with another
    /// on its port (RFC 9293 MUST-42) is closed. A socket set listening
    /// after it was added is checked the same way when a segment first
    /// reaches it.
    #[cold]
    #[inline(never)]
    fn admit_listen(&mut self, at: usize) {
        if matches!(
            self.tcp.admit_listen(at),
            Err(fictionet_layer_tcp::CallError::PortInUse)
        ) && let Some(Socket::Tcp(s)) = &mut self.tcp.rows.storage[at].socket
        {
            s.conn.close_row();
        }
    }

    fn insert_front_slot(&mut self, socket: Socket<'a>) -> usize {
        for (index, slot) in self.tcp.rows.storage.iter_mut().enumerate() {
            if slot.socket.is_none() {
                slot.socket = Some(socket);
                return index;
            }
        }
        match &mut self.tcp.rows.storage {
            ManagedSlice::Borrowed(_) => panic!("adding a socket to a full SocketSet"),
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(vec) => {
                vec.push(SocketStorage {
                    socket: Some(socket),
                });
                vec.len() - 1
            }
        }
    }

    fn insert_udp_slot(&mut self, socket: Socket<'a>) -> usize {
        match &mut self.tcp.rows.storage {
            ManagedSlice::Borrowed(slice) => {
                for index in (0..slice.len()).rev() {
                    if slice[index].socket.is_none() {
                        slice[index].socket = Some(socket);
                        return index;
                    }
                }
                panic!("adding a socket to a full SocketSet");
            }
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(vec) => {
                let start = self.bounds.udp_search_start(self.udp.send_error.is_some());
                let from = start.min(vec.len());
                for (offset, slot) in vec[from..].iter_mut().enumerate() {
                    if slot.socket.is_none() {
                        slot.socket = Some(socket);
                        return from + offset;
                    }
                }
                vec.push(SocketStorage {
                    socket: Some(socket),
                });
                vec.len() - 1
            }
        }
    }

    /// The socket at `handle`.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    #[must_use]
    pub fn get<T: AnySocket<'a>>(&self, handle: SocketHandle) -> &T {
        let socket = self
            .tcp
            .rows
            .storage
            .get(handle.0)
            .filter(|slot| slot.application_owned())
            .and_then(|s| s.socket.as_ref())
            .expect("handle does not refer to a valid socket");
        T::downcast(socket).expect("handle refers to a socket of a wrong type")
    }

    /// The socket at `handle`, to change.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    pub fn get_mut<T: AnySocket<'a>>(&mut self, handle: SocketHandle) -> &mut T {
        let socket = self
            .tcp
            .rows
            .storage
            .get_mut(handle.0)
            .filter(|slot| slot.application_owned())
            .and_then(|s| s.socket.as_mut())
            .expect("handle does not refer to a valid socket");
        T::downcast_mut(socket).expect("handle refers to a socket of a wrong type")
    }

    /// Releases a TCP socket and lets the set finish closing it in the
    /// background. The handle becomes invalid immediately. The slot becomes
    /// available again once the connection is closed and any reset has gone.
    ///
    /// # Panics
    ///
    /// When the handle names no application-owned TCP socket.
    pub fn release_tcp(&mut self, handle: SocketHandle) {
        let now = self.tcp.clock;
        let socket = self.get_mut::<crate::socket::tcp::Socket<'a>>(handle);
        socket.conn.release_application(now);
        self.released_tcp += 1;
        self.reap_released_tcp();
    }

    #[cold]
    #[inline(never)]
    fn reap_released_tcp(&mut self) -> bool {
        let mut reaped = 0;
        for slot in self.tcp.rows.storage.iter_mut().take(self.bounds.tcp_end) {
            if let Some(Socket::Tcp(socket)) = &slot.socket
                && socket.conn.is_orphaned()
                && matches!(
                    socket.conn.incarnation.state,
                    fictionet_layer_tcp::State::Closed
                )
                && !socket.conn.owes
            {
                slot.socket = None;
                reaped += 1;
            }
        }
        if reaped != 0 {
            self.released_tcp -= reaped;
            self.bounds.tcp_count -= reaped;
            self.recompute_bounds();
        }
        reaped != 0
    }

    /// Removes the socket at `handle` and gives it back, as it is. A reset
    /// its ABORT still owes is not sent. A DNS socket's pending queries
    /// leave this set's resolver, which sends nothing more for them; they
    /// start over when the socket is added to a set again.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket.
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        self.tcp.rows.tcp_end = self.bounds.tcp_end;
        self.tcp.unfile(handle.0);
        let mut removed = self
            .tcp
            .rows
            .storage
            .get_mut(handle.0)
            .filter(|slot| slot.application_owned())
            .and_then(|s| s.socket.take())
            .expect("handle does not refer to a valid socket");
        match &mut removed {
            Socket::Tcp(_) => self.bounds.tcp_count -= 1,
            Socket::Udp(_) => self.bounds.udp_count -= 1,
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => {
                self.dhcp_count -= 1;
                self.free_kept(Service::Dhcp(handle.0));
                self.update_has_aux();
            }
            #[cfg(feature = "socket-dns")]
            Socket::Dns(sock) => {
                sock.leave_set();
                self.dns_count -= 1;
                if self.dns_count == 0 {
                    self.free_kept(Service::Dns);
                }
                self.update_has_aux();
            }
        }
        self.recompute_bounds();
        removed
    }

    /// Closes the UDP sockets the set keeps for `service`, which drops what
    /// they hold; with no `DHCPv4` or DNS socket left, the set keeps none.
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    #[cold]
    #[inline(never)]
    fn free_kept(&mut self, service: Service) {
        for kept in &mut self.kept {
            if kept.service == service {
                kept.socket.close();
                kept.service = Service::Free;
            }
        }
        if self.kept.iter().all(|k| k.service == Service::Free) {
            self.kept.clear();
        }
    }

    /// Runs each `DHCPv4` socket of the set on the UDP socket the set keeps
    /// for it, bound to its client port on every address: gives the
    /// socket's binding the permission to send from 0.0.0.0 while the
    /// client acquires its address and takes it back after (dropping what
    /// it queued then), takes the replies the UDP socket received, and
    /// queues on it what the client sends. IP takes a unicast for the
    /// acquisition while any client acquires (`Stack::set_acquiring4`).
    #[cfg(feature = "socket-dhcpv4")]
    #[cold]
    #[inline(never)]
    fn serve_dhcp<I: fictionet_layer_ip::Memory, L: fictionet_layer_link::Memory>(
        &mut self,
        stack: &mut Stack<I, L>,
        now: Instant,
        hardware: HardwareAddress,
        random: &mut Stream,
    ) -> bool {
        let mut changed = false;
        let mut acquiring = false;
        let mut at = 0;
        while at < self.tcp.rows.storage.len() {
            let Some(Socket::Dhcpv4(s)) = &self.tcp.rows.storage[at].socket else {
                at += 1;
                continue;
            };
            let (port, acquires) = (s.client_port, s.acquiring());
            acquiring |= acquires;
            if let Some(place) = self.dhcp_socket(at, port, acquires) {
                changed |= self.serve_dhcp_on(at, place, now, hardware, random);
            }
            at += 1;
        }
        stack.set_acquiring4(acquiring);
        self.sync_kept();
        changed
    }

    /// The place of the UDP socket the set keeps for the `DHCPv4` socket
    /// in slot `at`, bound to `port` on every address, with the permission
    /// to send from 0.0.0.0 while it `acquires` and without it after.
    #[cfg(feature = "socket-dhcpv4")]
    fn dhcp_socket(&mut self, at: usize, port: u16, acquires: bool) -> Option<usize> {
        let service = Service::Dhcp(at);
        let place = match self.kept.iter().position(|k| k.service == service) {
            Some(place) if self.kept[place].socket.endpoint().port == port => place,
            found => {
                if let Some(place) = found {
                    self.kept[place].socket.close();
                    self.kept[place].service = Service::Free;
                }
                let any = crate::wire::IpListenEndpoint { addr: None, port };
                open_kept(&mut self.kept, service, any, DHCP_SOCKET)?
            }
        };
        let row = &mut self.kept[place].socket.row;
        if acquires {
            if row.bootstrap == fictionet_layer_udp::Bootstrap::Off {
                self.permit_kept(place);
            }
        } else if row.bootstrap == fictionet_layer_udp::Bootstrap::Acquiring {
            // The acquisition ended: what it queued from 0.0.0.0 goes no more.
            row.bootstrap = fictionet_layer_udp::Bootstrap::Off;
            row.tx.clear();
        }
        Some(place)
    }

    /// Gives the UDP socket the set keeps at `place` the permission to send
    /// from 0.0.0.0, by the UDP layer's rule (`Udp::permit_bootstrap`): it
    /// is refused while another socket holds its port.
    #[cfg(feature = "socket-dhcpv4")]
    fn permit_kept(&mut self, place: usize) {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        let slots = slice.len();
        if udp_reverse(&self.bounds) {
            let mut udp =
                self.udp
                    .make_full_view::<true>(slice, &mut self.kept[..], &self.udp_addresses);
            let _ = udp.permit_bootstrap(slots + place);
            self.udp.save_full_view(&udp);
        } else {
            let mut udp =
                self.udp
                    .make_full_view::<false>(slice, &mut self.kept[..], &self.udp_addresses);
            let _ = udp.permit_bootstrap(slots + place);
            self.udp.save_full_view(&udp);
        }
    }

    /// One `DHCPv4` socket, in slot `at`, on the UDP socket at `place`:
    /// the replies in, the client's messages out. A message of an exchange
    /// the client has moved on from is taken back from the UDP socket
    /// before it goes. True if the client took a reply or sent.
    #[cfg(feature = "socket-dhcpv4")]
    fn serve_dhcp_on(
        &mut self,
        at: usize,
        place: usize,
        now: Instant,
        hardware: HardwareAddress,
        random: &mut Stream,
    ) -> bool {
        let mut changed = self.dhcp_replies_on(at, place, now, hardware, random);
        let Some(Socket::Dhcpv4(s)) = &mut self.tcp.rows.storage[at].socket else {
            return false;
        };
        let udp = &mut self.kept[place].socket;
        if s.take_superseded() {
            udp.row.tx.clear();
        }
        if udp.row.tx.len == 0 {
            s.socket_drained();
        }
        let mut wire = [0u8; crate::socket::dhcpv4::MAX_OUTGOING_SIZE];
        while let Some(out) = s.next_outgoing(now, hardware, random, &mut wire) {
            if out.length == 0 {
                s.sent();
                continue;
            }
            let to = crate::socket::udp::UdpMetadata {
                endpoint: crate::wire::IpEndpoint::new(
                    IpAddress::Ipv4(out.destination),
                    out.remote_port,
                ),
                local_address: Some(IpAddress::Ipv4(out.source)),
                meta: crate::phy::PacketMeta::default(),
            };
            if udp.send_slice(&wire[..out.length], to).is_err() {
                // The UDP socket still holds the last message, which waits
                // for the link: the next goes when it has gone.
                s.wait_for_link();
                break;
            }
            s.sent();
            changed = true;
        }
        changed
    }

    /// The `DHCPv4` socket in slot `at` takes the replies the UDP socket at
    /// `place` received. True if it took one.
    #[cfg(feature = "socket-dhcpv4")]
    fn dhcp_replies_on(
        &mut self,
        at: usize,
        place: usize,
        now: Instant,
        hardware: HardwareAddress,
        random: &mut Stream,
    ) -> bool {
        let Some(Socket::Dhcpv4(s)) = &mut self.tcp.rows.storage[at].socket else {
            return false;
        };
        let udp = &mut self.kept[place].socket;
        let mut changed = false;
        let port = udp.endpoint().port;
        while let Ok((payload, meta)) = udp.recv() {
            let to = match meta.local_address {
                Some(a) => a,
                None => IpAddress::Ipv4(Ipv4Address::UNSPECIFIED),
            };
            let to = crate::wire::IpEndpoint::new(to, port);
            changed |= s.process(now, hardware, random, meta.endpoint, to, payload);
        }
        changed
    }

    /// The `DHCPv4` and DNS sockets take what their UDP sockets received,
    /// as smoltcp's take a datagram as it comes in; what they send waits
    /// for the egress. True if one took a reply.
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    #[cfg_attr(
        not(feature = "socket-dhcpv4"),
        expect(unused_variables, reason = "only the DHCPv4 sockets read them")
    )]
    #[cfg_attr(
        not(feature = "socket-dns"),
        expect(
            unused_variables,
            reason = "only the DNS sockets read the milliseconds"
        )
    )]
    #[cold]
    #[inline(never)]
    fn aux_replies(
        &mut self,
        now: Instant,
        hardware: HardwareAddress,
        random: &mut Stream,
        now_ms: u64,
    ) -> bool {
        let mut changed = false;
        #[cfg(feature = "socket-dns")]
        if let Some(runtime) = self.dns_runtime.as_deref_mut() {
            changed |= runtime.take_replies(&mut self.tcp.rows.storage, &mut self.kept, now_ms);
            self.tcp.rows.tcp_end = self.bounds.tcp_end;
        }
        #[cfg(feature = "socket-dhcpv4")]
        {
            let mut place = 0;
            while place < self.kept.len() {
                if let Service::Dhcp(at) = self.kept[place].service {
                    changed |= self.dhcp_replies_on(at, place, now, hardware, random);
                }
                place += 1;
            }
        }
        changed
    }

    /// Drives all DNS sockets in the set: takes the replies their UDP
    /// sockets received, runs the resolver, and queues its queries on those
    /// sockets.
    #[cfg(feature = "socket-dns")]
    #[cold]
    #[inline(never)]
    fn drive_dns<const ADDRESSES: usize>(
        &mut self,
        cx: &mut Context<ADDRESSES>,
        now_ms: u64,
    ) -> bool {
        let Some(runtime) = self.dns_runtime.as_deref_mut() else {
            return false;
        };
        let changed = runtime.drive(&mut self.tcp.rows.storage, &mut self.kept, cx, now_ms);
        self.tcp.rows.tcp_end = self.bounds.tcp_end;
        self.sync_kept();
        changed
    }

    /// Checks the addresses of the UDP sockets the set keeps, and of what
    /// they queued, against the host's (RFC 1122 section 3.3.4.2), as for
    /// the caller's sockets.
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    fn sync_kept(&mut self) {
        for kept in &mut self.kept {
            if kept.socket.is_open() {
                self.udp.sync_socket(&mut kept.socket, &self.udp_addresses);
            }
        }
    }

    /// Incorporates earliest `DHCPv4` and DNS poll deadlines into `wake`.
    #[cold]
    #[inline(never)]
    fn aux_poll_at(&self, timestamp: Instant, mut wake: Option<Instant>) -> Option<Instant> {
        #[cfg(feature = "socket-dns")]
        let dns_wake = self.dns_runtime.as_deref().and_then(DnsRuntime::poll_at_ms);
        #[cfg(not(feature = "socket-dns"))]
        let dns_wake: Option<u64> = None;
        let runtime = dns_wake.map(ms_to_instant);
        let sockets = self.tcp.rows.storage.iter().map(|slot| match &slot.socket {
            #[cfg(feature = "socket-dhcpv4")]
            Some(Socket::Dhcpv4(s)) => s.poll_at(),
            #[cfg(feature = "socket-dns")]
            Some(Socket::Dns(s)) => s.poll_at_ms().map(ms_to_instant),
            _ => None,
        });
        for dw in core::iter::once(runtime).chain(sockets).flatten() {
            let clamped = if dw < timestamp { timestamp } else { dw };
            wake = Some(match wake {
                Some(cur) if cur < clamped => cur,
                _ => clamped,
            });
        }
        wake
    }

    /// The sockets with their handles, in handle order.
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, &Socket<'a>)> {
        self.tcp
            .rows
            .storage
            .iter()
            .enumerate()
            .filter(|(_, slot)| slot.application_owned())
            .filter_map(|(i, slot)| slot.socket.as_ref().map(|s| (SocketHandle(i), s)))
    }

    /// The sockets with their handles, to change, in handle order.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (SocketHandle, &mut Socket<'a>)> {
        self.tcp.rows.tcp_end = self.bounds.tcp_end;
        self.tcp
            .rows
            .storage
            .iter_mut()
            .enumerate()
            .filter(|(_, slot)| slot.application_owned())
            .filter_map(|(i, slot)| slot.socket.as_mut().map(|s| (SocketHandle(i), s)))
    }

    /// Runs `f` on the set's in-place [`Tcp`] layer.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp<R>(&mut self, f: impl FnOnce(&mut Tcp<TcpArena<'a>>) -> R) -> R {
        self.tcp.rows.tcp_end = self.bounds.tcp_end;
        f(&mut self.tcp)
    }

    /// Runs `f` on a read-only reference to the set's in-place [`Tcp`] layer.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp_ref<R>(&self, f: impl FnOnce(&Tcp<TcpArena<'a>>) -> R) -> R {
        f(&self.tcp)
    }

    /// Out-of-line wakeup after IPv6 address/router sync (`sync6() == true`).
    #[cold]
    #[inline(never)]
    fn link_resolved_cold(&mut self) {
        if self.bounds.tcp_end == 1
            && (self.tcp.deferred_mask == 0)
            && let Some(Socket::Tcp(s)) = &self.tcp.rows.storage[0].socket
            && matches!(s.conn.incarnation.state, fictionet_layer_tcp::State::Closed)
            && !s.conn.owes
            && !s.conn.changed
        {
            self.tcp.rows.tcp_end = 0;
        } else {
            self.tcp.rows.tcp_end = self.bounds.tcp_end;
            self.tcp.unblocked();
        }
        self.unblock_udp();
    }

    /// Clears deferred UDP sockets once a lower-layer arrival may have
    /// resolved an earlier `Sending::Later` (e.g., ARP/ND completion).
    #[inline]
    fn unblock_udp(&mut self) {
        if self.udp.deferred_at != u64::MAX {
            self.unblock_udp_cold();
        }
    }

    #[cold]
    #[inline(never)]
    fn unblock_udp_cold(&mut self) {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        if udp_reverse(&self.bounds) {
            let mut udp =
                self.udp
                    .make_full_view::<true>(slice, &mut self.kept[..], &self.udp_addresses);
            udp.unblocked();
            self.udp.save_full_view(&udp);
        } else {
            let mut udp =
                self.udp
                    .make_full_view::<false>(slice, &mut self.kept[..], &self.udp_addresses);
            udp.unblocked();
            self.udp.save_full_view(&udp);
        }
    }

    /// Clears `changed` on all TCP sockets before a single-packet ingress check.
    #[inline]
    fn clear_tcp_changed(&mut self) {
        if self.bounds.tcp_count == 0 {
            return;
        }
        for slot in &mut self.tcp.rows.storage.as_mut()[..self.bounds.tcp_end] {
            if let Some(Socket::Tcp(s)) = &mut slot.socket {
                s.conn.changed = false;
            }
        }
    }

    /// Total queued received UDP datagrams across all UDP sockets in the set.
    #[inline]
    fn udp_rx_total(&self) -> usize {
        if self.bounds.udp_count == 0 {
            return 0;
        }
        let mut total = 0;
        for slot in &self.tcp.rows.storage.as_ref()[self.bounds.udp_start..self.bounds.udp_end] {
            if let Some(Socket::Udp(s)) = &slot.socket {
                total += s.row.rx.len;
            }
        }
        total
    }

    /// IP's `MMS_S` changed with the interface's configuration or link MTU:
    /// UDP drops the queued datagrams that no longer fit, each with its
    /// `DoesNotFit` handed up here and dropped ([`Udp::set_sizes`]).
    #[cold]
    #[inline(never)]
    fn set_udp_sizes(&mut self, size4_max: usize, size6_max: usize, now: u64) {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        if udp_reverse(&self.bounds) {
            let mut udp =
                self.udp
                    .make_full_view::<true>(slice, &mut self.kept[..], &self.udp_addresses);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            udp.set_sizes(size4_max, size6_max);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            self.udp.save_full_view(&udp);
        } else {
            let mut udp =
                self.udp
                    .make_full_view::<false>(slice, &mut self.kept[..], &self.udp_addresses);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            udp.set_sizes(size4_max, size6_max);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            self.udp.save_full_view(&udp);
        }
        self.udp.size4_max = size4_max;
        self.udp.size6_max = size6_max;
    }

    /// After a UDP drain that sent nothing: asks UDP's `pull` about the
    /// datagram first in a queue that UDP may not send as it stands. UDP
    /// drops and refuses it (its source is not one of the host's addresses,
    /// or it does not fit), so the datagrams behind it go at the next poll,
    /// or looks its source up once and lets it go then (RFC 1122 section
    /// 3.3.4.2). Answers whether it dropped one.
    #[cold]
    #[inline(never)]
    fn refuse_unsendable_udp(&mut self, now: u64) -> bool {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        let mut refused = false;
        if udp_reverse(&self.bounds) {
            let mut udp =
                self.udp
                    .make_full_view::<true>(slice, &mut self.kept[..], &self.udp_addresses);
            while let Pulled::Up(_) = udp.pull(now) {
                refused = true;
            }
            self.udp.save_full_view(&udp);
        } else {
            let mut udp =
                self.udp
                    .make_full_view::<false>(slice, &mut self.kept[..], &self.udp_addresses);
            while let Pulled::Up(_) = udp.pull(now) {
                refused = true;
            }
            self.udp.save_full_view(&udp);
        }
        refused
    }

    /// Drains any pending UDP send errors out-of-line so hot egress loops
    /// avoid stack-copying the UDP view when no send error is pending.
    #[cold]
    #[inline(never)]
    fn drain_udp_send_errors(&mut self, now: u64) {
        while self.udp.send_error.is_some() {
            let slice =
                &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
            if udp_reverse(&self.bounds) {
                let mut udp =
                    self.udp
                        .make_full_view::<true>(slice, &mut self.kept[..], &self.udp_addresses);
                let _ = udp.pull(now);
                self.udp.save_full_view(&udp);
            } else {
                let mut udp = self.udp.make_full_view::<false>(
                    slice,
                    &mut self.kept[..],
                    &self.udp_addresses,
                );
                let _ = udp.pull(now);
                self.udp.save_full_view(&udp);
            }
        }
    }

    /// Whether a UDP socket of the set, or one it keeps, has a datagram
    /// queued to send. The set keeps UDP sockets only for its `DHCPv4` and
    /// DNS sockets (`AUX`): with none it keeps none.
    #[inline]
    fn udp_waiting<const AUX: bool>(&self) -> bool {
        if (self.bounds.udp_count > 0) && (self.first_udp_tx() != usize::MAX) {
            return true;
        }
        AUX && !self.kept.is_empty() && self.kept_waiting()
    }

    /// Whether a UDP socket the set keeps has a datagram queued to send.
    #[cold]
    #[inline(never)]
    fn kept_waiting(&self) -> bool {
        self.kept.iter().any(|k| k.socket.row.tx.len > 0)
    }

    /// Relative index within `0..udp_span` of the first UDP socket with a
    /// queued outbound datagram, or `usize::MAX` if none.
    #[inline]
    fn first_udp_tx(&self) -> usize {
        let slice = self.tcp.rows.storage.as_ref();
        if self.bounds.udp_end - self.bounds.udp_start == 1 {
            return match slice.get(self.bounds.udp_start) {
                Some(SocketStorage {
                    socket: Some(Socket::Udp(s)),
                }) if s.row.tx.len > 0 => 0,
                _ => usize::MAX,
            };
        }
        self.first_udp_tx_many()
    }

    #[cold]
    #[inline(never)]
    fn first_udp_tx_many(&self) -> usize {
        let slice = self.tcp.rows.storage.as_ref();
        let span = self.bounds.udp_span();
        let sub = &slice[self.bounds.udp_start..self.bounds.udp_end];
        if udp_reverse(&self.bounds) {
            for rel in 0..span {
                if let Some(Socket::Udp(s)) = &sub[span - 1 - rel].socket
                    && s.row.tx.len > 0
                {
                    return rel;
                }
            }
        } else {
            for (rel, slot) in sub.iter().enumerate() {
                if let Some(Socket::Udp(s)) = &slot.socket
                    && s.row.tx.len > 0
                {
                    return rel;
                }
            }
        }
        usize::MAX
    }

    /// Post-poll sweep: collects and clears TCP `changed` flags and wakes any
    /// registered async wakers.
    #[inline]
    fn finish_poll(&mut self) -> bool {
        let reaped = self.released_tcp != 0 && self.reap_released_tcp();
        #[cfg(feature = "async")]
        let check_wakers = crate::socket::WakerRegistration::any_registered();
        #[cfg(not(feature = "async"))]
        let check_wakers = false;
        if check_wakers {
            return reaped | self.finish_poll_with_wakers();
        }
        let end = self.tcp.rows.tcp_end;
        if end == 0 {
            return reaped;
        }
        let slice = self.tcp.rows.storage.as_mut();
        if end == 1 {
            if let Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) = slice.get_mut(0)
                && s.conn.changed
            {
                s.conn.changed = false;
                return true;
            }
            return reaped;
        }
        let mut any = false;
        let Some(slots) = slice.get_mut(..end) else {
            return false;
        };
        // Every TCP row's flag is read and cleared, with no branch on it:
        // the same rows end cleared as when only set flags are cleared.
        for slot in slots {
            if let Some(Socket::Tcp(s)) = &mut slot.socket {
                any |= s.conn.changed;
                s.conn.changed = false;
            }
        }
        any | reaped
    }

    #[cold]
    #[inline(never)]
    fn finish_poll_with_wakers(&mut self) -> bool {
        let mut any = false;
        for slot in self.tcp.rows.storage.iter_mut() {
            match &mut slot.socket {
                Some(Socket::Tcp(s)) => {
                    if s.conn.changed {
                        any = true;
                        s.conn.changed = false;
                    }
                    #[cfg(feature = "async")]
                    s.wake_wakers();
                }
                Some(Socket::Udp(s)) => {
                    #[cfg(feature = "async")]
                    s.wake_wakers();
                    let _ = s;
                }
                #[cfg(feature = "socket-dhcpv4")]
                Some(Socket::Dhcpv4(_)) => {}
                #[cfg(feature = "socket-dns")]
                Some(Socket::Dns(_)) => {}
                None => {}
            }
        }
        any
    }

    #[inline]
    fn wake(&self) -> u64 {
        let tcp_wake = if (self.tcp.rows.tcp_end > 0) | (self.tcp.owed_len > 0) {
            self.tcp.earliest()
        } else if (self.bounds.tcp_end == 1)
            && matches!(
                self.tcp.rows.storage.as_ref().first(),
                Some(SocketStorage {
                    socket: Some(Socket::Tcp(s)),
                }) if s.conn.owes
            )
        {
            0
        } else {
            u64::MAX
        };
        let udp_rows = self.bounds.udp_count + self.kept.len();
        let udp_wake = if udp_rows > 0 {
            let slice = &self.tcp.rows.storage.as_ref()[self.bounds.udp_start..self.bounds.udp_end];
            if udp_reverse(&self.bounds) {
                self.udp
                    .make_ref_view::<true>(slice, &self.kept[..], &self.udp_addresses)
                    .wake()
            } else {
                self.udp
                    .make_ref_view::<false>(slice, &self.kept[..], &self.udp_addresses)
                    .wake()
            }
        } else {
            u64::MAX
        };
        select_transport_wake(
            self.bounds.tcp_count,
            self.tcp.owed_len,
            tcp_wake,
            udp_rows,
            udp_wake,
        )
    }

    #[cold]
    #[inline(never)]
    fn handle_udp_icmp(&mut self, handle: usize, msg: fictionet_interface_datagrams::IcmpMessage) {
        if let Some(abs) = self.bounds.udp_rel_to_abs(handle)
            && let Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) = self.tcp.rows.storage.get_mut(abs)
        {
            s.icmp_error = Some(msg);
            self.arrived_changed = true;
        }
    }

    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_udp<'x, const REV: bool, const AUX: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        if !matches!(
            below,
            fictionet_interface_datagrams::Up::Upward(
                fictionet_interface_datagrams::Upward::Transport { ref d, .. }
            ) if !matches!(d.specific, fictionet_interface_datagrams::Specific::Acquiring)
        ) {
            return self.arrive_udp_cold::<REV>(now, below);
        }
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        let mut udp =
            self.udp
                .make_tx_view::<REV, AUX>(slice, &mut self.kept[..], &self.udp_addresses, 0);
        match udp.arrive(now, below) {
            Arrival::Up(_) => {
                self.arrived_changed = true;
                None
            }
            Arrival::Held | Arrival::Done => None,
            Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
        }
    }

    #[cold]
    #[inline(never)]
    fn arrive_udp_cold<'x, const REV: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.bounds.udp_start..self.bounds.udp_end];
        let mut udp =
            self.udp
                .make_full_view::<REV>(slice, &mut self.kept[..], &self.udp_addresses);
        match udp.arrive(now, below) {
            Arrival::Up(FromUdp::Icmp { handle, e, .. }) => {
                let v6 = matches!(e.control.source, Address::V6(_));
                self.udp_too_big = too_big_of(e.message, v6, e.original_header);
                self.handle_udp_icmp(handle, e.message);
                None
            }
            Arrival::Up(_) => {
                self.arrived_changed = true;
                None
            }
            Arrival::Held | Arrival::Done => None,
            Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
        }
    }

    #[inline(never)]
    fn arrive_udp_fwd<'x, const AUX: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        self.arrive_udp::<false, AUX>(now, below)
    }

    #[cold]
    #[inline(never)]
    fn arrive_udp_rev<'x, const AUX: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        self.arrive_udp::<true, AUX>(now, below)
    }

    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_upper<'x, const AUX: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        let number = below.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            self.tcp.rows.tcp_end = self.bounds.tcp_end;
            return match self.tcp.arrive(now, below) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            if udp_reverse(&self.bounds) {
                return self.arrive_udp_rev::<AUX>(now, below);
            }
            return self.arrive_udp_fwd::<AUX>(now, below);
        }
        Some(PairRefusal::Neither(below))
    }
}

/// A [`SocketSet`] the hot ingress paths hand up to after they checked
/// `!sockets.has_aux()`: it keeps no UDP sockets for `DHCPv4` or DNS
/// sockets, so UDP's view of it has none to look at.
struct DirectSockets<'s, 'a>(&'s mut SocketSet<'a>);

impl Upper for DirectSockets<'_, '_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive<'a>(
        &mut self,
        now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        self.0.arrive_upper::<false>(now, above)
    }

    fn too_big_taken(&mut self) -> Option<TooBig> {
        self.0.too_big_taken()
    }

    fn link_resolved(&mut self) {
        if self.0.tcp.deferred_mask != 0 {
            self.0.tcp.rows.tcp_end = self.0.bounds.tcp_end;
            self.0.tcp.unblocked();
        }
        self.0.unblock_udp();
    }
}

impl Upper for SocketSet<'_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive<'a>(
        &mut self,
        now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        self.arrive_upper::<true>(now, above)
    }

    fn too_big_taken(&mut self) -> Option<TooBig> {
        let tcp = self.tcp.too_big.take();
        let udp = self.udp_too_big.take();
        tcp.or(udp)
    }

    fn link_resolved(&mut self) {
        if self.tcp.deferred_mask != 0 {
            self.tcp.rows.tcp_end = self.bounds.tcp_end;
            self.tcp.unblocked();
        }
        self.unblock_udp();
    }
}

#[cfg(all(test, feature = "std"))]
mod harness;
#[cfg(kani)]
mod kani_proofs;
#[cfg(test)]
mod nostd_tests;
#[cfg(all(test, feature = "std"))]
mod tcp_tests;
#[cfg(all(test, feature = "std"))]
mod tcp_tests2;
#[cfg(all(test, feature = "std"))]
mod tcp_tests3;
