//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! Thin smoltcp-compatible facade over [`fictionet_stack::Stack`]: translates
//! smoltcp's configuration, device tokens, time types, and caller-provided
//! [`SocketStorage`] into calls on the Aeneas-translated stack core.
//!
//! What differs from smoltcp:
//! - An IPv6 address on Ethernet is tested for duplicates before it is
//!   used (RFC 4862 section 5.4): IP holds only the addresses the link
//!   found unique, and the link's Router Advertisements give the default
//!   router when no IPv6 route is set.
//! - Frames shorter than Ethernet's minimum are padded to 60 octets (RFC
//!   894).
//! - IPv4 and IPv6 fragment reassembly is supported up to
//!   [`REASSEMBLY_DATA`] octets per datagram, with configurable timeout
//!   ([`Interface::reassembly_timeout`],
//!   [`Interface::set_reassembly_timeout`]).
//! - The layers count whole milliseconds, clamped monotonically inside
//!   [`fictionet_stack::Stack`].

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Routed, Rows, Takes};
use fictionet_interface_datagrams::{Datagram, IpSend, SendRefusal};
use fictionet_interface_datagrams_with_ports::FromUdp;
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Built, Conn, Memory as TcpMemory, NO_RESET, Owed as TcpOwed, Prepared, RESETS, Tcp,
};
use fictionet_layer_udp::{Memory as UdpMemory, Meta, Socket as UdpRow, Udp};
use fictionet_proto_udp::datagram as udp_datagram;
use fictionet_stack::{
    AUX_GEN_BIT, IpStep, RawUdpStep, Stack, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep, Upper,
    key_of_seed,
};

use crate::phy::{Device, Medium, RxToken, TxToken};
use crate::socket::dns::DnsRuntime;
use crate::socket::{AnySocket, Socket};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address, Ipv6Address};

/// The most data octets of a datagram the interface reassembles.
pub const REASSEMBLY_DATA: usize = fictionet_stack::REASSEMBLY_DATA;

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// Maximum millisecond timestamp representable without `Instant` overflow.
const MAX_INSTANT_MS: u64 = (i64::MAX / 1000) as u64;

/// Converts an `Instant` to whole non-negative milliseconds.
#[inline]
const fn instant_to_ms(timestamp: Instant) -> u64 {
    let micros = timestamp.total_micros();
    if micros < 0 { 0 } else { micros as u64 / 1000 }
}

/// Converts a millisecond timestamp from the stack into an `Instant`,
/// saturating at [`MAX_INSTANT_MS`].
#[inline]
const fn ms_to_instant(ms: u64) -> Instant {
    let capped = if ms > MAX_INSTANT_MS {
        MAX_INSTANT_MS
    } else {
        ms
    };
    Instant::from_millis_const(capped as i64)
}

/// An interface's settings.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct Config {
    /// The seed of the interface's secrets: IP's identification stream,
    /// and, for the socket set it first polls, TCP's keys of initial
    /// sequence numbers and ephemeral ports (RFC 6528, RFC 6056).
    pub random_seed: u64,
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
}

impl Config {
    /// Settings with `hardware_addr` and a seed of zero.
    #[must_use]
    pub const fn new(hardware_addr: HardwareAddress) -> Self {
        Self {
            random_seed: 0,
            hardware_addr,
        }
    }
}

/// The interface's addresses: a fixed list, as smoltcp's `heapless::Vec`.
#[derive(Debug, Clone, Copy)]
pub struct IpAddrs {
    len: usize,
    view: [IpCidr; IFACE_MAX_ADDR_COUNT],
}

impl IpAddrs {
    const fn new() -> Self {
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
    const fn split_cidrs(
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
    fn deref(&self) -> &[IpCidr] {
        &self.view[..self.len]
    }
}

impl core::ops::DerefMut for IpAddrs {
    fn deref_mut(&mut self) -> &mut [IpCidr] {
        &mut self.view[..self.len]
    }
}

/// The routes: default gateways.
#[derive(Debug, Clone, Copy, Default)]
pub struct Routes {
    ipv4: Option<Ipv4Address>,
    ipv6: Option<Ipv6Address>,
    changed: bool,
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
    /// Sets the IPv4 default gateway; gives the one it replaces.
    ///
    /// # Errors
    ///
    /// Never: there is one place.
    pub const fn add_default_ipv4_route(
        &mut self,
        gateway: Ipv4Address,
    ) -> Result<Option<Ipv4Address>, RouteTableFull> {
        self.changed = true;
        Ok(self.ipv4.replace(gateway))
    }

    /// Sets the IPv6 default gateway; gives the one it replaces.
    ///
    /// # Errors
    ///
    /// Never: there is one place.
    pub const fn add_default_ipv6_route(
        &mut self,
        gateway: Ipv6Address,
    ) -> Result<Option<Ipv6Address>, RouteTableFull> {
        self.changed = true;
        Ok(self.ipv6.replace(gateway))
    }

    /// The configured IPv4 default gateway, if any.
    #[must_use]
    pub const fn get_default_ipv4_route(&self) -> Option<Ipv4Address> {
        self.ipv4
    }

    /// The configured IPv6 default gateway, if any.
    #[must_use]
    pub const fn get_default_ipv6_route(&self) -> Option<Ipv6Address> {
        self.ipv6
    }

    /// Removes the IPv4 default gateway.
    pub const fn remove_default_ipv4_route(&mut self) -> Option<Ipv4Address> {
        self.changed = true;
        self.ipv4.take()
    }

    /// Removes the IPv6 default gateway.
    pub const fn remove_default_ipv6_route(&mut self) -> Option<Ipv6Address> {
        self.changed = true;
        self.ipv6.take()
    }
}

/// What the sockets read of the interface: its time, addresses and
/// secrets. smoltcp names it `InterfaceInner`.
#[derive(Debug)]
pub struct Context {
    now: Instant,
    addrs: IpAddrs,
    routes: Routes,
    /// The secret key of TCP's ISNs (RFC 6528 section 3): the
    /// interface's seed.
    tcp_key: [u8; 32],
    /// The state of the random stream of ephemeral ports (RFC 6056).
    draw: u64,
}

impl Context {
    /// The time of the last poll.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The time of the last poll in milliseconds.
    pub(crate) const fn now_ms(&self) -> u64 {
        instant_to_ms(self.now)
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

    /// The IPv4 source address for `dst_addr`: the first configured IPv4
    /// address in the same subnet, else the first IPv4 address.
    #[must_use]
    pub fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
        let (v4, n4, _, _) = self.addrs.split_cidrs();
        fictionet_stack::select_source4(&v4, n4, dst_addr.to_bits()).map(Ipv4Address::from_bits)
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

    /// The next value of the interface's random stream, drawn from its
    /// seed (xorshift64*).
    pub(crate) const fn rand_u32(&mut self) -> u32 {
        fictionet_stack::next_random(&mut self.draw)
    }

    /// An ephemeral port for an active open that names none (RFC 6056
    /// section 3.3.1).
    pub(crate) const fn ephemeral_port(&mut self) -> u16 {
        fictionet_stack::ephemeral_port(&mut self.draw)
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

/// What [`Interface::poll_ingress_single`] did, matching smoltcp 0.14.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PollIngressSingleResult {
    /// No packet was waiting in the device.
    None,
    /// One packet was processed, with no socket state change.
    PacketProcessed,
    /// One packet was processed and at least one socket may have changed.
    SocketStateChanged,
}

/// A network interface backed by [`fictionet_stack::Stack`].
pub struct Interface {
    inner: Context,
    hardware: HardwareAddress,
    stack: Stack,
}

impl core::fmt::Debug for Interface {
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
    /// Panics if the default static stack arenas fail validation.
    pub fn new<D: Device + ?Sized>(config: Config, device: &mut D, now: Instant) -> Self {
        let caps = device.capabilities();
        let (medium, address, mtu) = match (caps.medium, config.hardware_addr) {
            (Medium::Ethernet, HardwareAddress::Ethernet(a)) => (
                LinkMedium::Ethernet,
                a.0,
                caps.max_transmission_unit
                    .saturating_sub(fictionet_layer_link::HEADER),
            ),
            _ => (LinkMedium::Ip, [0; 6], caps.max_transmission_unit),
        };
        let initial_now_ms = instant_to_ms(now);
        let stack = Stack::new(medium, address, mtu, config.random_seed, initial_now_ms)
            .expect("default stack arenas fit");
        Self {
            inner: Context {
                now,
                addrs: IpAddrs::new(),
                routes: Routes::default(),
                tcp_key: key_of_seed(config.random_seed),
                draw: config.random_seed | 1,
            },
            hardware: config.hardware_addr,
            stack,
        }
    }

    /// What the sockets read of the interface.
    pub const fn context(&mut self) -> &mut Context {
        &mut self.inner
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.hardware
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
            (LinkMedium::Ip, HardwareAddress::Ip) => {
                self.hardware = addr;
            }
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
    pub fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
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
    pub fn update_ip_addrs<F: FnOnce(&mut IpAddrs)>(&mut self, f: F) {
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
        &mut self.inner.routes
    }

    /// Single facade time entry point: clamps `timestamp` against the stack's
    /// monotonic `last_now` watermark, updates `self.inner.now`, and returns
    /// the effective `Instant`.
    #[allow(
        clippy::inline_always,
        reason = "single-point clock clamp stays inline in poll entry points"
    )]
    #[inline(always)]
    const fn advance_time(&mut self, timestamp: Instant) -> Instant {
        if timestamp.total_micros() == self.inner.now.total_micros() {
            return timestamp;
        }
        let raw_ms = instant_to_ms(timestamp);
        let prev = self.stack.last_now();
        if raw_ms >= prev {
            if raw_ms > prev {
                let _ = self.stack.advance_clock(raw_ms);
                self.stack.advance_link_now();
            }
            self.inner.now = timestamp;
            timestamp
        } else {
            let eff = ms_to_instant(prev);
            self.inner.now = eff;
            eff
        }
    }

    /// Non-mutating clamped instant for `poll_at` / `poll_delay`.
    #[inline]
    const fn effective_timestamp(&self, timestamp: Instant) -> Instant {
        let raw_ms = instant_to_ms(timestamp);
        let clamped_ms = self.stack.clamped_now(raw_ms);
        if raw_ms == clamped_ms {
            timestamp
        } else {
            ms_to_instant(clamped_ms)
        }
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

    /// Synchronizes interface-owned parameters into `sockets` on the auxiliary
    /// path (masking out [`AUX_GEN_BIT`]).
    #[inline]
    const fn prepare_sockets_aux(&self, sockets: &mut SocketSet<'_>) {
        if (sockets.config_gen & !AUX_GEN_BIT) != self.stack.config_gen() {
            self.sync_sockets_slow(sockets);
        }
    }

    #[cold]
    #[inline(never)]
    const fn sync_sockets_slow(&self, sockets: &mut SocketSet<'_>) {
        let (v4, v6) = self.stack.sources();
        let (s4, s6) = self.stack.sizes();
        sockets.udp.source4 = v4;
        sockets.udp.source6 = v6;
        sockets.udp.size4_max = s4;
        sockets.udp.size6_max = s6;
        if !sockets.seeded {
            sockets.tcp.key = self.inner.tcp_key;
            sockets.seeded = true;
        }
        sockets.config_gen = self.stack.config_gen() | (sockets.config_gen & AUX_GEN_BIT);
    }

    /// Runs bounded interface maintenance at `timestamp`: clamps time, applies
    /// pending route updates, expires timed-out IP reassembly slots, and syncs
    /// link-layer IPv6 changes.
    pub fn poll_maintenance(&mut self, timestamp: Instant) {
        let _ = self.advance_time(timestamp);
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
        rx.consume(|frame| {
            stack.deliver_frame(&mut direct, frame);
        });
        let _ = self.stack.sync6();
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
        #[cfg(feature = "socket-dhcpv4")]
        let has_dhcp = sockets.dhcp_count != 0;
        #[cfg(not(feature = "socket-dhcpv4"))]
        let has_dhcp = false;
        if has_dhcp {
            #[cfg(feature = "socket-dhcpv4")]
            {
                let medium = match self.stack.medium() {
                    LinkMedium::Ethernet => Medium::Ethernet,
                    LinkMedium::Ip => Medium::Ip,
                };
                let hardware = self.hardware;
                let seed = self.inner.draw;
                let stack = &mut self.stack;
                rx.consume(|frame| {
                    if sockets.try_process_dhcp_frame(medium, frame, timestamp, hardware, seed) {
                        sockets.arrived_changed = true;
                    } else {
                        stack.deliver_frame(sockets, frame);
                    }
                });
            }
        } else {
            let stack = &mut self.stack;
            rx.consume(|frame| {
                stack.deliver_frame(sockets, frame);
            });
        }
        let _ = self.stack.sync6();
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
        let eff_ts = self.advance_time(timestamp);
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
        stack: &mut Stack,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while let Some(plan) = stack.prepare_link() {
            let Some(tx) = device.transmit(timestamp) else {
                break;
            };
            tx.consume(plan.frame_len, |buf| {
                stack.emit_link(&plan, buf);
            });
            sent = true;
        }
        sent
    }

    /// Emits any packets owed by the IP layer (ICMP echo / errors).
    #[cold]
    #[inline(never)]
    fn drain_ip<D: Device + ?Sized>(stack: &mut Stack, timestamp: Instant, device: &mut D) -> bool {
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
                    tx.consume(plan.frame_len, |buf| {
                        stack.emit_ip(&plan, buf);
                    });
                    sent = true;
                }
            }
        }
        sent
    }

    /// Emits queued outbound UDP datagrams in a dedicated right-associated
    /// loop so UDP TX stays fused without bloating TCP's `Interface::poll`.
    #[inline(never)]
    fn drain_udp_tx<D: Device + ?Sized, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
    ) -> bool {
        let udp_slice = &mut sockets.tcp.rows.storage.as_mut()[sockets.udp_start..sockets.udp_end];
        let mut udp: Udp<UdpView<'_, '_>> = Udp {
            rows: UdpRowsMut(udp_slice),
            turn: start_at,
            chosen: usize::MAX,
            source4: sockets.udp.source4,
            source6: sockets.udp.source6,
            size4_max: sockets.udp.size4_max,
            size6_max: sockets.udp.size6_max,
            send_error: None,
            send_error_at: 0,
            ephemeral_seed: 0,
            ephemeral_binds: 0,
            deferred_at: sockets.udp.deferred_at,
        };
        let mut sent = false;
        if IS_IP {
            loop {
                match self.stack.prepare_udp_ip(&mut udp) {
                    UdpIpStep::None => break,
                    UdpIpStep::Retry => sent = true,
                    UdpIpStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            break;
                        };
                        tx.consume(plan.total, |buf| {
                            self.stack.emit_udp_ip(&mut udp, &plan, buf);
                        });
                        sent = true;
                    }
                }
            }
        } else {
            loop {
                match self.stack.prepare_udp_eth(&mut udp) {
                    UdpEthStep::None => break,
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
                    }
                }
            }
        }
        sockets.udp.turn = udp.turn;
        sockets.udp.send_error = udp.send_error;
        sockets.udp.send_error_at = udp.send_error_at;
        sockets.udp.deferred_at = udp.deferred_at;
        sent
    }

    /// Right-associated TX loop shared by `poll_egress` and `poll`: delegates
    /// planning and framing to [`Stack`] so LLVM fuses layers without spills.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "right-associated TX loop stays in one body so LLVM fuses layers without Pending spills"
    )]
    #[inline(always)]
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
                if Self::drain_link(&mut self.stack, timestamp, device) {
                    changed = true;
                }
                if self.stack.has_link_owed() {
                    if !self.stack.sync6() {
                        break;
                    }
                    continue;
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
                    continue;
                }
            }
            if (sockets.tcp_count > 0) | (sockets.tcp.owed_len > 0) {
                if IS_IP {
                    loop {
                        match self.stack.prepare_tcp_ip(&mut sockets.tcp) {
                            TcpIpStep::None => break,
                            TcpIpStep::Retry => changed = true,
                            TcpIpStep::Emit(plan) => {
                                let Some(tx) = device.transmit(timestamp) else {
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
                                    break;
                                };
                                tx.consume(plan.frame_len, |buf| {
                                    self.stack.emit_tcp_eth(&mut sockets.tcp, &plan, buf);
                                });
                                changed = true;
                            }
                        }
                    }
                }
            }
            if sockets.udp_count > 0 {
                let udp_at = sockets.first_udp_tx();
                if udp_at != usize::MAX
                    && self.drain_udp_tx::<D, IS_IP>(timestamp, device, sockets, udp_at)
                {
                    changed = true;
                }
            }
            if AUX && sockets.has_aux() {
                changed |= self.egress_aux(timestamp, self.stack.last_now(), device, sockets);
            }
            if IS_IP || !self.stack.sync6() {
                break;
            }
        }
        changed
    }

    /// Out-of-line auxiliary egress for `DHCPv4` and DNS sockets.
    #[cold]
    #[inline(never)]
    fn egress_aux<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        now: u64,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> bool {
        let mut changed = false;
        if sockets.dns_count > 0 {
            changed |= self.drive_and_drain_dns(timestamp, now, device, sockets);
        }
        #[cfg(feature = "socket-dhcpv4")]
        if sockets.dhcp_count > 0 {
            changed |= self.dispatch_dhcpv4(timestamp, device, sockets);
        }
        changed
    }

    /// Emits any ready outgoing `DHCPv4` frames for sockets in `sockets`.
    #[cfg(feature = "socket-dhcpv4")]
    #[cold]
    #[inline(never)]
    fn dispatch_dhcpv4<D: Device + ?Sized>(
        &self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> bool {
        let medium = device.capabilities().medium;
        let hardware = self.hardware;
        let seed = self.inner.draw;
        let mut emitted = false;
        for slot in sockets.tcp.rows.storage.iter_mut() {
            if let Some(Socket::Dhcpv4(s)) = &mut slot.socket {
                while s.dispatch_frame(medium, timestamp, hardware, seed, |frame| {
                    if let Some(tx) = device.transmit(timestamp) {
                        tx.consume(frame.len(), |buf| {
                            buf[..frame.len()].copy_from_slice(frame);
                        });
                    }
                }) {
                    emitted = true;
                }
            }
        }
        emitted
    }

    /// Drives all DNS sockets and transmits queued outbound UDP DNS queries
    /// through [`Stack`] without heap allocation.
    #[cold]
    #[inline(never)]
    fn drive_and_drain_dns<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        now: u64,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> bool {
        let mut changed = sockets.drive_dns(&mut self.inner, now);
        let Some(runtime) = sockets.dns_runtime_mut() else {
            return changed;
        };
        while let Some(&item) = runtime.tx_queue.front() {
            let udp_len = fictionet_layer_udp::HEADER + item.len;
            let to_ip = IpSend {
                source: core_address_of(item.local_ip),
                destination: core_address_of(item.remote_ip),
                protocol: fictionet_layer_udp::PROTOCOL,
                tos: 0,
                hop_limit: item.hop_limit,
                dont_fragment: false,
                options: (),
                payload: fictionet_interface_datagrams::length(udp_len),
                receiver_limit: None,
                initializing: false,
            };
            match self.stack.prepare_raw_udp(to_ip, udp_len) {
                RawUdpStep::Drop => {
                    runtime.tx_queue.pop();
                    changed = true;
                }
                RawUdpStep::Wait => break,
                RawUdpStep::DrainLink => {
                    if Self::drain_link(&mut self.stack, timestamp, device) {
                        changed = true;
                    }
                    if self.stack.has_link_owed() {
                        break;
                    }
                }
                RawUdpStep::Emit(plan) => {
                    let Some(tx) = device.transmit(timestamp) else {
                        break;
                    };
                    let payload = &item.payload[..item.len];
                    tx.consume(plan.frame_len, |buf| {
                        self.stack.emit_raw_udp(
                            &plan,
                            item.local_port,
                            item.remote_port,
                            payload,
                            buf,
                        );
                    });
                    runtime.tx_queue.pop();
                    changed = true;
                }
            }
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
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
    }

    /// Pulls upward notices and transmits frames owed by the interface and
    /// `sockets` through `device`.
    pub fn poll_egress<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let eff_ts = self.advance_time(timestamp);
        if self.inner.routes.changed {
            self.configure();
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
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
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
        #[cfg(feature = "socket-dhcpv4")]
        let has_dhcp = sockets.dhcp_count != 0;
        #[cfg(not(feature = "socket-dhcpv4"))]
        let has_dhcp = false;
        if has_dhcp {
            #[cfg(feature = "socket-dhcpv4")]
            {
                let medium = device.capabilities().medium;
                let hardware = self.hardware;
                let seed = self.inner.draw;
                while let Some((rx, _)) = device.receive(timestamp) {
                    let stack = &mut self.stack;
                    rx.consume(|frame| {
                        if !sockets.try_process_dhcp_frame(medium, frame, timestamp, hardware, seed)
                        {
                            stack.deliver_frame(sockets, frame);
                        }
                    });
                    received = true;
                }
            }
        } else {
            while let Some((rx, _)) = device.receive(timestamp) {
                let stack = &mut self.stack;
                rx.consume(|frame| {
                    stack.deliver_frame(sockets, frame);
                });
                received = true;
            }
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, true>(timestamp, device, sockets, received)
        } else {
            self.egress_loop::<D, false, true>(timestamp, device, sockets, received)
        } | sockets.finish_poll();
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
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
        let eff_ts = self.advance_time(timestamp);
        if self.inner.routes.changed {
            self.configure();
        }
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_aux() {
                return self.poll_with_aux(device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let mut received = false;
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
        }
        let changed = self.egress_loop::<D, IS_IP, false>(eff_ts, device, sockets, received)
            | sockets.finish_poll();
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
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

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        let base = self.effective_timestamp(timestamp);
        let raw_ms = instant_to_ms(timestamp);
        let mut wake = self.stack.next_poll_ms(raw_ms, sockets.wake()).map(|at| {
            let w = ms_to_instant(at);
            if w < base { base } else { w }
        });
        if sockets.has_aux() {
            wake = sockets.aux_poll_at(base, wake);
        }
        wake
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Duration> {
        let base = self.effective_timestamp(timestamp);
        self.poll_at(timestamp, sockets).map(|at| {
            let diff = at.total_micros().saturating_sub(base.total_micros());
            if diff > 0 {
                Duration::from_micros(diff as u64)
            } else {
                Duration::ZERO
            }
        })
    }
}

/// A place for one socket in a [`SocketSet`]: holds a socket in place with
/// zero heap allocation, matching smoltcp's `SocketStorage`.
#[derive(Debug, Default)]
pub struct SocketStorage<'a> {
    pub(crate) socket: Option<Socket<'a>>,
}

impl SocketStorage<'_> {
    /// An empty place.
    pub const EMPTY: Self = Self { socket: None };
}

/// A socket's handle in its [`SocketSet`]. A removed socket's handle may be
/// reused by the next socket added.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct SocketHandle(usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// The TCP layer's rows backed directly by the set's [`SocketStorage`] slice.
/// `tcp_end` tracks one past the highest occupied TCP slot so scans skip
/// trailing UDP and empty slots.
pub(crate) struct SocketRows<'a> {
    storage: ManagedSlice<'a, SocketStorage<'a>>,
    tcp_end: usize,
}

impl<'a> Rows<Conn<ManagedSlice<'a, u8>>> for SocketRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.tcp_end
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&Conn<ManagedSlice<'a, u8>>> {
        match self.storage.as_ref().get(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => Some(&s.conn),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut Conn<ManagedSlice<'a, u8>>> {
        match self.storage.as_mut().get_mut(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => Some(&mut s.conn),
            _ => None,
        }
    }
}

/// The TCP layer's memory in a [`SocketSet`]: in-place storage over the
/// caller's [`SocketStorage`] slice and fixed reset ring, zero heap allocation.
pub(crate) struct TcpArena<'a>(core::marker::PhantomData<&'a ()>);

impl<'a> TcpMemory for TcpArena<'a> {
    type Buffer = ManagedSlice<'a, u8>;
    type Rows = SocketRows<'a>;
    type Owed = [TcpOwed; RESETS];
}

/// A UDP row of the set.
type UdpQueues<'a> = UdpRow<ManagedSlice<'a, Meta>, ManagedSlice<'a, u8>>;

/// Mutable view of the UDP sockets inside a [`SocketSet`]'s storage slice.
pub(crate) struct UdpRowsMut<'b, 'a>(&'b mut [SocketStorage<'a>]);

impl<'a> Rows<UdpQueues<'a>> for UdpRowsMut<'_, 'a> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        match self.0.get(at) {
            Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) => Some(&s.row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut UdpQueues<'a>> {
        match self.0.get_mut(at) {
            Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) => Some(&mut s.row),
            _ => None,
        }
    }
}

/// Read-only view of the UDP sockets inside a [`SocketSet`]'s storage slice.
pub(crate) struct UdpRowsRef<'b, 'a>(&'b [SocketStorage<'a>]);

impl<'a> Rows<UdpQueues<'a>> for UdpRowsRef<'_, 'a> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        match self.0.get(at) {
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
pub(crate) struct UdpView<'b, 'a>(core::marker::PhantomData<&'b mut &'a ()>);

impl<'b, 'a> UdpMemory for UdpView<'b, 'a> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsMut<'b, 'a>;
}

/// Read-only UDP memory view for `&self` wake queries.
pub(crate) struct UdpRefView<'b, 'a>(core::marker::PhantomData<&'b &'a ()>);

impl<'b, 'a> UdpMemory for UdpRefView<'b, 'a> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsRef<'b, 'a>;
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
    ephemeral_seed: u32,
    ephemeral_binds: u32,
    deferred_at: u64,
}

impl UdpState {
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
            ephemeral_seed: 0,
            ephemeral_binds: 0,
            deferred_at: u64::MAX,
        }
    }
}

const fn core_address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

const fn ip_address_of(a: Address) -> IpAddress {
    match a {
        Address::V4(o) => IpAddress::Ipv4(Ipv4Address::from_octets(o)),
        Address::V6(o) => IpAddress::Ipv6(Ipv6Address::from_octets(o)),
    }
}

/// Kind of socket added to a [`SocketSet`].
#[derive(Clone, Copy)]
enum AddedKind {
    Tcp,
    Udp,
    #[cfg(feature = "socket-dhcpv4")]
    Dhcpv4,
    Dns,
}

/// A set of sockets backed by caller-provided [`SocketStorage`] (borrowed
/// slice in `no_std`, or growable `Vec` with the `alloc` feature).
pub struct SocketSet<'a> {
    tcp: Tcp<TcpArena<'a>>,
    udp: UdpState,
    tcp_count: usize,
    udp_count: usize,
    udp_start: usize,
    udp_end: usize,
    seeded: bool,
    config_gen: u64,
    arrived_changed: bool,
    #[cfg(feature = "socket-dhcpv4")]
    dhcp_count: usize,
    dns_count: usize,
    #[cfg(feature = "alloc")]
    dns_runtime: Option<alloc::boxed::Box<DnsRuntime>>,
    #[cfg(not(feature = "alloc"))]
    dns_runtime: Option<DnsRuntime>,
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let count = self
            .tcp
            .rows
            .storage
            .iter()
            .filter(|slot| slot.socket.is_some())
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
    /// Pass `&mut [SocketStorage::EMPTY; N]` for fixed-capacity zero-heap
    /// storage, or a `Vec<SocketStorage<'_>>` (when `alloc` is enabled) for
    /// growable storage.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        Self {
            tcp: Tcp {
                rows: SocketRows {
                    storage: sockets.into(),
                    tcp_end: 0,
                },
                owed: [NO_RESET; RESETS],
                owed_start: 0,
                owed_len: 0,
                key: [0; 32],
                turn: 0,
                prepared: Prepared::Nothing,
                built: Built::NONE,
                reports_owed: false,
                deferred_mask: 0,
                deferred_at: u64::MAX,
            },
            udp: UdpState::new(),
            tcp_count: 0,
            udp_count: 0,
            udp_start: 0,
            udp_end: 0,
            seeded: false,
            config_gen: 0,
            arrived_changed: false,
            #[cfg(feature = "socket-dhcpv4")]
            dhcp_count: 0,
            dns_count: 0,
            dns_runtime: None,
        }
    }

    /// Whether any auxiliary (`DHCPv4` or DNS) socket is present in the set.
    #[inline]
    const fn has_aux(&self) -> bool {
        (self.config_gen & AUX_GEN_BIT) != 0
    }

    /// Recomputes [`AUX_GEN_BIT`] on `config_gen` from the auxiliary socket counts.
    const fn update_has_aux(&mut self) {
        #[cfg(feature = "socket-dhcpv4")]
        let any = (self.dhcp_count | self.dns_count) != 0;
        #[cfg(not(feature = "socket-dhcpv4"))]
        let any = self.dns_count != 0;
        if any {
            self.config_gen |= AUX_GEN_BIT;
        } else {
            self.config_gen &= !AUX_GEN_BIT;
        }
    }

    /// Updates cached socket counts and TCP/UDP index bounds after inserting
    /// at `index`.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "allocates Box<DnsRuntime> when the alloc feature is enabled"
    )]
    fn note_added(&mut self, index: usize, kind: AddedKind) {
        match kind {
            AddedKind::Tcp => {
                self.tcp_count += 1;
                if index + 1 > self.tcp.rows.tcp_end {
                    self.tcp.rows.tcp_end = index + 1;
                }
            }
            AddedKind::Udp => {
                if self.udp_count == 0 {
                    if self.udp.send_error.is_none() {
                        self.udp_start = index;
                    }
                    self.udp_end = index + 1;
                    self.udp.turn = 0;
                } else {
                    if index < self.udp_start && self.udp.send_error.is_none() {
                        let shift = self.udp_start - index;
                        self.udp_start = index;
                        self.udp.turn = self.udp.turn.saturating_add(shift);
                    }
                    if index + 1 > self.udp_end {
                        self.udp_end = index + 1;
                    }
                }
                self.udp_count += 1;
            }
            #[cfg(feature = "socket-dhcpv4")]
            AddedKind::Dhcpv4 => {
                self.dhcp_count += 1;
                self.config_gen |= AUX_GEN_BIT;
            }
            AddedKind::Dns => {
                self.dns_count += 1;
                self.config_gen |= AUX_GEN_BIT;
                if self.dns_runtime.is_none() {
                    #[cfg(feature = "alloc")]
                    {
                        self.dns_runtime = Some(alloc::boxed::Box::new(DnsRuntime::new()));
                    }
                    #[cfg(not(feature = "alloc"))]
                    {
                        self.dns_runtime = Some(DnsRuntime::new());
                    }
                }
            }
        }
    }

    /// Recomputes cached TCP/UDP index bounds after removing a socket.
    fn recompute_bounds(&mut self) {
        let mut tcp_end = 0;
        let mut udp_start = usize::MAX;
        let mut udp_end = 0;
        for (i, slot) in self.tcp.rows.storage.iter().enumerate() {
            match &slot.socket {
                Some(Socket::Tcp(_)) => tcp_end = i + 1,
                Some(Socket::Udp(_)) => {
                    if udp_start == usize::MAX {
                        udp_start = i;
                    }
                    udp_end = i + 1;
                }
                #[cfg(feature = "socket-dhcpv4")]
                Some(Socket::Dhcpv4(_)) => {}
                Some(Socket::Dns(_)) | None => {}
            }
        }
        self.tcp.rows.tcp_end = tcp_end;
        if self.tcp.turn >= tcp_end {
            self.tcp.turn = 0;
        }
        if self.udp.send_error.is_none() {
            if udp_start == usize::MAX {
                self.udp_start = 0;
                self.udp_end = 0;
            } else {
                self.udp_start = udp_start;
                self.udp_end = udp_end;
            }
            self.udp.turn = 0;
        } else if udp_end > self.udp_end {
            self.udp_end = udp_end;
        }
    }

    /// Adds `socket` to the set and returns its handle.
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
            Socket::Dns(_) => AddedKind::Dns,
        };
        for (index, slot) in self.tcp.rows.storage.iter_mut().enumerate() {
            if slot.socket.is_none() {
                slot.socket = Some(socket);
                self.note_added(index, kind);
                return SocketHandle(index);
            }
        }
        match &mut self.tcp.rows.storage {
            ManagedSlice::Borrowed(_) => panic!("adding a socket to a full SocketSet"),
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(vec) => {
                vec.push(SocketStorage {
                    socket: Some(socket),
                });
                let index = vec.len() - 1;
                self.note_added(index, kind);
                SocketHandle(index)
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
            .and_then(|s| s.socket.as_mut())
            .expect("handle does not refer to a valid socket");
        T::downcast_mut(socket).expect("handle refers to a socket of a wrong type")
    }

    /// Removes the socket at `handle` and gives it back, as it is. A reset
    /// its ABORT still owes is not sent.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket.
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        let removed = self
            .tcp
            .rows
            .storage
            .get_mut(handle.0)
            .and_then(|s| s.socket.take())
            .expect("handle does not refer to a valid socket");
        match removed {
            Socket::Tcp(_) => self.tcp_count -= 1,
            Socket::Udp(_) => self.udp_count -= 1,
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => {
                self.dhcp_count -= 1;
                self.update_has_aux();
            }
            Socket::Dns(_) => {
                self.dns_count -= 1;
                self.update_has_aux();
            }
        }
        self.recompute_bounds();
        removed
    }

    /// Mutable access to the lazily initialized DNS runtime.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "dereferences Box<DnsRuntime> when the alloc feature is enabled"
    )]
    fn dns_runtime_mut(&mut self) -> Option<&mut DnsRuntime> {
        #[cfg(feature = "alloc")]
        {
            self.dns_runtime.as_deref_mut()
        }
        #[cfg(not(feature = "alloc"))]
        {
            self.dns_runtime.as_mut()
        }
    }

    /// Feeds one raw frame to any registered `DHCPv4` sockets; returns `true`
    /// if a `DHCPv4` socket consumed the frame.
    #[cfg(feature = "socket-dhcpv4")]
    #[cold]
    #[inline(never)]
    fn try_process_dhcp_frame(
        &mut self,
        medium: Medium,
        frame: &[u8],
        timestamp: Instant,
        hardware: HardwareAddress,
        seed: u64,
    ) -> bool {
        let mut consumed = false;
        for slot in self.tcp.rows.storage.iter_mut() {
            if let Some(Socket::Dhcpv4(s)) = &mut slot.socket
                && s.process_frame(medium, frame, timestamp, hardware, seed)
            {
                consumed = true;
            }
        }
        consumed
    }

    /// Drives all DNS sockets in the set, queueing any outbound UDP queries
    /// into `self.dns_runtime.tx_queue`.
    #[cold]
    #[inline(never)]
    fn drive_dns(&mut self, cx: &mut Context, now_ms: u64) -> bool {
        #[cfg(feature = "alloc")]
        let Some(runtime) = self.dns_runtime.as_deref_mut() else {
            return false;
        };
        #[cfg(not(feature = "alloc"))]
        let Some(runtime) = self.dns_runtime.as_mut() else {
            return false;
        };
        let mut changed = false;
        for slot in self.tcp.rows.storage.iter_mut() {
            if let Some(Socket::Dns(sock)) = &mut slot.socket {
                changed |= sock.drive(runtime, cx, now_ms);
            }
        }
        changed
    }

    /// Delivers a validated UDP datagram whose destination port was unclaimed
    /// by user UDP sockets to any active DNS socket listening on that port.
    #[cold]
    #[inline(never)]
    fn try_arrive_dns(&mut self, now_ms: u64, d: Datagram<&[u8]>) -> bool {
        let Ok(u) = udp_datagram::read(d.datagram()) else {
            return false;
        };
        let local_port = u.header.destination.get();
        let remote_port = u.header.source.get();
        let (source, destination) = d.addresses();
        let local = IpEndpoint::new(ip_address_of(destination), local_port);
        let remote = IpEndpoint::new(ip_address_of(source), remote_port);
        #[cfg(feature = "alloc")]
        let Some(runtime) = self.dns_runtime.as_deref_mut() else {
            return false;
        };
        #[cfg(not(feature = "alloc"))]
        let Some(runtime) = self.dns_runtime.as_mut() else {
            return false;
        };
        let mut claimed = false;
        for slot in self.tcp.rows.storage.iter_mut() {
            if let Some(Socket::Dns(sock)) = &mut slot.socket
                && sock.uses_port(local_port)
            {
                claimed = true;
                if sock.process_reply(runtime, now_ms, local, remote, u.data) {
                    self.arrived_changed = true;
                    break;
                }
            }
        }
        claimed
    }

    /// Incorporates earliest `DHCPv4` and DNS poll deadlines into `wake`.
    #[cold]
    #[inline(never)]
    fn aux_poll_at(&self, timestamp: Instant, mut wake: Option<Instant>) -> Option<Instant> {
        for slot in self.tcp.rows.storage.iter() {
            let candidate = match &slot.socket {
                #[cfg(feature = "socket-dhcpv4")]
                Some(Socket::Dhcpv4(s)) => s.poll_at(),
                Some(Socket::Dns(s)) => s.poll_at_ms().map(ms_to_instant),
                _ => None,
            };
            if let Some(dw) = candidate {
                let clamped = if dw < timestamp { timestamp } else { dw };
                wake = Some(match wake {
                    Some(cur) if cur < clamped => cur,
                    _ => clamped,
                });
            }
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
            .filter_map(|(i, slot)| slot.socket.as_ref().map(|s| (SocketHandle(i), s)))
    }

    /// The sockets with their handles, to change, in handle order.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (SocketHandle, &mut Socket<'a>)> {
        self.tcp
            .rows
            .storage
            .iter_mut()
            .enumerate()
            .filter_map(|(i, slot)| slot.socket.as_mut().map(|s| (SocketHandle(i), s)))
    }

    /// Runs `f` on the set's in-place [`Tcp`] layer.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp<R>(&mut self, f: impl FnOnce(&mut Tcp<TcpArena<'a>>) -> R) -> R {
        f(&mut self.tcp)
    }

    /// Runs `f` on a read-only reference to the set's in-place [`Tcp`] layer.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp_ref<R>(&self, f: impl FnOnce(&Tcp<TcpArena<'a>>) -> R) -> R {
        f(&self.tcp)
    }

    /// Runs `f` on a zero-copy mutable [`Udp`] view over this set's storage.
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies into the stack during poll"
    )]
    #[inline(always)]
    fn with_udp<R>(&mut self, f: impl FnOnce(&mut Udp<UdpView<'_, 'a>>) -> R) -> R {
        let slice = &mut self.tcp.rows.storage.as_mut()[self.udp_start..self.udp_end];
        let mut udp: Udp<UdpView<'_, '_>> = Udp {
            rows: UdpRowsMut(slice),
            turn: self.udp.turn,
            chosen: self.udp.chosen,
            source4: self.udp.source4,
            source6: self.udp.source6,
            size4_max: self.udp.size4_max,
            size6_max: self.udp.size6_max,
            send_error: self.udp.send_error,
            send_error_at: self.udp.send_error_at,
            ephemeral_seed: self.udp.ephemeral_seed,
            ephemeral_binds: self.udp.ephemeral_binds,
            deferred_at: self.udp.deferred_at,
        };
        let out = f(&mut udp);
        self.udp.turn = udp.turn;
        self.udp.chosen = udp.chosen;
        self.udp.send_error = udp.send_error;
        self.udp.send_error_at = udp.send_error_at;
        self.udp.ephemeral_binds = udp.ephemeral_binds;
        self.udp.deferred_at = udp.deferred_at;
        out
    }

    /// Runs `f` on a read-only [`Udp`] view over this set's storage.
    #[inline]
    fn with_udp_ref<R>(&self, f: impl FnOnce(&Udp<UdpRefView<'_, 'a>>) -> R) -> R {
        let slice = &self.tcp.rows.storage.as_ref()[self.udp_start..self.udp_end];
        let udp = Udp {
            rows: UdpRowsRef(slice),
            turn: self.udp.turn,
            chosen: self.udp.chosen,
            source4: self.udp.source4,
            source6: self.udp.source6,
            size4_max: self.udp.size4_max,
            size6_max: self.udp.size6_max,
            send_error: self.udp.send_error,
            send_error_at: self.udp.send_error_at,
            ephemeral_seed: self.udp.ephemeral_seed,
            ephemeral_binds: self.udp.ephemeral_binds,
            deferred_at: self.udp.deferred_at,
        };
        f(&udp)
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
        self.with_udp(|u| u.unblocked());
    }

    /// Clears `changed` on all TCP sockets before a single-packet ingress check.
    #[inline]
    fn clear_tcp_changed(&mut self) {
        if self.tcp_count == 0 {
            return;
        }
        for slot in &mut self.tcp.rows.storage.as_mut()[..self.tcp.rows.tcp_end] {
            if let Some(Socket::Tcp(s)) = &mut slot.socket {
                s.conn.changed = false;
            }
        }
    }

    /// Total queued received UDP datagrams across all UDP sockets in the set.
    #[inline]
    fn udp_rx_total(&self) -> usize {
        if self.udp_count == 0 {
            return 0;
        }
        let mut total = 0;
        for slot in &self.tcp.rows.storage.as_ref()[self.udp_start..self.udp_end] {
            if let Some(Socket::Udp(s)) = &slot.socket {
                total += s.row.rx.len;
            }
        }
        total
    }

    /// Drains any pending UDP send errors out-of-line so hot egress loops
    /// avoid stack-copying the UDP view when no send error is pending.
    #[cold]
    #[inline(never)]
    fn drain_udp_send_errors(&mut self, now: u64) {
        while self.udp.send_error.is_some() {
            let _ = self.with_udp(|u| u.pull(now));
        }
    }

    /// Relative index within `udp_start..udp_end` of the first UDP socket with
    /// a queued outbound datagram, or `usize::MAX` if none.
    #[inline]
    fn first_udp_tx(&self) -> usize {
        let slice = self.tcp.rows.storage.as_ref();
        if self.udp_end - self.udp_start == 1 {
            return match slice.get(self.udp_start) {
                Some(SocketStorage {
                    socket: Some(Socket::Udp(s)),
                }) if s.row.tx.len > 0 => 0,
                _ => usize::MAX,
            };
        }
        for (i, slot) in slice[self.udp_start..self.udp_end].iter().enumerate() {
            if let Some(Socket::Udp(s)) = &slot.socket
                && s.row.tx.len > 0
            {
                return i;
            }
        }
        usize::MAX
    }

    /// Post-poll sweep: collects and clears TCP `changed` flags and wakes any
    /// registered async wakers.
    #[inline]
    fn finish_poll(&mut self) -> bool {
        #[cfg(feature = "async")]
        let check_wakers = crate::socket::WakerRegistration::any_registered();
        #[cfg(not(feature = "async"))]
        let check_wakers = false;
        if check_wakers {
            return self.finish_poll_with_wakers();
        }
        let end = self.tcp.rows.tcp_end;
        if end == 0 {
            return false;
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
            return false;
        }
        let mut any = false;
        for slot in slice.iter_mut().take(end) {
            if let Some(Socket::Tcp(s)) = &mut slot.socket
                && s.conn.changed
            {
                any = true;
                s.conn.changed = false;
            }
        }
        any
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
                Some(Socket::Dns(_)) | None => {}
            }
        }
        any
    }

    #[inline]
    fn wake(&self) -> u64 {
        let a = if self.tcp_count > 0 {
            self.tcp.earliest()
        } else {
            u64::MAX
        };
        let b = if self.udp_count > 0 {
            self.with_udp_ref(|u| u.wake())
        } else {
            u64::MAX
        };
        if a < b { a } else { b }
    }
}

/// Zero-cost wrapper over [`SocketSet`] used by hot ingress paths that already
/// checked `!sockets.has_aux()`, statically omitting DNS fallback checks.
struct DirectSockets<'s, 'a>(&'s mut SocketSet<'a>);

impl SocketSet<'_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive_upper<'x, const CHECK_DNS: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        let number = below.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            return match self.tcp.arrive(now, below) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            return self.arrive_udp::<CHECK_DNS>(now, below);
        }
        Some(PairRefusal::Neither(below))
    }

    #[inline(never)]
    fn arrive_udp<'x, const CHECK_DNS: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        let udp_start = self.udp_start;
        let udp_end = self.udp_end;
        let mut udp: Udp<UdpView<'_, '_>> = Udp {
            rows: UdpRowsMut(&mut self.tcp.rows.storage.as_mut()[udp_start..udp_end]),
            turn: 0,
            chosen: usize::MAX,
            source4: self.udp.source4,
            source6: self.udp.source6,
            size4_max: 0,
            size6_max: 0,
            send_error: None,
            send_error_at: 0,
            ephemeral_seed: 0,
            ephemeral_binds: 0,
            deferred_at: u64::MAX,
        };
        match udp.arrive(now, below) {
            Arrival::Up(FromUdp::Icmp { handle, e, .. }) => {
                if let Some(SocketStorage {
                    socket: Some(Socket::Udp(s)),
                }) = self.tcp.rows.storage.get_mut(udp_start + handle)
                {
                    s.icmp_error = Some(e.message);
                    self.arrived_changed = true;
                }
                None
            }
            Arrival::Up(FromUdp::PathMtu(notice)) => {
                for slot in &mut self.tcp.rows.storage.as_mut()[udp_start..udp_end] {
                    if let Some(Socket::Udp(s)) = &mut slot.socket
                        && s.is_open()
                    {
                        s.path_mtu = Some(notice);
                        self.arrived_changed = true;
                    }
                }
                None
            }
            Arrival::Up(_) => {
                self.arrived_changed = true;
                None
            }
            Arrival::Held | Arrival::Done => None,
            Arrival::Refused(why) => {
                if CHECK_DNS && self.dns_count > 0 && self.try_arrive_dns(now, why.datagram) {
                    return None;
                }
                Some(PairRefusal::Refused(why))
            }
        }
    }
}

impl Upper for DirectSockets<'_, '_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive<'a>(
        &mut self,
        now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        self.0.arrive_upper::<false>(now, above)
    }

    fn link_resolved(&mut self) {
        self.0.tcp.unblocked();
        self.0.unblock_udp();
    }
}

impl Upper for SocketSet<'_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive<'a>(
        &mut self,
        now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        self.arrive_upper::<true>(now, above)
    }

    fn link_resolved(&mut self) {
        self.tcp.unblocked();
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
