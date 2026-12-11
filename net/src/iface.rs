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
//! - The IP reassembly and ICMP message arenas are sized for a link MTU
//!   chosen at compile time ([`InterfaceOf`]; [`Interface`] is the one for
//!   1500 octets). The device IP MTU is used up to that MTU, and received
//!   frames are taken up to the MTU in use, jumbo frames included.
//! - IPv4 and IPv6 fragment reassembly is supported up to the datagram of
//!   the configured MTU, with configurable timeout
//!   ([`Interface::reassembly_timeout`],
//!   [`Interface::set_reassembly_timeout`]).
//! - The layers count whole milliseconds, clamped monotonically inside
//!   [`fictionet_stack::Stack`] and [`fictionet_stack::facade`].
//! - There is no `random_seed`. Each use of randomness has its own secret
//!   32-octet source in [`Config`]. The sources cover TCP initial sequence numbers
//!   ([`Config::isn_key`], RFC 6528), TCP SYN cookies ([`Config::cookie_key`]),
//!   TCP ephemeral ports ([`Config::ports`],
//!   RFC 6056), Neighbor Discovery timers and DAD nonces
//!   ([`Config::link_sources`], RFC 4861 and RFC 7527), the `DHCPv4` client
//!   ([`Config::dhcp`]), and DNS ([`Config::dns`]). The stack reads nothing
//!   from the machine, its randomness included. [`Config::new`] takes every
//!   source from the caller, who draws each independently from the platform's
//!   randomness. A source moves into its one user, so what
//!   one user sends on the wire (DHCP transaction ids, ephemeral ports)
//!   tells an observer nothing about another's secret, such as the ISN
//!   key.
//! - With [`Config::with_cookie_key`], a port stays open between `listen`
//!   calls. A SYN that finds no socket in LISTEN, on a port and address
//!   where a connection a socket accepted is still open (TIME-WAIT
//!   included), is answered with a SYN cookie (RFC 4987 section 3.6) and
//!   takes no socket. The cookie SYN,ACK offers window 0 and only an MSS
//!   option. The client's next segment after a socket listens on the port
//!   is seated in that socket; until then it is dropped without a reply.
//!   A connection keeps the port until it is closed (2 MSL after TIME-WAIT,
//!   a reset or `abort`), its socket is removed from the set, or its socket
//!   connects out. Without the key a client that arrives while no socket
//!   listens is reset, as in smoltcp. Limits: a client that waits for the
//!   server to speak first (SMTP, SSH) is never seated unless a socket is in
//!   LISTEN when its ACK arrives; a cookie is good for 60 to 120 s; a SYN
//!   for a pair in TIME-WAIT gets no cookie; once the port's last accepted
//!   connection is closed, a waiting client's next segment is reset unless a
//!   socket listens; a client that sends more than one segment into window
//!   0 has the later ones reset; and a copy of a client's ACK that arrives
//!   within the cookie's life, after its connection ended, while a socket
//!   listens, opens the connection again. `rfc/tcp/DEVIATIONS.md` has the
//!   details.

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

pub(crate) mod types;

use fictionet_core::Address;
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
use fictionet_core::Stream;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Pulled, Routed, Rows, Takes};
use fictionet_interface_datagrams::{SendRefusal, TooBig, too_big_of};
use fictionet_interface_datagrams_with_ports::FromUdp;
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_udp::{
    Addresses as UdpAddresses, Memory as UdpMemory, Meta, Socket as UdpRow, Udp,
};
use fictionet_stack::facade::{
    ScanBounds, SlotBounds, UdpLayout, aux_gen_set, clamp_micros, effective_micros, has_aux_flag,
    micros_to_ms, ms_to_micros, needs_config_sync, poll_at_micros, poll_delay_micros,
    select_transport_wake,
};
use fictionet_stack::{IpStep, Stack, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep, Upper};

/// What an interface's arenas take: the octets of IP's reassembly and ICMP
/// message arenas for a link MTU, the standard ones (for a 1500-octet link),
/// and the largest MTU a pair of them takes.
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, arena_mtu, message_arena, reassembly_arena,
};

use crate::phy::{Device, Medium, RxToken, TxToken};
#[cfg(feature = "socket-dns")]
use crate::socket::dns::DnsRuntime;
use crate::socket::{AnySocket, Socket, SocketRef};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The entropy sources [`Config::new`] takes, one per consumer of
/// randomness.
pub use fictionet_core::{
    CookieKey, DadSource, DhcpSource, DnsSource, IsnKey, NdSource, PortSource,
};
pub use fictionet_layer_link::Sources as LinkSources;
pub use types::{
    Config, Context, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, IpAddrs, PollIngressSingleResult,
    PollResult, Route, RouteList, RouteTableFull, Routes, SocketHandle, SocketStorage,
};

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

/// A network interface backed by a configured [`fictionet_stack::Stack`].
///
/// The `R` octets of IP reassembly arena and `MB` of ICMP message arena
/// set the largest link MTU it uses ([`arena_mtu`]). For a link of `mtu`,
/// `R` is [`reassembly_arena(mtu)`][reassembly_arena] and `MB` is
/// [`message_arena(mtu)`][message_arena].
pub struct InterfaceOf<const R: usize, const MB: usize> {
    inner: Context,
    hardware: HardwareAddress,
    stack: Stack<R, MB>,
}

/// An interface configured for a 1500-octet link: it uses a device MTU of
/// up to 1500 octets.
pub type Interface = InterfaceOf<STANDARD_REASSEMBLY, STANDARD_MESSAGES>;

impl<const R: usize, const MB: usize> core::fmt::Debug for InterfaceOf<R, MB> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("inner", &self.inner)
            .finish_non_exhaustive()
    }
}

impl<const R: usize, const MB: usize> InterfaceOf<R, MB> {
    /// An interface on `device`, with no addresses.
    ///
    /// # Panics
    ///
    /// Panics if the device IP MTU is below 68 octets or the stack's arenas
    /// fail validation. On [`Medium::Ethernet`], the device IP MTU excludes
    /// the Ethernet header, and an all-zero or multicast Ethernet address
    /// also causes a panic. The interface uses the device IP MTU up to the
    /// MTU it is configured for, [`arena_mtu(R, MB)`][arena_mtu]: it sends no larger
    /// datagram than it reassembles.
    #[allow(clippy::expect_used)]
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
        let mtu = mtu.min(arena_mtu(R, MB));
        let mut stack = Stack::<R, MB>::new(
            medium,
            address,
            mtu,
            config.link_sources,
            instant_to_ms(now),
        )
        .expect("the stack's arenas fit");
        stack.set_loopback(caps.loopback);
        stack.set_receive_limit(config.receive_limit);
        Self {
            inner: Context {
                now,
                device_ip_mtu: mtu as u32,
                addrs: IpAddrs::new(),
                routes: Routes::default(),
                tcp_key: config.isn_key.into_key(),
                cookie_key: config.cookie_key.map(CookieKey::into_key),
                ports: config.ports.into_stream(),
                due: false,
                #[cfg(feature = "socket-dns")]
                dns_stream: config.dns.into_stream(),
                #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
                dhcp_stream: config.dhcp.into_stream(),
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
    /// Panics if `addr` does not match the interface's medium, or on
    /// [`Medium::Ethernet`] if `addr` is an all-zero or multicast Ethernet
    /// address.
    #[allow(clippy::panic)]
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

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.stack.receive_limit()
    }

    /// Sets the longest frame the interface takes, apart from the transmit
    /// MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.stack.set_receive_limit(limit);
    }

    /// The packet reassembly timeout.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        Duration::from_micros(self.stack.reassembly_timeout_ms().saturating_mul(1000))
    }

    /// Sets the packet reassembly timeout.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.stack.set_reassembly_timeout_ms(timeout.total_millis());
    }

    /// Changes the addresses with `f`.
    ///
    /// # Panics
    ///
    /// As smoltcp's, if `f` leaves an address a host may not hold (RFC 1122
    /// section 3.2.1.3, RFC 4291 sections 2.5 and 2.7): an IPv4 address in
    /// 0/8, 127/8 or 224/4 and above, a directed broadcast of the list or a
    /// prefix over 32; an IPv6 multicast, `::` or `::1` address or a prefix
    /// over 128.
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
        self.inner.due = true;
        &mut self.inner.routes
    }

    /// Turns `any_ip` on or off, as smoltcp's. With it on, the interface takes
    /// a unicast packet for an address it does not hold when the
    /// longest-prefix route to that address goes through one of its own
    /// addresses, and answers from the address the packet was sent to:
    /// one interface can serve many addresses. It is outside the RFC host
    /// model (RFC 1122 section 3.2.1.3), which holds every address a host
    /// sends from.
    pub fn set_any_ip(&mut self, any_ip: bool) {
        self.stack.set_any_ip(any_ip);
    }

    /// Whether `any_ip` is on ([`Interface::set_any_ip`]).
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.stack.any_ip()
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
    ///
    /// # Panics
    ///
    /// If the stack refuses the addresses as ones a host may not hold
    /// ([`Interface::update_ip_addrs`], the only call that changes them).
    #[cold]
    #[inline(never)]
    fn configure(&mut self) {
        let (v4, n4, v6, n6) = self.inner.addrs.split_cidrs();
        let routing = self.inner.routes.routing(&self.inner.addrs);
        assert!(
            self.stack.configure(&v4, n4, &v6, n6, &routing),
            "update_ip_addrs: an address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291 section 2.5)"
        );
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
        sockets.udp_addresses = self.stack.addresses();
        sockets.set_udp_sizes(s4, s6, self.stack.last_now());
        sockets.device_ip_mtu = self.inner.device_ip_mtu;
        sockets.sync_udp_sockets();
        if !sockets.tcp.keyed() {
            sockets.tcp.key(self.inner.tcp_key, self.inner.cookie_key);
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
        let udp_before = sockets.udp_rx_total();
        sockets.arrived_changed = false;
        let stack = &mut self.stack;
        let mut direct = DirectSockets(sockets);
        rx.consume(|frame| stack.deliver_frame(&mut direct, frame));
        if self.stack.sync6() {
            self.sync_sockets_slow(sockets);
        }
        let changed = sockets.arrived_changed
            | sockets.finish_poll(self.stack.last_now())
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
            | sockets.finish_poll(self.stack.last_now())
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
        stack: &mut Stack<R, MB>,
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
        stack: &mut Stack<R, MB>,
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
        let slice = sockets
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(sockets.bounds.udp_start..sockets.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut udp = sockets.udp.make_tx_view::<REV, AUX>(
            slice,
            sockets.kept.as_mut_slice(),
            &sockets.udp_addresses,
            start_at,
        );
        let mut sent = false;
        if IS_IP {
            loop {
                match self.stack.prepare_udp_ip(&mut udp) {
                    UdpIpStep::None => {
                        if (udp.deferred_at != u64::MAX) | udp.send_error.is_some() {
                            break;
                        }
                        sockets.udp.save_tx_view(&udp);
                        return sent || sockets.refuse_unsendable_udp(self.stack.last_now());
                    }
                    UdpIpStep::Retry => {
                        sent = true;
                        if (udp.deferred_at != u64::MAX) | udp.send_error.is_some() {
                            break;
                        }
                    }
                    UdpIpStep::Emit(plan) => {
                        let Some(tx) = device.transmit(timestamp) else {
                            sockets.udp.save_tx_view(&udp);
                            return sent;
                        };
                        tx.consume(plan.total, |buf| {
                            self.stack.emit_udp_ip(&mut udp, &plan, buf);
                        });
                        sent = true;
                        if udp.rows.0.len() == 1
                            && (!AUX || udp.rows.1.is_empty())
                            && matches!(
                                udp.rows.0.first(),
                                Some(SocketStorage {
                                    socket: Some(Socket::Udp(s)),
                                }) if s.row.tx.len == 0
                            )
                        {
                            udp.turn = 0;
                            sockets.udp.save_tx_view(&udp);
                            return sent;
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
                                udp.rows.0.first(),
                                Some(SocketStorage {
                                    socket: Some(Socket::Udp(s)),
                                }) if s.row.tx.len == 0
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
        let slice = sockets
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(sockets.bounds.udp_start..sockets.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut udp = sockets.udp.make_tx_view::<REV, true>(
            slice,
            sockets.kept.as_mut_slice(),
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
                                udp.rows.0.first(),
                                Some(SocketStorage {
                                    socket: Some(Socket::Udp(s)),
                                }) if s.row.tx.len == 0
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
                                udp.rows.0.first(),
                                Some(SocketStorage {
                                    socket: Some(Socket::Udp(s)),
                                }) if s.row.tx.len == 0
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
            let now = self.stack.last_now();
            sockets.tcp.now = now;
            if sockets.tcp.egress_due(now) {
                let mut tcp_sent = false;
                if IS_IP {
                    loop {
                        match self.stack.prepare_tcp_ip(&mut sockets.tcp.host) {
                            TcpIpStep::None => break,
                            TcpIpStep::Retry => {
                                changed = true;
                                tcp_sent = true;
                            }
                            TcpIpStep::Emit(plan) => {
                                let Some(tx) = device.transmit(timestamp) else {
                                    sockets.udp_first =
                                        !udp_went_first & (sockets.bounds.udp_count > 0);
                                    break;
                                };
                                tx.consume(plan.total, |buf| {
                                    self.stack.emit_tcp_ip(&mut sockets.tcp.host, &plan, buf);
                                });
                                changed = true;
                                tcp_sent = true;
                                let wake = sockets.tcp.host.single_row_idle_wake();
                                if wake != 0 {
                                    sockets.tcp.set_due_at(wake);
                                    break;
                                }
                            }
                        }
                    }
                } else {
                    loop {
                        match self.stack.prepare_tcp_eth(&mut sockets.tcp.host) {
                            TcpEthStep::None => break,
                            TcpEthStep::Retry => {
                                changed = true;
                                tcp_sent = true;
                            }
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
                                    self.stack.emit_tcp_eth(&mut sockets.tcp.host, &plan, buf);
                                });
                                changed = true;
                                tcp_sent = true;
                                let wake = sockets.tcp.host.single_row_idle_wake();
                                if wake != 0 {
                                    sockets.tcp.set_due_at(wake);
                                    break;
                                }
                            }
                        }
                    }
                }
                sockets.tcp.egress_done(tcp_sent);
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
        } | sockets.finish_egress_poll();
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
            self.routes_due();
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
        } | sockets.finish_egress_poll();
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
        while let Some((rx, _)) = device.receive(timestamp) {
            let stack = &mut self.stack;
            rx.consume(|frame| stack.deliver_frame(sockets, frame));
            received = true;
        }
        #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
        if received && sockets.has_aux() {
            received |= sockets.aux_replies(
                timestamp,
                self.hardware,
                &mut self.inner.dhcp_stream,
                self.stack.last_now(),
            );
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, true>(timestamp, device, sockets, received)
        } else {
            self.egress_loop::<D, false, true>(timestamp, device, sockets, received)
        } | sockets.finish_egress_poll();
        poll_result_of(changed)
    }

    /// The poll's work before its frames (`Context::due`): applies changed
    /// routes.
    #[cold]
    #[inline(never)]
    fn routes_due(&mut self) {
        self.inner.due = false;
        if self.inner.routes.changed {
            self.configure();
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
        let eff_ts = self.advance_time::<IS_IP>(timestamp);
        if self.inner.due {
            self.routes_due();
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
            | sockets.finish_egress_poll();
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

/// Whether `kept` has the exact queue sizes `queues`.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
fn has_queues(kept: &ServiceSocket<'_>, queues: Queues) -> bool {
    (kept.socket.packet_recv_capacity() == queues.rx_entries)
        & (kept.socket.payload_recv_capacity() == queues.rx_octets)
        & (kept.socket.packet_send_capacity() == queues.tx_entries)
        & (kept.socket.payload_send_capacity() == queues.tx_octets)
}

/// Pre-allocates free UDP service sockets with `queues` until `kept` holds at
/// least `count` sockets of those sizes. Called only when sockets are added
/// to a [`SocketSet`], so polling never allocates.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
pub(crate) fn reserve_kept(kept: &mut ServiceSockets<'_>, count: usize, queues: Queues) {
    use crate::socket::udp::{PacketBuffer, Socket as UdpSocket};
    let have = kept.iter().filter(|k| has_queues(k, queues)).count();
    let missing = count.saturating_sub(have);
    if missing == 0 {
        return;
    }
    kept.reserve(missing);
    for _ in 0..missing {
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
    }
}

/// Binds a pre-allocated free UDP socket from `kept` to `endpoint` for
/// `service`. Answers its place, or `None` when no free slot fits or the bind
/// is refused (port zero). Never allocates.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
pub(crate) fn open_kept<'a>(
    kept: &mut ServiceSockets<'a>,
    service: Service,
    endpoint: crate::wire::IpListenEndpoint,
    queues: Queues,
) -> Option<usize> {
    let exact = |k: &ServiceSocket<'a>| (k.service == Service::Free) & has_queues(k, queues);
    let fits = |k: &ServiceSocket<'a>| {
        (k.service == Service::Free)
            & (k.socket.packet_recv_capacity() >= queues.rx_entries)
            & (k.socket.payload_recv_capacity() >= queues.rx_octets)
            & (k.socket.packet_send_capacity() >= queues.tx_entries)
            & (k.socket.payload_send_capacity() >= queues.tx_octets)
    };
    let at = kept
        .iter()
        .position(exact)
        .or_else(|| kept.iter().position(fits))?;
    let slot = kept.get_mut(at)?;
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
            self.0.len().saturating_add(self.1.len())
        } else {
            self.0.len()
        }
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if at >= slots {
            if AUX {
                return self
                    .1
                    .get(at.saturating_sub(slots))
                    .map(|kept| &kept.socket.row);
            }
            return None;
        }
        let idx = if REV {
            slots.saturating_sub(1).saturating_sub(at)
        } else {
            at
        };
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
        if at >= slots {
            if AUX {
                return self
                    .1
                    .get_mut(at.saturating_sub(slots))
                    .map(|kept| &mut kept.socket.row);
            }
            return None;
        }
        let idx = if REV {
            slots.saturating_sub(1).saturating_sub(at)
        } else {
            at
        };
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
            self.0.len().saturating_add(self.1.len())
        } else {
            self.0.len()
        }
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if at >= slots {
            if AUX {
                return self
                    .1
                    .get(at.saturating_sub(slots))
                    .map(|kept| &kept.socket.row);
            }
            return None;
        }
        let idx = if REV {
            slots.saturating_sub(1).saturating_sub(at)
        } else {
            at
        };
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
    type Addresses = &'b UdpAddresses;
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
    type Addresses = &'b UdpAddresses;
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
    fn sync_socket(&self, socket: &mut crate::socket::udp::Socket<'_>, addresses: &UdpAddresses) {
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
        addresses: &'b UdpAddresses,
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
        addresses: &'b UdpAddresses,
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
        addresses: &'b UdpAddresses,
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
    /// The TCP host, whose memory is the set's storage, as the member
    /// `get_mut` hands out.
    tcp: crate::socket::tcp::Member<'a>,
    udp: UdpState,
    /// The host's addresses UDP may send from (RFC 1122 section 3.3.4.2).
    udp_addresses: UdpAddresses,
    /// The UDP sockets the set keeps for its `DHCPv4` and DNS sockets, rows
    /// of the UDP table after the caller's.
    kept: ServiceSockets<'a>,
    bounds: SlotBounds,
    device_ip_mtu: u32,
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
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let count = self
            .tcp
            .slots()
            .iter()
            .filter(|slot| slot.socket.is_some())
            .count();
        f.debug_struct("SocketSet")
            .field("sockets", &count)
            .field("capacity", &self.tcp.slots().len())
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
        let storage = sockets.into();
        let udp_layout = match &storage {
            ManagedSlice::Borrowed(_) => UdpLayout::Reverse,
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(_) => UdpLayout::Forward,
        };
        let bounds = SlotBounds::new(storage.len(), udp_layout);
        Self {
            tcp: crate::socket::tcp::Member::new(storage),
            udp: UdpState::new(),
            udp_addresses: UdpAddresses::NONE,
            bounds,
            device_ip_mtu: 0,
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
        }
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

    /// Gives every UDP socket the most data octets a datagram carries under
    /// the interface's MTU, for `send_slice` to refuse a larger one, and
    /// checks its bound address against the host's addresses.
    #[cold]
    #[inline(never)]
    fn sync_udp_sockets(&mut self) {
        if let Some(slots) = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
        {
            for slot in slots {
                if let Some(Socket::Udp(s)) = &mut slot.socket {
                    self.udp.sync_socket(s, &self.udp_addresses);
                }
            }
        }
        for kept in self.kept.as_mut_slice() {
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
                self.tcp.enter(index);
            }
            AddedKind::Udp => {
                if self
                    .bounds
                    .note_add_udp(index, self.udp.send_error.is_some())
                {
                    self.udp.turn = 0;
                }
                if let Some(SocketStorage {
                    socket: Some(Socket::Udp(s)),
                }) = self.tcp.slots_mut().get_mut(index)
                {
                    self.udp.sync_socket(s, &self.udp_addresses);
                }
            }
            #[cfg(feature = "socket-dhcpv4")]
            AddedKind::Dhcpv4 => {
                self.dhcp_count = self.dhcp_count.saturating_add(1);
                self.config_gen = aux_gen_set(self.config_gen, true);
                reserve_kept(&mut self.kept, self.dhcp_count, DHCP_SOCKET);
            }
            #[cfg(feature = "socket-dns")]
            AddedKind::Dns => {
                self.dns_count = self.dns_count.saturating_add(1);
                self.config_gen = aux_gen_set(self.config_gen, true);
                if self.dns_runtime.is_none() {
                    self.dns_runtime = Some(alloc::boxed::Box::new(DnsRuntime::new()));
                }
                reserve_kept(
                    &mut self.kept,
                    crate::socket::dns::QUERY_SOCKETS_MAX,
                    crate::socket::dns::QUERY_SOCKET,
                );
            }
        }
    }

    /// Recomputes cached TCP/UDP index bounds via [`SlotBounds::apply_recomputed`].
    fn recompute_bounds(&mut self) {
        let capacity = self.tcp.slots().len();
        let mut tcp_end = 0;
        let mut min_udp = capacity;
        let mut max_udp_end = 0;
        for (i, slot) in self.tcp.slots().iter().enumerate() {
            match &slot.socket {
                Some(Socket::Tcp(_)) => tcp_end = i.saturating_add(1),
                Some(Socket::Udp(_)) => {
                    if i < min_udp {
                        min_udp = i;
                    }
                    max_udp_end = i.saturating_add(1);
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
            0,
            self.udp.turn,
        );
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
        let index = if matches!(kind, AddedKind::Udp) {
            self.insert_udp_slot(socket)
        } else {
            self.insert_front_slot(socket)
        };
        self.note_added(index, kind);
        SocketHandle(index)
    }

    #[allow(clippy::panic)]
    fn insert_front_slot(&mut self, socket: Socket<'a>) -> usize {
        for (index, slot) in self.tcp.slots_mut().iter_mut().enumerate() {
            if slot.socket.is_none() {
                slot.socket = Some(socket);
                return index;
            }
        }
        match self.tcp.slots_mut() {
            ManagedSlice::Borrowed(_) => panic!("adding a socket to a full SocketSet"),
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(vec) => {
                vec.push(SocketStorage {
                    socket: Some(socket),
                });
                vec.len().saturating_sub(1)
            }
        }
    }

    #[allow(clippy::panic)]
    fn insert_udp_slot(&mut self, socket: Socket<'a>) -> usize {
        match self.tcp.slots_mut() {
            ManagedSlice::Borrowed(slice) => {
                for (index, slot) in slice.iter_mut().enumerate().rev() {
                    if slot.socket.is_none() {
                        slot.socket = Some(socket);
                        return index;
                    }
                }
                panic!("adding a socket to a full SocketSet");
            }
            #[cfg(feature = "alloc")]
            ManagedSlice::Owned(vec) => {
                let start = self.bounds.udp_search_start(self.udp.send_error.is_some());
                let from = start.min(vec.len());
                if let Some(tail) = vec.get_mut(from..) {
                    for (offset, slot) in tail.iter_mut().enumerate() {
                        if slot.socket.is_none() {
                            slot.socket = Some(socket);
                            return from.saturating_add(offset);
                        }
                    }
                }
                vec.push(SocketStorage {
                    socket: Some(socket),
                });
                vec.len().saturating_sub(1)
            }
        }
    }

    /// The socket at `handle`: for a TCP socket, a [`tcp::View`] of it,
    /// for the others a reference.
    ///
    /// [`tcp::View`]: crate::socket::tcp::View
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    #[inline]
    #[must_use]
    pub fn get<T: AnySocket<'a>>(&self, handle: SocketHandle) -> T::Ref<'_> {
        T::get(self, handle)
    }

    /// The socket at `handle`, to change: for a TCP socket, the set's
    /// [`tcp::Member`] pointed at it, for the others a reference.
    ///
    /// [`tcp::Member`]: crate::socket::tcp::Member
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    #[inline]
    #[allow(clippy::expect_used)]
    pub fn get_mut<T: AnySocket<'a>>(&mut self, handle: SocketHandle) -> T::Mut<'_> {
        T::get_mut(self, handle)
    }

    /// The socket in slot `handle`.
    #[inline]
    #[allow(clippy::expect_used)]
    pub(crate) fn socket(&self, handle: SocketHandle) -> &Socket<'a> {
        self.tcp
            .slots()
            .get(handle.0)
            .and_then(|s| s.socket.as_ref())
            .expect("handle does not refer to a valid socket")
    }

    /// The socket in slot `handle`, to change.
    #[inline]
    #[allow(clippy::expect_used)]
    pub(crate) fn socket_mut(&mut self, handle: SocketHandle) -> &mut Socket<'a> {
        self.tcp
            .slots_mut()
            .get_mut(handle.0)
            .and_then(|s| s.socket.as_mut())
            .expect("handle does not refer to a valid socket")
    }

    /// The set's TCP member, to read.
    #[inline]
    pub(crate) const fn tcp_member(&self) -> &crate::socket::tcp::Member<'a> {
        &self.tcp
    }

    /// The set's TCP member, pointed at slot `handle`.
    #[inline]
    pub(crate) fn tcp_member_at(
        &mut self,
        handle: SocketHandle,
    ) -> &mut crate::socket::tcp::Member<'a> {
        self.tcp.point(handle.0)
    }

    /// Releases a TCP socket and closes its send side. The handle becomes invalid
    /// immediately. The host keeps the slot until the connection closes.
    ///
    /// # Panics
    ///
    /// When `handle` names no TCP socket.
    pub fn release_tcp(&mut self, handle: SocketHandle, timestamp: Instant) {
        if self.tcp_member_at(handle).release(instant_to_ms(timestamp)) {
            self.bounds.tcp_count = self.bounds.tcp_count.saturating_sub(1);
            self.settle_pending();
        } else {
            self.remove(handle);
        }
    }

    /// Removes the socket at `handle` and gives it back. An open TCP
    /// socket is aborted first, so its peer gets the reset (RFC 9293
    /// section 3.10.5), and its row leaves the host with its buffers. When
    /// the host's ring of resets is full and the row still owes its reset,
    /// the host keeps the row until the reset has gone into the ring; the
    /// socket given back then has no buffers, and the slot stays taken
    /// until then. A DNS socket's pending queries leave this set's
    /// resolver, which sends nothing more for them; they start over when
    /// the socket is added to a set again.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket.
    #[allow(clippy::expect_used)]
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        if let Some(SocketStorage {
            socket: Some(Socket::Tcp(_)),
        }) = self.tcp.slots().get(handle.0)
        {
            let removed = match self.tcp.remove(handle.0) {
                Some(s) => s,
                None => self.leaving_copy(handle.0),
            };
            self.bounds.tcp_count = self.bounds.tcp_count.saturating_sub(1);
            self.recompute_bounds();
            return Socket::Tcp(removed);
        }
        let mut removed = self
            .tcp
            .slots_mut()
            .get_mut(handle.0)
            .and_then(|s| s.socket.take())
            .expect("handle does not refer to a valid socket");
        match &mut removed {
            Socket::Tcp(_) => {}
            Socket::Udp(_) => self.bounds.udp_count = self.bounds.udp_count.saturating_sub(1),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => {
                self.dhcp_count = self.dhcp_count.saturating_sub(1);
                self.free_kept(Service::Dhcp(handle.0));
                self.update_has_aux();
            }
            #[cfg(feature = "socket-dns")]
            Socket::Dns(sock) => {
                sock.leave_set();
                self.dns_count = self.dns_count.saturating_sub(1);
                if self.dns_count == 0 {
                    self.free_kept(Service::Dns);
                }
                self.update_has_aux();
            }
        }
        self.recompute_bounds();
        removed
    }

    /// The socket whose row the host keeps, with no buffers.
    #[cold]
    #[inline(never)]
    #[allow(clippy::panic)]
    fn leaving_copy(&self, at: usize) -> crate::socket::tcp::Socket<'a> {
        match self.tcp.slots().get(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => s.without_buffers(),
            _ => panic!("handle does not refer to a valid socket"),
        }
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
    fn serve_dhcp<const R: usize, const MB: usize>(
        &mut self,
        stack: &mut Stack<R, MB>,
        now: Instant,
        hardware: HardwareAddress,
        random: &mut Stream,
    ) -> bool {
        let mut changed = false;
        let mut acquiring = false;
        let mut at = 0usize;
        while at < self.tcp.slots().len() {
            let Some(SocketStorage {
                socket: Some(Socket::Dhcpv4(s)),
            }) = self.tcp.slots().get(at)
            else {
                at = at.saturating_add(1);
                continue;
            };
            let (port, acquires) = (s.client_port, s.acquiring());
            acquiring |= acquires;
            if let Some(place) = self.dhcp_socket(at, port, acquires) {
                changed |= self.serve_dhcp_on(at, place, now, hardware, random);
            }
            at = at.saturating_add(1);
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
            Some(place)
                if self
                    .kept
                    .get(place)
                    .is_some_and(|k| k.socket.endpoint().port == port) =>
            {
                place
            }
            found => {
                if let Some(place) = found
                    && let Some(entry) = self.kept.get_mut(place)
                {
                    entry.socket.close();
                    entry.service = Service::Free;
                }
                let any = crate::wire::IpListenEndpoint { addr: None, port };
                open_kept(&mut self.kept, service, any, DHCP_SOCKET)?
            }
        };
        let row = &mut self.kept.get_mut(place)?.socket.row;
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        let slots = slice.len();
        let target = slots.saturating_add(place);
        if udp_reverse(&self.bounds) {
            let mut udp = self.udp.make_full_view::<true>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            let _ = udp.permit_bootstrap(target);
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            let _ = udp.permit_bootstrap(target);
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
        let Some(SocketStorage {
            socket: Some(Socket::Dhcpv4(s)),
        }) = self.tcp.slots_mut().get_mut(at)
        else {
            return false;
        };
        let Some(entry) = self.kept.get_mut(place) else {
            return false;
        };
        let udp = &mut entry.socket;
        if s.take_superseded() {
            udp.row.tx.clear();
        }
        if udp.row.tx.len == 0 {
            s.socket_drained();
        }
        let mut wire = [0u8; crate::socket::dhcpv4::MAX_OUTGOING_SIZE];
        while let Some(out) = s.next_outgoing(now, hardware, random, &mut wire) {
            let Some(bytes) = wire.get(..out.length) else {
                break;
            };
            let to = crate::socket::udp::UdpMetadata {
                endpoint: crate::wire::IpEndpoint::new(
                    IpAddress::Ipv4(out.destination),
                    out.remote_port,
                ),
                local_address: Some(IpAddress::Ipv4(out.source)),
                meta: crate::phy::PacketMeta::default(),
            };
            if udp.send_slice(bytes, to).is_err() {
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
        let Some(SocketStorage {
            socket: Some(Socket::Dhcpv4(s)),
        }) = self.tcp.slots_mut().get_mut(at)
        else {
            return false;
        };
        let Some(entry) = self.kept.get_mut(place) else {
            return false;
        };
        let udp = &mut entry.socket;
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
        expect(
            unused_variables,
            clippy::needless_pass_by_ref_mut,
            reason = "only the DHCPv4 sockets read them"
        )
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
            changed |= runtime.take_replies(
                &mut crate::socket::tcp::Slots(&mut self.tcp),
                &mut self.kept,
                now_ms,
            );
        }
        #[cfg(feature = "socket-dhcpv4")]
        {
            let mut place = 0usize;
            while place < self.kept.len() {
                if let Some(Service::Dhcp(at)) = self.kept.get(place).map(|k| k.service) {
                    changed |= self.dhcp_replies_on(at, place, now, hardware, random);
                }
                place = place.saturating_add(1);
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
    fn drive_dns(&mut self, cx: &mut Context, now_ms: u64) -> bool {
        let Some(runtime) = self.dns_runtime.as_deref_mut() else {
            return false;
        };
        self.tcp.now = now_ms;
        let changed = runtime.drive(
            &mut crate::socket::tcp::Slots(&mut self.tcp),
            &mut self.kept,
            cx,
            now_ms,
        );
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
        let sockets = self.tcp.slots().iter().map(|slot| match &slot.socket {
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

    /// The sockets with their handles, in handle order. A TCP socket is
    /// read through the set's TCP host (`SocketRef::Tcp`, a [`tcp::View`]);
    /// one removed whose row the host still keeps is not in the set.
    ///
    /// [`tcp::View`]: crate::socket::tcp::View
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, SocketRef<'_, 'a>)> {
        let host = &self.tcp.host;
        self.tcp
            .slots()
            .iter()
            .enumerate()
            .filter_map(move |(i, slot)| {
                let socket = match slot.socket.as_ref()? {
                    Socket::Tcp(s) if s.shell().leaving => return None,
                    Socket::Tcp(_) => SocketRef::Tcp(crate::socket::tcp::View::at(host, i)),
                    Socket::Udp(s) => SocketRef::Udp(s),
                    #[cfg(feature = "socket-dhcpv4")]
                    Socket::Dhcpv4(s) => SocketRef::Dhcpv4(s),
                    #[cfg(feature = "socket-dns")]
                    Socket::Dns(s) => SocketRef::Dns(s),
                };
                Some((SocketHandle(i), socket))
            })
    }

    /// The sockets with their handles, to change, in handle order, but the
    /// TCP ones: a TCP socket's calls are the set's TCP host's, made one
    /// socket at a time through `get_mut`.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (SocketHandle, &mut Socket<'a>)> {
        self.tcp
            .slots_mut()
            .iter_mut()
            .enumerate()
            .filter_map(|(i, slot)| match &mut slot.socket {
                Some(Socket::Tcp(_)) | None => None,
                Some(s) => Some((SocketHandle(i), s)),
            })
    }

    /// Runs `f` on the set's TCP host.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp<R>(
        &mut self,
        f: impl FnOnce(&mut crate::socket::tcp::Host<'a>) -> R,
    ) -> R {
        f(&mut self.tcp.host)
    }

    /// Runs `f` on the set's TCP host, to read.
    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn with_tcp_ref<R>(&self, f: impl FnOnce(&crate::socket::tcp::Host<'a>) -> R) -> R {
        f(&self.tcp.host)
    }

    /// Whether the TCP host may have work: a TCP socket, or with none a
    /// reset owed or a removed socket's row.
    #[inline]
    const fn tcp_live(&self) -> bool {
        (self.bounds.tcp_count > 0) | self.tcp.pending
    }

    /// After a poll that marked the host as having work with no TCP
    /// socket, or a removed socket's row: frees the slots of removed
    /// sockets whose rows the host gives back, and keeps the mark while the
    /// host still has work.
    #[cold]
    #[inline(never)]
    fn settle_pending(&mut self) {
        if self.tcp.sweep_leaving(self.tcp.now) {
            self.recompute_bounds();
        }
        self.tcp.pending = self.tcp.any_leaving()
            || ((self.bounds.tcp_count == 0) && (Layer::wake(&self.tcp.host) != u64::MAX));
    }

    /// Out-of-line wakeup after IPv6 address/router sync (`sync6() == true`).
    #[cold]
    #[inline(never)]
    fn link_resolved_cold(&mut self) {
        self.tcp.mark_input();
        self.tcp.host.unblocked();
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        if udp_reverse(&self.bounds) {
            let mut udp = self.udp.make_full_view::<true>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            udp.unblocked();
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            udp.unblocked();
            self.udp.save_full_view(&udp);
        }
    }

    /// Total queued received UDP datagrams across all UDP sockets in the set.
    #[inline]
    fn udp_rx_total(&self) -> usize {
        if self.bounds.udp_count == 0 {
            return 0;
        }
        let mut total = 0usize;
        if let Some(slots) = self
            .tcp
            .slots()
            .as_ref()
            .get(self.bounds.udp_start..self.bounds.udp_end)
        {
            for slot in slots {
                if let Some(Socket::Udp(s)) = &slot.socket {
                    total = total.saturating_add(s.row.rx.len);
                }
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        if udp_reverse(&self.bounds) {
            let mut udp = self.udp.make_full_view::<true>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            udp.set_sizes(size4_max, size6_max);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut refused = false;
        if udp_reverse(&self.bounds) {
            let mut udp = self.udp.make_full_view::<true>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
            while let Pulled::Up(_) = udp.pull(now) {
                refused = true;
            }
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(
                slice,
                self.kept.as_mut_slice(),
                &self.udp_addresses,
            );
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
            let slice = self
                .tcp
                .slots_mut()
                .as_mut()
                .get_mut(self.bounds.udp_start..self.bounds.udp_end)
                .unwrap_or(&mut []);
            if udp_reverse(&self.bounds) {
                let mut udp = self.udp.make_full_view::<true>(
                    slice,
                    self.kept.as_mut_slice(),
                    &self.udp_addresses,
                );
                let _ = udp.pull(now);
                self.udp.save_full_view(&udp);
            } else {
                let mut udp = self.udp.make_full_view::<false>(
                    slice,
                    self.kept.as_mut_slice(),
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
        // `udp_end >= udp_start` always, so the span cannot wrap. A span
        // of one is read at once, whatever `udp_count` says: a slot that
        // holds no UDP socket has no datagram queued.
        let span = self.bounds.udp_end.wrapping_sub(self.bounds.udp_start);
        if span == 1 {
            if let Some(SocketStorage {
                socket: Some(Socket::Udp(s)),
            }) = self.tcp.slots().as_ref().get(self.bounds.udp_start)
                && s.row.tx.len > 0
            {
                return true;
            }
        } else if (span != 0)
            && (self.bounds.udp_count > 0)
            && (self.first_udp_tx_many() != usize::MAX)
        {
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
    #[cold]
    #[inline(never)]
    fn first_udp_tx_many(&self) -> usize {
        let Some(sub) = self
            .tcp
            .slots()
            .as_ref()
            .get(self.bounds.udp_start..self.bounds.udp_end)
        else {
            return usize::MAX;
        };
        if udp_reverse(&self.bounds) {
            for (rel, slot) in sub.iter().rev().enumerate() {
                if let Some(Socket::Udp(s)) = &slot.socket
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

    /// The end of a poll: pulls the TCP host's reports, answers whether a
    /// host call changed a connection since the last poll or a report came,
    /// and wakes any registered async wakers.
    #[inline]
    fn finish_poll(&mut self, now: u64) -> bool {
        self.tcp.now = now;
        self.finish_egress_poll()
    }

    #[inline]
    fn finish_egress_poll(&mut self) -> bool {
        let mut changed = false;
        if self.tcp.touched {
            self.tcp.touched = false;
            changed = core::mem::take(&mut self.tcp.called) | self.tcp.pull_reports(self.tcp.now);
            if self.tcp.pending {
                self.settle_pending();
            }
        }
        #[cfg(feature = "async")]
        if crate::socket::WakerRegistration::any_registered() {
            self.finish_poll_with_wakers();
        }
        changed
    }

    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn finish_poll_with_wakers(&mut self) {
        if self.bounds.tcp_count > 0 {
            self.tcp.wake_wakers();
        }
        for slot in self.tcp.slots_mut().iter_mut() {
            if let Some(Socket::Udp(s)) = &mut slot.socket {
                s.wake_wakers();
            }
        }
    }

    #[inline]
    fn wake(&self) -> u64 {
        let tcp_wake = if self.tcp_live() {
            Layer::wake(&self.tcp.host)
        } else {
            u64::MAX
        };
        let udp_rows = self.bounds.udp_count.saturating_add(self.kept.len());
        let udp_wake = if udp_rows > 0 {
            let slice = self
                .tcp
                .slots()
                .as_ref()
                .get(self.bounds.udp_start..self.bounds.udp_end)
                .unwrap_or(&[]);
            if udp_reverse(&self.bounds) {
                self.udp
                    .make_ref_view::<true>(slice, self.kept.as_slice(), &self.udp_addresses)
                    .wake()
            } else {
                self.udp
                    .make_ref_view::<false>(slice, self.kept.as_slice(), &self.udp_addresses)
                    .wake()
            }
        } else {
            u64::MAX
        };
        select_transport_wake(
            self.bounds.tcp_count,
            usize::from(self.tcp.pending),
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
            }) = self.tcp.slots_mut().get_mut(abs)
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut udp = self.udp.make_tx_view::<REV, AUX>(
            slice,
            self.kept.as_mut_slice(),
            &self.udp_addresses,
            0,
        );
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
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut udp =
            self.udp
                .make_full_view::<REV>(slice, self.kept.as_mut_slice(), &self.udp_addresses);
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
            self.arrived_changed = true;
            self.tcp.mark_input();
            if self.bounds.tcp_count == 0 {
                self.tcp.pending = true;
            }
            return match self
                .tcp
                .host
                .arrive_with_mtu(now, below, self.device_ip_mtu)
            {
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
        self.0.tcp.mark_input();
        self.0.tcp.host.unblocked();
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
        let tcp = self.tcp.host.take_too_big();
        let udp = self.udp_too_big.take();
        tcp.or(udp)
    }

    fn link_resolved(&mut self) {
        self.tcp.mark_input();
        self.tcp.host.unblocked();
        self.unblock_udp();
    }
}

#[cfg(all(test, feature = "std"))]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod harness;
#[cfg(kani)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod kani_proofs;
#[cfg(test)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod nostd_tests;
#[cfg(all(test, feature = "std"))]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod tcp_tests;
#[cfg(all(test, feature = "std"))]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod tcp_tests_states;
#[cfg(all(test, feature = "std"))]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod tcp_tests_transfer;
