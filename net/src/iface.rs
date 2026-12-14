//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! Thin smoltcp-compatible facade over [`fictionet_stack::Stack`] and
//! [`fictionet_stack::facade`]: translates smoltcp's configuration, time
//! types, and caller-provided [`SocketStorage`] into calls on the
//! Aeneas-translated stack core.
//!
//! What differs from smoltcp:
//! - The device lends frame bytes in place ([`Device`]) instead of handing
//!   out tokens that take closures.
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
use fictionet_core::layer::{Arrival, Layer, Learns, PairRefusal, Pulled, Routed, Rows, Takes};
use fictionet_interface_datagrams::{IcmpMessage, SendRefusal, SendResult, TooBig};
use fictionet_interface_datagrams_with_ports::FromUdp;

use fictionet_layer_link::Medium as LinkMedium;
/// Why a UDP socket could not acquire the interface's IPv4 address.
pub use fictionet_layer_udp::BootstrapRefusal;
use fictionet_layer_udp::{
    Addresses as UdpAddresses, Bootstrap, Memory as UdpMemory, Meta, Socket as UdpRow, Udp,
};
use fictionet_stack::facade::{
    ScanBounds, SlotBounds, UdpLayout, aux_gen_set, clamp_micros, effective_micros, has_aux_flag,
    micros_to_ms, needs_config_sync, poll_at_micros, poll_delay_micros, select_transport_wake,
};
use fictionet_stack::{
    EthPlan, IpPlan, LowerStep, Stack, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep, Upper,
};

/// What an interface's arenas take: the octets of IP's reassembly and ICMP
/// message arenas for a link MTU, the standard ones (for a 1500-octet link),
/// and the largest MTU a pair of them takes.
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, arena_mtu, message_arena, reassembly_arena,
};

use crate::phy::{Device, Medium};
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
    pub fn learn_neighbour4(&mut self, address: Ipv4Address, link: crate::wire::EthernetAddress) {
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

    /// Synchronizes the set and checks whether a binding is acquiring IPv4.
    #[inline]
    fn prepare_sockets_bootstrap(&self, sockets: &mut SocketSet<'_>) -> bool {
        if needs_config_sync(sockets.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(sockets);
        }
        sockets.refresh_ipv4_bootstrap()
    }

    /// What the layers owe up with no input, pulled as core's join is
    /// before a poll's frames (`Stack::poll_maintenance_now`), after the
    /// sockets hold the interface's configuration; a change of IP's
    /// addresses it brought is copied to them.
    #[allow(
        clippy::inline_always,
        reason = "a few compares when nothing is owed, on every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull_phase(&mut self, sockets: &mut SocketSet<'_>) -> bool {
        let mut direct = DirectSockets {
            sockets,
            udp_tx_empty: false,
        };
        let changed = self.stack.poll_maintenance_now(&mut direct);
        let udp_tx_empty = direct.udp_tx_empty;
        if changed && needs_config_sync(sockets.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(sockets);
        }
        udp_tx_empty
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
        sockets.sync_udp_sockets();
        if !sockets.tcp.keyed() {
            sockets.tcp.key(self.inner.tcp_key, self.inner.cookie_key);
        }
        sockets.tcp.host.set_device_mtu(self.inner.device_ip_mtu);
        sockets.config_gen = aux_gen_set(self.stack.config_gen(), sockets.has_ipv4_bootstrap());
        sockets.unblocked_cold();
    }

    /// Runs bounded interface maintenance at `timestamp`: clamps time, applies
    /// pending route updates, and pulls what the link owes IP (address
    /// reports, parameters, unreachable neighbours). The transports' own
    /// records wait for the next poll that has the sockets.
    pub fn poll_maintenance(&mut self, timestamp: Instant) {
        let _ = self.advance_time::<false>(timestamp);
        if self.inner.routes.changed {
            self.configure();
        }
        let _ = self.stack.poll_maintenance_now(&mut NoTransports);
    }

    /// Delivers one frame and settles the host work it triggers.
    #[inline]
    fn socket_ingress<D: Device + ?Sized, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        let acquiring = ACQUIRING && self.prepare_sockets_bootstrap(sockets);
        let Some(frame) = device.receive(timestamp) else {
            return PollIngressSingleResult::None;
        };
        let udp_before = sockets.udp_rx_total();
        sockets.arrived_changed = false;
        let stack = &mut self.stack;
        if ACQUIRING {
            stack.set_acquiring4(acquiring);
            stack.deliver_frame(sockets, frame);
            stack.set_acquiring4(false);
        } else {
            let mut direct = DirectSockets {
                sockets,
                udp_tx_empty: false,
            };
            stack.deliver_frame(&mut direct, frame);
        }
        device.release();
        let _ = self.pull_phase(sockets);
        let changed = sockets.arrived_changed
            | sockets.finish_poll(self.stack.last_now())
            | (sockets.udp_rx_total() != udp_before);
        if changed {
            PollIngressSingleResult::SocketStateChanged
        } else {
            PollIngressSingleResult::PacketProcessed
        }
    }

    #[cold]
    #[inline(never)]
    fn acquisition_ingress<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        let _ = self.prepare_sockets_bootstrap(sockets);
        let _ = self.pull_phase(sockets);
        self.socket_ingress::<D, true>(timestamp, device, sockets)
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
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_ipv4_bootstrap() {
                return self.acquisition_ingress(eff_ts, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let _ = self.pull_phase(sockets);
        self.socket_ingress::<D, false>(eff_ts, device, sockets)
    }

    /// The link's own output, else IP's own (`Stack::prepare_lower`), sent.
    #[allow(
        clippy::inline_always,
        reason = "two compares when the link and IP owe nothing, before every frame"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn lower_step<D: Device + ?Sized>(
        stack: &mut Stack<R, MB>,
        timestamp: Instant,
        device: &mut D,
    ) -> Went {
        let Some(step) = stack.prepare_lower() else {
            return Went::Nothing;
        };
        Self::lower_send(stack, timestamp, device, &step)
    }

    /// Sends the link's or IP's own frame `step`.
    #[cold]
    #[inline(never)]
    fn lower_send<D: Device + ?Sized>(
        stack: &mut Stack<R, MB>,
        timestamp: Instant,
        device: &mut D,
        step: &LowerStep,
    ) -> Went {
        let Some(buf) = device.transmit(timestamp, step.frame_len()) else {
            return Went::Full;
        };
        stack.emit_lower(step, buf);
        device.send();
        Went::Sent
    }

    /// Sends TCP's segment `plan` on a bare-IP medium, or answers `false`
    /// when the device takes no frame. Out of line, so the poll loop stays
    /// small.
    #[inline(never)]
    fn send_tcp_ip<D: Device + ?Sized>(
        stack: &mut Stack<R, MB>,
        host: &mut crate::socket::tcp::Host<'_>,
        plan: &IpPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = device.transmit(timestamp, plan.total) else {
            return false;
        };
        stack.emit_tcp_ip(host, plan, buf);
        device.send();
        true
    }

    /// Sends TCP's segment `plan` on Ethernet, or answers `false` when the
    /// device takes no frame. Out of line, so the poll loop stays small.
    #[inline(never)]
    fn send_tcp_eth<D: Device + ?Sized>(
        stack: &mut Stack<R, MB>,
        host: &mut crate::socket::tcp::Host<'_>,
        plan: &EthPlan,
        timestamp: Instant,
        device: &mut D,
    ) -> bool {
        let Some(buf) = device.transmit(timestamp, plan.frame_len) else {
            return false;
        };
        stack.emit_tcp_eth(host, plan, buf);
        device.send();
        true
    }

    /// TCP's turn: its segments until it has none (`Nothing`, which a
    /// single idle row tells without another prepare), one passes its turn
    /// (`Retry`), the device takes no frame, or UDP may have output, whose
    /// turn follows TCP's (`Sent`). A segment sent sets `changed`. The
    /// scheduler checks the lower layers when a transport requests retry.
    #[allow(
        clippy::inline_always,
        reason = "the TCP egress stays fused in each medium's poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn tcp_turn<D: Device + ?Sized, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        udp_may: bool,
        changed: &mut bool,
    ) -> Went {
        let mut sent = false;
        let went = loop {
            if IS_IP {
                match self.stack.prepare_tcp_ip(&mut sockets.tcp.host) {
                    TcpIpStep::None => break Went::Nothing,
                    TcpIpStep::Retry => break Went::Retry,
                    TcpIpStep::Emit(plan) => {
                        let host = &mut sockets.tcp.host;
                        if !Self::send_tcp_ip(&mut self.stack, host, &plan, timestamp, device) {
                            break Went::Full;
                        }
                    }
                }
            } else {
                match self.stack.prepare_tcp_eth(&mut sockets.tcp.host) {
                    TcpEthStep::None => break Went::Nothing,
                    TcpEthStep::Retry => break Went::Retry,
                    TcpEthStep::Emit(plan) => {
                        let host = &mut sockets.tcp.host;
                        if !Self::send_tcp_eth(&mut self.stack, host, &plan, timestamp, device) {
                            break Went::Full;
                        }
                    }
                }
            }
            sent = true;
            let wake = sockets.tcp.host.single_row_idle_wake();
            if wake != 0 {
                sockets.tcp.set_due_at(wake);
                if wake > sockets.tcp.now {
                    break Went::Nothing;
                }
            }
            if udp_may {
                break Went::Sent;
            }
        };
        *changed |= sent;
        sockets
            .tcp
            .egress_done(sent | !matches!(went, Went::Nothing));
        went
    }

    /// UDP's turn: its datagrams until it has none (`Nothing`, which a
    /// single row with an empty queue tells without another prepare), one
    /// passes its turn (`Retry`), the device takes no frame, or TCP's
    /// egress is due, whose turn follows UDP's (`Sent`). A datagram sent
    /// sets `changed`.
    #[allow(
        clippy::inline_always,
        reason = "the UDP egress stays fused in each medium's poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn udp_turn_body<
        D: Device + ?Sized,
        const IS_IP: bool,
        const REV: bool,
        const ACQUIRING: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        tcp_due: bool,
        changed: &mut bool,
    ) -> Went {
        let slice = sockets
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(sockets.bounds.udp_start..sockets.bounds.udp_end)
            .unwrap_or(&mut []);
        let single_row = slice.len() == 1;
        let mut udp = sockets.udp.make_tx_view::<REV, ACQUIRING>(
            slice,
            &sockets.udp_addresses,
            sockets.udp.turn,
        );
        let mut sent = false;
        let went = loop {
            if IS_IP {
                match self.stack.prepare_udp_ip(&mut udp) {
                    UdpIpStep::None => break Went::Nothing,
                    UdpIpStep::Retry => break Went::Retry,
                    UdpIpStep::Emit(plan) => {
                        let Some(buf) = device.transmit(timestamp, plan.total) else {
                            break Went::Full;
                        };
                        self.stack.emit_udp_ip(&mut udp, &plan, buf);
                        device.send();
                    }
                }
            } else {
                match self.stack.prepare_udp_eth(&mut udp) {
                    UdpEthStep::None => break Went::Nothing,
                    UdpEthStep::Retry => break Went::Retry,
                    UdpEthStep::Emit(plan) => {
                        let Some(buf) = device.transmit(timestamp, plan.frame_len) else {
                            break Went::Full;
                        };
                        self.stack.emit_udp_eth(&mut udp, &plan, buf);
                        device.send();
                    }
                }
            }
            sent = true;
            if single_row
                && matches!(
                    udp.rows.0.first(),
                    Some(SocketStorage {
                        socket: Some(Socket::Udp(s)),
                    }) if s.row.tx.len == 0
                )
            {
                break Went::Nothing;
            }
            if tcp_due {
                break Went::Sent;
            }
        };
        sockets.udp.save_tx_view(&udp);
        *changed |= sent;
        went
    }

    /// UDP's turn, on a socket set laid out forward.
    #[inline(never)]
    fn udp_turn_fwd<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        tcp_due: bool,
        changed: &mut bool,
    ) -> Went {
        self.udp_turn_body::<D, IS_IP, false, ACQUIRING>(
            timestamp, device, sockets, tcp_due, changed,
        )
    }

    /// UDP's turn, on a socket set laid out in reverse.
    #[cold]
    #[inline(never)]
    fn udp_turn_rev<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        tcp_due: bool,
        changed: &mut bool,
    ) -> Went {
        self.udp_turn_body::<D, IS_IP, true, ACQUIRING>(
            timestamp, device, sockets, tcp_due, changed,
        )
    }

    /// UDP's turn, for the set's layout.
    #[allow(
        clippy::inline_always,
        reason = "the layout dispatch stays one branch in the medium loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn udp_turn<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        tcp_due: bool,
        changed: &mut bool,
    ) -> Went {
        if udp_reverse(&sockets.bounds) {
            self.udp_turn_rev::<D, IS_IP, ACQUIRING>(timestamp, device, sockets, tcp_due, changed)
        } else {
            self.udp_turn_fwd::<D, IS_IP, ACQUIRING>(timestamp, device, sockets, tcp_due, changed)
        }
    }

    /// The egress of one poll, in the order core's
    /// `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>` prepares its frames: the
    /// link's and IP's own output first, then the transport whose turn it
    /// is (`Stack::tcp_first`), the other when it has none. A unit the
    /// layers below cannot send yet, or ever (`Retry`), passes the turn.
    /// Drain any link and IP output it made before asking for another
    /// transport unit. A transport is asked only when it may have output: TCP
    /// when its egress is due, UDP when a socket has a datagram queued and
    /// no send error waits for its pull.
    #[allow(
        clippy::inline_always,
        reason = "right-associated TX loop stays in one body so LLVM fuses layers without Pending spills"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_loop<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
        udp_tx_empty: bool,
    ) -> bool {
        // Ingress and maintenance are complete. Egress cannot enqueue a UDP
        // datagram or make a quiet TCP host due at this timestamp.
        if udp_tx_empty {
            self.egress_for_queues::<D, IS_IP, ACQUIRING, true, false>(
                timestamp,
                device,
                sockets,
                already_changed,
            )
        } else if !sockets.tcp.egress_due(self.stack.last_now()) {
            self.egress_for_queues::<D, IS_IP, ACQUIRING, false, true>(
                timestamp,
                device,
                sockets,
                already_changed,
            )
        } else {
            self.egress_with_udp::<D, IS_IP, ACQUIRING>(timestamp, device, sockets, already_changed)
        }
    }

    /// Keeps arbitration between the two transports out of either
    /// single-transport poll path.
    #[inline(never)]
    fn egress_with_udp<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
    ) -> bool {
        self.egress_for_queues::<D, IS_IP, ACQUIRING, false, false>(
            timestamp,
            device,
            sockets,
            already_changed,
        )
    }

    #[allow(
        clippy::inline_always,
        reason = "the poll already knows whether every UDP send queue is empty"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_for_queues<
        D: Device + ?Sized,
        const IS_IP: bool,
        const ACQUIRING: bool,
        const UDP_EMPTY: bool,
        const TCP_IDLE: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
    ) -> bool {
        let (changed, resume) = self
            .egress_until_blocked::<D, IS_IP, ACQUIRING, UDP_EMPTY, TCP_IDLE>(
                timestamp,
                device,
                sockets,
                already_changed,
            );
        if resume {
            self.resume_egress::<D, IS_IP, ACQUIRING, UDP_EMPTY, TCP_IDLE>(
                timestamp, device, sockets,
            );
        }
        changed
    }

    /// Returns whether anything changed and whether a retry needs to
    /// resume egress after the lower layers had no frame to emit.
    #[allow(
        clippy::inline_always,
        reason = "keeps the ordinary egress loop in the medium poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn egress_until_blocked<
        D: Device + ?Sized,
        const IS_IP: bool,
        const ACQUIRING: bool,
        const UDP_EMPTY: bool,
        const TCP_IDLE: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
    ) -> (bool, bool) {
        let mut changed = already_changed;
        if !self.lower_drain(timestamp, device, &mut changed) {
            return (changed, false);
        }
        loop {
            let now = self.stack.last_now();
            sockets.tcp.now = now;
            let tcp_due = !TCP_IDLE && sockets.tcp.egress_due(now);
            let udp_may = !UDP_EMPTY && sockets.udp.send_error.is_none() && sockets.udp_waiting();
            if !tcp_due && !udp_may {
                break;
            }
            let went = if self.stack.tcp_first() {
                let first = if tcp_due {
                    self.tcp_turn::<D, IS_IP>(timestamp, device, sockets, udp_may, &mut changed)
                } else {
                    Went::Nothing
                };
                match first {
                    Went::Nothing if udp_may => self.udp_turn::<D, IS_IP, ACQUIRING>(
                        timestamp,
                        device,
                        sockets,
                        false,
                        &mut changed,
                    ),
                    went => went,
                }
            } else {
                let first = if udp_may {
                    self.udp_turn::<D, IS_IP, ACQUIRING>(
                        timestamp,
                        device,
                        sockets,
                        tcp_due,
                        &mut changed,
                    )
                } else {
                    Went::Nothing
                };
                match first {
                    Went::Nothing if tcp_due => {
                        self.tcp_turn::<D, IS_IP>(timestamp, device, sockets, false, &mut changed)
                    }
                    went => went,
                }
            };
            match went {
                Went::Sent => changed = true,
                Went::Retry => {
                    changed = true;
                    match Self::lower_step(&mut self.stack, timestamp, device) {
                        Went::Sent => {
                            if !self.lower_drain(timestamp, device, &mut changed) {
                                break;
                            }
                            if self.stack.tcp_first() {
                                sockets.pull_udp(self.stack.last_now());
                            }
                        }
                        Went::Nothing | Went::Retry => return (true, true),
                        Went::Full => break,
                    }
                }
                Went::Nothing | Went::Full => break,
            }
        }
        (changed, false)
    }

    /// A rejected transport unit consumed its turn without a lower frame.
    /// Check the next UDP head when its previous head was the one rejected.
    #[cold]
    #[inline(never)]
    fn resume_egress<
        D: Device + ?Sized,
        const IS_IP: bool,
        const ACQUIRING: bool,
        const UDP_EMPTY: bool,
        const TCP_IDLE: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) {
        loop {
            if self.stack.tcp_first() {
                sockets.pull_udp(self.stack.last_now());
            }
            let (_, resume) = self
                .egress_until_blocked::<D, IS_IP, ACQUIRING, UDP_EMPTY, TCP_IDLE>(
                    timestamp, device, sockets, true,
                );
            if !resume {
                break;
            }
        }
    }

    /// The link's and IP's own output until they have none; `false` when
    /// the device took no frame.
    #[allow(
        clippy::inline_always,
        reason = "two compares when the link and IP owe nothing, once a poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn lower_drain<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        changed: &mut bool,
    ) -> bool {
        loop {
            match Self::lower_step(&mut self.stack, timestamp, device) {
                Went::Sent => *changed = true,
                Went::Full => return false,
                Went::Nothing | Went::Retry => return true,
            }
        }
    }

    /// Sends frames after the clock and configuration are ready.
    #[inline]
    fn ready_egress<D: Device + ?Sized, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        if ACQUIRING {
            let _ = self.prepare_sockets_bootstrap(sockets);
        }
        let changed = if self.stack.is_ip_medium() {
            self.egress_loop::<D, true, ACQUIRING>(timestamp, device, sockets, false, false)
        } else {
            self.egress_loop::<D, false, ACQUIRING>(timestamp, device, sockets, false, false)
        } | sockets.finish_egress_poll();
        poll_result_of(changed)
    }

    #[cold]
    #[inline(never)]
    fn acquisition_egress<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let _ = self.prepare_sockets_bootstrap(sockets);
        let _ = self.pull_phase(sockets);
        self.ready_egress::<D, true>(timestamp, device, sockets)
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
            if sockets.has_ipv4_bootstrap() {
                return self.acquisition_egress(eff_ts, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let _ = self.pull_phase(sockets);
        self.ready_egress::<D, false>(eff_ts, device, sockets)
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
            if sockets.has_ipv4_bootstrap() {
                return self.acquisition_poll(eff_ts, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let received = self.receive_frames::<D, IS_IP, false>(eff_ts, device, sockets, false);
        // One pull, after the frames: what the poll's start and each
        // arrival left owed up. Only socket calls enqueue UDP datagrams, so
        // empty send queues stay empty through the remainder of this poll.
        let udp_tx_empty = self.pull_phase(sockets);
        self.finish_frame_cycle::<D, IS_IP, false>(eff_ts, device, sockets, received, udp_tx_empty)
    }

    /// Receives before egress while an IPv4 acquisition is active.
    #[cold]
    #[inline(never)]
    fn acquisition_poll<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let _ = self.prepare_sockets_bootstrap(sockets);
        let _ = self.pull_phase(sockets);
        let active = self.prepare_sockets_bootstrap(sockets);
        self.stack.set_acquiring4(active);
        let received = self.receive_frames::<D, false, true>(timestamp, device, sockets, false);
        self.stack.set_acquiring4(false);
        let _ = self.pull_phase(sockets);
        if self.stack.is_ip_medium() {
            self.finish_frame_cycle::<D, true, true>(timestamp, device, sockets, received, false)
        } else {
            self.finish_frame_cycle::<D, false, true>(timestamp, device, sockets, received, false)
        }
    }

    /// Drains the device's ingress queue after the interface clock advances.
    #[allow(
        clippy::inline_always,
        reason = "keeps ingress and egress in the medium-specialized poll body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn receive_frames<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        udp_tx_empty: bool,
    ) -> bool {
        let mut received = false;
        while let Some(frame) = device.receive(timestamp) {
            let stack = &mut self.stack;
            if ACQUIRING {
                stack.deliver_frame(sockets, frame);
            } else {
                let mut direct = DirectSockets {
                    sockets,
                    udp_tx_empty,
                };
                if IS_IP {
                    stack.deliver_frame_ip(&mut direct, frame);
                } else {
                    stack.deliver_frame_eth(&mut direct, frame);
                }
            }
            device.release();
            received = true;
        }
        received
    }

    /// Sends everything queued and collects transport changes.
    #[allow(
        clippy::inline_always,
        reason = "keeps egress and socket settlement fused in each medium's poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn finish_frame_cycle<D: Device + ?Sized, const IS_IP: bool, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        received: bool,
        udp_tx_empty: bool,
    ) -> PollResult {
        let changed = self.egress_loop::<D, IS_IP, ACQUIRING>(
            timestamp,
            device,
            sockets,
            received,
            udp_tx_empty,
        ) | sockets.finish_egress_poll();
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
        let wake = sockets.wake();
        let next_ms = self.stack.next_poll_ms(raw_ms, wake);
        poll_at_micros(base.total_micros(), next_ms).map(Instant::from_micros_const)
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Duration> {
        let base = self.effective_timestamp(timestamp);
        self.poll_at(timestamp, sockets).map(|at| {
            Duration::from_micros(poll_delay_micros(base.total_micros(), at.total_micros()))
        })
    }
}

/// Pull reports and check the queued head selected by UDP. A silent
/// source deferral passes the socket's turn, so check the next head too.
/// A deferral that wraps to the same turn has exhausted all eligible
/// sockets in that round.
fn pull_udp_heads<M: UdpMemory>(udp: &mut Udp<M>, now: u64) {
    loop {
        let turn = udp.turn;
        if matches!(udp.pull(now), Pulled::Nothing) && udp.turn == turn {
            break;
        }
    }
}

/// What one egress step did.
#[derive(Clone, Copy)]
enum Went {
    /// It sent a frame.
    Sent,
    /// The unit it chose cannot go yet or ever: the turn passed.
    Retry,
    /// It had nothing to send.
    Nothing,
    /// The device took no frame.
    Full,
}

/// The transports of no socket set: what the layers owe them waits.
struct NoTransports;

impl Upper for NoTransports {
    fn arrive<'a>(
        &mut self,
        _now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        Some(PairRefusal::Neither(above))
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

/// Mutable view of the UDP sockets inside a [`SocketSet`]'s storage slice.
pub(crate) struct UdpRowsMut<'b, 'a, const REV: bool>(&'b mut [SocketStorage<'a>]);

impl<'a, const REV: bool> UdpRowsMut<'_, 'a, REV> {
    fn socket_mut(&mut self, at: usize) -> Option<&mut crate::socket::udp::Socket<'a>> {
        let slots = self.0.len();
        if at >= slots {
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
            }) => Some(s),
            _ => None,
        }
    }
}

impl<'a, const REV: bool> Rows<UdpQueues<'a>> for UdpRowsMut<'_, 'a, REV> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if at >= slots {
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
        self.socket_mut(at).map(|s| &mut s.row)
    }
}

/// Read-only view of the UDP sockets inside a [`SocketSet`]'s storage slice.
pub(crate) struct UdpRowsRef<'b, 'a, const REV: bool>(&'b [SocketStorage<'a>]);

impl<'a, const REV: bool> Rows<UdpQueues<'a>> for UdpRowsRef<'_, 'a, REV> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        let slots = self.0.len();
        if at >= slots {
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
pub(crate) struct UdpView<'b, 'a, const REV: bool, const ACQUIRING: bool>(
    core::marker::PhantomData<&'b mut &'a ()>,
);

impl<'b, 'a, const REV: bool, const ACQUIRING: bool> UdpMemory for UdpView<'b, 'a, REV, ACQUIRING> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsMut<'b, 'a, REV>;
    type Addresses = &'b UdpAddresses;
    const BOOTSTRAP: Bootstrap = bootstrap_of(ACQUIRING);
}

/// Read-only UDP memory view for `&self` wake queries.
pub(crate) struct UdpRefView<'b, 'a, const REV: bool, const ACQUIRING: bool>(
    core::marker::PhantomData<&'b &'a ()>,
);

impl<'b, 'a, const REV: bool, const ACQUIRING: bool> UdpMemory
    for UdpRefView<'b, 'a, REV, ACQUIRING>
{
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRowsRef<'b, 'a, REV>;
    type Addresses = &'b UdpAddresses;
    const BOOTSTRAP: Bootstrap = bootstrap_of(ACQUIRING);
}

/// Whether the UDP view allows addressing during IPv4 acquisition.
const fn bootstrap_of(acquiring: bool) -> Bootstrap {
    if acquiring {
        Bootstrap::Acquiring
    } else {
        Bootstrap::Off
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
    const fn make_tx_view<'b, 'a, const REV: bool, const ACQUIRING: bool>(
        &self,
        slice: &'b mut [SocketStorage<'a>],
        addresses: &'b UdpAddresses,
        turn: usize,
    ) -> Udp<UdpView<'b, 'a, REV, ACQUIRING>> {
        Udp {
            rows: UdpRowsMut(slice),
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
            too_big: None,
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    #[allow(
        clippy::inline_always,
        reason = "inlining eliminates Udp view copies on hot TX/RX paths"
    )]
    const fn save_tx_view<const REV: bool, const ACQUIRING: bool>(
        &mut self,
        udp: &Udp<UdpView<'_, '_, REV, ACQUIRING>>,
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
        addresses: &'b UdpAddresses,
    ) -> Udp<UdpView<'b, 'a, REV, true>> {
        Udp {
            rows: UdpRowsMut(slice),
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
            // refuses port zero.
            ephemeral_key: [0; 32],
            ephemeral_binds: self.ephemeral_binds,
            deferred_at: self.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
            too_big: None,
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
        addresses: &'b UdpAddresses,
    ) -> Udp<UdpRefView<'b, 'a, REV, true>> {
        Udp {
            rows: UdpRowsRef(slice),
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
            // refuses port zero.
            ephemeral_key: [0; 32],
            ephemeral_binds: self.ephemeral_binds,
            deferred_at: self.deferred_at,
            bootstrap: fictionet_layer_udp::BootstrapMode::configured(),
            too_big: None,
        }
    }
}

const fn core_address_of(a: IpAddress) -> Address {
    match a {
        IpAddress::Ipv4(v4) => Address::V4(v4.octets()),
        IpAddress::Ipv6(v6) => Address::V6(v6.octets()),
    }
}

#[cold]
fn report_failed_udp_v6<const REV: bool>(
    state: &mut UdpState,
    slots: &mut [SocketStorage<'_>],
    addresses: &UdpAddresses,
    now: u64,
    hop: u64,
    changed: &mut bool,
) {
    let mut udp = state.make_full_view::<REV>(slots, addresses);
    udp.failed_v6(now, hop);
    while udp.send_error.is_some() {
        if let Pulled::Up(FromUdp::IpResult {
            handle: Some(at),
            result: SendResult::Refused(SendRefusal::AddressUnreachable6),
        }) = udp.pull(now)
            && let Some(socket) = udp.rows.socket_mut(at)
        {
            socket.icmp_error = Some(IcmpMessage::ADDRESS_UNREACHABLE6);
            *changed = true;
        }
    }
    state.save_full_view(&udp);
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
    bounds: SlotBounds,
    config_gen: u64,
    arrived_changed: bool,
    /// What UDP learned from the last ICMP error it took (`Learns`): a
    /// Fragmentation Needed or Packet Too Big about a datagram one of its
    /// sockets sent, until IP is told.
    udp_too_big: Option<TooBig>,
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
            config_gen: 0,
            arrived_changed: false,
            udp_too_big: None,
        }
    }

    /// Whether the set may have a UDP binding acquiring an IPv4 address.
    #[inline]
    const fn has_ipv4_bootstrap(&self) -> bool {
        has_aux_flag(self.config_gen)
    }

    /// Allows an ordinary UDP socket to acquire an IPv4 address. Bind the
    /// socket to a port without a local address first. It can then send
    /// from 0.0.0.0 to the limited broadcast address, and receive IPv4
    /// replies addressed to an address the interface does not yet own on
    /// Ethernet. Bind or close the socket, or call [`Self::end_ipv4_bootstrap`],
    /// to end the permission.
    ///
    /// # Errors
    ///
    /// An invalid handle, an unbound or address-specific socket, or a port
    /// shared by another socket is refused.
    pub fn permit_ipv4_bootstrap(&mut self, handle: SocketHandle) -> Result<(), BootstrapRefusal> {
        let at = self
            .bounds
            .udp_abs_to_rel(handle.0)
            .ok_or(BootstrapRefusal::NotBound)?;
        let slice = self
            .tcp
            .slots_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .ok_or(BootstrapRefusal::NotBound)?;
        if udp_reverse(&self.bounds) {
            self.udp
                .make_full_view::<true>(slice, &self.udp_addresses)
                .permit_bootstrap(at)?;
        } else {
            self.udp
                .make_full_view::<false>(slice, &self.udp_addresses)
                .permit_bootstrap(at)?;
        }
        self.config_gen = aux_gen_set(self.config_gen, true);
        Ok(())
    }

    /// Ends IPv4 acquisition on this UDP socket. Queued datagrams from
    /// 0.0.0.0 are refused before transmission.
    pub fn end_ipv4_bootstrap(&mut self, handle: SocketHandle) {
        if let Some(SocketStorage {
            socket: Some(Socket::Udp(socket)),
        }) = self.tcp.slots_mut().get_mut(handle.0)
        {
            socket.row.bootstrap = Bootstrap::Off;
        }
    }

    /// Refreshes IPv4 acquisition after a binding may have been changed
    /// through its ordinary UDP socket API.
    fn refresh_ipv4_bootstrap(&mut self) -> bool {
        let active = self
            .tcp
            .slots()
            .get(self.bounds.udp_start..self.bounds.udp_end)
            .is_some_and(|slots| {
                slots.iter().any(|slot| {
                    matches!(&slot.socket, Some(Socket::Udp(socket))
                        if socket.row.bootstrap == Bootstrap::Acquiring)
                })
            });
        self.config_gen = aux_gen_set(self.config_gen, active);
        active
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
    }

    /// Updates cached socket counts and TCP/UDP index bounds via [`SlotBounds`].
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
    /// TCP sockets take the lowest empty slot; UDP sockets grow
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
            Socket::Udp(socket) => {
                socket.row.bootstrap = Bootstrap::Off;
                self.bounds.udp_count = self.bounds.udp_count.saturating_sub(1);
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

    /// The layers below took an arrival or a record themselves: TCP and UDP
    /// may send what they were told to wait for (`Layer::unblocked`).
    #[cold]
    #[inline(never)]
    fn unblocked_cold(&mut self) {
        self.tcp.mark_input();
        self.tcp.host.unblocked();
        self.unblock_udp();
    }

    /// What TCP and UDP owe their sockets with no input, as core's `Pair`
    /// pulls it: TCP's reports, then UDP's send errors and the datagram at
    /// the head of a queue that UDP may not send as it stands, which UDP
    /// drops and refuses (RFC 1122 section 3.3.4.2). UDP's `pull` answers
    /// nothing while no send error waits and no socket has a datagram
    /// queued, so it is asked only then.
    #[allow(
        clippy::inline_always,
        reason = "two compares when nothing is owed, on every frame and every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull_transports(&mut self, now: u64, udp_tx_empty: bool) -> bool {
        if self.tcp.pull_reports(now) {
            self.tcp.reported = true;
        }
        if self.udp.send_error.is_none() && (udp_tx_empty || !self.udp_waiting()) {
            return true;
        }
        self.pull_udp(now);
        udp_tx_empty
    }

    /// UDP's `pull`, until it answers nothing.
    #[cold]
    #[inline(never)]
    fn pull_udp(&mut self, now: u64) {
        let start = self.bounds.udp_start;
        let end = self.bounds.udp_end;
        if end.wrapping_sub(start) == 1
            && let Some(slot) = self.tcp.slots_mut().as_mut().get_mut(start)
        {
            // With no refusal or deferral to process, a sendable head leaves
            // a single-row pull with nothing to report or write back.
            if self.udp.send_error.is_none()
                && self.udp.deferred_at == u64::MAX
                && let Some(Socket::Udp(socket)) = &slot.socket
                && let Some(head) = socket.row.tx.front()
                && self
                    .udp
                    .make_ref_view::<false>(core::slice::from_ref(slot), &self.udp_addresses)
                    .queued_is_sendable(head)
            {
                return;
            }
            let slice = core::slice::from_mut(slot);
            let mut udp = self.udp.make_full_view::<false>(slice, &self.udp_addresses);
            while !matches!(udp.pull(now), Pulled::Nothing) {}
            self.udp.save_full_view(&udp);
        } else {
            self.pull_udp_range(now);
        }
    }

    #[cold]
    #[inline(never)]
    fn pull_udp_range(&mut self, now: u64) {
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        if udp_reverse(&self.bounds) {
            let mut udp = self.udp.make_full_view::<true>(slice, &self.udp_addresses);
            pull_udp_heads(&mut udp, now);
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(slice, &self.udp_addresses);
            pull_udp_heads(&mut udp, now);
            self.udp.save_full_view(&udp);
        }
    }

    #[cold]
    fn report_failed_v6(&mut self, now: u64, hop: u64) {
        self.tcp.host.failed_v6(now, hop);
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        if udp_reverse(&self.bounds) {
            report_failed_udp_v6::<true>(
                &mut self.udp,
                slice,
                &self.udp_addresses,
                now,
                hop,
                &mut self.arrived_changed,
            );
        } else {
            report_failed_udp_v6::<false>(
                &mut self.udp,
                slice,
                &self.udp_addresses,
                now,
                hop,
                &mut self.arrived_changed,
            );
        }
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
            let mut udp = self.udp.make_full_view::<true>(slice, &self.udp_addresses);
            udp.unblocked();
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(slice, &self.udp_addresses);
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
            let mut udp = self.udp.make_full_view::<true>(slice, &self.udp_addresses);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            udp.set_sizes(size4_max, size6_max);
            while udp.send_error.is_some() {
                let _ = udp.pull(now);
            }
            self.udp.save_full_view(&udp);
        } else {
            let mut udp = self.udp.make_full_view::<false>(slice, &self.udp_addresses);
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

    /// Whether a UDP socket of the set has a datagram queued to send.
    #[inline]
    fn udp_waiting(&self) -> bool {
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
        false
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
            changed =
                core::mem::take(&mut self.tcp.called) | core::mem::take(&mut self.tcp.reported);
            if self.tcp.pending {
                self.settle_pending();
            }
        }
        #[cfg(feature = "async")]
        if crate::socket::WakerRegistration::any_registered() {
            self.wake_socket_waiters();
        }
        changed
    }

    /// Notifies registered TCP and UDP waiters after host state settles.
    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn wake_socket_waiters(&mut self) {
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
        let udp_rows = self.bounds.udp_count;
        let udp_wake = if udp_rows > 0 {
            let slice = self
                .tcp
                .slots()
                .as_ref()
                .get(self.bounds.udp_start..self.bounds.udp_end)
                .unwrap_or(&[]);
            if udp_reverse(&self.bounds) {
                self.udp
                    .make_ref_view::<true>(slice, &self.udp_addresses)
                    .wake()
            } else {
                self.udp
                    .make_ref_view::<false>(slice, &self.udp_addresses)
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
    fn handle_udp_icmp(&mut self, handle: usize, msg: IcmpMessage) {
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
    fn arrive_udp<'x, const REV: bool, const ACQUIRING: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        let fictionet_interface_datagrams::Up::Upward(
            fictionet_interface_datagrams::Upward::Transport { d, .. },
        ) = below
        else {
            return self.arrive_udp_cold::<REV>(now, below);
        };
        if matches!(
            d.specific,
            fictionet_interface_datagrams::Specific::Acquiring
        ) {
            return self.arrive_udp_cold::<REV>(now, below);
        }
        let slice = self
            .tcp
            .slots_mut()
            .as_mut()
            .get_mut(self.bounds.udp_start..self.bounds.udp_end)
            .unwrap_or(&mut []);
        let mut udp = self
            .udp
            .make_tx_view::<REV, ACQUIRING>(slice, &self.udp_addresses, 0);
        match udp.take(d) {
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
        let mut udp = self.udp.make_full_view::<REV>(slice, &self.udp_addresses);
        let answer = udp.arrive(now, below);
        self.udp_too_big = udp.learned();
        match answer {
            Arrival::Up(FromUdp::Icmp { handle, e, .. }) => {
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
    fn arrive_udp_fwd<'x, const ACQUIRING: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        self.arrive_udp::<false, ACQUIRING>(now, below)
    }

    #[cold]
    #[inline(never)]
    fn arrive_udp_rev<'x, const ACQUIRING: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Option<fictionet_layer_ip::Refusal<'x>> {
        self.arrive_udp::<true, ACQUIRING>(now, below)
    }

    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive_upper<'x, const ACQUIRING: bool>(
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
            return match Takes::arrive(&mut self.tcp.host, now, below) {
                Arrival::Refused(why) => Some(PairRefusal::Refused(why)),
                Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
            if udp_reverse(&self.bounds) {
                return self.arrive_udp_rev::<ACQUIRING>(now, below);
            }
            return self.arrive_udp_fwd::<ACQUIRING>(now, below);
        }
        Some(PairRefusal::Neither(below))
    }
}

/// A socket set's ingress path without IPv4 address acquisition.
struct DirectSockets<'s, 'a> {
    sockets: &'s mut SocketSet<'a>,
    udp_tx_empty: bool,
}

impl Upper for DirectSockets<'_, '_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive<'a>(
        &mut self,
        now: u64,
        above: fictionet_layer_ip::Above<'a>,
    ) -> Option<fictionet_layer_ip::Refusal<'a>> {
        self.sockets.arrive_upper::<false>(now, above)
    }

    fn too_big_taken(&mut self) -> Option<TooBig> {
        self.sockets.too_big_taken()
    }

    fn unblocked(&mut self) {
        self.sockets.unblocked_cold();
    }

    fn failed_v6(&mut self, now: u64, hop: u64) {
        self.sockets.report_failed_v6(now, hop);
    }

    #[allow(clippy::inline_always, reason = "two compares when nothing is owed")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) {
        self.udp_tx_empty = self.sockets.pull_transports(now, self.udp_tx_empty);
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
        match self.tcp.host.learned() {
            Some(t) => Some(t),
            None => self.udp_too_big.take(),
        }
    }

    fn unblocked(&mut self) {
        self.unblocked_cold();
    }

    fn failed_v6(&mut self, now: u64, hop: u64) {
        self.report_failed_v6(now, hop);
    }

    #[allow(clippy::inline_always, reason = "two compares when nothing is owed")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) {
        let _ = self.pull_transports(now, false);
    }
}

#[cfg(test)]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
mod device_tests;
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
#[cfg(all(test, feature = "std"))]
#[allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    clippy::string_slice,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    missing_docs
)]
mod join_poll_tests;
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
