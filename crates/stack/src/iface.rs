//! The interface: the stack, its clock and configuration, and the public
//! poll over a [`SocketSet`].
//!
//! The poll is the stack's join of link, IP, TCP and UDP driven to a
//! device: every frame the device received goes up, then the link's and
//! IP's own frames go out, then the transport whose turn it is sends, the
//! other when it has nothing, in the order core's
//! `Chain<Chain<Link, Ip>, Pair<Tcp, Udp>>` prepares its frames.

use fictionet_core::Cidr;
use fictionet_layer_ip::{
    ADDRESSES, Cidr4, Cidr6, LENGTH_MAX, Memory as IpMemory, NO_CIDR4, NO_CIDR6,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, MIN_DEVICE_MTU, Medium as LinkMedium, Memory as LinkMemory,
    Sources as LinkSources, station_allowed,
};
use fictionet_layer_udp::Addresses;

use crate::device::{Device, Medium};
use crate::facade::{
    aux_gen_set, clamp_micros, effective_micros, micros_to_ms, needs_config_sync, poll_at_micros,
    poll_delay_micros,
};
use crate::sockets::{
    BindError, ListenEndpoint, SocketSet, TcpMemory, UdpHandle, UdpMemory, UdpSockets,
};
use crate::time::{Duration, Instant};
use crate::{GivenAddrs, GivenRoute, GivenRoutes, IFACE_MAX_ADDR_COUNT, Routing, Stack};

mod context;
mod egress;
mod ingress;
mod settings;

pub(crate) use context::Context;

/// Whether a poll changed anything for your sockets. You may ignore it and look
/// at the sockets after every poll.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PollResult {
    /// No socket changed.
    None,
    /// A socket may have changed: read its status and errors again.
    SocketStateChanged,
}

/// What [`poll_ingress_single`](InterfaceOf::poll_ingress_single) did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PollIngressSingleResult {
    /// No packet had arrived. If a socket changed, the next poll that takes
    /// a packet, or else the next `poll` or `poll_egress`, says so.
    None,
    /// A packet was taken; no socket changed.
    PacketProcessed,
    /// A packet was taken and a socket may have changed.
    SocketStateChanged,
}

/// The interface's addresses and routes, as the stack takes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addressing {
    /// The IPv4 addresses, the first `n4`.
    pub v4: [Cidr4; IFACE_MAX_ADDR_COUNT],
    /// How many.
    pub n4: usize,
    /// The IPv6 addresses, the first `n6`.
    pub v6: [Cidr6; IFACE_MAX_ADDR_COUNT],
    /// How many.
    pub n6: usize,
    /// Gateways and static routes.
    pub routing: Routing,
}

impl Addressing {
    /// No address and no route.
    pub const NONE: Self = Self {
        v4: [NO_CIDR4; IFACE_MAX_ADDR_COUNT],
        n4: 0,
        v6: [NO_CIDR6; IFACE_MAX_ADDR_COUNT],
        n6: 0,
        routing: Routing::NONE,
    };
}

/// A network interface: the link and IP of one device, whose reassembly arena
/// holds `R` octets and whose ICMP message arena `MB`.
///
/// Give an interface one [`SocketSet`] for all its calls, and give that set to
/// no other interface: the proofs speak of one interface with one set. A set
/// moved to a second interface may keep the addresses of the first, and its
/// datagrams are then refused. `fictionet_net::Net` owns the two together.
pub struct InterfaceOf<LM: LinkMemory, IM: IpMemory> {
    /// The moment of the last poll.
    pub(crate) now: Instant,
    /// The addresses, the device's IP MTU and the ephemeral ports.
    pub(crate) cx: Context,
    /// The addresses changed since the stack last took them.
    pub(crate) changed: bool,
    /// Local TCP segments turned back during the current egress cycle.
    pub(crate) local_turns: u8,
    pub(crate) stack: Stack<LM, IM>,
}

impl<LM: LinkMemory, IM: IpMemory> Clone for InterfaceOf<LM, IM>
where
    Stack<LM, IM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            now: self.now,
            cx: self.cx.clone(),
            changed: self.changed,
            local_turns: self.local_turns,
            stack: self.stack.clone(),
        }
    }
}

/// What one egress step did.
#[derive(Clone, Copy)]
pub(crate) enum Went {
    /// It sent a frame.
    Sent,
    /// The unit it chose cannot go yet or ever: the turn passed.
    Retry,
    /// It had nothing to send.
    Nothing,
    /// The device took no frame.
    Full,
}

#[inline]
pub(crate) const fn poll_result_of(changed: bool) -> PollResult {
    if changed {
        PollResult::SocketStateChanged
    } else {
        PollResult::None
    }
}

#[inline]
const fn instant_to_ms(timestamp: Instant) -> u64 {
    micros_to_ms(timestamp.total_micros())
}

/// The medium, hardware address and IP MTU the stack takes for a device
/// that can do `caps`, from the hardware address `address`. None for an
/// Ethernet device without one: there IP datagrams go in Ethernet frames
/// (RFC 894).
const fn link_of(
    caps: crate::device::DeviceCapabilities,
    address: Option<[u8; 6]>,
) -> Option<(LinkMedium, [u8; 6], usize)> {
    match (caps.medium, address) {
        (Medium::Ethernet, Some(a)) => Some((
            LinkMedium::Ethernet,
            a,
            caps.max_transmission_unit
                .saturating_sub(fictionet_layer_link::HEADER),
        )),
        (Medium::Ethernet, None) => None,
        (Medium::Ip, _) => Some((LinkMedium::Ip, [0; 6], caps.max_transmission_unit)),
    }
}

/// The IP MTU an interface that sends and takes up to `packet_bytes` octets
/// uses on a device of `mtu`: at most the 65,535 octets of the longest
/// datagram (RFC 791 section 3.1).
const fn held_mtu(mtu: usize, packet_bytes: usize) -> usize {
    let most = if packet_bytes < LENGTH_MAX {
        packet_bytes
    } else {
        LENGTH_MAX
    };
    if mtu < most { mtu } else { most }
}

/// Whether [`InterfaceOf::new`] takes a device that can do `caps` at the
/// hardware address `address`: asked before there is memory for the link.
#[must_use]
pub const fn takes_device(
    caps: crate::device::DeviceCapabilities,
    address: Option<[u8; 6]>,
) -> bool {
    let Some((medium, address, mtu)) = link_of(caps, address) else {
        return false;
    };
    station_allowed(medium, address) & (mtu >= MIN_DEVICE_MTU as usize)
}

impl<LM: LinkMemory, IM: IpMemory> InterfaceOf<LM, IM> {
    /// An interface on `device` and `link_arenas`, with no addresses: on Ethernet at the
    /// hardware address `address`. `None` when the stack refuses the device:
    /// an IP MTU below 68 octets, or on Ethernet no address, an all-zero or
    /// a multicast one; and when `ip_arenas` cannot reassemble a datagram of
    /// the IP MTU it uses, the device's up to `packet_bytes`.
    #[expect(
        clippy::too_many_arguments,
        reason = "each is one thing only the caller has"
    )]
    pub fn new<D: Device + ?Sized>(
        link_arenas: LinkArenas<LM>,
        ip_arenas: fictionet_layer_ip::Arenas<IM>,
        address: Option<[u8; 6]>,
        link_sources: LinkSources,
        ports: fictionet_core::PortSource,
        ipv4_ids: fictionet_core::Ipv4IdKey,
        packet_bytes: usize,
        device: &mut D,
        now: Instant,
    ) -> Option<Self> {
        let caps = device.capabilities();
        let Some((medium, address, mtu)) = link_of(caps, address) else {
            return None;
        };
        let mtu = held_mtu(mtu, packet_bytes);
        let Some(mut stack) = Stack::<LM, IM>::new(
            link_arenas,
            ip_arenas,
            medium,
            address,
            mtu,
            link_sources,
            ipv4_ids,
            instant_to_ms(now),
        ) else {
            return None;
        };
        stack.set_loopback(caps.loopback);
        Some(Self {
            now,
            cx: Context {
                addressing: Addressing::NONE,
                device_ip_mtu: mtu as u32,
                ports: ports.into_stream(),
                given_addrs: GivenAddrs::NONE,
                given_routes: GivenRoutes::NONE,
            },
            changed: false,
            local_turns: 0,
            stack,
        })
    }

    /// The moment of the last poll, as the interface clamped it.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The addresses and routes the interface holds or takes at its next
    /// poll.
    #[must_use]
    pub const fn addressing(&self) -> &Addressing {
        &self.cx.addressing
    }

    /// Applies `addressing` now; `false`, with nothing changed, when it
    /// holds an address a host may not hold (RFC 1122 section 3.2.1.3, RFC
    /// 4291 sections 2.5 and 2.7).
    fn configure(&mut self, addressing: &Addressing) -> bool {
        let a = addressing;
        if !self.stack.configure(&a.v4, a.n4, &a.v6, a.n6, &a.routing) {
            return false;
        }
        self.cx.addressing = *addressing;
        self.changed = false;
        true
    }

    /// Replaces the addresses and routes; they apply at the next poll.
    const fn set_addressing(&mut self, addressing: &Addressing) {
        self.cx.addressing = *addressing;
        self.changed = true;
    }

    /// Replaces the addresses with `cidrs`, now, with the routes routed
    /// over them, and tells the sockets: what waited may go now. On a link
    /// with no address test an IPv6 address is the host's from this call.
    /// `false`,
    /// with nothing changed, for more than [`ADDRESSES`] of a family, all
    /// that IP and the link hold, an address a host may not hold (RFC 1122
    /// section 3.2.1.3, RFC 4291 sections 2.5 and 2.7), or an IPv6 address
    /// on a link whose MTU is under 1280, which carries no IPv6 (RFC 8200
    /// section 5; Linux's `ipv6_add_dev` refuses such a device).
    pub fn set_ip_addrs<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        cidrs: &[Cidr],
        socket_set: &mut SocketSet<TM, UM>,
    ) -> bool {
        if !self.give_ip_addrs(cidrs) {
            return false;
        }
        self.tell_ip_addrs(socket_set);
        true
    }

    /// Tells the sockets the interface's clock and its addresses, and pulls
    /// what the layers owe up: IP hears at once of an address the link does
    /// not test.
    fn tell_ip_addrs<TM: TcpMemory, UM: UdpMemory>(&mut self, socket_set: &mut SocketSet<TM, UM>) {
        let _ = self.advance_clocks(self.now, socket_set);
        self.sync_sockets(socket_set);
        let _ = self.pull_phase(socket_set);
    }

    /// The addresses of [`Self::set_ip_addrs`], before the sockets hear of
    /// them.
    fn give_ip_addrs(&mut self, cidrs: &[Cidr]) -> bool {
        let Some(addrs) = GivenAddrs::of(cidrs) else {
            return false;
        };
        let (v4, n4, v6, n6) = addrs.split();
        if (n4 > ADDRESSES) | (n6 > ADDRESSES) | ((n6 > 0) & self.stack.link.ipv6_disabled()) {
            return false;
        }
        let addressing = Addressing {
            v4,
            n4,
            v6,
            n6,
            routing: self.cx.given_routes.routing(&addrs),
        };
        // What the stack holds already is no change.
        let held = !self.changed & (addressing == self.cx.addressing);
        if !held && !self.configure(&addressing) {
            return false;
        }
        self.cx.given_addrs = addrs;
        true
    }

    /// Replaces the routes with `routes`; they apply at the next poll.
    /// `false`, with nothing changed, for more than
    /// [`IFACE_MAX_ROUTE_COUNT`](crate::IFACE_MAX_ROUTE_COUNT), or a route
    /// with an invalid gateway.
    pub fn set_routes(&mut self, routes: &[GivenRoute]) -> bool {
        let Some(list) = GivenRoutes::of(routes) else {
            return false;
        };
        self.cx.given_routes = list;
        let (v4, n4, v6, n6) = self.cx.given_addrs.split();
        let routing = list.routing(&self.cx.given_addrs);
        let addressing = Addressing {
            v4,
            n4,
            v6,
            n6,
            routing,
        };
        // What the stack holds or takes already is no change.
        if addressing != self.cx.addressing {
            self.set_addressing(&addressing);
        }
        true
    }

    /// Puts the routes set since the last poll in force now, and tells the
    /// sockets: what waited may go now.
    pub fn apply_routes<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
    ) {
        if self.changed {
            self.routes_due();
            self.sync_sockets(socket_set);
        }
    }

    /// Turns `any_ip` on or off, and tells the sockets: what waited may go
    /// now. With it on, IP takes a unicast datagram for an address it does
    /// not hold when that address's longest-prefix static route points at
    /// one of the host's own addresses, and answers from that address; UDP
    /// then leaves such a source to IP. A new interface has it off. Without
    /// a static route it takes nothing in.
    pub fn set_any_ip<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        any_ip: bool,
        socket_set: &mut SocketSet<TM, UM>,
    ) {
        self.stack.set_any_ip(any_ip);
        self.sync_sockets(socket_set);
    }

    /// The addresses the interface was given, in the order given.
    #[must_use]
    pub fn ip_addrs(&self) -> &[Cidr] {
        self.cx.given_addrs.as_slice()
    }

    /// The routes the interface was given, in the order given.
    #[must_use]
    pub fn routes(&self) -> &[GivenRoute] {
        self.cx.given_routes.as_slice()
    }

    /// Clamps time monotonically to `timestamp`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) const fn advance_time(&mut self, timestamp: Instant) -> Instant {
        if timestamp.total_micros() == self.now.total_micros() {
            return timestamp;
        }
        let clamped = clamp_micros(
            self.now.total_micros(),
            self.stack.last_now(),
            timestamp.total_micros(),
        );
        if clamped.ms_advanced {
            let _ = self.stack.advance_clock(clamped.ms);
        }
        let eff = Instant::from_micros(clamped.micros);
        self.now = eff;
        eff
    }

    /// Moves the interface's clock to `timestamp` and the socket table's with
    /// it, at the start of every poll: TCP socket calls run at the table's
    /// clock, and TCP chooses its initial sequence numbers by the microsecond.
    #[inline]
    pub(crate) const fn advance_clocks<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> Instant {
        let eff = self.advance_time(timestamp);
        socket_set.tcp.now = self.stack.last_now();
        // Before zero the milliseconds stand at zero, and so do these.
        let micros = eff.total_micros();
        let micros = if micros < 0 { 0 } else { micros as u64 };
        socket_set.tcp.host.set_micros(micros);
        eff
    }

    /// Applies the addresses and routes sockets since the last poll. Ones the
    /// stack refuses are dropped; the stack keeps what it held.
    #[cold]
    #[inline(never)]
    pub(crate) fn routes_due(&mut self) {
        self.changed = false;
        let a = self.cx.addressing;
        let _ = self.stack.configure(&a.v4, a.n4, &a.v6, a.n6, &a.routing);
    }

    /// Synchronizes the sockets and checks whether a binding acquires IPv4.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn prepare_sockets_bootstrap<TM: TcpMemory, UM: UdpMemory>(
        &self,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> bool {
        if needs_config_sync(socket_set.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(socket_set);
        }
        socket_set.refresh_ipv4_bootstrap()
    }

    /// What the layers owe up with no input, pulled as core's join is
    /// before a poll's frames (`Stack::poll_maintenance_now`); a change of
    /// IP's addresses it brought is copied to the sockets. Whether every UDP
    /// send queue is empty, with no send error waiting.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn pull_phase<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> bool {
        let changed = self.stack.poll_maintenance_now(socket_set);
        let udp_tx_empty = socket_set.udp_quiet;
        if changed && needs_config_sync(socket_set.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(socket_set);
        }
        udp_tx_empty
    }

    /// Copies the interface's configuration to the sockets when they have
    /// not taken its latest. A poll does this itself, and [`Self::bind_udp`]
    /// copies what UDP takes of it.
    fn sync_sockets<TM: TcpMemory, UM: UdpMemory>(&self, socket_set: &mut SocketSet<TM, UM>) {
        if needs_config_sync(socket_set.config_gen, self.stack.config_gen()) {
            self.sync_sockets_slow(socket_set);
        }
    }

    /// Binds the UDP socket to `local`: it takes the datagrams for that port
    /// and address, or every address of the interface. Port zero takes an
    /// ephemeral port (RFC 6056). The addresses are those the interface
    /// holds now.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket, `InvalidState` when
    /// bound, `InUse` when another socket holds the port for the address,
    /// `NotLocal` for an address the interface does not hold,
    /// `Unaddressable` when no ephemeral port is free.
    pub fn bind_udp<TM: TcpMemory, UM: UdpMemory>(
        &self,
        socket_set: &mut SocketSet<TM, UM>,
        h: UdpHandle,
        local: ListenEndpoint,
    ) -> Result<(), BindError> {
        let sources = self.stack.first_addresses();
        let addresses = self.stack.all_addresses();
        self.copy_to_udp(&mut socket_set.udp, sources, addresses);
        socket_set.udp.bind(h, local)
    }

    /// Copies the interface's sources, addresses and sizes to the UDP
    /// sockets, and checks the source of every datagram queued.
    fn copy_to_udp<UM: UdpMemory>(
        &self,
        udp: &mut UdpSockets<UM>,
        sources: (u32, u128),
        addresses: Addresses,
    ) {
        let (v4, v6) = sources;
        let (s4, s6) = self.stack.sizes();
        udp.udp.source4 = v4;
        udp.udp.source6 = v6;
        UM::set_addresses(&mut udp.udp.addresses, addresses);
        // A queued datagram that no longer fits is refused at its socket's
        // turn (`pull_once`).
        udp.udp.set_sizes(s4, s6);
        udp.udp.check_sources();
    }

    /// Copies the interface's sources, addresses, sizes and device MTU to
    /// the sockets.
    #[cold]
    #[inline(never)]
    pub(crate) fn sync_sockets_slow<TM: TcpMemory, UM: UdpMemory>(
        &self,
        socket_set: &mut SocketSet<TM, UM>,
    ) {
        let sources = self.stack.sources();
        let addresses = self.stack.addresses();
        self.copy_to_udp(&mut socket_set.udp, sources, addresses);
        socket_set.tcp.host.set_device_mtu(self.cx.device_ip_mtu);
        let acquiring = socket_set.has_ipv4_bootstrap();
        socket_set.config_gen = aux_gen_set(self.stack.config_gen(), acquiring);
        socket_set.unblocked_cold();
    }

    /// Brings the interface and `sockets` to `timestamp`: runs maintenance,
    /// drains every frame the device received, and emits every frame the
    /// layers owe.
    #[inline]
    pub fn poll<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        if self.stack.is_ip_medium() {
            self.poll_medium::<D, TM, UM, true>(timestamp, device, socket_set)
        } else {
            self.poll_medium::<D, TM, UM, false>(timestamp, device, socket_set)
        }
    }

    /// The poll body for one medium.
    #[inline(never)]
    fn poll_medium<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        let eff_ts = self.advance_clocks(timestamp, socket_set);
        if self.changed {
            self.routes_due();
        }
        if socket_set.config_gen != self.stack.config_gen() {
            if socket_set.has_ipv4_bootstrap() {
                return self.acquisition_poll(eff_ts, device, socket_set);
            }
            self.sync_sockets_slow(socket_set);
        }
        let _ = self.pull_phase(socket_set);
        let received = self.receive_frames::<D, TM, UM, IS_IP, false>(eff_ts, device, socket_set);
        // Pull again after frames for what any arrival left owed up. Only
        // socket calls enqueue UDP datagrams, so empty send queues stay empty
        // through the rest of this poll.
        let udp_tx_empty = self.pull_phase(socket_set);
        self.finish_frame_cycle::<D, TM, UM, IS_IP>(
            eff_ts,
            device,
            socket_set,
            received,
            udp_tx_empty,
        )
    }

    /// Receives before egress while an IPv4 acquisition is active.
    #[cold]
    #[inline(never)]
    fn acquisition_poll<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollResult {
        let _ = self.prepare_sockets_bootstrap(socket_set);
        let _ = self.pull_phase(socket_set);
        let active = self.prepare_sockets_bootstrap(socket_set);
        self.stack.set_acquiring4(active);
        let received = self.receive_frames::<D, TM, UM, false, true>(timestamp, device, socket_set);
        self.stack.set_acquiring4(false);
        let _ = self.pull_phase(socket_set);
        if self.stack.is_ip_medium() {
            self.finish_frame_cycle::<D, TM, UM, true>(
                timestamp, device, socket_set, received, false,
            )
        } else {
            self.finish_frame_cycle::<D, TM, UM, false>(
                timestamp, device, socket_set, received, false,
            )
        }
    }

    /// Sends everything queued and collects transport changes.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn finish_frame_cycle<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const IS_IP: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
        received: bool,
        udp_tx_empty: bool,
    ) -> PollResult {
        let changed = self.egress_loop::<D, TM, UM, IS_IP>(
            timestamp,
            device,
            socket_set,
            received,
            udp_tx_empty,
        ) | socket_set.end_egress_poll(self.stack.last_now());
        poll_result_of(changed)
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        socket_set: &SocketSet<TM, UM>,
    ) -> Option<Instant> {
        let base = effective_micros(self.stack.last_now(), timestamp.total_micros());
        let raw_ms = instant_to_ms(timestamp);
        let wake = socket_set.wake();
        let next_ms = self.stack.next_poll_ms(raw_ms, wake);
        match poll_at_micros(base, next_ms) {
            Some(at) => Some(Instant::from_micros(at)),
            None => None,
        }
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        socket_set: &SocketSet<TM, UM>,
    ) -> Option<Duration> {
        let base = effective_micros(self.stack.last_now(), timestamp.total_micros());
        match self.poll_at(timestamp, socket_set) {
            Some(at) => Some(Duration::from_micros(poll_delay_micros(
                base,
                at.total_micros(),
            ))),
            None => None,
        }
    }
}
