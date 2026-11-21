//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! [`Interface::poll`] moves packets between the device, the IP engine
//! (`fictionet_engine_ip::IpLayer`) and the sockets' engines, and runs
//! their timers:
//!
//! - each packet the device received is handed to IP; each datagram IP
//!   delivers goes, by its protocol number, to the TCP socket of its socket
//!   pair (or one listening on its port) or the UDP socket bound to its
//!   port, and IP is told the delivery is done with, or, for UDP with no
//!   socket, to send Port Unreachable;
//! - a TCP segment no socket takes is answered with a reset (RFC 9293
//!   3.10.7.1);
//! - each socket's engine is brought to the poll's time, and what it sends
//!   goes to IP;
//! - what IP sends goes to the device.
//!
//! What differs from smoltcp:
//! - IPv4 only. IPv6 addresses given to `update_ip_addrs` are kept but not
//!   used.
//! - `Medium::Ip` only: Fictionet's link engine (Ethernet and ARP) is not
//!   joined here yet, so `Interface::new` panics on an Ethernet device.
//! - The IP engine refuses loopback addresses (127.0.0.0/8) as an
//!   interface's own (RFC 1122 3.2.1.3 (g)), so an interface needs another
//!   address.
//! - Changing the addresses or routes rebuilds the IP engine.
//! - The engines count whole milliseconds.

use fictionet_core::{Down, Holds, Outgoing, Queue, SM, Source, Stream, Time, Up};
use fictionet_engine_ip::{
    Config as IpConfig, Datagram, Ip as IpEngine, List, Local4, Prefix6, Request, Set256, Tables,
};
use fictionet_engine_tcp::rules::reset_reply;
use fictionet_interface_datagrams::{
    IpSend, Options4, Passed, PortUnreachable, Up as FromIp, Upward as Transport,
};
use fictionet_interface_packets::{FromIp as ToLink, IpInput, LinkCast, ToIp};

use crate::buf::{self, Buf};
use crate::phy::{Device, Medium, RxToken, TxToken};
use crate::socket::tcp::{self, Accepts};
use crate::socket::udp::Verdict;
use crate::socket::{AnySocket, Socket};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address, Ipv6Address};

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = 5;

/// The IP engine's memory: on the heap, over the thread's buffers.
type IpMemory = fictionet_engine_ip::Heap<buf::Packets>;

/// The IP engine.
type Ip = IpEngine<IpMemory>;

/// The IP engine's memory, made with the interface: 64 rows in each queue,
/// the reassemblies, routes, paths and failed gateways, 128 fragment rows,
/// and 64 buckets of each index.
fn ip_tables() -> Tables<IpMemory> {
    IpMemory::tables(buf::Packets, 64, 128, 64)
}

/// Requests waiting for IP's room.
const TO_IP: usize = 256;

/// An interface's settings.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct Config {
    /// The seed of the interface's secrets: the key of its initial
    /// sequence numbers and IP's identification stream.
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

    /// Sets the IPv6 default gateway; gives the one it replaces. IPv6 is
    /// not used yet.
    ///
    /// # Errors
    ///
    /// Never: there is one place.
    pub const fn add_default_ipv6_route(
        &mut self,
        gateway: Ipv6Address,
    ) -> Result<Option<Ipv6Address>, RouteTableFull> {
        Ok(self.ipv6.replace(gateway))
    }

    /// Removes the IPv4 default gateway.
    pub const fn remove_default_ipv4_route(&mut self) -> Option<Ipv4Address> {
        self.changed = true;
        self.ipv4.take()
    }
}

/// What the sockets read of the interface: its time, addresses and
/// secrets. smoltcp names it `InterfaceInner`.
#[derive(Debug)]
pub struct Context {
    now: Instant,
    addrs: IpAddrs,
    routes: Routes,
    key: [u8; 32],
    mtu: usize,
}

impl Context {
    /// The time of the last poll.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    pub(crate) const fn now_ms(&self) -> u64 {
        let ms = self.now.total_millis();
        if ms < 0 { 0 } else { ms as u64 }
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

    /// The source for `destination`: an address on its network, else the
    /// first of its family.
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        let same = |c: &&IpCidr| {
            matches!(
                (c.address(), destination),
                (IpAddress::Ipv4(_), IpAddress::Ipv4(_))
            )
        };
        self.addrs
            .iter()
            .filter(same)
            .find(|c| c.contains_addr(destination))
            .or_else(|| self.addrs.iter().find(same))
            .map(IpCidr::address)
    }

    /// Whether `address` is the directed broadcast address of one of the
    /// interface's IPv4 networks (RFC 1122 3.2.1.3: { <Network-number>, -1
    /// }), which no connection may name as its remote (RFC 9293 3.9.1.1,
    /// MUST-46).
    pub(crate) fn directed_broadcast(&self, address: &IpAddress) -> bool {
        let IpAddress::Ipv4(a) = address else {
            return false;
        };
        self.addrs.iter().any(|c| match c.address() {
            IpAddress::Ipv4(own) if c.prefix_len() < 31 => {
                let host = u32::MAX >> c.prefix_len();
                let net = !host;
                (a.to_bits() & net) == (own.to_bits() & net) && (a.to_bits() & host) == host
            }
            _ => false,
        })
    }

    pub(crate) fn isn_offset(&self, local: IpEndpoint, remote: IpEndpoint) -> u32 {
        tcp::offset(&self.key, local, remote)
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

/// A network interface.
pub struct Interface {
    inner: Context,
    seed: u64,
    ip: Box<Ip>,
    to_ip: Box<Queue<Down<Outgoing<Request<IpMemory>>>, TO_IP>>,
}

impl core::fmt::Debug for Interface {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("inner", &self.inner)
            .finish_non_exhaustive()
    }
}

/// A source over the requests waiting for IP.
struct Waiting<'q>(&'q mut Queue<Down<Outgoing<Request<IpMemory>>>, TO_IP>);

/// IP takes a request when it has room for that request: it reads it here
/// first.
impl Source<Down<Outgoing<Request<IpMemory>>>> for Waiting<'_> {
    fn next(&mut self) -> Option<Down<Outgoing<Request<IpMemory>>>> {
        self.0.pop()
    }

    fn front(&self) -> Option<&Down<Outgoing<Request<IpMemory>>>> {
        self.0.front()
    }
}

/// The IP engine's settings for these addresses, gateway, MTU and seed.
fn ip_config(addrs: &IpAddrs, routes: &Routes, mtu: usize, seed: u64) -> IpConfig {
    let mut local4 = List::<Local4>::EMPTY;
    let mut first = 1u32;
    for cidr in addrs.iter() {
        if let IpAddress::Ipv4(a) = cidr.address()
            && local4.len < local4.items.len()
        {
            if local4.len == 0 {
                first = a.to_bits();
            }
            local4.items[local4.len] = Local4 {
                address: a.to_bits(),
                mask: crate::wire::mask4(cidr.prefix_len()),
            };
            local4.len += 1;
        }
    }
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = (0xfe80_u128 << 112) | u128::from(first);
    own6.len = 1;
    let mut gateways4 = List::<u32>::EMPTY;
    if let Some(g) = routes.ipv4 {
        gateways4.items[0] = g.to_bits();
        gateways4.len = 1;
    }
    let upper = Set256::EMPTY.with(6).with(17);
    let mtu4 = mtu.clamp(68, 65535) as u32;
    let mut id_seed = [0u8; 32];
    Stream::new([seed.to_le_bytes()[0] ^ 0x5a; 32]).fill(&mut id_seed);
    id_seed[..8].copy_from_slice(&seed.to_le_bytes());
    IpConfig {
        local4,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6: List::<Prefix6>::EMPTY,
        gateways4,
        gateways6: List::<u128>::EMPTY,
        upper4: upper,
        upper6: upper,
        known_option6: Set256::EMPTY,
        mtu4,
        mtu6: mtu4.max(1280),
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 60000,
        mdl_beyond_minute: 0,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 1000,
        error_burst: 100,
        probe_interval: 600_000,
        unreachable6: true,
        discover4: false,
        discover6: false,
        pmtu_age: None,
        table_key: seed,
        id_seed,
    }
}

/// A new IP engine.
fn new_ip(addrs: &IpAddrs, routes: &Routes, mtu: usize, seed: u64, now: u64) -> Box<Ip> {
    let config = ip_config(addrs, routes, mtu, seed);
    Box::new(Ip::new(config, now, ip_tables()).expect("the IP settings are valid"))
}

impl Interface {
    /// An interface on `device`, with no addresses yet.
    ///
    /// # Panics
    ///
    /// On a device whose medium is not `Medium::Ip`.
    pub fn new<D: Device + ?Sized>(config: Config, device: &mut D, now: Instant) -> Self {
        let caps = device.capabilities();
        assert!(
            caps.medium == Medium::Ip,
            "fictionet-net joins no link engine yet: the device's medium must be Medium::Ip"
        );
        buf::prefill();
        let mut key = [0u8; 32];
        Stream::new([config.random_seed.to_le_bytes()[0]; 32]).fill(&mut key);
        key[..8].copy_from_slice(&config.random_seed.to_le_bytes());
        let inner = Context {
            now,
            addrs: IpAddrs::new(),
            routes: Routes::default(),
            key,
            mtu: caps.ip_mtu(),
        };
        let ip = new_ip(
            &inner.addrs,
            &inner.routes,
            inner.mtu,
            config.random_seed,
            0,
        );
        Self {
            inner,
            seed: config.random_seed,
            ip,
            to_ip: Box::new(Queue::new()),
        }
    }

    /// What sockets read of the interface, for `connect`.
    pub const fn context(&mut self) -> &mut Context {
        &mut self.inner
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        HardwareAddress::Ip
    }

    /// The addresses.
    #[must_use]
    pub fn ip_addrs(&self) -> &[IpCidr] {
        &self.inner.addrs
    }

    /// The first IPv4 address.
    #[must_use]
    pub fn ipv4_addr(&self) -> Option<Ipv4Address> {
        self.inner.ipv4_addr()
    }

    /// Whether `addr` is one of the interface's.
    pub fn has_ip_addr<T: Into<IpAddress>>(&self, addr: T) -> bool {
        let addr = addr.into();
        self.inner.addrs.iter().any(|c| c.address() == addr)
    }

    /// The source for `destination`.
    #[must_use]
    pub fn get_source_address(&self, destination: &IpAddress) -> Option<IpAddress> {
        self.inner.get_source_address(destination)
    }

    /// Changes the addresses. The IP engine is rebuilt with them.
    pub fn update_ip_addrs<F: FnOnce(&mut IpAddrs)>(&mut self, f: F) {
        f(&mut self.inner.addrs);
        self.rebuild();
    }

    /// The routes.
    #[must_use]
    pub const fn routes(&self) -> &Routes {
        &self.inner.routes
    }

    /// The routes, to change. The IP engine is rebuilt at the next poll.
    pub const fn routes_mut(&mut self) -> &mut Routes {
        &mut self.inner.routes
    }

    fn rebuild(&mut self) {
        self.inner.routes.changed = false;
        let now = self.inner.now_ms();
        self.ip = new_ip(
            &self.inner.addrs,
            &self.inner.routes,
            self.inner.mtu,
            self.seed,
            now,
        );
        while self.to_ip.pop().is_some() {}
    }

    /// Hands the waiting requests to IP, while it has room.
    fn flush(&mut self, now: Time) {
        if !self.to_ip.is_empty() {
            let _ = SM::<Down<Outgoing<Request<IpMemory>>>>::step(
                &mut *self.ip,
                now,
                &mut Waiting(&mut self.to_ip),
            );
        }
    }

    /// Whether a request can wait for IP.
    fn room(&self) -> bool {
        self.to_ip.len() < TO_IP
    }

    /// Puts a request in line for IP and hands what waits to it.
    fn request(&mut self, now: Time, protocol: u8, request: Request<IpMemory>) {
        let _ = self.to_ip.push(Down(Outgoing::Stamped(protocol, request)));
        self.flush(now);
    }

    /// A send to IP of `bytes`, of `protocol`, from `source` to
    /// `destination`.
    fn send(
        &mut self,
        now: Time,
        (source, destination): (IpAddress, IpAddress),
        protocol: u8,
        bytes: Buf,
        (tos, hop_limit, dont_fragment, receiver_limit): (u8, Option<u8>, bool, Option<u32>),
    ) {
        let send = IpSend {
            source: source.to_engine(),
            destination: destination.to_engine(),
            protocol,
            tos,
            hop_limit,
            dont_fragment,
            options: Options4::NONE,
            payload: bytes,
            receiver_limit,
            initializing: false,
        };
        self.request(now, protocol, Request::<IpMemory>::Send(send));
    }

    /// Brings the interface to `timestamp`: what the device received goes
    /// up, what the sockets send goes down, timers run.
    pub fn poll<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        self.inner.now = timestamp;
        if self.inner.routes.changed {
            self.rebuild();
        }
        let now = Time(self.inner.now_ms());
        let source = self.inner.ipv4_addr().map(IpAddress::Ipv4);
        let mtu = self.inner.mtu;
        for item in sockets.items_mut() {
            if let Socket::Udp(s) = item {
                s.set_ip(source, mtu);
            }
        }
        let mut changed = false;
        let mut going = true;
        while going {
            going = false;
            while let Some(packet) = device
                .receive(timestamp)
                .map(|(rx, _)| rx.consume(|bytes| Buf::copy_of(bytes, 0)))
            {
                let mut one =
                    fictionet_core::endpoints::One(Some(Up(ToIp::Packet(IpInput::Ipv4 {
                        bytes: packet,
                        link: LinkCast::Unicast,
                    }))));
                let _ = SM::<Up<fictionet_engine_ip::ToIp<IpMemory>>>::step(
                    &mut *self.ip,
                    now,
                    &mut one,
                );
                self.deliver(now, sockets);
                self.transmit(timestamp, device);
                changed = true;
            }
            if self.egress(now, sockets) {
                going = true;
                changed = true;
            }
            self.deliver(now, sockets);
            self.transmit(timestamp, device);
        }
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
    }

    /// Runs the sockets' timers and hands what they send to IP. Says
    /// whether any sent.
    fn egress(&mut self, now: Time, sockets: &mut SocketSet<'_>) -> bool {
        let mut sent = false;
        for item in sockets.items_mut() {
            match item {
                Socket::Tcp(s) => {
                    s.advance(now);
                    while self.room() && s.holds_output() {
                        let Some(out) = s.dispatch() else {
                            break;
                        };
                        self.send(
                            now,
                            (out.source, out.destination),
                            6,
                            out.bytes,
                            (out.tos, Some(out.ttl), true, Some(out.receiver_limit)),
                        );
                        sent = true;
                    }
                }
                Socket::Udp(s) => {
                    while self.room() && s.holds_output() {
                        let Some(out) = s.dispatch(now) else {
                            break;
                        };
                        self.send(
                            now,
                            (out.source, out.destination),
                            17,
                            out.bytes,
                            (0, out.ttl, true, None),
                        );
                        sent = true;
                    }
                }
            }
        }
        sent
    }

    /// Hands what IP delivers to the sockets.
    fn deliver(&mut self, now: Time, sockets: &mut SocketSet<'_>) {
        self.flush(now);
        while self.room() {
            let Some(Up(output)) =
                Source::<Up<fictionet_engine_ip::Up<IpMemory>>>::next(&mut *self.ip)
            else {
                break;
            };
            match output {
                FromIp::Upward(Transport::Transport { protocol, d }) => {
                    let bytes = d.received.datagram.bytes;
                    let payload = d.packet.part(bytes.start, bytes.end);
                    let source = IpAddress::from_engine(d.received.datagram.source);
                    let destination = IpAddress::from_engine(d.received.datagram.destination);
                    let verdict = match protocol {
                        6 => {
                            let ce = d.received.datagram.tos & 3 == 3;
                            // RFC 1122 3.4: the options IP received, passed
                            // up with the segment.
                            let options = match d.received.datagram.options {
                                Passed::Ipv4(options) => options,
                                Passed::Ipv6(_) => Options4::NONE,
                            };
                            let ip = (ce, options);
                            self.tcp_input(now, sockets, (source, destination), &payload, ip);
                            Verdict::Release
                        }
                        17 => udp_input(now, sockets, &d, payload),
                        _ => Verdict::Release,
                    };
                    if let Verdict::PortUnreachable = verdict {
                        self.request(
                            now,
                            protocol,
                            Request::<IpMemory>::PortUnreachable(PortUnreachable { datagram: d }),
                        );
                    }
                }
                FromIp::PathMtu { notice, .. } => {
                    let destination = IpAddress::from_engine(notice.destination);
                    for item in sockets.items_mut() {
                        if let Socket::Tcp(s) = item
                            && s.remote_endpoint().is_some_and(|r| r.addr == destination)
                        {
                            s.path_mtu(now, notice.mtu);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// A TCP segment from IP: to its connection, else a listener, else
    /// answered with a reset.
    fn tcp_input(
        &mut self,
        now: Time,
        sockets: &mut SocketSet<'_>,
        (source, destination): (IpAddress, IpAddress),
        payload: &Buf,
        ip: (bool, Options4),
    ) {
        let (IpAddress::Ipv4(s), IpAddress::Ipv4(d)) = (source, destination) else {
            return;
        };
        let Some(segment) = crate::segment::decode(s.to_bits(), d.to_bits(), payload) else {
            return;
        };
        let local = IpEndpoint::new(destination, segment.destination_port);
        let remote = IpEndpoint::new(source, segment.source_port);
        let syn = tcp::is_syn(segment.flags);
        let mut found = None;
        for (at, place) in sockets.sockets.iter().enumerate() {
            if let Some(Socket::Tcp(socket)) = &place.inner {
                match socket.accepts(local, remote, syn) {
                    Accepts::Connection => {
                        found = Some(at);
                        break;
                    }
                    Accepts::Listener if found.is_none() => found = Some(at),
                    _ => {}
                }
            }
        }
        if let Some(at) = found
            && let Some(Socket::Tcp(socket)) = sockets.item_mut(at)
        {
            socket.input(now, local, remote, segment, ip, &self.inner.key);
            while self.room() && socket.holds_output() {
                let Some(out) = socket.dispatch() else {
                    break;
                };
                self.send(
                    now,
                    (out.source, out.destination),
                    6,
                    out.bytes,
                    (out.tos, Some(out.ttl), true, Some(out.receiver_limit)),
                );
            }
            return;
        }
        if let Some(reset) = reset_reply(&segment)
            && let Some(bytes) = crate::segment::encode(d.to_bits(), s.to_bits(), reset)
        {
            self.send(
                now,
                (destination, source),
                6,
                bytes,
                (0, Some(64), true, None),
            );
        }
    }

    /// Writes what IP sends to the device, while the device takes it.
    fn transmit<D: Device + ?Sized>(&mut self, timestamp: Instant, device: &mut D) {
        while Holds::<Down<fictionet_engine_ip::FromIp<IpMemory>>>::holds(&*self.ip) {
            // What is not a datagram (an address to install on a link, a
            // group to join) has no link here to take it.
            let sends = self.ip.sends_next();
            if !sends {
                let _ = Source::<Down<fictionet_engine_ip::FromIp<IpMemory>>>::next(&mut *self.ip);
                continue;
            }
            let Some(token) = device.transmit(timestamp) else {
                break;
            };
            let Some(Down(ToLink::Send(frame))) =
                Source::<Down<fictionet_engine_ip::FromIp<IpMemory>>>::next(&mut *self.ip)
            else {
                break;
            };
            let bytes = frame.bytes.as_ref();
            token.consume(bytes.len(), |out| out.copy_from_slice(bytes));
        }
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        if !self.to_ip.is_empty()
            || Holds::<Down<fictionet_engine_ip::FromIp<IpMemory>>>::holds(&*self.ip)
        {
            return Some(timestamp);
        }
        let mut at: Option<Instant> = None;
        for item in sockets.items() {
            let next = match item {
                Socket::Tcp(s) => s.poll_at(),
                Socket::Udp(s) => {
                    if s.holds_output() {
                        Some(timestamp)
                    } else {
                        None
                    }
                }
            };
            at = match (at, next) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, None) => a,
                (None, b) => b,
            };
        }
        at
    }

    /// How long until the interface next needs a poll, `None` for never.
    pub fn poll_delay(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Duration> {
        self.poll_at(timestamp, sockets).map(|at| {
            if at > timestamp {
                at - timestamp
            } else {
                Duration::ZERO
            }
        })
    }
}

/// A UDP datagram from IP: to the socket bound to its port; its verdict
/// for IP. With no socket, Port Unreachable (RFC 1122 4.1.3.1).
fn udp_input(
    now: Time,
    sockets: &mut SocketSet<'_>,
    d: &Datagram<IpMemory>,
    payload: Buf,
) -> Verdict {
    let r = &d.received.datagram;
    let destination = IpAddress::from_engine(r.destination);
    let bytes = payload.as_ref();
    if bytes.len() < 8 {
        return Verdict::Release;
    }
    let port = u16::from_be_bytes([bytes[2], bytes[3]]);
    for item in sockets.items_mut() {
        if let Socket::Udp(socket) = item
            && socket.accepts(destination, port)
        {
            let datagram = fictionet_engine_udp::Received {
                datagram: fictionet_engine_udp::IpDatagram {
                    source: r.source,
                    destination: r.destination,
                    specific_destination: Some(r.specific_destination.unwrap_or(r.destination)),
                    bytes: payload,
                    options: Buf::empty(),
                    tos: r.tos,
                    reply_allowed: r.reply_allowed,
                    directed_broadcast: r.directed_broadcast,
                },
                facts: fictionet_engine_udp::AddressFacts {
                    interface_addresses: (),
                    link: LinkCast::Unicast,
                    source_directed_broadcast: false,
                    from_outside: true,
                    source_anycast: false,
                },
            };
            return socket.input(now, datagram);
        }
    }
    if d.received.datagram.reply_allowed {
        Verdict::PortUnreachable
    } else {
        Verdict::Release
    }
}

/// A place for one socket in a [`SocketSet`].
#[derive(Debug, Default)]
pub struct SocketStorage<'a> {
    inner: Option<Socket<'a>>,
}

impl SocketStorage<'_> {
    /// An empty place.
    pub const EMPTY: Self = Self { inner: None };
}

/// Names a socket in a [`SocketSet`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct SocketHandle(usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// The sockets of an interface, in the caller's storage.
#[derive(Debug)]
pub struct SocketSet<'a> {
    sockets: ManagedSlice<'a, SocketStorage<'a>>,
}

impl<'a> SocketSet<'a> {
    /// A set over `sockets`: a slice of empty places, or a vector that
    /// grows as sockets are added.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        Self {
            sockets: sockets.into(),
        }
    }

    /// Adds `socket`; gives its handle.
    ///
    /// # Panics
    ///
    /// When a borrowed slice has no empty place.
    pub fn add<T: AnySocket<'a>>(&mut self, socket: T) -> SocketHandle {
        let socket = socket.upcast();
        if let Some(at) = self.sockets.iter().position(|s| s.inner.is_none()) {
            self.sockets[at].inner = Some(socket);
            return SocketHandle(at);
        }
        match &mut self.sockets {
            ManagedSlice::Owned(vec) => {
                vec.push(SocketStorage {
                    inner: Some(socket),
                });
                SocketHandle(vec.len() - 1)
            }
            ManagedSlice::Borrowed(_) => panic!("adding a socket to a full SocketSet"),
        }
    }

    /// The socket `handle` names.
    ///
    /// # Panics
    ///
    /// When it names no socket, or one of another type.
    #[must_use]
    pub fn get<T: AnySocket<'a>>(&self, handle: SocketHandle) -> &T {
        match self.sockets[handle.0].inner.as_ref() {
            Some(socket) => T::downcast(socket).expect("handle refers to a socket of a wrong type"),
            None => panic!("handle does not refer to a valid socket"),
        }
    }

    /// The socket `handle` names, to change.
    ///
    /// # Panics
    ///
    /// When it names no socket, or one of another type.
    pub fn get_mut<T: AnySocket<'a>>(&mut self, handle: SocketHandle) -> &mut T {
        match self.sockets[handle.0].inner.as_mut() {
            Some(socket) => {
                T::downcast_mut(socket).expect("handle refers to a socket of a wrong type")
            }
            None => panic!("handle does not refer to a valid socket"),
        }
    }

    /// Removes the socket `handle` names.
    ///
    /// # Panics
    ///
    /// When it names no socket.
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        self.sockets[handle.0]
            .inner
            .take()
            .expect("handle does not refer to a valid socket")
    }

    /// Every socket with its handle.
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, &Socket<'a>)> {
        self.sockets
            .iter()
            .enumerate()
            .filter_map(|(at, s)| s.inner.as_ref().map(|s| (SocketHandle(at), s)))
    }

    /// Every socket with its handle, to change.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (SocketHandle, &mut Socket<'a>)> {
        self.sockets
            .iter_mut()
            .enumerate()
            .filter_map(|(at, s)| s.inner.as_mut().map(|s| (SocketHandle(at), s)))
    }

    fn items(&self) -> impl Iterator<Item = &Socket<'a>> {
        self.sockets.iter().filter_map(|s| s.inner.as_ref())
    }

    fn items_mut(&mut self) -> impl Iterator<Item = &mut Socket<'a>> {
        self.sockets.iter_mut().filter_map(|s| s.inner.as_mut())
    }

    fn item_mut(&mut self, at: usize) -> Option<&mut Socket<'a>> {
        self.sockets.get_mut(at).and_then(|s| s.inner.as_mut())
    }
}
