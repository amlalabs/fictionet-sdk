//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! The stack is Fictionet's fused stack: the link and IP layers in the
//! interface, joined by core's `Chain`, and the TCP and UDP layers in the
//! socket set, side by side under core's `Pair`; each socket is one row of
//! its transport. [`Interface::poll`] joins the two halves for the call:
//! each frame the device received goes up through the link, IP and the
//! transport in one call, read where it lies; then each frame to send is
//! sized by one call and written, top layer first, into the device's
//! buffer by another.
//!
//! What differs from smoltcp:
//! - An IPv6 address on Ethernet is tested for duplicates before it is
//!   used (RFC 4862 section 5.4): IP holds only the addresses the link
//!   found unique, and the link's Router Advertisements give the default
//!   router when no IPv6 route is set.
//! - Frames shorter than Ethernet's minimum are padded to 60 octets (RFC
//!   894).
//! - Fragments are dropped: reassembly is not yet in the IP layer.
//! - The layers count whole milliseconds.

use fictionet_core::layer::{
    Chain, Layer, Pair, Pending, Rows, arrive_through, emit_through, prepare_through,
};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_layer_ip::{Cidr4, Cidr6, Config as IpConfig, Ip};
use fictionet_layer_link::{Link, Medium as LinkMedium};
use fictionet_layer_tcp::{Conn, Tcp, ToIp};
use fictionet_layer_udp::{Meta, Socket as UdpRow, Udp};

use crate::phy::{Device, Medium, RxToken, TxToken};
use crate::socket::{AnySocket, Socket, tcp, udp};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The most addresses an interface holds, as smoltcp's default.
pub const IFACE_MAX_ADDR_COUNT: usize = 5;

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
    /// The state of the initial sequence numbers of active opens.
    iss: u64,
}

impl Context {
    /// The time of the last poll.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The time of the last poll in milliseconds.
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
                (IpAddress::Ipv4(_), IpAddress::Ipv4(_)) | (IpAddress::Ipv6(_), IpAddress::Ipv6(_))
            )
        };
        self.addrs
            .iter()
            .filter(same)
            .find(|c| c.contains_addr(destination))
            .or_else(|| self.addrs.iter().find(same))
            .map(IpCidr::address)
    }

    /// The initial sequence number of an active open now (RFC 9293
    /// section 3.4.1): the 4-microsecond clock, offset by a value drawn
    /// from the interface's seed.
    pub(crate) const fn next_iss(&mut self) -> u32 {
        // xorshift64*: a new offset for each open.
        let mut x = self.iss;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.iss = x;
        let offset = (x.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as u32;
        offset.wrapping_add((self.now_ms() as u32).wrapping_mul(250))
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

/// The interface's half of the stack: IP over the link.
type Lower = Chain<Link, Ip>;

/// A network interface.
pub struct Interface {
    inner: Context,
    hardware: HardwareAddress,
    lower: Lower,
    /// What the last `prepare` chose between the two halves.
    pending: Pending<ToIp>,
    /// The first address of each family.
    sources: (u32, u128),
    /// The link's count of address and router changes IP last took.
    generation: u64,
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
        let link = Link::new(medium, address, config.random_seed);
        let ip = Ip::new(IpConfig::new(mtu));
        let mut iface = Self {
            inner: Context {
                now,
                addrs: IpAddrs::new(),
                routes: Routes::default(),
                iss: config.random_seed | 1,
            },
            hardware: config.hardware_addr,
            lower: Chain::new(link, ip),
            pending: Pending::Nothing,
            sources: (0, 0),
            generation: 0,
        };
        iface.configure();
        iface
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

    /// Gives the link and IP layers the addresses and routes: IPv4's to
    /// both, IPv6's to the link as `AddressRequest`s (each new one
    /// installed, each dropped one withdrawn), and to IP once the link
    /// reports it assigned (`configure6`).
    fn configure(&mut self) {
        let now = self.inner.now_ms();
        let config = &mut self.lower.upper.config;
        config.v4_len = 0;
        let link = &mut self.lower.lower;
        link.addresses_len = 0;
        for cidr in self.inner.addrs.iter() {
            match cidr.address() {
                IpAddress::Ipv4(a) => {
                    if config.v4_len < config.v4.len() {
                        config.v4[config.v4_len] = Cidr4 {
                            address: a.to_bits(),
                            prefix: cidr.prefix_len(),
                        };
                        config.v4_len += 1;
                    }
                    if link.addresses_len < link.addresses.len() {
                        link.addresses[link.addresses_len] = a.to_bits();
                        link.addresses_len += 1;
                    }
                }
                IpAddress::Ipv6(a) => link.request(
                    now,
                    AddressRequest::Install {
                        address: a.to_bits(),
                        anycast: false,
                        preferred_lifetime: None,
                        valid_lifetime: None,
                    },
                ),
            }
        }
        let mut at = 0;
        while at < link.nd.own_len {
            let held = link.nd.own[at].address;
            let kept = self
                .inner
                .addrs
                .iter()
                .any(|c| matches!(c.address(), IpAddress::Ipv6(a) if a.to_bits() == held));
            if kept {
                at += 1;
            } else {
                link.request(now, AddressRequest::Withdraw(held));
            }
        }
        config.gateway4 = self.inner.routes.ipv4.map_or(0, Ipv4Address::to_bits);
        self.configure6();
        self.inner.routes.changed = false;
    }

    /// Gives IP the IPv6 addresses the link reports assigned (RFC 4862
    /// section 5.4) and the default router: the route set, else one the
    /// link learned from Router Advertisements (RFC 4861 section 6.3.6).
    fn configure6(&mut self) {
        let link = &self.lower.lower;
        let config = &mut self.lower.upper.config;
        config.v6_len = 0;
        for cidr in self.inner.addrs.iter() {
            let IpAddress::Ipv6(a) = cidr.address() else {
                continue;
            };
            let address = a.to_bits();
            if !matches!(link.report(address), Some(AddressReport::Assigned(_))) {
                continue;
            }
            if config.v6_len < config.v6.len() {
                config.v6[config.v6_len] = Cidr6 {
                    address,
                    prefix: cidr.prefix_len(),
                };
                config.v6_len += 1;
            }
        }
        config.gateway6 = match self.inner.routes.ipv6 {
            Some(router) => router.to_bits(),
            None => link.nd.default_router(),
        };
        self.generation = link.nd.generation;
        self.lower.upper.configured();
        self.sources = self.first_addresses();
    }

    /// Takes the link's new address states and routers to IP, if any
    /// changed; answers whether they did.
    fn sync6(&mut self) -> bool {
        if self.lower.lower.nd.generation == self.generation {
            return false;
        }
        self.configure6();
        true
    }

    /// The interface's first address of each family, the source of a
    /// datagram queued with none.
    const fn first_addresses(&self) -> (u32, u128) {
        let config = &self.lower.upper.config;
        let v4 = if config.v4_len > 0 {
            config.v4[0].address
        } else {
            0
        };
        let v6 = if config.v6_len > 0 {
            config.v6[0].address
        } else {
            0
        };
        (v4, v6)
    }

    /// Brings the interface and `sockets` to `timestamp`: each frame the
    /// device received goes up, and each frame the layers owe goes down.
    pub fn poll<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        self.inner.now = timestamp;
        if self.inner.routes.changed {
            self.configure();
        }
        let now = self.inner.now_ms();
        let (v4, v6) = self.sources;
        let upper = &mut sockets.transports;
        upper.second.source4 = v4;
        upper.second.source6 = v6;
        if !sockets.seeded {
            upper.first.iss = self.inner.next_iss();
            sockets.seeded = true;
        }
        let mut changed = false;
        while let Some((rx, _)) = device.receive(timestamp) {
            let lower = &mut self.lower;
            rx.consume(|frame| {
                let mut passed = None;
                let _ = arrive_through(lower, upper, &mut passed, now, &Wire, frame);
            });
            changed = true;
        }
        loop {
            while let Some(next) = prepare_through(&mut self.lower, upper, &mut self.pending, now) {
                let Some(tx) = device.transmit(timestamp) else {
                    self.pending = Pending::Nothing;
                    break;
                };
                let lower = &mut self.lower;
                let pending = &mut self.pending;
                tx.consume(next.len, |buf| {
                    emit_through(lower, upper, pending, now, buf);
                });
                changed = true;
            }
            // An address the link found unique, or a router it learned,
            // lets units wait no longer: IP takes them and the layers send
            // again.
            if !self.sync6() {
                break;
            }
        }
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        let a = self.lower.wake();
        let b = sockets.transports.wake();
        let at = if a < b { a } else { b };
        if at == u64::MAX {
            return None;
        }
        let wake = Instant::from_millis(i64::try_from(at).unwrap_or(i64::MAX));
        Some(if wake < timestamp { timestamp } else { wake })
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

/// A place for one socket in a [`SocketSet`]: smoltcp's storage, which a
/// set of this crate does not need; a set keeps its rows itself.
#[derive(Debug, Default)]
pub struct SocketStorage<'a> {
    socket: core::marker::PhantomData<Socket<'a>>,
}

impl SocketStorage<'_> {
    /// An empty place.
    pub const EMPTY: Self = Self {
        socket: core::marker::PhantomData,
    };
}

/// A socket's name in its set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct SocketHandle(usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// Where a handle's socket is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    /// The TCP row at this index.
    Tcp(usize),
    /// The UDP row at this index.
    Udp(usize),
    /// Removed.
    Gone,
}

/// The TCP layer's rows: the set's TCP sockets.
pub(crate) struct TcpRows<'a>(Vec<Option<tcp::Socket<'a>>>);

impl<'a> Rows<Conn<ManagedSlice<'a, u8>>> for TcpRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&Conn<ManagedSlice<'a, u8>>> {
        match self.0.get(at) {
            Some(Some(s)) => Some(&s.conn),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut Conn<ManagedSlice<'a, u8>>> {
        match self.0.get_mut(at) {
            Some(Some(s)) => Some(&mut s.conn),
            _ => None,
        }
    }
}

/// The UDP layer's rows: the set's UDP sockets.
pub(crate) struct UdpRows<'a>(Vec<Option<udp::Socket<'a>>>);

/// A UDP row of the set.
type UdpQueues<'a> = UdpRow<ManagedSlice<'a, Meta>, ManagedSlice<'a, u8>>;

impl<'a> Rows<UdpQueues<'a>> for UdpRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&UdpQueues<'a>> {
        match self.0.get(at) {
            Some(Some(s)) => Some(&s.row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut UdpQueues<'a>> {
        match self.0.get_mut(at) {
            Some(Some(s)) => Some(&mut s.row),
            _ => None,
        }
    }
}

/// The set's half of the stack: TCP and UDP side by side.
type Transports<'a> = Pair<
    Tcp<ManagedSlice<'a, u8>, TcpRows<'a>>,
    Udp<ManagedSlice<'a, Meta>, ManagedSlice<'a, u8>, UdpRows<'a>>,
>;

/// A set of sockets: the transports' rows.
pub struct SocketSet<'a> {
    places: Vec<Place>,
    transports: Transports<'a>,
    seeded: bool,
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SocketSet")
            .field("sockets", &self.places.len())
            .finish_non_exhaustive()
    }
}

impl<'a> SocketSet<'a> {
    /// An empty set. The storage smoltcp's set takes is not needed: the
    /// set keeps its rows itself.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        let _ = sockets.into();
        Self {
            places: Vec::new(),
            transports: Pair::new(
                Tcp::new(TcpRows(Vec::new()), 0),
                fictionet_layer_tcp::PROTOCOL,
                Udp::new(UdpRows(Vec::new())),
                fictionet_layer_udp::PROTOCOL,
            ),
            seeded: false,
        }
    }

    /// Adds `socket`; gives its handle.
    pub fn add<T: AnySocket<'a>>(&mut self, socket: T) -> SocketHandle {
        socket.add_to(self)
    }

    pub(crate) fn add_tcp(&mut self, socket: tcp::Socket<'a>) -> SocketHandle {
        let rows = &mut self.transports.first.rows.0;
        rows.push(Some(socket));
        self.places.push(Place::Tcp(rows.len() - 1));
        SocketHandle(self.places.len() - 1)
    }

    pub(crate) fn add_udp(&mut self, socket: udp::Socket<'a>) -> SocketHandle {
        let rows = &mut self.transports.second.rows.0;
        rows.push(Some(socket));
        self.places.push(Place::Udp(rows.len() - 1));
        SocketHandle(self.places.len() - 1)
    }

    pub(crate) fn tcp(&self, handle: SocketHandle) -> Option<&tcp::Socket<'a>> {
        match self.places.get(handle.0) {
            Some(Place::Tcp(at)) => self.transports.first.rows.0[*at].as_ref(),
            _ => None,
        }
    }

    pub(crate) fn tcp_mut(&mut self, handle: SocketHandle) -> Option<&mut tcp::Socket<'a>> {
        match self.places.get(handle.0) {
            Some(Place::Tcp(at)) => self.transports.first.rows.0[*at].as_mut(),
            _ => None,
        }
    }

    pub(crate) fn udp(&self, handle: SocketHandle) -> Option<&udp::Socket<'a>> {
        match self.places.get(handle.0) {
            Some(Place::Udp(at)) => self.transports.second.rows.0[*at].as_ref(),
            _ => None,
        }
    }

    pub(crate) fn udp_mut(&mut self, handle: SocketHandle) -> Option<&mut udp::Socket<'a>> {
        match self.places.get(handle.0) {
            Some(Place::Udp(at)) => self.transports.second.rows.0[*at].as_mut(),
            _ => None,
        }
    }

    /// The socket at `handle`.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket of this kind.
    #[must_use]
    pub fn get<T: AnySocket<'a>>(&self, handle: SocketHandle) -> &T {
        T::downcast(self, handle).expect("handle names a socket of this kind")
    }

    /// The socket at `handle`, to change.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket of this kind.
    pub fn get_mut<T: AnySocket<'a>>(&mut self, handle: SocketHandle) -> &mut T {
        T::downcast_mut(self, handle).expect("handle names a socket of this kind")
    }

    /// Removes the socket at `handle` and gives it back.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket.
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        let place = self.places.get(handle.0).copied().unwrap_or(Place::Gone);
        let socket = match place {
            Place::Tcp(at) => self.transports.first.rows.0[at]
                .take()
                .map(|s| Socket::Tcp(Box::new(s))),
            Place::Udp(at) => self.transports.second.rows.0[at]
                .take()
                .map(|s| Socket::Udp(Box::new(s))),
            Place::Gone => None,
        };
        self.places[handle.0] = Place::Gone;
        socket.expect("handle names a socket")
    }
}
