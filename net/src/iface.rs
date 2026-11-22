//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! An interface holds the IP engine (`fictionet_engine_ip::Ip`). A socket
//! set holds the stack its sockets run on (`crate::stack`): TCP's host
//! with its codec and UDP under core's demux, and the socket layer above
//! them. [`Interface::poll`] reads each packet the device received into a
//! packet of the pool and hands it to IP, moves items between IP, the
//! demux, the transports and the socket layer until none moves, and writes
//! each datagram IP sends into the device's buffer. Each socket's calls go
//! to the socket layer as they are made.
//!
//! What differs from smoltcp:
//! - IPv4 only. IPv6 addresses given to `update_ip_addrs` are kept but not
//!   used.
//! - On an Ethernet device, Fictionet's link engine (RFC 894 framing, RFC
//!   826 address resolution with RFC 1122 2.3's rules, and IPv6 Neighbor
//!   Discovery and address autoconfiguration, RFC 4861 and 4862) runs under
//!   IP, so the link forms its IPv6 link-local address and solicits
//!   routers as RFC 4862 and 4861 have a host do.
//! - The IP engine refuses loopback addresses (127.0.0.0/8) as an
//!   interface's own (RFC 1122 3.2.1.3 (g)), so an interface needs another
//!   address.
//! - Changing the addresses or routes rebuilds the IP engine, and the link
//!   under it.
//! - The engines count whole milliseconds.
//! - A socket set's stack is made when an interface first polls it, from
//!   that interface's seed, and a set is polled by that interface only. A
//!   socket's `listen`, `connect` and `bind` before then are carried out
//!   at that poll.
//! - A set holds as many TCP and UDP sockets as the larger of its storage's
//!   size when it is made and 64; past that, opens are refused.

use std::cell::RefCell;
use std::rc::Rc;

use fictionet_core::{Stack, Stream, Time, Wake};
use fictionet_engine_ip::{Config as IpConfig, List, Local4, Prefix6, Set256};

use crate::lower::{Lower, Wire};
use crate::phy::{Device, Medium, RxToken};
use crate::pool::Packets;
use crate::socket::{AnySocket, Socket};
use crate::stack::{self, Addresses, Ip, IpMemory, Net};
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

    /// The addresses and MTU as the transports ask IP of them.
    pub(crate) fn addresses(&self) -> Addresses {
        let mut out = Addresses::NONE;
        out.mtu = self.mtu;
        for cidr in self.addrs.iter() {
            if let IpAddress::Ipv4(a) = cidr.address()
                && out.len < out.v4.len()
            {
                out.v4[out.len] = (a.to_bits(), crate::wire::mask4(cidr.prefix_len()));
                out.len += 1;
            }
        }
        out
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
}

thread_local! {
    /// The number the next interface made on this thread gets.
    static NEXT_ID: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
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
    /// The interface's number on this thread and the version of its
    /// addresses, up by one at each change: a socket set's stack is told the
    /// addresses again only when these are not the ones it was told last.
    addressed: (u64, u64),
    /// The hardware address: an Ethernet address on an Ethernet device.
    hardware: HardwareAddress,
    /// IP, and the link under it on an Ethernet device.
    wire: Wire,
}

impl core::fmt::Debug for Interface {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Interface")
            .field("inner", &self.inner)
            .finish_non_exhaustive()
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

/// A new IP engine: 64 rows in each queue, the reassemblies, routes, paths
/// and failed gateways, 128 fragment rows, and 64 buckets of each index.
fn new_ip(addrs: &IpAddrs, routes: &Routes, mtu: usize, seed: u64, now: u64) -> Ip {
    let config = ip_config(addrs, routes, mtu, seed);
    let tables = IpMemory::tables(Packets::thread(), 64, 128, 64);
    Ip::new(config, now, tables).expect("the IP settings are valid")
}

/// IP on these settings, over the link on `hardware` when it is an
/// Ethernet address.
fn new_wire(
    hardware: HardwareAddress,
    addrs: &IpAddrs,
    routes: &Routes,
    mtu: usize,
    seed: u64,
    now: u64,
) -> Wire {
    let ip = new_ip(addrs, routes, mtu, seed, now);
    let HardwareAddress::Ethernet(mac) = hardware else {
        return Wire::Ip(Box::new(ip));
    };
    let mut v4 = [0u32; IFACE_MAX_ADDR_COUNT];
    let mut count = 0;
    for cidr in addrs.iter() {
        if let IpAddress::Ipv4(a) = cidr.address() {
            v4[count] = a.to_bits();
            count += 1;
        }
    }
    let mut link_seed = [0u8; 32];
    Stream::new([seed.to_le_bytes()[0] ^ 0x3c; 32]).fill(&mut link_seed);
    link_seed[..8].copy_from_slice(&seed.to_le_bytes());
    let link = crate::lower::link(mac.0, &v4[..count], link_seed);
    Wire::Ethernet(Box::new(Stack::new(link, ip)))
}

impl Interface {
    /// An interface on `device`, with no addresses yet.
    ///
    /// # Panics
    ///
    /// When the hardware address is not the medium's: an Ethernet address
    /// on an Ethernet device, `HardwareAddress::Ip` on an IP device.
    pub fn new<D: Device + ?Sized>(config: Config, device: &mut D, now: Instant) -> Self {
        let caps = device.capabilities();
        match (caps.medium, config.hardware_addr) {
            (Medium::Ethernet, HardwareAddress::Ethernet(_))
            | (Medium::Ip, HardwareAddress::Ip) => {}
            _ => panic!("the hardware address does not match the device's medium"),
        }
        let inner = Context {
            now,
            addrs: IpAddrs::new(),
            routes: Routes::default(),
            mtu: caps.ip_mtu(),
        };
        let wire = new_wire(
            config.hardware_addr,
            &inner.addrs,
            &inner.routes,
            inner.mtu,
            config.random_seed,
            0,
        );
        let id = NEXT_ID.with(|next| {
            let id = next.get();
            next.set(id + 1);
            id
        });
        Self {
            inner,
            seed: config.random_seed,
            addressed: (id, 0),
            hardware: config.hardware_addr,
            wire,
        }
    }

    /// What sockets read of the interface, for `connect`.
    pub const fn context(&mut self) -> &mut Context {
        &mut self.inner
    }

    /// The hardware address.
    #[must_use]
    pub const fn hardware_addr(&self) -> HardwareAddress {
        self.hardware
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

    /// Changes the addresses. IP, and the link under it, are rebuilt with
    /// them.
    pub fn update_ip_addrs<F: FnOnce(&mut IpAddrs)>(&mut self, f: F) {
        f(&mut self.inner.addrs);
        self.rebuild();
    }

    /// The routes.
    #[must_use]
    pub const fn routes(&self) -> &Routes {
        &self.inner.routes
    }

    /// The routes, to change. IP, and the link under it, are rebuilt at the
    /// next poll.
    pub const fn routes_mut(&mut self) -> &mut Routes {
        &mut self.inner.routes
    }

    fn rebuild(&mut self) {
        self.inner.routes.changed = false;
        self.addressed.1 += 1;
        let now = self.inner.now_ms();
        self.wire = new_wire(
            self.hardware,
            &self.inner.addrs,
            &self.inner.routes,
            self.inner.mtu,
            self.seed,
            now,
        );
    }

    /// Brings the interface and `sockets` to `timestamp`: what the device
    /// received goes up, what the sockets send goes down, timers run.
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
        let shared = Rc::clone(&sockets.shared);
        let mut shared = shared.borrow_mut();
        let shared = &mut *shared;
        let sizes = shared.sizes;
        let seed = self.seed;
        let net = shared.net.get_or_insert_with(|| Net::new(sizes, seed));
        net.now = now;
        if net.addressed != Some(self.addressed) {
            net.set_addresses(self.inner.addresses());
            net.addressed = Some(self.addressed);
        }
        let mut changed = false;
        if !shared.pending.is_empty() {
            changed = true;
            core::mem::swap(&mut shared.pending, &mut shared.started);
            for handle in shared.started.drain(..) {
                if let Some(socket) = sockets.item_mut(handle.0)
                    && socket.start(net)
                {
                    shared.pending.push(handle);
                }
            }
        }
        changed |= match &mut self.wire {
            Wire::Ip(ip) => run(&mut **ip, net, timestamp, device),
            Wire::Ethernet(stack) => run(&mut **stack, net, timestamp, device),
        };
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        let shared = sockets.shared.borrow();
        let sends = match &self.wire {
            Wire::Ip(ip) => ip.sends(),
            Wire::Ethernet(stack) => stack.sends(),
        };
        if !shared.pending.is_empty() || sends {
            return Some(timestamp);
        }
        let mut at = match &self.wire {
            Wire::Ip(ip) => Wake::wake(&**ip),
            Wire::Ethernet(stack) => Wake::wake(&**stack),
        };
        if let Some(net) = &shared.net {
            if net.holds_for_ip() {
                return Some(timestamp);
            }
            at = Time::earliest(at, net.wake());
        }
        at.map(|t| {
            let wake = Instant::from_millis(i64::try_from(t.0).unwrap_or(i64::MAX));
            if wake < timestamp { timestamp } else { wake }
        })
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

/// Brings `lower` and `net` to `net.now` on `device`: the machines' due
/// work, what the device received, each packet's effects above IP and what
/// they send, then what the sockets' calls led to. Whether anything moved.
fn run<L: Lower, D: Device + ?Sized>(
    lower: &mut L,
    net: &mut Net<'_>,
    timestamp: Instant,
    device: &mut D,
) -> bool {
    let now = net.now;
    let mut changed = lower.tick(now);
    let mut received_any = false;
    let packets = Packets::thread();
    loop {
        let Some(received) = device
            .receive(timestamp)
            .map(|(rx, _)| rx.consume(|bytes| packets.copy_of(bytes)))
        else {
            break;
        };
        // A frame no slot is free for is dropped, as a full ring drops it.
        let Some(packet) = received else {
            continue;
        };
        lower.receive(now, packet);
        net.exchange(lower);
        lower.transmit(now, timestamp, device);
        received_any = true;
    }
    changed |= received_any;
    // After a received packet the exchange left nothing to move but what
    // IP had no room for until it sent.
    if !received_any || net.holds_for_ip() {
        changed |= net.exchange(lower);
        changed |= lower.transmit(now, timestamp, device);
    }
    changed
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

/// What a socket set's sockets share: the stack, once an interface has
/// polled the set, and the sockets whose calls wait for it.
pub(crate) struct Shared<'a> {
    /// The stack.
    pub(crate) net: Option<Net<'a>>,
    /// The sockets with calls that wait for the next poll.
    pub(crate) pending: Vec<SocketHandle>,
    /// The sockets a poll is carrying out the calls of.
    started: Vec<SocketHandle>,
    /// The stack's sizes.
    sizes: stack::Sizes,
}

/// A socket's way to its set's stack.
pub(crate) type Link<'a> = Rc<RefCell<Shared<'a>>>;

/// The fewest sockets of each kind a set has room for.
const SOCKETS_MIN: usize = 64;

/// The sockets of an interface, in the caller's storage, and the stack
/// they run on.
pub struct SocketSet<'a> {
    sockets: ManagedSlice<'a, SocketStorage<'a>>,
    shared: Link<'a>,
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SocketSet")
            .field("sockets", &self.sockets)
            .finish_non_exhaustive()
    }
}

impl<'a> SocketSet<'a> {
    /// A set over `sockets`: a slice of empty places, or a vector that
    /// grows as sockets are added.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        let sockets = sockets.into();
        let size = match &sockets {
            ManagedSlice::Borrowed(slice) => slice.len(),
            ManagedSlice::Owned(vec) => vec.capacity(),
        };
        let records = size.max(SOCKETS_MIN);
        let shared = Shared {
            net: None,
            pending: Vec::with_capacity(records),
            started: Vec::with_capacity(records),
            sizes: stack::Sizes { records },
        };
        Self {
            sockets,
            shared: Rc::new(RefCell::new(shared)),
        }
    }

    /// Adds `socket`; gives its handle.
    ///
    /// # Panics
    ///
    /// When a borrowed slice has no empty place.
    pub fn add<T: AnySocket<'a>>(&mut self, socket: T) -> SocketHandle {
        let mut socket = socket.upcast();
        let at = match self.sockets.iter().position(|s| s.inner.is_none()) {
            Some(at) => at,
            None => match &mut self.sockets {
                ManagedSlice::Owned(vec) => {
                    vec.push(SocketStorage { inner: None });
                    vec.len() - 1
                }
                ManagedSlice::Borrowed(_) => panic!("adding a socket to a full SocketSet"),
            },
        };
        let handle = SocketHandle(at);
        socket.attach(Rc::clone(&self.shared), handle);
        self.sockets[at].inner = Some(socket);
        handle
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

    /// Removes the socket `handle` names. What it had open on the stack is
    /// ended: a connection aborted, a binding or a UDP port closed.
    ///
    /// # Panics
    ///
    /// When it names no socket.
    pub fn remove(&mut self, handle: SocketHandle) -> Socket<'a> {
        let mut socket = self.sockets[handle.0]
            .inner
            .take()
            .expect("handle does not refer to a valid socket");
        socket.detach();
        socket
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

    fn item_mut(&mut self, at: usize) -> Option<&mut Socket<'a>> {
        self.sockets.get_mut(at).and_then(|s| s.inner.as_mut())
    }
}
