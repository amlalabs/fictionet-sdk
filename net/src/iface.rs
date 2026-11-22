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

use fictionet_core::layer::{Arrival, Chain, Holds, Layer, Pair, Rows, Takes, arrive_through};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, MESSAGE_MAX, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE,
    QUEUE, SLOTS, Slot,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link, Medium as LinkMedium,
};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Memory as TcpMemory, NO_RESET, Owed as TcpOwed,
    RESETS,
};
use fictionet_layer_tcp::{Conn, Tcp};
use fictionet_layer_udp::{
    Arenas as UdpArenas, Config as UdpConfig, Memory as UdpMemory, Meta, Socket as UdpRow, Udp,
};

use crate::phy::{Device, Medium, RxToken, TxToken};
use crate::socket::{AnySocket, Socket};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The most data octets of a datagram the interface reassembles.
///
/// That is `EMTU_R` less the header: a full 1500-octet Ethernet frame's
/// datagram, and the 1500-octet IPv6 packet a node must reassemble (RFC
/// 8200 section 5); RFC 1122 section 3.3.2 asks at least 576 octets.
pub const REASSEMBLY_DATA: usize = 1504;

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
    /// The secret key of TCP's ISNs (RFC 6528 section 3): the
    /// interface's seed.
    tcp_key: [u8; 32],
    /// The state of the random stream of ephemeral ports (RFC 6056).
    draw: u64,
}

/// The secret key of TCP's ISNs from the interface's seed: its eight
/// octets, little-endian, then zeros.
const fn key_of_seed(seed: u64) -> [u8; 32] {
    let mut key = [0; 32];
    let octets = seed.to_le_bytes();
    let mut at = 0;
    while at < 8 {
        key[at] = octets[at];
        at += 1;
    }
    key
}

impl Context {
    /// The time of the last poll.
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The time of the last poll in milliseconds.
    pub(crate) const fn now_ms(&self) -> u64 {
        let micros = self.now.total_micros();
        if micros < 0 { 0 } else { micros as u64 / 1000 }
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

    /// The next value of the interface's random stream, drawn from its
    /// seed (xorshift64*).
    const fn rand_u32(&mut self) -> u32 {
        let mut x = self.draw;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.draw = x;
        (x.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as u32
    }

    /// An ephemeral port for an active open that names none (RFC 6056
    /// section 3.3.1).
    pub(crate) const fn ephemeral_port(&mut self) -> u16 {
        let draw = self.rand_u32();
        fictionet_layer_tcp::ephemeral_port(draw)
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

/// An interface's link layer on arrays of the default sizes
/// (`fictionet_layer_link::Config::DEFAULT`).
fn link_layer(medium: LinkMedium, address: [u8; 6], seed: u64) -> Link<LinkArrays> {
    Link::new(
        &LinkConfig::DEFAULT,
        LinkArenas::arrays(),
        medium,
        address,
        seed,
    )
    .expect("the arrays are the default layout's")
}

/// The IP layer's memory in an interface: arrays of the default sizes for
/// its tables, and the reassembly octets and the ICMP messages' octets (a
/// message of up to `MESSAGE_MAX` octets each) in vectors sized once, when
/// the interface is made.
pub(crate) struct IpArena;

impl IpMemory for IpArena {
    type Addresses4 = [Cidr4; IP_ADDRESSES];
    type Addresses6 = [Cidr6; IP_ADDRESSES];
    type Slots = [Slot; SLOTS];
    type Reassembly = Vec<u8>;
    type Messages = [Message; QUEUE];
    type MessageBytes = Vec<u8>;
}

/// An interface's IP layer for a link of MTU `mtu`, reassembling datagrams
/// of `REASSEMBLY_DATA` data octets, owing ICMP messages of up to
/// `MESSAGE_MAX` octets, as before the memory was the caller's.
fn ip_layer(mtu: usize) -> Ip<IpArena> {
    let limits = IpLimits::new(MESSAGE_MAX, REASSEMBLY_DATA);
    let need = fictionet_layer_ip::layout(&limits);
    let arenas = IpArenas {
        addresses4: [NO_CIDR4; IP_ADDRESSES],
        addresses6: [NO_CIDR6; IP_ADDRESSES],
        slots: [FREE; SLOTS],
        reassembly: vec![0; need.reassembly_bytes],
        messages: [NO_MESSAGE; QUEUE],
        message_bytes: vec![0; need.messages_bytes],
    };
    Ip::new(IpConfig::new(mtu), &limits, arenas).expect("the arenas are the layout's")
}

/// The interface's half of the stack: IP over the link.
type Lower = Chain<Link<LinkArrays>, Ip<IpArena>>;

/// A network interface.
pub struct Interface {
    inner: Context,
    hardware: HardwareAddress,
    lower: Lower,
    /// The first address of each family.
    sources: (u32, u128),
    /// IP's `MMS_S` to an IPv4 and an IPv6 destination: the MTU less the
    /// header IP writes (RFC 1122 section 3.3.3).
    sizes: (usize, usize),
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
        let link = link_layer(medium, address, config.random_seed);
        let ip = ip_layer(mtu);
        let mut iface = Self {
            inner: Context {
                now,
                addrs: IpAddrs::new(),
                routes: Routes::default(),
                tcp_key: key_of_seed(config.random_seed),
                draw: config.random_seed | 1,
            },
            hardware: config.hardware_addr,
            lower: Chain::new(link, ip),
            sources: (0, 0),
            sizes: (0, 0),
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
    #[cold]
    #[inline(never)]
    fn configure(&mut self) {
        let now = self.inner.now_ms();
        let host = &mut self.lower.upper.host;
        host.v4_len = 0;
        let link = &mut self.lower.lower;
        link.addresses_len = 0;
        for cidr in self.inner.addrs.iter() {
            match cidr.address() {
                IpAddress::Ipv4(a) => {
                    let _ = host.add4(Cidr4 {
                        address: a.to_bits(),
                        prefix: cidr.prefix_len(),
                    });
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
        host.config.gateway4 = self.inner.routes.ipv4.map_or(0, Ipv4Address::to_bits);
        self.configure6();
        self.inner.routes.changed = false;
    }

    /// Gives IP the IPv6 addresses the link reports assigned (RFC 4862
    /// section 5.4) and the default router: the route set, else one the
    /// link learned from Router Advertisements (RFC 4861 section 6.3.6).
    #[cold]
    #[inline(never)]
    fn configure6(&mut self) {
        let link = &self.lower.lower;
        let host = &mut self.lower.upper.host;
        host.v6_len = 0;
        for cidr in self.inner.addrs.iter() {
            let IpAddress::Ipv6(a) = cidr.address() else {
                continue;
            };
            let address = a.to_bits();
            if !matches!(link.report(address), Some(AddressReport::Assigned(_))) {
                continue;
            }
            let _ = host.add6(Cidr6 {
                address,
                prefix: cidr.prefix_len(),
            });
        }
        host.config.gateway6 = match self.inner.routes.ipv6 {
            Some(router) => router.to_bits(),
            None => link.nd.default_router(),
        };
        self.generation = link.nd.generation;
        self.lower.upper.configured();
        self.sources = self.first_addresses();
        let mtu = self.lower.upper.host.config.mtu;
        self.sizes = (
            mtu.saturating_sub(fictionet_layer_ip::HEADER4),
            mtu.saturating_sub(fictionet_layer_ip::HEADER6),
        );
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
        let host = &self.lower.upper.host;
        let v4 = if host.v4_len > 0 {
            host.v4[0].address
        } else {
            0
        };
        let v6 = if host.v6_len > 0 {
            host.v6[0].address
        } else {
            0
        };
        (v4, v6)
    }

    /// Emits any frames owed by the link layer (ARP / Neighbor Discovery)
    /// and advances link timers when due.
    #[cold]
    #[inline(never)]
    fn drain_link<D: Device + ?Sized>(
        link: &mut Link<LinkArrays>,
        timestamp: Instant,
        now: u64,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while let Some(next) = link.prepare(now) {
            let Some(tx) = device.transmit(timestamp) else {
                break;
            };
            let len = if next.len < next.least {
                next.least
            } else {
                next.len
            };
            tx.consume(len, |buf| {
                link.emit(now, &mut buf[..next.len]);
                if next.len < len {
                    buf[next.len..].fill(0);
                }
            });
            sent = true;
        }
        sent
    }

    /// Emits any packets owed by the IP layer (ICMP echo / errors) and
    /// expires reassembly timers when due, wrapping each through `link`.
    #[cold]
    #[inline(never)]
    fn drain_ip<D: Device + ?Sized>(
        link: &mut Link<LinkArrays>,
        ip: &mut Ip<IpArena>,
        timestamp: Instant,
        now: u64,
        device: &mut D,
    ) -> bool {
        let mut sent = false;
        while let Some(unit) = ip.prepare(now) {
            let Some(link_hdr) = link.header(&unit.requested) else {
                link.want(now, &unit.requested);
                sent |= Self::drain_link(link, timestamp, now, device);
                break;
            };
            let Some(tx) = device.transmit(timestamp) else {
                break;
            };
            let total = link_hdr.len + unit.len;
            let len = if total < link_hdr.least {
                link_hdr.least
            } else {
                total
            };
            tx.consume(len, |buf| {
                ip.emit(now, &mut buf[link_hdr.len..total]);
                link.wrap(now, &unit.requested, &mut buf[..total]);
                if total < len {
                    buf[total..].fill(0);
                }
            });
            sent = true;
        }
        sent
    }

    /// Brings the interface and `sockets` to `timestamp`: each frame the
    /// device received goes up, and each frame the layers owe goes down.
    #[allow(
        clippy::too_many_lines,
        reason = "right-associated RX/TX loop stays in one body so LLVM fuses layers without Pending spills"
    )]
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
        let upper = &mut sockets.transports;
        if upper.second.rows.count() > 0 {
            let (v4, v6) = self.sources;
            let (s4, s6) = self.sizes;
            if (upper.second.source4 != v4)
                | (upper.second.size4_max != s4)
                | (upper.second.source6 != v6)
                | (upper.second.size6_max != s6)
            {
                upper.second.source4 = v4;
                upper.second.source6 = v6;
                upper.second.size4_max = s4;
                upper.second.size6_max = s6;
            }
        }
        if !sockets.seeded {
            upper.first.key = self.inner.tcp_key;
            sockets.seeded = true;
        }
        let mut changed = false;
        while let Some((rx, _)) = device.receive(timestamp) {
            let link = &mut self.lower.lower;
            let ip = &mut self.lower.upper;
            rx.consume(|frame| match link.arrive(now, Wire { bytes: frame }) {
                Arrival::Up(packet) => {
                    if let Arrival::Refused(why) = arrive_through(ip, upper, now, packet) {
                        link.refused(now, why);
                    }
                }
                Arrival::Held => {
                    let refused = match link.held() {
                        Some(packet) => match arrive_through(ip, upper, now, packet) {
                            Arrival::Refused(why) => {
                                link.held_refused(why);
                                Some(())
                            }
                            Arrival::Up(_) | Arrival::Held | Arrival::Done => None,
                        },
                        None => None,
                    };
                    link.release(now, refused);
                }
                Arrival::Refused(_) | Arrival::Done => {}
            });
            changed = true;
        }
        loop {
            let link = &mut self.lower.lower;
            let ip = &mut self.lower.upper;
            link.advance(now);
            if (link.owed_len > 0) | (now >= link.due) {
                if Self::drain_link(link, timestamp, now, device) {
                    changed = true;
                }
                if link.owed_len > 0 {
                    if !self.sync6() {
                        break;
                    }
                    continue;
                }
            }
            if (ip.host.icmp.len > 0) | (ip.reasm.wake() <= now) {
                if Self::drain_ip(link, ip, timestamp, now, device) {
                    changed = true;
                }
                if ip.host.icmp.len > 0 {
                    if !self.sync6() {
                        break;
                    }
                    continue;
                }
            }
            while let Some(unit) = upper.prepare(now) {
                let Some(ip_hdr) = ip.header(&unit.requested) else {
                    ip.want(now, &unit.requested);
                    break;
                };
                let (link_len, dst_mac, min_frame) = if matches!(link.medium, LinkMedium::Ip) {
                    (0, [0u8; 6], 0)
                } else {
                    let Some(mac) = link.destination(&ip_hdr.requested.next_hop) else {
                        link.want(now, &ip_hdr.requested);
                        if link.owed_len > 0 {
                            if Self::drain_link(link, timestamp, now, device) {
                                changed = true;
                            }
                            if link.owed_len > 0 {
                                break;
                            }
                            continue;
                        }
                        break;
                    };
                    (
                        fictionet_layer_link::HEADER,
                        mac,
                        fictionet_layer_link::MIN_FRAME,
                    )
                };
                let Some(tx) = device.transmit(timestamp) else {
                    break;
                };
                let hdr_len = link_len + ip_hdr.len;
                let total = hdr_len + unit.len;
                let frame_len = if total < min_frame { min_frame } else { total };
                tx.consume(frame_len, |buf| {
                    upper.emit(now, &mut buf[hdr_len..total]);
                    ip.wrap(now, &unit.requested, &mut buf[link_len..total]);
                    if link_len > 0 {
                        link.wrap_resolved(now, &ip_hdr.requested, dst_mac, &mut buf[..total]);
                        if total < frame_len {
                            buf[total..].fill(0);
                        }
                    }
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

/// A socket's name in its set: the place of its row, the TCP rows at even
/// numbers and the UDP rows at odd ones. A removed socket's handle names
/// the next socket of its kind added.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct SocketHandle(usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

impl SocketHandle {
    /// The handle of the TCP row at `at`.
    const fn tcp(at: usize) -> Self {
        Self(2 * at)
    }

    /// The handle of the UDP row at `at`.
    const fn udp(at: usize) -> Self {
        Self(2 * at + 1)
    }

    /// The row it names: its place, and whether that is among the UDP
    /// rows.
    const fn place(self) -> (usize, bool) {
        (self.0 / 2, self.0 % 2 == 1)
    }
}

/// The places of one transport's rows: each a socket, or empty.
type Places<'a> = Vec<Option<Socket<'a>>>;

/// The TCP layer's rows: the set's TCP sockets.
pub(crate) struct TcpRows<'a>(Places<'a>);

impl<'a> Rows<Conn<ManagedSlice<'a, u8>>> for TcpRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.0.len()
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&Conn<ManagedSlice<'a, u8>>> {
        match self.0.get(at) {
            Some(Some(Socket::Tcp(s))) => Some(&s.conn),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut Conn<ManagedSlice<'a, u8>>> {
        match self.0.get_mut(at) {
            Some(Some(Socket::Tcp(s))) => Some(&mut s.conn),
            _ => None,
        }
    }
}

/// The TCP layer's memory in a set: its rows are the set's TCP sockets,
/// each on the two buffers it was made with (smoltcp's `SocketBuffer`s);
/// the resets it owes are an array.
pub(crate) struct TcpArena<'a>(core::marker::PhantomData<&'a ()>);

impl<'a> TcpMemory for TcpArena<'a> {
    type Buffer = ManagedSlice<'a, u8>;
    type Rows = TcpRows<'a>;
    type Owed = [TcpOwed; RESETS];
}

/// The configuration of a set's TCP layer: no rows at first (a socket
/// brings its own row and buffers when added), [`RESETS`] resets owed.
const TCP: TcpConfig = TcpConfig {
    connections: 0,
    receive_bytes: 0,
    send_bytes: 0,
    resets: RESETS,
};

/// The UDP layer's rows: the set's UDP sockets.
pub(crate) struct UdpRows<'a>(Places<'a>);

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
            Some(Some(Socket::Udp(s))) => Some(&s.row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut UdpQueues<'a>> {
        match self.0.get_mut(at) {
            Some(Some(Socket::Udp(s))) => Some(&mut s.row),
            _ => None,
        }
    }
}

/// The UDP layer's memory in a set: its rows are the set's UDP sockets,
/// each on the two queues it was made with (smoltcp's `PacketBuffer`s).
pub(crate) struct UdpArena<'a>(core::marker::PhantomData<&'a ()>);

impl<'a> UdpMemory for UdpArena<'a> {
    type Meta = ManagedSlice<'a, Meta>;
    type Payload = ManagedSlice<'a, u8>;
    type Rows = UdpRows<'a>;
}

/// The configuration of a set's UDP layer: no rows at first (a socket
/// brings its own row and queues when added).
const UDP: UdpConfig = UdpConfig {
    sockets: 0,
    entries: 0,
    payload_bytes: 0,
};

/// A set's UDP layer, on its arenas: no rows yet.
fn udp_layer<'a>() -> Udp<UdpArena<'a>> {
    let arenas = UdpArenas {
        rows: UdpRows(Vec::new()),
    };
    Udp::new(&UDP, arenas).expect("no arena is needed at first")
}

/// The set's half of the stack: TCP and UDP side by side.
type Transports<'a> = Pair<Tcp<TcpArena<'a>>, Udp<UdpArena<'a>>>;

/// A set of sockets: the transports' rows.
///
/// What differs from smoltcp: a set grows as sockets are added and keeps
/// no storage of the caller's; `iter` and `iter_mut` give the sockets in
/// the order of their handles, as smoltcp's do; a socket put in the place
/// of one of the other kind through `iter_mut` is kept but not run.
pub struct SocketSet<'a> {
    transports: Transports<'a>,
    seeded: bool,
}

impl core::fmt::Debug for SocketSet<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SocketSet")
            .field("tcp", &self.transports.first.rows.0.len())
            .field("udp", &self.transports.second.rows.0.len())
            .finish_non_exhaustive()
    }
}

/// Puts `socket` in the first empty place of `places`, or a new one at the
/// end. Answers its place.
fn put<'a>(places: &mut Places<'a>, socket: Socket<'a>) -> usize {
    if let Some(at) = places.iter().position(Option::is_none) {
        places[at] = Some(socket);
        return at;
    }
    places.push(Some(socket));
    places.len() - 1
}

/// A set's TCP layer, on its arenas: no rows yet, and the places of the
/// resets it owes.
fn tcp_layer<'a>() -> Tcp<TcpArena<'a>> {
    let arenas = TcpArenas {
        rows: TcpRows(Vec::new()),
        owed: [NO_RESET; RESETS],
    };
    Tcp::new(&TCP, arenas, [0; 32]).expect("the owed arena is the layout's")
}

impl<'a> SocketSet<'a> {
    /// An empty set. The storage smoltcp's set takes is not needed: the
    /// set keeps its rows itself.
    pub fn new<S: Into<ManagedSlice<'a, SocketStorage<'a>>>>(sockets: S) -> Self {
        let _ = sockets.into();
        Self {
            transports: Pair::new(
                tcp_layer(),
                fictionet_layer_tcp::PROTOCOL,
                udp_layer(),
                fictionet_layer_udp::PROTOCOL,
            ),
            seeded: false,
        }
    }

    /// Adds `socket`; gives its handle.
    pub fn add<T: AnySocket<'a>>(&mut self, socket: T) -> SocketHandle {
        match socket.upcast() {
            s @ Socket::Tcp(_) => SocketHandle::tcp(put(&mut self.transports.first.rows.0, s)),
            s @ Socket::Udp(_) => SocketHandle::udp(put(&mut self.transports.second.rows.0, s)),
        }
    }

    /// The place `handle` names.
    fn place(&self, handle: SocketHandle) -> Option<&Socket<'a>> {
        let (at, udp) = handle.place();
        let places = if udp {
            &self.transports.second.rows.0
        } else {
            &self.transports.first.rows.0
        };
        places.get(at).and_then(Option::as_ref)
    }

    /// The place `handle` names, to change.
    fn place_mut(&mut self, handle: SocketHandle) -> &mut Option<Socket<'a>> {
        let (at, udp) = handle.place();
        let places = if udp {
            &mut self.transports.second.rows.0
        } else {
            &mut self.transports.first.rows.0
        };
        places
            .get_mut(at)
            .expect("handle does not refer to a valid socket")
    }

    /// The socket at `handle`.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    #[must_use]
    pub fn get<T: AnySocket<'a>>(&self, handle: SocketHandle) -> &T {
        let socket = self
            .place(handle)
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
            .place_mut(handle)
            .as_mut()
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
        self.place_mut(handle)
            .take()
            .expect("handle does not refer to a valid socket")
    }

    /// The sockets with their handles, in the order of the handles.
    pub fn iter(&self) -> impl Iterator<Item = (SocketHandle, &Socket<'a>)> {
        let tcp = &self.transports.first.rows.0;
        let udp = &self.transports.second.rows.0;
        let places = tcp.len().max(udp.len());
        (0..places).flat_map(move |at| {
            let t = tcp.get(at).and_then(Option::as_ref);
            let u = udp.get(at).and_then(Option::as_ref);
            [
                t.map(|s| (SocketHandle::tcp(at), s)),
                u.map(|s| (SocketHandle::udp(at), s)),
            ]
            .into_iter()
            .flatten()
        })
    }

    /// The sockets with their handles, to change, in the order of the
    /// handles.
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (SocketHandle, &mut Socket<'a>)> {
        let mut tcp = self.transports.first.rows.0.iter_mut();
        let mut udp = self.transports.second.rows.0.iter_mut();
        let places = tcp.len().max(udp.len());
        (0..places).flat_map(move |at| {
            let t = tcp.next().and_then(Option::as_mut);
            let u = udp.next().and_then(Option::as_mut);
            [
                t.map(|s| (SocketHandle::tcp(at), s)),
                u.map(|s| (SocketHandle::udp(at), s)),
            ]
            .into_iter()
            .flatten()
        })
    }
}

#[cfg(test)]
mod harness;
#[cfg(test)]
mod tcp_tests;
#[cfg(test)]
mod tcp_tests2;
#[cfg(test)]
mod tcp_tests3;
