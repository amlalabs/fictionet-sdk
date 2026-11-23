//! The interface: smoltcp's `Interface`, `Config` and `SocketSet`.
//!
//! The stack is Fictionet's fused stack: the link and IP layers in the
//! interface, joined by core's `Chain`, and the TCP and UDP layers in the
//! socket set, side by side over one [`SocketStorage`] slice; each socket is
//! one row of its transport. [`Interface::poll`] joins the two halves for
//! the call: each frame the device received goes up through the link, IP
//! and the transport in one call, read where it lies; then each frame to
//! send is sized by one call and written, top layer first, into the
//! device's buffer by another. Callers that need bounded work per step can
//! drive [`Interface::poll_maintenance`], [`Interface::poll_ingress_single`]
//! and [`Interface::poll_egress`] directly.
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
//! - The layers count whole milliseconds.

use fictionet_core::Address;
use fictionet_core::layer::{
    Arrival, Chain, Either, Header, Holds, Layer, NoUnit, PairRefusal, Pulled, Routed, Rows,
    Sending, Takes, Turn, arrive_through,
};
use fictionet_interface_datagrams::{Datagram, IpSend, SendRefusal};
use fictionet_interface_datagrams_with_ports::{FromUdp, RecvError as UdpRecvError};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, MESSAGE_MAX, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE,
    NO_ROUTE4, NO_ROUTE6, QUEUE, ROUTES as IP_ROUTES, Route4, Route6, SLOTS, Slot,
    reassembly_bytes,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link, Medium as LinkMedium,
};
use fictionet_layer_tcp::{
    Built, CallError as TcpCallError, Conn, Memory as TcpMemory, NO_RESET, Owed as TcpOwed,
    Prepared, RESETS, Tcp, ToIp,
};
use fictionet_layer_udp::{Memory as UdpMemory, Meta, Socket as UdpRow, Udp};
use fictionet_proto_udp::datagram::{
    self as udp_datagram, Addresses as UdpAddresses, Checksum as UdpChecksum,
};

use crate::phy::{Device, Medium, RxToken, TxToken};
use crate::socket::dns::DnsRuntime;
use crate::socket::{AnySocket, Socket};
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{
    HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address, Ipv4Cidr, Ipv6Address, Ipv6Cidr,
};

/// High bit reserved on [`SocketSet::config_gen`] whenever at least one
/// auxiliary (`DHCPv4` or DNS) socket is present, so hot poll entry points
/// detect both interface config changes and auxiliary sockets in a single
/// `config_gen` comparison.
const AUX_GEN_BIT: u64 = 1 << 63;

/// The most data octets of a datagram the interface reassembles.
///
/// That is `EMTU_R` less the header: a full 1500-octet Ethernet frame's
/// datagram, and the 1500-octet IPv6 packet a node must reassemble (RFC
/// 8200 section 5); RFC 1122 section 3.3.2 asks at least 576 octets.
pub const REASSEMBLY_DATA: usize = 1504;

/// Fixed byte capacity of the IP layer's reassembly arena.
const REASSEMBLY_BYTES: usize = reassembly_bytes(REASSEMBLY_DATA);

/// Fixed byte capacity of the IP layer's queued ICMP message arena.
const MESSAGE_BYTES: usize = QUEUE * MESSAGE_MAX;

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

/// RFC 6724 section 3.1 address scope for source address selection.
const fn ipv6_scope(addr: &Ipv6Address) -> u8 {
    if addr.is_multicast() {
        return addr.octets()[1] & 0x0f;
    }
    if addr.is_loopback() || addr.is_unicast_link_local() {
        return 0x02;
    }
    if (addr.segments()[0] & 0xffc0) == 0xfec0 {
        return 0x05;
    }
    0x0e
}

/// RFC 6724 section 2.2 common prefix length bounded by `cidr.prefix_len()`.
const fn common_prefix_len6(cidr: &Ipv6Cidr, dst: &Ipv6Address) -> u32 {
    let common = (cidr.address().to_bits() ^ dst.to_bits()).leading_zeros();
    let max = cidr.prefix_len() as u32;
    if common < max { common } else { max }
}

/// Whether `src` is a better RFC 6724 source candidate than `best` for `dst`
/// (Rules 1, 2, and 8).
const fn better_ipv6_source(best: &Ipv6Cidr, cand: &Ipv6Cidr, dst: &Ipv6Address) -> bool {
    let best_addr = best.address();
    let cand_addr = cand.address();
    // Rule 1: Prefer same address.
    if cand_addr.to_bits() == dst.to_bits() && best_addr.to_bits() != dst.to_bits() {
        return true;
    }
    if best_addr.to_bits() == dst.to_bits() && cand_addr.to_bits() != dst.to_bits() {
        return false;
    }
    // Rule 2: Prefer appropriate scope.
    let s_best = ipv6_scope(&best_addr);
    let s_cand = ipv6_scope(&cand_addr);
    let s_dst = ipv6_scope(dst);
    if s_best != s_cand {
        if s_best < s_cand {
            return s_best < s_dst;
        }
        return s_cand >= s_dst;
    }
    // Rule 8: Use longest matching prefix.
    common_prefix_len6(cand, dst) > common_prefix_len6(best, dst)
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
        let mut first = None;
        for cidr in self.addrs.iter() {
            if let IpAddress::Ipv4(addr) = cidr.address() {
                if first.is_none() {
                    first = Some(addr);
                }
                if Ipv4Cidr::new(addr, cidr.prefix_len()).contains_addr(dst_addr) {
                    return Some(addr);
                }
            }
        }
        first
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
        let mut best: Option<Ipv6Cidr> = None;
        for cidr in self.addrs.iter() {
            let IpAddress::Ipv6(addr) = cidr.address() else {
                continue;
            };
            if addr.is_unspecified() || addr.is_multicast() {
                continue;
            }
            if dst_addr.is_unicast_link_local() && !addr.is_unicast_link_local() {
                // Keep non-link-local only as fallback if no link-local exists.
                if best.is_none() {
                    best = Some(Ipv6Cidr::new(addr, cidr.prefix_len()));
                }
                continue;
            }
            let cand = Ipv6Cidr::new(addr, cidr.prefix_len());
            match best {
                None => best = Some(cand),
                Some(ref current) => {
                    if (dst_addr.is_unicast_link_local()
                        && !current.address().is_unicast_link_local())
                        || better_ipv6_source(current, &cand, dst_addr)
                    {
                        best = Some(cand);
                    }
                }
            }
        }
        best.map(|c| c.address())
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

/// The IP layer's memory in an interface: fixed-size arrays for every table
/// and byte arena, requiring no heap allocation.
pub(crate) struct IpArena;

impl IpMemory for IpArena {
    type Addresses4 = [Cidr4; IP_ADDRESSES];
    type Addresses6 = [Cidr6; IP_ADDRESSES];
    type Routes4 = [Route4; IP_ROUTES];
    type Routes6 = [Route6; IP_ROUTES];
    type Slots = [Slot; SLOTS];
    type Reassembly = [u8; REASSEMBLY_BYTES];
    type Messages = [Message; QUEUE];
    type MessageBytes = [u8; MESSAGE_BYTES];
}

/// An interface's IP layer for a link of MTU `mtu`, reassembling datagrams
/// of `REASSEMBLY_DATA` data octets, owing ICMP messages of up to
/// `MESSAGE_MAX` octets, with zero heap allocation.
fn ip_layer(mtu: usize) -> Ip<IpArena> {
    let limits = IpLimits::new(MESSAGE_MAX, REASSEMBLY_DATA);
    let arenas = IpArenas {
        addresses4: [NO_CIDR4; IP_ADDRESSES],
        addresses6: [NO_CIDR6; IP_ADDRESSES],
        routes4: [NO_ROUTE4; IP_ROUTES],
        routes6: [NO_ROUTE6; IP_ROUTES],
        slots: [FREE; SLOTS],
        reassembly: [0; REASSEMBLY_BYTES],
        messages: [NO_MESSAGE; QUEUE],
        message_bytes: [0; MESSAGE_BYTES],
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
    /// Monotonic count incremented whenever interface sources/sizes change.
    config_gen: u64,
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
            config_gen: 1,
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

    /// Updates the interface's hardware address.
    ///
    /// # Panics
    ///
    /// Panics if `addr` does not match the interface's medium (for example,
    /// setting `HardwareAddress::Ip` on an Ethernet interface or an Ethernet
    /// address on an IP interface).
    pub fn set_hardware_addr(&mut self, addr: HardwareAddress) {
        match (self.lower.lower.medium, addr) {
            (LinkMedium::Ethernet, HardwareAddress::Ethernet(eth)) => {
                self.hardware = addr;
                self.lower.lower.address = eth.0;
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
        Duration::from_millis(self.lower.upper.host.config.reassembly_timeout_ms)
    }

    /// Sets the packet reassembly timeout.
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) {
        self.lower.upper.host.config.reassembly_timeout_ms = timeout.total_millis();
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
        self.sizes = (
            self.lower.upper.host.payload_max.0 as usize,
            self.lower.upper.host.payload_max.1 as usize,
        );
        let (v4, v6) = self.sources;
        let (s4, s6) = self.sizes;
        self.config_gen = ((u64::from(v4)
            ^ (s4 as u64).rotate_left(32)
            ^ (v6 as u64)
            ^ ((v6 >> 64) as u64).rotate_left(17)
            ^ (s6 as u64).rotate_left(49))
            | 1)
            & !AUX_GEN_BIT;
    }

    /// Joins an IPv4 or IPv6 multicast group (`IGMPv2` RFC 2236 / `MLDv2` RFC
    /// 3810) and queues the corresponding unsolicited membership report.
    #[cold]
    #[inline(never)]
    pub fn join_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        let host = &mut self.lower.upper.host;
        match addr.into() {
            IpAddress::Ipv4(a) => {
                let g = a.to_bits();
                if host.join_group4(g) {
                    let _ = host.emit_igmp_report(g);
                    true
                } else {
                    false
                }
            }
            IpAddress::Ipv6(a) => {
                let g = a.to_bits();
                if host.join_group6(g) {
                    let _ = host.emit_mld_report(g, true);
                    true
                } else {
                    false
                }
            }
        }
    }

    /// Leaves a dynamically joined IPv4 or IPv6 multicast group (`IGMPv2`
    /// Leave / `MLDv2` `CHANGE_TO_INCLUDE_MODE` Report).
    #[cold]
    #[inline(never)]
    pub fn leave_multicast_group(&mut self, addr: impl Into<IpAddress>) -> bool {
        let host = &mut self.lower.upper.host;
        match addr.into() {
            IpAddress::Ipv4(a) => {
                let g = a.to_bits();
                if host.leave_group4(g) {
                    let _ = host.emit_igmp_leave(g);
                    true
                } else {
                    false
                }
            }
            IpAddress::Ipv6(a) => {
                let g = a.to_bits();
                if host.leave_group6(g) {
                    let _ = host.emit_mld_report(g, false);
                    true
                } else {
                    false
                }
            }
        }
    }

    /// Whether `addr` is in this interface's dynamic multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_multicast_group(&self, addr: impl Into<IpAddress>) -> bool {
        let host = &self.lower.upper.host;
        match addr.into() {
            IpAddress::Ipv4(a) => host.has_group4(a.to_bits()),
            IpAddress::Ipv6(a) => host.has_group6(a.to_bits()),
        }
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

    /// Synchronizes interface-owned parameters into `sockets` before driving
    /// ingress or egress (auxiliary path, masking out [`AUX_GEN_BIT`]).
    #[inline]
    const fn prepare_sockets_aux(&self, sockets: &mut SocketSet<'_>) {
        if (sockets.config_gen & !AUX_GEN_BIT) != self.config_gen {
            self.sync_sockets_slow(sockets);
        }
    }

    #[cold]
    #[inline(never)]
    const fn sync_sockets_slow(&self, sockets: &mut SocketSet<'_>) {
        let (v4, v6) = self.sources;
        let (s4, s6) = self.sizes;
        sockets.udp.source4 = v4;
        sockets.udp.source6 = v6;
        sockets.udp.size4_max = s4;
        sockets.udp.size6_max = s6;
        if !sockets.seeded {
            sockets.tcp.key = self.inner.tcp_key;
            sockets.seeded = true;
        }
        sockets.config_gen = self.config_gen | (sockets.config_gen & AUX_GEN_BIT);
    }

    /// Runs bounded interface maintenance at `timestamp`: applies pending
    /// route updates, expires timed-out IP reassembly slots, and syncs any
    /// link-layer IPv6 address or router changes.
    pub fn poll_maintenance(&mut self, timestamp: Instant) {
        self.inner.now = timestamp;
        if self.inner.routes.changed {
            self.configure();
        }
        let now = self.inner.now_ms();
        if self.lower.upper.reasm.wake() <= now {
            self.lower.upper.expire(now);
        }
        let _ = self.sync6();
    }

    /// Delivers a held link-layer frame (out of line so the common direct RX
    /// path stays small and inlined inside `Interface::poll`).
    #[cold]
    #[inline(never)]
    fn deliver_held<U>(lower: &mut Lower, upper: &mut U, now: u64)
    where
        U: for<'x> Takes<
                'x,
                Below = fictionet_layer_ip::Above<'x>,
                Refusal = fictionet_layer_ip::Refusal<'x>,
            >,
    {
        let link = &mut lower.lower;
        let ip = &mut lower.upper;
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

    /// Delivers one received frame up through link, IP, and `upper` in a
    /// right-associated pass so LLVM fuses the layers without `Pending` spills.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll and socket_ingress keeps RX fused across link, IP, and transports"
    )]
    #[inline(always)]
    fn deliver_frame<U>(lower: &mut Lower, upper: &mut U, now: u64, frame: &[u8])
    where
        U: for<'x> Takes<
                'x,
                Below = fictionet_layer_ip::Above<'x>,
                Refusal = fictionet_layer_ip::Refusal<'x>,
            >,
    {
        let link = &mut lower.lower;
        let ip = &mut lower.upper;
        match link.arrive(now, Wire { bytes: frame }) {
            Arrival::Up(packet) => {
                if let Arrival::Refused(why) = arrive_through(ip, upper, now, packet) {
                    link.refused(now, why);
                }
            }
            Arrival::Held => Self::deliver_held(lower, upper, now),
            Arrival::Refused(_) | Arrival::Done => {}
        }
    }

    /// Processes at most one incoming packet from `device` into `sockets`
    /// without running maintenance again (fast path when no auxiliary sockets
    /// are registered).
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
        let now = self.inner.now_ms();
        sockets.clear_tcp_changed();
        let udp_before = sockets.udp_rx_total();
        sockets.arrived_changed = false;
        let lower = &mut self.lower;
        let mut direct = DirectSockets(sockets);
        rx.consume(|frame| {
            Self::deliver_frame(lower, &mut direct, now, frame);
        });
        let _ = self.sync6();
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
        let now = self.inner.now_ms();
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
                let medium = match self.lower.lower.medium {
                    LinkMedium::Ethernet => Medium::Ethernet,
                    LinkMedium::Ip => Medium::Ip,
                };
                let hardware = self.hardware;
                let seed = self.inner.draw;
                let lower = &mut self.lower;
                rx.consume(|frame| {
                    if sockets.try_process_dhcp_frame(medium, frame, timestamp, hardware, seed) {
                        sockets.arrived_changed = true;
                    } else {
                        Self::deliver_frame(lower, sockets, now, frame);
                    }
                });
            }
        } else {
            let lower = &mut self.lower;
            rx.consume(|frame| {
                Self::deliver_frame(lower, sockets, now, frame);
            });
        }
        let _ = self.sync6();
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
    ///
    /// Performs bounded work per call, matching smoltcp 0.14's
    /// `poll_ingress_single`.
    pub fn poll_ingress_single<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollIngressSingleResult {
        self.poll_maintenance(timestamp);
        if sockets.config_gen != self.config_gen {
            if sockets.has_aux() {
                return self.poll_ingress_single_with_aux(device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        self.socket_ingress_direct(timestamp, device, sockets)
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
            let link_hdr = match link.header(&unit.requested) {
                Sending::Now(hdr) => hdr,
                Sending::Later => {
                    link.want(now, &unit.requested);
                    sent |= Self::drain_link(link, timestamp, now, device);
                    break;
                }
                Sending::Never(why) => {
                    ip.unsent(now, why);
                    continue;
                }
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

    /// Emits queued outbound UDP datagrams in a dedicated right-associated
    /// loop so UDP TX stays fused without bloating TCP's `Interface::poll`.
    #[allow(
        clippy::too_many_lines,
        reason = "dedicated right-associated UDP TX loop stays fused across UDP, IP, and link"
    )]
    #[inline(never)]
    fn drain_udp_tx<D: Device + ?Sized>(
        &mut self,
        timestamp: Instant,
        now: u64,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        start_at: usize,
    ) -> bool {
        let link = &mut self.lower.lower;
        let ip = &mut self.lower.upper;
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
        };
        let mut sent = false;
        while let Some(unit) = udp.prepare(now) {
            let ip_hdr = match ip.header(&unit.requested) {
                Sending::Now(hdr) => hdr,
                Sending::Later => {
                    ip.want(now, &unit.requested);
                    break;
                }
                Sending::Never(why) => {
                    udp.unsent(now, why);
                    while !matches!(udp.pull(now), Pulled::Nothing) {}
                    sent = true;
                    continue;
                }
            };
            if matches!(link.medium, LinkMedium::Ip) {
                let Some(tx) = device.transmit(timestamp) else {
                    break;
                };
                let hdr_len = ip_hdr.len;
                let total = hdr_len + unit.len;
                tx.consume(total, |buf| {
                    udp.emit(now, &mut buf[hdr_len..total]);
                    ip.wrap(now, &unit.requested, &mut buf[..total]);
                });
            } else {
                if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
                    udp.unsent(now, SendRefusal::TooLarge);
                    while !matches!(udp.pull(now), Pulled::Nothing) {}
                    sent = true;
                    continue;
                }
                let Some(mac) = link.destination(&ip_hdr.requested.next_hop) else {
                    if matches!(ip_hdr.requested.next_hop, Address::V4(_))
                        & (link.addresses_len == 0)
                    {
                        udp.unsent(now, SendRefusal::LocalNetwork);
                        while !matches!(udp.pull(now), Pulled::Nothing) {}
                        sent = true;
                        continue;
                    }
                    link.want(now, &ip_hdr.requested);
                    if link.owed_len > 0 {
                        if Self::drain_link(link, timestamp, now, device) {
                            sent = true;
                        }
                        if link.owed_len > 0 {
                            break;
                        }
                        continue;
                    }
                    break;
                };
                let Some(tx) = device.transmit(timestamp) else {
                    break;
                };
                let link_len = fictionet_layer_link::HEADER;
                let hdr_len = link_len + ip_hdr.len;
                let total = hdr_len + unit.len;
                let min_frame = fictionet_layer_link::MIN_FRAME;
                let frame_len = if total < min_frame { min_frame } else { total };
                tx.consume(frame_len, |buf| {
                    udp.emit(now, &mut buf[hdr_len..total]);
                    ip.wrap(now, &unit.requested, &mut buf[link_len..total]);
                    link.wrap_resolved(now, &ip_hdr.requested, mac, &mut buf[..total]);
                    if total < frame_len {
                        buf[total..].fill(0);
                    }
                });
            }
            sent = true;
        }
        sockets.udp.turn = udp.turn;
        sockets.udp.send_error = udp.send_error;
        sockets.udp.send_error_at = udp.send_error_at;
        sent
    }

    /// Right-associated TX loop shared by `poll_egress` and `poll`: avoids
    /// `Pending` spills and resolves Ethernet MACs once per frame.
    #[allow(
        clippy::inline_always,
        clippy::too_many_lines,
        reason = "right-associated TX loop stays in one body so LLVM fuses layers without Pending spills"
    )]
    #[inline(always)]
    fn egress_loop<D: Device + ?Sized, const AUX: bool>(
        &mut self,
        timestamp: Instant,
        now: u64,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
        already_changed: bool,
    ) -> bool {
        let mut changed = already_changed;
        loop {
            if sockets.udp.send_error.is_some() {
                sockets.drain_udp_send_errors(now);
                changed = true;
            }
            let link = &mut self.lower.lower;
            let ip = &mut self.lower.upper;
            if !matches!(link.medium, LinkMedium::Ip) {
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
            if (sockets.tcp_count > 0) | (sockets.tcp.owed_len > 0) {
                let tcp = &mut sockets.tcp;
                while let Some(unit) = tcp.prepare(now) {
                    let ip_hdr = match ip.header(&unit.requested) {
                        Sending::Now(hdr) => hdr,
                        Sending::Later => {
                            ip.want(now, &unit.requested);
                            break;
                        }
                        Sending::Never(why) => {
                            tcp.unsent(now, why);
                            changed = true;
                            continue;
                        }
                    };
                    if matches!(link.medium, LinkMedium::Ip) {
                        let Some(tx) = device.transmit(timestamp) else {
                            break;
                        };
                        let hdr_len = ip_hdr.len;
                        let total = hdr_len + unit.len;
                        tx.consume(total, |buf| {
                            tcp.emit(now, &mut buf[hdr_len..total]);
                            ip.wrap(now, &unit.requested, &mut buf[..total]);
                        });
                    } else {
                        if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
                            tcp.unsent(now, SendRefusal::TooLarge);
                            changed = true;
                            continue;
                        }
                        let Some(mac) = link.destination(&ip_hdr.requested.next_hop) else {
                            if matches!(ip_hdr.requested.next_hop, Address::V4(_))
                                & (link.addresses_len == 0)
                            {
                                tcp.unsent(now, SendRefusal::LocalNetwork);
                                changed = true;
                                continue;
                            }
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
                        let Some(tx) = device.transmit(timestamp) else {
                            break;
                        };
                        let link_len = fictionet_layer_link::HEADER;
                        let hdr_len = link_len + ip_hdr.len;
                        let total = hdr_len + unit.len;
                        let min_frame = fictionet_layer_link::MIN_FRAME;
                        let frame_len = if total < min_frame { min_frame } else { total };
                        tx.consume(frame_len, |buf| {
                            tcp.emit(now, &mut buf[hdr_len..total]);
                            ip.wrap(now, &unit.requested, &mut buf[link_len..total]);
                            match ip_hdr.requested.next_hop {
                                Address::V4(_) => {
                                    buf[0..6].copy_from_slice(&mac);
                                    buf[6..12].copy_from_slice(&link.address);
                                    buf[12..14].copy_from_slice(&[0x08, 0x00]);
                                }
                                Address::V6(_) => {
                                    link.wrap_resolved(
                                        now,
                                        &ip_hdr.requested,
                                        mac,
                                        &mut buf[..total],
                                    );
                                }
                            }
                            if total < frame_len {
                                buf[total..].fill(0);
                            }
                        });
                    }
                    changed = true;
                }
            }
            if sockets.udp_count > 0 {
                let udp_at = sockets.first_udp_tx();
                if udp_at != usize::MAX
                    && self.drain_udp_tx(timestamp, now, device, sockets, udp_at)
                {
                    changed = true;
                }
            }
            if AUX && sockets.has_aux() {
                changed |= self.egress_aux(timestamp, now, device, sockets);
            }
            // An address the link found unique, or a router it learned,
            // lets units wait no longer: IP takes them and the layers send
            // again.
            if !self.sync6() {
                break;
            }
        }
        changed
    }

    /// Out-of-line auxiliary egress for `DHCPv4` and DNS sockets so TCP/UDP
    /// hot loops stay untouched when neither is registered.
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

    /// Drives all DNS sockets and transmits any queued outbound UDP DNS
    /// queries through IP and link without heap allocation.
    #[cold]
    #[inline(never)]
    #[allow(
        clippy::too_many_lines,
        reason = "alloc-free DNS UDP TX path mirrors drain_udp_tx over IP and link"
    )]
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
        let link = &mut self.lower.lower;
        let ip = &mut self.lower.upper;
        while let Some(&item) = runtime.tx_queue.front() {
            let udp_len = fictionet_layer_udp::HEADER + item.len;
            let local = core_address_of(item.local_ip);
            let remote = core_address_of(item.remote_ip);
            let to_ip = IpSend {
                source: local,
                destination: remote,
                protocol: fictionet_layer_udp::PROTOCOL,
                tos: 0,
                hop_limit: item.hop_limit,
                dont_fragment: false,
                options: (),
                payload: fictionet_interface_datagrams::length(udp_len),
                receiver_limit: None,
                initializing: false,
            };
            let ip_hdr = match ip.header(&to_ip) {
                Sending::Now(hdr) => hdr,
                Sending::Later => {
                    ip.want(now, &to_ip);
                    break;
                }
                Sending::Never(_) => {
                    runtime.tx_queue.pop();
                    changed = true;
                    continue;
                }
            };
            let (link_len, dst_mac, min_frame) = if matches!(link.medium, LinkMedium::Ip) {
                (0, [0u8; 6], 0)
            } else {
                if ip_hdr.requested.bytes > fictionet_layer_link::MTU {
                    runtime.tx_queue.pop();
                    changed = true;
                    continue;
                }
                let Some(mac) = link.destination(&ip_hdr.requested.next_hop) else {
                    if matches!(ip_hdr.requested.next_hop, Address::V4(_))
                        & (link.addresses_len == 0)
                    {
                        runtime.tx_queue.pop();
                        changed = true;
                        continue;
                    }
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
            let udp_addrs = match (local, remote) {
                (Address::V4(source), Address::V4(destination)) => UdpAddresses::V4 {
                    source,
                    destination,
                },
                (Address::V6(source), Address::V6(destination)) => UdpAddresses::V6 {
                    source,
                    destination,
                },
                _ => {
                    runtime.tx_queue.pop();
                    continue;
                }
            };
            let hdr_len = link_len + ip_hdr.len;
            let total = hdr_len + udp_len;
            let frame_len = if total < min_frame { min_frame } else { total };
            let payload = &item.payload[..item.len];
            tx.consume(frame_len, |buf| {
                buf[hdr_len + fictionet_layer_udp::HEADER..total].copy_from_slice(payload);
                let _ = udp_datagram::write(
                    &udp_addrs,
                    item.local_port,
                    item.remote_port,
                    UdpChecksum::Computed,
                    &mut buf[hdr_len..total],
                );
                ip.wrap(now, &to_ip, &mut buf[link_len..total]);
                if link_len > 0 {
                    link.wrap_resolved(now, &ip_hdr.requested, dst_mac, &mut buf[..total]);
                    if total < frame_len {
                        buf[total..].fill(0);
                    }
                }
            });
            runtime.tx_queue.pop();
            changed = true;
        }
        changed
    }

    /// Out-of-line `poll_egress` path when `DHCPv4` or DNS sockets are present.
    #[cold]
    #[inline(never)]
    fn poll_egress_with_aux<D: Device + ?Sized>(
        &mut self,
        now: u64,
        device: &mut D,
        sockets: &mut SocketSet<'_>,
    ) -> PollResult {
        let timestamp = self.inner.now;
        self.prepare_sockets_aux(sockets);
        let changed = self.egress_loop::<D, true>(timestamp, now, device, sockets, false)
            | sockets.finish_poll();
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
        self.inner.now = timestamp;
        if self.inner.routes.changed {
            self.configure();
        }
        let now = self.inner.now_ms();
        if sockets.config_gen != self.config_gen {
            if sockets.has_aux() {
                return self.poll_egress_with_aux(now, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let changed = self.egress_loop::<D, false>(timestamp, now, device, sockets, false)
            | sockets.finish_poll();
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
        now: u64,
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
                    let lower = &mut self.lower;
                    rx.consume(|frame| {
                        if !sockets.try_process_dhcp_frame(medium, frame, timestamp, hardware, seed)
                        {
                            Self::deliver_frame(lower, sockets, now, frame);
                        }
                    });
                    received = true;
                }
            }
        } else {
            while let Some((rx, _)) = device.receive(timestamp) {
                let lower = &mut self.lower;
                rx.consume(|frame| {
                    Self::deliver_frame(lower, sockets, now, frame);
                });
                received = true;
            }
        }
        let changed = self.egress_loop::<D, true>(timestamp, now, device, sockets, received)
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
        if sockets.config_gen != self.config_gen {
            if sockets.has_aux() {
                return self.poll_with_aux(now, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let mut received = false;
        while let Some((rx, _)) = device.receive(timestamp) {
            let lower = &mut self.lower;
            let mut direct = DirectSockets(sockets);
            rx.consume(|frame| {
                Self::deliver_frame(lower, &mut direct, now, frame);
            });
            received = true;
        }
        let changed = self.egress_loop::<D, false>(timestamp, now, device, sockets, received)
            | sockets.finish_poll();
        if changed {
            PollResult::SocketStateChanged
        } else {
            PollResult::None
        }
    }

    /// When the interface next needs a poll, `None` for never.
    pub fn poll_at(&mut self, timestamp: Instant, sockets: &SocketSet<'_>) -> Option<Instant> {
        let a = self.lower.wake();
        let b = sockets.wake();
        let at = if a < b { a } else { b };
        let mut wake = if at == u64::MAX {
            None
        } else {
            let w = Instant::from_millis(i64::try_from(at).unwrap_or(i64::MAX));
            Some(if w < timestamp { timestamp } else { w })
        };
        if sockets.has_aux() {
            wake = sockets.aux_poll_at(timestamp, wake);
        }
        wake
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
    turn: Turn,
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
            },
            udp: UdpState::new(),
            tcp_count: 0,
            udp_count: 0,
            udp_start: 0,
            udp_end: 0,
            turn: Turn::First,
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
    ///
    /// Returns `true` if a DNS socket owns the destination port (suppressing
    /// ICMP Port Unreachable).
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
                Some(Socket::Dns(s)) => s
                    .poll_at_ms()
                    .map(|ms| Instant::from_millis(i64::try_from(ms).unwrap_or(i64::MAX))),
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
        };
        let out = f(&mut udp);
        self.udp.turn = udp.turn;
        self.udp.chosen = udp.chosen;
        self.udp.send_error = udp.send_error;
        self.udp.send_error_at = udp.send_error_at;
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
        };
        f(&udp)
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
            let _ = self.pull(now);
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
}

impl Holds for SocketSet<'_> {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<Self::Answer>) {}
}

impl Layer for SocketSet<'_> {
    type Request = Either<NoUnit, NoUnit>;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    fn header(&self, _request: &Self::Request) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &Self::Request) {}

    #[allow(clippy::inline_always, reason = "keeps mixed-set egress fused")]
    #[inline(always)]
    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        if self.udp_count == 0 {
            if self.tcp_count == 0 {
                return None;
            }
            let out = self.tcp.prepare(now)?;
            self.turn = Turn::First;
            return Some(out);
        }
        if self.tcp_count == 0 {
            let out = self.with_udp(|u| u.prepare(now))?;
            self.turn = Turn::Second;
            return Some(out);
        }
        let first_go = matches!(self.turn, Turn::First);
        if first_go {
            if let Some(out) = self.tcp.prepare(now) {
                return Some(out);
            }
            if let Some(out) = self.with_udp(|u| u.prepare(now)) {
                self.turn = Turn::Second;
                return Some(out);
            }
        } else {
            if let Some(out) = self.with_udp(|u| u.prepare(now)) {
                return Some(out);
            }
            if let Some(out) = self.tcp.prepare(now) {
                self.turn = Turn::First;
                return Some(out);
            }
        }
        None
    }

    #[allow(clippy::inline_always, reason = "keeps mixed-set egress fused")]
    #[inline(always)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        match self.turn {
            Turn::First => {
                self.tcp.emit(now, out);
                self.turn = Turn::Second;
            }
            Turn::Second => {
                self.with_udp(|u| u.emit(now, out));
                self.turn = Turn::First;
            }
        }
    }

    #[inline]
    fn unsent(&mut self, now: u64, why: SendRefusal) {
        match self.turn {
            Turn::First => {
                self.tcp.unsent(now, why);
                self.turn = Turn::Second;
            }
            Turn::Second => {
                self.with_udp(|u| u.unsent(now, why));
                self.turn = Turn::First;
            }
        }
    }

    fn wrap(&mut self, _now: u64, _request: &Self::Request, _out: &mut [u8]) {}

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

impl Holds for DirectSockets<'_, '_> {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<Self::Answer>) {}
}

impl Layer for DirectSockets<'_, '_> {
    type Request = Either<NoUnit, NoUnit>;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    fn header(&self, _request: &Self::Request) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &Self::Request) {}

    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        self.0.prepare(now)
    }

    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.0.emit(now, out);
    }

    fn unsent(&mut self, now: u64, why: SendRefusal) {
        self.0.unsent(now, why);
    }

    fn wrap(&mut self, _now: u64, _request: &Self::Request, _out: &mut [u8]) {}

    fn wake(&self) -> u64 {
        self.0.wake()
    }
}

impl SocketSet<'_> {
    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive_impl<'x, const CHECK_DNS: bool>(
        &mut self,
        now: u64,
        below: fictionet_layer_ip::Above<'x>,
    ) -> Arrival<
        Either<fictionet_layer_tcp::ToUser<'x>, fictionet_layer_udp::ToUser<'x>>,
        fictionet_layer_ip::Refusal<'x>,
    > {
        let number = below.protocol();
        if number == fictionet_layer_tcp::PROTOCOL {
            let out = self.tcp.arrive(now, below);
            return match out {
                Arrival::Up(above) => Arrival::Up(Either::First(above)),
                Arrival::Held => Arrival::Held,
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        if number == fictionet_layer_udp::PROTOCOL {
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
            };
            let out = udp.arrive(now, below);
            return match out {
                Arrival::Up(FromUdp::Icmp { handle, e, .. }) => {
                    if let Some(SocketStorage {
                        socket: Some(Socket::Udp(s)),
                    }) = self.tcp.rows.storage.get_mut(udp_start + handle)
                    {
                        s.icmp_error = Some(e.message);
                        self.arrived_changed = true;
                    }
                    Arrival::Done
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
                    Arrival::Done
                }
                Arrival::Up(above) => {
                    self.arrived_changed = true;
                    Arrival::Up(Either::Second(above))
                }
                Arrival::Held => Arrival::Held,
                Arrival::Refused(why) => {
                    if CHECK_DNS && self.dns_count > 0 && self.try_arrive_dns(now, why.datagram) {
                        return Arrival::Done;
                    }
                    Arrival::Refused(PairRefusal::Refused(why))
                }
                Arrival::Done => Arrival::Done,
            };
        }
        Arrival::Refused(PairRefusal::Neither(below))
    }
}

impl<'x> Takes<'x> for DirectSockets<'_, '_> {
    type Below = fictionet_layer_ip::Above<'x>;
    type Above = Either<fictionet_layer_tcp::ToUser<'x>, fictionet_layer_udp::ToUser<'x>>;
    type Refusal = fictionet_layer_ip::Refusal<'x>;
    type UpperRefusal = Either<TcpCallError, UdpRecvError>;

    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        self.0.arrive_impl::<false>(now, below)
    }

    fn refused(&mut self, _now: u64, _why: Self::UpperRefusal) {}

    fn held(&'x self) -> Option<Self::Above> {
        None
    }

    fn held_refused(&self, _why: Self::UpperRefusal) {}

    #[allow(clippy::inline_always, reason = "fast check on Udp send_error")]
    #[inline(always)]
    fn pull(&mut self, now: u64) -> Pulled<Self::Above> {
        self.0.pull(now)
    }
}

impl<'x> Takes<'x> for SocketSet<'_> {
    type Below = fictionet_layer_ip::Above<'x>;
    type Above = Either<fictionet_layer_tcp::ToUser<'x>, fictionet_layer_udp::ToUser<'x>>;
    type Refusal = fictionet_layer_ip::Refusal<'x>;
    type UpperRefusal = Either<TcpCallError, UdpRecvError>;

    #[allow(clippy::inline_always, reason = "keeps mixed-set ingress fused")]
    #[inline(always)]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        self.arrive_impl::<true>(now, below)
    }

    fn refused(&mut self, _now: u64, _why: Self::UpperRefusal) {}

    fn held(&'x self) -> Option<Self::Above> {
        None
    }

    fn held_refused(&self, _why: Self::UpperRefusal) {}

    #[allow(clippy::inline_always, reason = "fast check on Udp send_error")]
    #[inline(always)]
    fn pull(&mut self, now: u64) -> Pulled<Self::Above> {
        if self.udp.send_error.is_none() {
            return Pulled::Nothing;
        }
        match self.with_udp(|u| u.pull(now)) {
            Pulled::Up(above) => Pulled::Up(Either::Second(above)),
            Pulled::Taken => Pulled::Taken,
            Pulled::Nothing => Pulled::Nothing,
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod harness;
#[cfg(test)]
mod nostd_tests;
#[cfg(all(test, feature = "std"))]
mod tcp_tests;
#[cfg(all(test, feature = "std"))]
mod tcp_tests2;
#[cfg(all(test, feature = "std"))]
mod tcp_tests3;
