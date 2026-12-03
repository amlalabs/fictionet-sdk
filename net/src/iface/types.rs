//! Pure smoltcp-compatible interface container types (`Config`, `IpAddrs`,
//! `Routes`, `Context`, `PollResult`, `PollIngressSingleResult`,
//! `SocketStorage`, `SocketHandle`).

use fictionet_core::{
    CookieKey, DadSource, DhcpSource, DnsSource, IcmpSource, IsnKey, NdSource, PortSource, Stream,
};
use fictionet_layer_ip::{Cidr4, Cidr6};
use fictionet_layer_link::Sources;
use fictionet_stack::facade::micros_to_ms;

use crate::socket::Socket;
use crate::time::Instant;
use crate::wire::{HardwareAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

/// The default combined IPv4 and IPv6 address capacity.
pub const IFACE_MAX_ADDR_COUNT: usize = fictionet_stack::IFACE_MAX_ADDR_COUNT;

/// An interface's settings.
///
/// Each consumer of randomness has its own entropy source, moved into it
/// alone: TCP's ISN and SYN cookie keys, TCP's ephemeral ports, Neighbor Discovery's
/// times, the `DHCPv4` client and DNS. No secret is a function of a value
/// another consumer publishes. Each host needs its own sources, kept
/// secret; a simulation stays reproducible by giving each its own seed.
#[derive(Debug)]
#[non_exhaustive]
pub struct Config {
    /// The hardware address.
    pub hardware_addr: HardwareAddress,
    /// Maximum receive length in octets, including the link header if
    /// present and excluding the Ethernet FCS. Defaults to accepting any
    /// length the protocol supports.
    pub receive_limit: usize,
    /// Lowest learned IPv4 path MTU on this interface. Values below the
    /// forwarding minimum in RFC 791 section 3.2 use that minimum.
    pub ipv4_path_mtu_floor: u16,
    /// Maximum IP fragment data octets assembled into one datagram.
    /// With allocation, the default is at least the device IP MTU less its
    /// IPv4 header. Without allocation, the inline arena provides up to
    /// [`super::REASSEMBLY_DATA`] octets.
    pub reassembly_limit: Option<usize>,
    /// The complete IP table and queue limits. When set, these replace the
    /// MTU-derived defaults including `reassembly_limit` and
    /// `icmp_queue_capacity`.
    pub ip_limits: Option<super::IpLimits>,
    /// The link address, neighbour, router, and frame queue limits.
    pub link_limits: super::LinkLimits,
    /// Maximum number of outbound ICMP messages waiting to be sent.
    pub icmp_queue_capacity: usize,
    /// Burst and refill rate for ICMP errors in each IP family.
    pub icmp_error_rate: super::IcmpErrorRate,
    /// The key of TCP's initial sequence numbers (RFC 6528).
    pub isn_key: IsnKey,
    /// The key of TCP's SYN cookies (RFC 4987 section 3.6).
    pub cookie_key: CookieKey,
    /// The source of TCP's ephemeral ports (RFC 6056).
    pub ports: PortSource,
    /// The sources of Neighbor Discovery's random times (RFC 4861) and of
    /// duplicate address detection's nonces (RFC 7527).
    pub nd: Sources,
    /// The source of the `DHCPv4` client's transaction ids and jitter
    /// (RFC 2131).
    pub dhcp: DhcpSource,
    /// The source of DNS query ids and source ports (RFC 5452 section 9.2).
    pub dns: DnsSource,
    /// The source of the random cost of each ICMP error IP sends (Linux
    /// `icmp_global_consume`). [`Config::new`] draws it; with none, each
    /// error costs one token of IP's budget, and an observer who counts
    /// the errors it draws can count the others.
    pub icmp: Option<IcmpSource>,
}

impl Config {
    /// Settings with `hardware_addr` and every source drawn separately from
    /// the operating system's randomness, so no two hosts share one by
    /// default (RFC 5452 section 9.2: "Use an unpredictable source port",
    /// "Use an unpredictable query ID"). Without `std` there is no such
    /// source: use [`Config::with_sources`].
    #[cfg(feature = "std")]
    #[must_use]
    pub fn new(hardware_addr: HardwareAddress) -> Self {
        Self {
            icmp: Some(IcmpSource::new(os_seed())),
            ..Self::with_sources(
                hardware_addr,
                IsnKey::new(os_seed()),
                CookieKey::new(os_seed()),
                PortSource::new(os_seed()),
                Sources {
                    nd: NdSource::new(os_seed()),
                    dad: DadSource::new(os_seed()),
                },
                DhcpSource::new(os_seed()),
                DnsSource::new(os_seed()),
            )
        }
    }

    /// Settings with `hardware_addr` and the entropy sources given, which
    /// the caller draws separately from its platform's randomness. The
    /// ICMP source is none: set [`Config::icmp`] for it.
    #[must_use]
    pub const fn with_sources(
        hardware_addr: HardwareAddress,
        isn_key: IsnKey,
        cookie_key: CookieKey,
        ports: PortSource,
        nd: Sources,
        dhcp: DhcpSource,
        dns: DnsSource,
    ) -> Self {
        Self {
            hardware_addr,
            receive_limit: usize::MAX,
            ipv4_path_mtu_floor: fictionet_interface_datagrams::DEFAULT_IPV4_PATH_MTU_FLOOR,
            reassembly_limit: None,
            ip_limits: None,
            link_limits: super::LinkLimits::DEFAULT,
            icmp_queue_capacity: fictionet_layer_ip::QUEUE,
            icmp_error_rate: super::IcmpErrorRate::DEFAULT,
            isn_key,
            cookie_key,
            ports,
            nd,
            dhcp,
            dns,
            icmp: None,
        }
    }

    pub(crate) fn default_ip_limits(&self, mtu: usize) -> super::IpLimits {
        use fictionet_layer_ip as ip;

        #[cfg(feature = "alloc")]
        let (message_bytes, reassembly) = (
            mtu.min(u16::MAX as usize + ip::HEADER6),
            super::REASSEMBLY_DATA.max(mtu.saturating_sub(ip::HEADER4)),
        );
        #[cfg(not(feature = "alloc"))]
        let (message_bytes, reassembly) = (
            mtu.min(fictionet_stack::INLINE_IP_LAYOUT.message_bytes),
            super::REASSEMBLY_DATA,
        );
        super::IpLimits {
            messages: self.icmp_queue_capacity,
            ..super::IpLimits::new(
                message_bytes,
                self.reassembly_limit
                    .unwrap_or(reassembly)
                    .min(ip::DATA_MAX),
            )
        }
    }
}

#[cfg(test)]
impl Config {
    /// Settings with `hardware_addr` and every source seeded from the test
    /// number `seed` and its place, so a test run repeats.
    pub(crate) const fn for_test(hardware_addr: HardwareAddress, seed: u64) -> Self {
        const fn of(seed: u64, place: u8) -> [u8; 32] {
            let mut bytes = [place; 32];
            let octets = seed.to_le_bytes();
            let mut at = 0;
            while at < 8 {
                bytes[at] = octets[at];
                at += 1;
            }
            bytes
        }
        Self {
            icmp: Some(IcmpSource::new(of(seed, 8))),
            ..Self::with_sources(
                hardware_addr,
                IsnKey::new(of(seed, 1)),
                CookieKey::new(of(seed, 6)),
                PortSource::new(of(seed, 2)),
                Sources {
                    nd: NdSource::new(of(seed, 3)),
                    dad: DadSource::new(of(seed, 7)),
                },
                DhcpSource::new(of(seed, 4)),
                DnsSource::new(of(seed, 5)),
            )
        }
    }
}

/// 32 bytes from the operating system's randomness: four hashes under the
/// keys `std` draws from the operating system for each thread, moved on
/// for each one.
#[cfg(feature = "std")]
fn os_seed() -> [u8; 32] {
    use core::hash::{BuildHasher, Hasher};
    let mut seed = [0; 32];
    for part in seed.as_chunks_mut::<8>().0 {
        let word = std::collections::hash_map::RandomState::new()
            .build_hasher()
            .finish();
        *part = word.to_le_bytes();
    }
    seed
}

/// The interface's address list, with one limit per address family.
#[derive(Debug, Clone)]
#[cfg_attr(not(feature = "alloc"), derive(Copy))]
pub struct IpAddrs<const CAPACITY: usize = IFACE_MAX_ADDR_COUNT> {
    limits: (usize, usize),
    #[cfg(feature = "alloc")]
    view: alloc::vec::Vec<IpCidr>,
    #[cfg(not(feature = "alloc"))]
    len: usize,
    #[cfg(not(feature = "alloc"))]
    view: [IpCidr; CAPACITY],
}

#[cfg(feature = "alloc")]
type CidrList<T, const CAPACITY: usize> = alloc::vec::Vec<T>;
#[cfg(not(feature = "alloc"))]
type CidrList<T, const CAPACITY: usize> = [T; CAPACITY];

impl<const CAPACITY: usize> IpAddrs<CAPACITY> {
    #[cfg(all(test, any(feature = "std", feature = "socket-dns")))]
    pub(crate) const fn new() -> Self {
        Self::with_limits(fictionet_layer_ip::ADDRESSES, fictionet_layer_ip::ADDRESSES)
    }

    pub(crate) const fn with_limits(v4: usize, v6: usize) -> Self {
        Self {
            limits: (v4, v6),
            #[cfg(feature = "alloc")]
            view: alloc::vec::Vec::new(),
            #[cfg(not(feature = "alloc"))]
            len: 0,
            #[cfg(not(feature = "alloc"))]
            view: [IpCidr::new(IpAddress::v4(0, 0, 0, 0), 0); CAPACITY],
        }
    }

    const fn as_slice(&self) -> &[IpCidr] {
        #[cfg(feature = "alloc")]
        {
            self.view.as_slice()
        }
        #[cfg(not(feature = "alloc"))]
        {
            self.view.split_at(self.len).0
        }
    }

    /// Adds `cidr` at the end.
    /// # Errors
    ///
    /// Returns `cidr` when the list is full for its address family.
    pub fn push(&mut self, cidr: IpCidr) -> Result<(), IpCidr> {
        let v4 = matches!(cidr.address(), IpAddress::Ipv4(_));
        let limit = if v4 { self.limits.0 } else { self.limits.1 };
        let count = self
            .iter()
            .filter(|entry| matches!(entry.address(), IpAddress::Ipv4(_)) == v4)
            .count();
        if count >= limit {
            return Err(cidr);
        }
        #[cfg(feature = "alloc")]
        self.view.push(cidr);
        #[cfg(not(feature = "alloc"))]
        {
            if self.len == self.view.len() {
                return Err(cidr);
            }
            self.view[self.len] = cidr;
            self.len += 1;
        }
        Ok(())
    }

    /// Removes every address.
    #[cfg(feature = "alloc")]
    pub fn clear(&mut self) {
        self.view.clear();
    }

    /// Removes every address.
    #[cfg(not(feature = "alloc"))]
    pub const fn clear(&mut self) {
        self.len = 0;
    }

    /// Removes and gives the last address.
    pub fn pop(&mut self) -> Option<IpCidr> {
        #[cfg(feature = "alloc")]
        {
            self.view.pop()
        }
        #[cfg(not(feature = "alloc"))]
        {
            self.len = self.len.checked_sub(1)?;
            Some(self.view[self.len])
        }
    }

    /// Packs configured addresses into one list per IP family.
    pub(crate) fn split_cidrs(
        &self,
    ) -> (
        CidrList<Cidr4, CAPACITY>,
        usize,
        CidrList<Cidr6, CAPACITY>,
        usize,
    ) {
        #[cfg(feature = "alloc")]
        let (mut v4, mut v6) = (alloc::vec::Vec::new(), alloc::vec::Vec::new());
        #[cfg(not(feature = "alloc"))]
        let (mut v4, mut v6) = (
            [fictionet_layer_ip::NO_CIDR4; CAPACITY],
            [fictionet_layer_ip::NO_CIDR6; CAPACITY],
        );
        let (mut n4, mut n6) = (0, 0);
        for cidr in self.iter() {
            match cidr.address() {
                IpAddress::Ipv4(address) if n4 < self.limits.0 => {
                    let entry = Cidr4 {
                        address: address.to_bits(),
                        prefix: cidr.prefix_len(),
                    };
                    #[cfg(feature = "alloc")]
                    v4.push(entry);
                    #[cfg(not(feature = "alloc"))]
                    {
                        v4[n4] = entry;
                    }
                    n4 += 1;
                }
                IpAddress::Ipv6(address) if n6 < self.limits.1 => {
                    let entry = Cidr6 {
                        address: address.to_bits(),
                        prefix: cidr.prefix_len(),
                    };
                    #[cfg(feature = "alloc")]
                    v6.push(entry);
                    #[cfg(not(feature = "alloc"))]
                    {
                        v6[n6] = entry;
                    }
                    n6 += 1;
                }
                _ => {}
            }
        }
        (v4, n4, v6, n6)
    }
}

impl<const CAPACITY: usize> core::ops::Deref for IpAddrs<CAPACITY> {
    type Target = [IpCidr];
    #[inline]
    fn deref(&self) -> &[IpCidr] {
        self.as_slice()
    }
}

impl<const CAPACITY: usize> core::ops::DerefMut for IpAddrs<CAPACITY> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [IpCidr] {
        #[cfg(feature = "alloc")]
        {
            &mut self.view
        }
        #[cfg(not(feature = "alloc"))]
        {
            &mut self.view[..self.len]
        }
    }
}

/// The routes: default gateways.
#[derive(Debug, Clone, Copy, Default)]
pub struct Routes {
    pub(crate) ipv4: Option<Ipv4Address>,
    pub(crate) ipv6: Option<Ipv6Address>,
    pub(crate) changed: bool,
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
pub struct Context<const CAPACITY: usize = IFACE_MAX_ADDR_COUNT> {
    pub(crate) now: Instant,
    pub(crate) device_ip_mtu: u32,
    pub(crate) addrs: IpAddrs<CAPACITY>,
    pub(crate) routes: Routes,
    /// The secret key of TCP's ISNs (RFC 6528 section 3), from
    /// [`Config::isn_key`].
    pub(crate) tcp_key: [u8; 32],
    /// The key of TCP's SYN cookies, from [`Config::cookie_key`].
    pub(crate) cookie_key: [u8; 32],
    /// The `ChaCha20` keystream of ephemeral ports (RFC 6056), from
    /// [`Config::ports`].
    pub(crate) ports: Stream,
    /// Whether the next poll has work before its frames: routes handed
    /// out to change (`routes_mut`), an active open (`connect`), or an
    /// ephemeral port a `connect` drew, to check against the connections in
    /// the set (RFC 6056 section 3.3.1).
    pub(crate) due: bool,
    /// The `ChaCha20` keystream DNS query IDs and source ports are drawn
    /// from (RFC 5452 section 9.2), from [`Config::dns`].
    #[cfg(feature = "socket-dns")]
    pub(crate) dns_stream: Stream,
    /// The `ChaCha20` keystream the `DHCPv4` clients draw their keys from
    /// (RFC 2131 section 4.1), from [`Config::dhcp`].
    #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
    pub(crate) dhcp_stream: Stream,
}

impl<const CAPACITY: usize> Context<CAPACITY> {
    /// The time of the last poll.
    #[inline]
    #[must_use]
    pub const fn now(&self) -> Instant {
        self.now
    }

    /// The time of the last poll in milliseconds.
    #[inline]
    pub(crate) const fn now_ms(&self) -> u64 {
        micros_to_ms(self.now.total_micros())
    }

    /// The interface's addresses.
    #[inline]
    #[must_use]
    pub fn ip_addrs(&self) -> &[IpCidr] {
        &self.addrs
    }

    /// The first IPv4 address.
    #[inline]
    #[must_use]
    pub fn ipv4_addr(&self) -> Option<Ipv4Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv4(a) => Some(a),
            IpAddress::Ipv6(_) => None,
        })
    }

    /// The first IPv6 address.
    #[inline]
    #[must_use]
    pub fn ipv6_addr(&self) -> Option<Ipv6Address> {
        self.addrs.iter().find_map(|c| match c.address() {
            IpAddress::Ipv6(a) => Some(a),
            IpAddress::Ipv4(_) => None,
        })
    }

    /// The IPv4 source address for `dst_addr`: the first configured IPv4
    /// address in the same subnet, else the first IPv4 address.
    #[inline]
    #[must_use]
    pub const fn get_source_address_ipv4(&self, dst_addr: &Ipv4Address) -> Option<Ipv4Address> {
        let dst = dst_addr.to_bits();
        let mut first = None;
        let mut i = 0;
        let addrs = self.addrs.as_slice();
        while i < addrs.len() {
            let cidr = addrs[i];
            if let IpAddress::Ipv4(a) = cidr.address() {
                if first.is_none() {
                    first = Some(a);
                }
                let mask = crate::wire::mask4(cidr.prefix_len());
                if (a.to_bits() & mask) == (dst & mask) {
                    return Some(a);
                }
            }
            i += 1;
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
        let destination = dst_addr.to_bits();
        let mut best = None;
        for (address, prefix) in self
            .addrs
            .iter()
            .filter_map(|cidr| match cidr.address() {
                IpAddress::Ipv6(a) => Some((a, cidr.prefix_len())),
                IpAddress::Ipv4(_) => None,
            })
            .take(self.addrs.limits.1)
        {
            if !address.is_unspecified() && !address.is_multicast() {
                let candidate = Cidr6 {
                    address: address.to_bits(),
                    prefix,
                };
                if best.is_none_or(|old| fictionet_layer_ip::prefer6(candidate, old, destination)) {
                    best = Some(candidate);
                }
            }
        }
        best.map(|cidr| Ipv6Address::from_bits(cidr.address))
    }

    /// The source for `destination`: an address on its network, else the
    /// best matching address of its family (RFC 6724 for IPv6).
    #[inline]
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

    /// An ephemeral port for an active open that names none (RFC 6056
    /// section 3.3.1).
    #[inline]
    pub(crate) fn ephemeral_port(&mut self) -> u16 {
        fictionet_stack::ephemeral_port(&mut self.ports)
    }

    /// A DNS query ID, uniform over 0 to 65535, a source port, uniform
    /// over 1024 to 65535 (RFC 5452 section 9.2: "Use an unpredictable
    /// query ID for outgoing queries, utilizing the full range available
    /// (0-65535)", "Use an unpredictable source port"), and 256 uniform
    /// bits for the case of the query name's letters
    /// (draft-vixie-dnsext-dns0x20), from the `ChaCha20` keystream of
    /// [`Config::dns`]. None when the keystream has ended.
    #[cfg(feature = "socket-dns")]
    pub(crate) fn dns_draw(&mut self) -> Option<fictionet_engine_dns::Draw> {
        if !self.dns_stream.can_draw(96) {
            return None;
        }
        let id = self.dns_stream.random_below(0x1_0000) as u16;
        let port = 1024 + self.dns_stream.random_below(64512) as u16;
        let mut case = [0; 32];
        self.dns_stream.fill(&mut case);
        Some(fictionet_engine_dns::Draw { id, port, case })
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

/// What `Interface::poll_ingress_single` did, matching smoltcp 0.14.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PollIngressSingleResult {
    /// No packet was waiting in the device.
    None,
    /// One packet was processed, with no socket state change.
    PacketProcessed,
    /// One packet was processed and at least one socket may have changed.
    SocketStateChanged,
}

/// A place for one socket in a `SocketSet`: holds a socket in place with
/// zero heap allocation, matching smoltcp's `SocketStorage`.
#[derive(Debug, Default)]
pub struct SocketStorage<'a> {
    pub(crate) socket: Option<Socket<'a>>,
}

impl SocketStorage<'_> {
    /// An empty place.
    pub const EMPTY: Self = Self { socket: None };

    /// Whether the slot is visible to the application.
    pub(crate) const fn application_owned(&self) -> bool {
        !matches!(&self.socket, Some(Socket::Tcp(socket)) if socket.conn.is_orphaned())
    }
}

/// A socket's handle in its `SocketSet`. A removed socket's handle may be
/// reused by the next socket added.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct SocketHandle(pub(crate) usize);

impl core::fmt::Display for SocketHandle {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "#{}", self.0)
    }
}
