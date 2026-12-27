//! Addresses, prefixes, protocol identifiers, and endpoints, under
//! smoltcp's `wire` names.
//!
//! Only the address, protocol, and endpoint types are here. smoltcp's
//! `wire` also holds packet parsers and emitters; the stack underneath uses
//! Fictionet's own codecs (`fictionet::protocols`), so this module does not
//! repeat them.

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

use core::fmt;

/// An IPv4 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv4Address = core::net::Ipv4Addr;

/// An IPv6 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv6Address = core::net::Ipv6Addr;

/// Generator function for TCP `TSval` timestamps (RFC 7323), matching
/// smoltcp's `TcpTimestampGenerator`.
pub type TcpTimestampGenerator = fn() -> u32;

/// Ethernet protocol type (`EtherType`), matching smoltcp's
/// `wire::EthernetProtocol`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EthernetProtocol {
    /// IPv4 (`0x0800`).
    Ipv4,
    /// ARP (`0x0806`).
    Arp,
    /// IPv6 (`0x86DD`).
    Ipv6,
    /// Any other `EtherType`.
    Unknown(u16),
}

impl From<u16> for EthernetProtocol {
    fn from(value: u16) -> Self {
        match value {
            0x0800 => Self::Ipv4,
            0x0806 => Self::Arp,
            0x86DD => Self::Ipv6,
            other => Self::Unknown(other),
        }
    }
}

impl From<EthernetProtocol> for u16 {
    fn from(value: EthernetProtocol) -> Self {
        match value {
            EthernetProtocol::Ipv4 => 0x0800,
            EthernetProtocol::Arp => 0x0806,
            EthernetProtocol::Ipv6 => 0x86DD,
            EthernetProtocol::Unknown(other) => other,
        }
    }
}

impl fmt::Display for EthernetProtocol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Ipv4 => write!(f, "IPv4"),
            Self::Arp => write!(f, "ARP"),
            Self::Ipv6 => write!(f, "IPv6"),
            Self::Unknown(id) => write!(f, "0x{id:04x}"),
        }
    }
}

/// Internet protocol version, matching smoltcp's `wire::IpVersion`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IpVersion {
    /// IPv4.
    Ipv4,
    /// IPv6.
    Ipv6,
}

impl IpVersion {
    /// Returns the version of an IP packet stored in `data`, or `None` when
    /// `data` is empty or carries an unknown version nibble.
    #[must_use]
    #[allow(clippy::indexing_slicing, reason = "`data` has an octet")]
    pub const fn of_packet(data: &[u8]) -> Option<Self> {
        if data.is_empty() {
            return None;
        }
        match data[0].wrapping_shr(4) {
            4 => Some(Self::Ipv4),
            6 => Some(Self::Ipv6),
            _ => None,
        }
    }
}

impl fmt::Display for IpVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Ipv4 => write!(f, "IPv4"),
            Self::Ipv6 => write!(f, "IPv6"),
        }
    }
}

/// IP datagram encapsulated protocol number, matching smoltcp's
/// `wire::IpProtocol`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IpProtocol {
    /// IPv6 Hop-by-Hop Option (`0x00`).
    HopByHop,
    /// ICMP (`0x01`).
    Icmp,
    /// IGMP (`0x02`).
    Igmp,
    /// TCP (`0x06`).
    Tcp,
    /// UDP (`0x11`).
    Udp,
    /// IPv6 Routing Header (`0x2b`).
    Ipv6Route,
    /// IPv6 Fragment Header (`0x2c`).
    Ipv6Frag,
    /// `IPsec` Encapsulating Security Payload (`0x32`).
    IpSecEsp,
    /// `IPsec` Authentication Header (`0x33`).
    IpSecAh,
    /// `ICMPv6` (`0x3a`).
    Icmpv6,
    /// IPv6 No Next Header (`0x3b`).
    Ipv6NoNxt,
    /// IPv6 Destination Options (`0x3c`).
    Ipv6Opts,
    /// Any other protocol number.
    Unknown(u8),
}

impl From<u8> for IpProtocol {
    fn from(value: u8) -> Self {
        match value {
            0x00 => Self::HopByHop,
            0x01 => Self::Icmp,
            0x02 => Self::Igmp,
            0x06 => Self::Tcp,
            0x11 => Self::Udp,
            0x2b => Self::Ipv6Route,
            0x2c => Self::Ipv6Frag,
            0x32 => Self::IpSecEsp,
            0x33 => Self::IpSecAh,
            0x3a => Self::Icmpv6,
            0x3b => Self::Ipv6NoNxt,
            0x3c => Self::Ipv6Opts,
            other => Self::Unknown(other),
        }
    }
}

impl From<IpProtocol> for u8 {
    fn from(value: IpProtocol) -> Self {
        match value {
            IpProtocol::HopByHop => 0x00,
            IpProtocol::Icmp => 0x01,
            IpProtocol::Igmp => 0x02,
            IpProtocol::Tcp => 0x06,
            IpProtocol::Udp => 0x11,
            IpProtocol::Ipv6Route => 0x2b,
            IpProtocol::Ipv6Frag => 0x2c,
            IpProtocol::IpSecEsp => 0x32,
            IpProtocol::IpSecAh => 0x33,
            IpProtocol::Icmpv6 => 0x3a,
            IpProtocol::Ipv6NoNxt => 0x3b,
            IpProtocol::Ipv6Opts => 0x3c,
            IpProtocol::Unknown(other) => other,
        }
    }
}

impl fmt::Display for IpProtocol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::HopByHop => write!(f, "Hop-by-Hop"),
            Self::Icmp => write!(f, "ICMP"),
            Self::Igmp => write!(f, "IGMP"),
            Self::Tcp => write!(f, "TCP"),
            Self::Udp => write!(f, "UDP"),
            Self::Ipv6Route => write!(f, "IPv6-Route"),
            Self::Ipv6Frag => write!(f, "IPv6-Frag"),
            Self::IpSecEsp => write!(f, "IPsec-ESP"),
            Self::IpSecAh => write!(f, "IPsec-AH"),
            Self::Icmpv6 => write!(f, "ICMPv6"),
            Self::Ipv6NoNxt => write!(f, "IPv6-NoNxt"),
            Self::Ipv6Opts => write!(f, "IPv6-Opts"),
            Self::Unknown(id) => write!(f, "0x{id:02x}"),
        }
    }
}

/// A 48-bit Ethernet address.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct EthernetAddress(pub [u8; 6]);

impl EthernetAddress {
    /// The broadcast address.
    pub const BROADCAST: Self = Self([0xff; 6]);

    /// The address's six octets.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Display for EthernetAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [b0, b1, b2, b3, b4, b5] = self.0;
        write!(f, "{b0:02x}-{b1:02x}-{b2:02x}-{b3:02x}-{b4:02x}-{b5:02x}")
    }
}

/// The hardware address of an interface.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HardwareAddress {
    /// An IP interface: no hardware address.
    Ip,
    /// An Ethernet interface.
    Ethernet(EthernetAddress),
}

impl From<EthernetAddress> for HardwareAddress {
    fn from(address: EthernetAddress) -> Self {
        Self::Ethernet(address)
    }
}

/// An IP address of either family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u64)]
pub enum IpAddress {
    /// An IPv4 address.
    Ipv4(Ipv4Address),
    /// An IPv6 address.
    Ipv6(Ipv6Address),
}

impl IpAddress {
    /// The IPv4 address `a.b.c.d`.
    #[inline]
    #[must_use]
    pub const fn v4(a: u8, b: u8, c: u8, d: u8) -> Self {
        Self::Ipv4(Ipv4Address::from_octets([a, b, c, d]))
    }

    /// The IPv6 address of these eight 16-bit groups.
    #[allow(
        clippy::too_many_arguments,
        clippy::many_single_char_names,
        reason = "smoltcp's signature"
    )]
    #[inline]
    #[must_use]
    pub const fn v6(a: u16, b: u16, c: u16, d: u16, e: u16, f: u16, g: u16, h: u16) -> Self {
        let [a, b, c, d] = [
            a.to_be_bytes(),
            b.to_be_bytes(),
            c.to_be_bytes(),
            d.to_be_bytes(),
        ];
        let [e, f, g, h] = [
            e.to_be_bytes(),
            f.to_be_bytes(),
            g.to_be_bytes(),
            h.to_be_bytes(),
        ];
        Self::Ipv6(Ipv6Address::from_octets([
            a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1], e[0], e[1], f[0], f[1], g[0], g[1],
            h[0], h[1],
        ]))
    }

    /// The IP version of this address.
    #[inline]
    #[must_use]
    pub const fn version(&self) -> IpVersion {
        match self {
            Self::Ipv4(_) => IpVersion::Ipv4,
            Self::Ipv6(_) => IpVersion::Ipv6,
        }
    }

    /// Whether it is the unspecified address of its family.
    #[inline]
    #[must_use]
    pub const fn is_unspecified(&self) -> bool {
        match self {
            Self::Ipv4(a) => a.to_bits() == 0,
            Self::Ipv6(a) => a.to_bits() == 0,
        }
    }
}

impl From<Ipv4Address> for IpAddress {
    #[inline]
    fn from(address: Ipv4Address) -> Self {
        Self::Ipv4(address)
    }
}

impl From<Ipv6Address> for IpAddress {
    #[inline]
    fn from(address: Ipv6Address) -> Self {
        Self::Ipv6(address)
    }
}

impl fmt::Display for IpAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ipv4(a) => a.fmt(f),
            Self::Ipv6(a) => a.fmt(f),
        }
    }
}

/// A prefix length longer than the family's addresses: a CIDR constructor
/// refused it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrefixTooLong;

impl fmt::Display for PrefixTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("prefix length longer than the address")
    }
}

impl core::error::Error for PrefixTooLong {}

/// An IPv4 address and the length of its network prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ipv4Cidr {
    address: Ipv4Address,
    prefix_len: u8,
}

impl Ipv4Cidr {
    /// `address/prefix_len`.
    ///
    /// # Errors
    ///
    /// `PrefixTooLong` when `prefix_len` is over 32.
    pub const fn new(address: Ipv4Address, prefix_len: u8) -> Result<Self, PrefixTooLong> {
        if prefix_len > 32 {
            return Err(PrefixTooLong);
        }
        Ok(Self {
            address,
            prefix_len,
        })
    }

    /// The address.
    #[must_use]
    pub const fn address(&self) -> Ipv4Address {
        self.address
    }

    /// The prefix length.
    #[must_use]
    pub const fn prefix_len(&self) -> u8 {
        self.prefix_len
    }

    /// The network mask.
    #[must_use]
    pub const fn netmask(&self) -> Ipv4Address {
        Ipv4Address::from_bits(mask4(self.prefix_len))
    }

    /// Whether `address` is in this network.
    #[must_use]
    pub const fn contains_addr(&self, address: &Ipv4Address) -> bool {
        let mask = mask4(self.prefix_len);
        address.to_bits() & mask == self.address.to_bits() & mask
    }

    /// Whether `subnet` is contained in this network.
    #[must_use]
    pub const fn contains_subnet(&self, subnet: &Self) -> bool {
        self.prefix_len <= subnet.prefix_len && self.contains_addr(&subnet.address)
    }
}

impl fmt::Display for Ipv4Cidr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.address, self.prefix_len)
    }
}

/// The IPv4 mask of a prefix length.
#[inline]
pub(crate) const fn mask4(prefix_len: u8) -> u32 {
    if prefix_len == 0 {
        0
    } else if prefix_len >= 32 {
        u32::MAX
    } else {
        u32::MAX.wrapping_shl(32u32.saturating_sub(prefix_len as u32))
    }
}

/// An IPv6 address and the length of its network prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ipv6Cidr {
    address: Ipv6Address,
    prefix_len: u8,
}

impl Ipv6Cidr {
    /// The solicited-node multicast prefix (`ff02::1:ff00:0/104`, RFC 4291
    /// section 2.7.1).
    pub const SOLICITED_NODE_PREFIX: Self = Self {
        address: Ipv6Address::from_bits(0xff02_0000_0000_0000_0000_0001_ff00_0000),
        prefix_len: 104,
    };

    /// The link-local address prefix (`fe80::/10`, RFC 4291 section 2.5.6).
    pub const LINK_LOCAL_PREFIX: Self = Self {
        address: Ipv6Address::from_bits(0xfe80_0000_0000_0000_0000_0000_0000_0000),
        prefix_len: 10,
    };

    /// `address/prefix_len`.
    ///
    /// # Errors
    ///
    /// `PrefixTooLong` when `prefix_len` is over 128.
    pub const fn new(address: Ipv6Address, prefix_len: u8) -> Result<Self, PrefixTooLong> {
        if prefix_len > 128 {
            return Err(PrefixTooLong);
        }
        Ok(Self {
            address,
            prefix_len,
        })
    }

    /// The address.
    #[must_use]
    pub const fn address(&self) -> Ipv6Address {
        self.address
    }

    /// The prefix length.
    #[must_use]
    pub const fn prefix_len(&self) -> u8 {
        self.prefix_len
    }

    /// Whether `address` is in this network.
    #[must_use]
    pub const fn contains_addr(&self, address: &Ipv6Address) -> bool {
        let mask = mask6(self.prefix_len);
        address.to_bits() & mask == self.address.to_bits() & mask
    }

    /// Whether `subnet` is contained in this network.
    #[must_use]
    pub const fn contains_subnet(&self, subnet: &Self) -> bool {
        self.prefix_len <= subnet.prefix_len && self.contains_addr(&subnet.address)
    }
}

impl fmt::Display for Ipv6Cidr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.address, self.prefix_len)
    }
}

/// The IPv6 mask of a prefix length.
pub(crate) const fn mask6(prefix_len: u8) -> u128 {
    if prefix_len == 0 {
        0
    } else if prefix_len >= 128 {
        u128::MAX
    } else {
        u128::MAX.wrapping_shl(128u32.saturating_sub(prefix_len as u32))
    }
}

/// An IP address and the length of its network prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IpCidr {
    address: IpAddress,
    prefix_len: u8,
}

impl IpCidr {
    /// `0.0.0.0/0`.
    pub(crate) const IPV4_DEFAULT: Self = Self {
        address: IpAddress::Ipv4(Ipv4Address::from_octets([0; 4])),
        prefix_len: 0,
    };

    /// `::/0`.
    pub(crate) const IPV6_DEFAULT: Self = Self {
        address: IpAddress::Ipv6(Ipv6Address::from_octets([0; 16])),
        prefix_len: 0,
    };

    /// `address/prefix_len` as the stack keeps it, which took it from
    /// [`IpCidr::new`].
    pub(crate) const fn of_parts(address: IpAddress, prefix_len: u8) -> Self {
        Self {
            address,
            prefix_len,
        }
    }

    /// `address/prefix_len`.
    ///
    /// # Errors
    ///
    /// `PrefixTooLong` when `prefix_len` is longer than the family's
    /// addresses.
    pub const fn new(address: IpAddress, prefix_len: u8) -> Result<Self, PrefixTooLong> {
        let max = match address {
            IpAddress::Ipv4(_) => 32,
            IpAddress::Ipv6(_) => 128,
        };
        if prefix_len > max {
            return Err(PrefixTooLong);
        }
        Ok(Self {
            address,
            prefix_len,
        })
    }

    /// The address.
    #[inline]
    #[must_use]
    pub const fn address(&self) -> IpAddress {
        self.address
    }

    /// The prefix length.
    #[inline]
    #[must_use]
    pub const fn prefix_len(&self) -> u8 {
        self.prefix_len
    }

    /// Whether `address` is in this network.
    #[inline]
    #[must_use]
    pub const fn contains_addr(&self, address: &IpAddress) -> bool {
        match (self.address, address) {
            (IpAddress::Ipv4(own), IpAddress::Ipv4(other)) => Ipv4Cidr {
                address: own,
                prefix_len: self.prefix_len,
            }
            .contains_addr(other),
            (IpAddress::Ipv6(own), IpAddress::Ipv6(other)) => Ipv6Cidr {
                address: own,
                prefix_len: self.prefix_len,
            }
            .contains_addr(other),
            _ => false,
        }
    }
}

impl From<Ipv4Cidr> for IpCidr {
    #[inline]
    fn from(cidr: Ipv4Cidr) -> Self {
        Self {
            address: IpAddress::Ipv4(cidr.address),
            prefix_len: cidr.prefix_len,
        }
    }
}

impl From<Ipv6Cidr> for IpCidr {
    #[inline]
    fn from(cidr: Ipv6Cidr) -> Self {
        Self {
            address: IpAddress::Ipv6(cidr.address),
            prefix_len: cidr.prefix_len,
        }
    }
}

impl fmt::Display for IpCidr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.address, self.prefix_len)
    }
}

/// An address and a port.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IpEndpoint {
    /// The address.
    pub addr: IpAddress,
    /// The port.
    pub port: u16,
}

impl IpEndpoint {
    /// `addr:port`.
    #[inline]
    #[must_use]
    pub const fn new(addr: IpAddress, port: u16) -> Self {
        Self { addr, port }
    }
}

impl<T: Into<IpAddress>> From<(T, u16)> for IpEndpoint {
    #[inline]
    fn from((addr, port): (T, u16)) -> Self {
        Self::new(addr.into(), port)
    }
}

impl fmt::Display for IpEndpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.addr {
            IpAddress::Ipv4(a) => write!(f, "{a}:{}", self.port),
            IpAddress::Ipv6(a) => write!(f, "[{a}]:{}", self.port),
        }
    }
}

/// What a socket listens or binds on: a port, and an address or any.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IpListenEndpoint {
    /// The address, or `None` for every address of the interface.
    pub addr: Option<IpAddress>,
    /// The port.
    pub port: u16,
}

#[allow(
    clippy::derivable_impls,
    reason = "the derived default calls Option's, which Aeneas translates as an axiom"
)]
impl Default for IpListenEndpoint {
    fn default() -> Self {
        Self {
            addr: None,
            port: 0,
        }
    }
}

impl IpListenEndpoint {
    /// Whether the port is set.
    #[inline]
    #[must_use]
    pub const fn is_specified(&self) -> bool {
        self.port != 0
    }
}

impl From<u16> for IpListenEndpoint {
    #[inline]
    fn from(port: u16) -> Self {
        Self { addr: None, port }
    }
}

impl From<IpEndpoint> for IpListenEndpoint {
    #[inline]
    fn from(endpoint: IpEndpoint) -> Self {
        Self {
            addr: Some(endpoint.addr),
            port: endpoint.port,
        }
    }
}

impl<T: Into<IpAddress>> From<(T, u16)> for IpListenEndpoint {
    #[inline]
    fn from((addr, port): (T, u16)) -> Self {
        Self {
            addr: Some(addr.into()),
            port,
        }
    }
}

impl fmt::Display for IpListenEndpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.addr {
            Some(addr) => IpEndpoint::new(addr, self.port).fmt(f),
            None => write!(f, "*:{}", self.port),
        }
    }
}

/// DNS query record types (RFC 1035 section 3.2.2, RFC 3596, RFC 2782),
/// matching smoltcp's `wire::DnsQueryType`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum DnsQueryType {
    /// IPv4 host address (RFC 1035 section 3.4.1).
    A = 1,
    /// Authoritative name server (RFC 1035 section 3.3.11).
    Ns = 2,
    /// Canonical name for an alias (RFC 1035 section 3.3.1).
    Cname = 5,
    /// Start of a zone of authority (RFC 1035 section 3.3.13).
    Soa = 6,
    /// Domain name pointer (RFC 1035 section 3.3.12).
    Ptr = 12,
    /// Mail exchange (RFC 1035 section 3.3.9).
    Mx = 15,
    /// Text strings (RFC 1035 section 3.3.14).
    Txt = 16,
    /// IPv6 host address (RFC 3596 section 2.2).
    Aaaa = 28,
    /// Service locator (RFC 2782).
    Srv = 33,
}

impl DnsQueryType {
    /// Wire numeric code for this record type.
    #[must_use]
    pub const fn to_u16(self) -> u16 {
        self as u16
    }

    /// Converts a wire numeric code to a known query type.
    #[must_use]
    pub const fn from_u16(value: u16) -> Option<Self> {
        match value {
            1 => Some(Self::A),
            2 => Some(Self::Ns),
            5 => Some(Self::Cname),
            6 => Some(Self::Soa),
            12 => Some(Self::Ptr),
            15 => Some(Self::Mx),
            16 => Some(Self::Txt),
            28 => Some(Self::Aaaa),
            33 => Some(Self::Srv),
            _ => None,
        }
    }
}

impl From<DnsQueryType> for u16 {
    fn from(value: DnsQueryType) -> Self {
        value.to_u16()
    }
}
