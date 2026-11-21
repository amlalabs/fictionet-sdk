//! Addresses and endpoints, under smoltcp's `wire` names.
//!
//! Only the address types are here. smoltcp's `wire` also holds packet
//! parsers and emitters; the stack underneath uses Fictionet's own codecs
//! (`fictionet::proto`), so this module does not repeat them.

use core::fmt;

use fictionet_core::net::Address;

/// An IPv4 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv4Address = core::net::Ipv4Addr;

/// An IPv6 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv6Address = core::net::Ipv6Addr;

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
        let b = self.0;
        write!(
            f,
            "{:02x}-{:02x}-{:02x}-{:02x}-{:02x}-{:02x}",
            b[0], b[1], b[2], b[3], b[4], b[5]
        )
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
pub enum IpAddress {
    /// An IPv4 address.
    Ipv4(Ipv4Address),
    /// An IPv6 address.
    Ipv6(Ipv6Address),
}

impl IpAddress {
    /// The IPv4 address `a.b.c.d`.
    #[must_use]
    pub const fn v4(a: u8, b: u8, c: u8, d: u8) -> Self {
        Self::Ipv4(Ipv4Address::new(a, b, c, d))
    }

    /// The IPv6 address of these eight 16-bit groups.
    #[allow(
        clippy::too_many_arguments,
        clippy::many_single_char_names,
        reason = "smoltcp's signature"
    )]
    #[must_use]
    pub const fn v6(a: u16, b: u16, c: u16, d: u16, e: u16, f: u16, g: u16, h: u16) -> Self {
        Self::Ipv6(Ipv6Address::new(a, b, c, d, e, f, g, h))
    }

    /// Whether it is the unspecified address of its family.
    #[must_use]
    pub const fn is_unspecified(&self) -> bool {
        match self {
            Self::Ipv4(a) => a.is_unspecified(),
            Self::Ipv6(a) => a.is_unspecified(),
        }
    }

    /// The address as the engines name it.
    pub(crate) const fn to_engine(self) -> Address {
        match self {
            Self::Ipv4(a) => Address::V4(a.to_bits()),
            Self::Ipv6(a) => Address::V6(a.to_bits()),
        }
    }

    /// An engine's address under this name.
    pub(crate) const fn from_engine(address: Address) -> Self {
        match address {
            Address::V4(a) => Self::Ipv4(Ipv4Address::from_bits(a)),
            Address::V6(a) => Self::Ipv6(Ipv6Address::from_bits(a)),
        }
    }
}

impl From<Ipv4Address> for IpAddress {
    fn from(address: Ipv4Address) -> Self {
        Self::Ipv4(address)
    }
}

impl From<Ipv6Address> for IpAddress {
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

/// An IPv4 address and the length of its network prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ipv4Cidr {
    address: Ipv4Address,
    prefix_len: u8,
}

impl Ipv4Cidr {
    /// `address/prefix_len`.
    ///
    /// # Panics
    ///
    /// When `prefix_len` is over 32, as smoltcp's does.
    #[must_use]
    pub const fn new(address: Ipv4Address, prefix_len: u8) -> Self {
        assert!(prefix_len <= 32);
        Self {
            address,
            prefix_len,
        }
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
}

/// The IPv4 mask of a prefix length.
pub(crate) const fn mask4(prefix_len: u8) -> u32 {
    if prefix_len == 0 {
        0
    } else {
        u32::MAX << (32 - prefix_len as u32)
    }
}

/// An IP address and the length of its network prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IpCidr {
    address: IpAddress,
    prefix_len: u8,
}

impl IpCidr {
    /// `address/prefix_len`.
    ///
    /// # Panics
    ///
    /// When `prefix_len` is longer than the family's addresses.
    #[must_use]
    pub const fn new(address: IpAddress, prefix_len: u8) -> Self {
        match address {
            IpAddress::Ipv4(_) => assert!(prefix_len <= 32),
            IpAddress::Ipv6(_) => assert!(prefix_len <= 128),
        }
        Self {
            address,
            prefix_len,
        }
    }

    /// The address.
    #[must_use]
    pub const fn address(&self) -> IpAddress {
        self.address
    }

    /// The prefix length.
    #[must_use]
    pub const fn prefix_len(&self) -> u8 {
        self.prefix_len
    }

    /// Whether `address` is in this network.
    #[must_use]
    pub const fn contains_addr(&self, address: &IpAddress) -> bool {
        match (self.address, address) {
            (IpAddress::Ipv4(own), IpAddress::Ipv4(other)) => {
                Ipv4Cidr::new(own, self.prefix_len).contains_addr(other)
            }
            (IpAddress::Ipv6(own), IpAddress::Ipv6(other)) => {
                let mask = if self.prefix_len == 0 {
                    0
                } else {
                    u128::MAX << (128 - self.prefix_len as u32)
                };
                own.to_bits() & mask == other.to_bits() & mask
            }
            _ => false,
        }
    }
}

impl From<Ipv4Cidr> for IpCidr {
    fn from(cidr: Ipv4Cidr) -> Self {
        Self::new(IpAddress::Ipv4(cidr.address), cidr.prefix_len)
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
    #[must_use]
    pub const fn new(addr: IpAddress, port: u16) -> Self {
        Self { addr, port }
    }
}

impl<T: Into<IpAddress>> From<(T, u16)> for IpEndpoint {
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
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct IpListenEndpoint {
    /// The address, or `None` for every address of the interface.
    pub addr: Option<IpAddress>,
    /// The port.
    pub port: u16,
}

impl IpListenEndpoint {
    /// Whether the port is set.
    #[must_use]
    pub const fn is_specified(&self) -> bool {
        self.port != 0
    }
}

impl From<u16> for IpListenEndpoint {
    fn from(port: u16) -> Self {
        Self { addr: None, port }
    }
}

impl From<IpEndpoint> for IpListenEndpoint {
    fn from(endpoint: IpEndpoint) -> Self {
        Self {
            addr: Some(endpoint.addr),
            port: endpoint.port,
        }
    }
}

impl<T: Into<IpAddress>> From<(T, u16)> for IpListenEndpoint {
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
