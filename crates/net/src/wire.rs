//! Hardware addresses, address prefixes and protocol identifiers, under
//! smoltcp's `wire` names.
//!
//! Only these types are here. smoltcp's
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

use fictionet_core::Address;

/// An IPv4 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv4Address = core::net::Ipv4Addr;

/// An IPv6 address: the standard library's, as smoltcp 0.14 uses it.
pub type Ipv6Address = core::net::Ipv6Addr;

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
    address: Address,
    prefix_len: u8,
}

impl IpCidr {
    /// `0.0.0.0/0`.
    pub(crate) const IPV4_DEFAULT: Self = Self {
        address: Address::V4([0; 4]),
        prefix_len: 0,
    };

    /// `::/0`.
    pub(crate) const IPV6_DEFAULT: Self = Self {
        address: Address::V6([0; 16]),
        prefix_len: 0,
    };

    /// `address/prefix_len` as the stack keeps it, which took it from
    /// [`IpCidr::new`].
    pub(crate) const fn of_parts(address: Address, prefix_len: u8) -> Self {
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
    pub const fn new(address: Address, prefix_len: u8) -> Result<Self, PrefixTooLong> {
        let max = match address {
            Address::V4(_) => 32,
            Address::V6(_) => 128,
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
    pub const fn address(&self) -> Address {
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
    pub const fn contains_addr(&self, address: &Address) -> bool {
        match (self.address, address) {
            (Address::V4(own), Address::V4(other)) => {
                let mask = mask4(self.prefix_len);
                u32::from_be_bytes(own) & mask == u32::from_be_bytes(*other) & mask
            }
            (Address::V6(own), Address::V6(other)) => {
                let mask = mask6(self.prefix_len);
                u128::from_be_bytes(own) & mask == u128::from_be_bytes(*other) & mask
            }
            _ => false,
        }
    }
}

impl From<Ipv4Cidr> for IpCidr {
    #[inline]
    fn from(cidr: Ipv4Cidr) -> Self {
        Self {
            address: Address::V4(cidr.address.octets()),
            prefix_len: cidr.prefix_len,
        }
    }
}

impl From<Ipv6Cidr> for IpCidr {
    #[inline]
    fn from(cidr: Ipv6Cidr) -> Self {
        Self {
            address: Address::V6(cidr.address.octets()),
            prefix_len: cidr.prefix_len,
        }
    }
}

impl fmt::Display for IpCidr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.address, self.prefix_len)
    }
}
