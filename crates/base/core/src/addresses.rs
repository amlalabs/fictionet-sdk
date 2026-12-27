//! The IP address, and the address with the length of its prefix: the two
//! small types every part that names a host or a network shares.

use core::fmt;
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};

/// An IPv4 or IPv6 address, as the octets an IP header carries.
///
/// The octets are in header order, most significant first (RFC 791 3.1:
/// "Addresses are fixed length of four octets (32 bits)"; RFC 4291 2:
/// "IPv6 addresses are 128-bit identifiers"). Every part of Fictionet that
/// names a host by its IP address uses this one type. It prints as the
/// standard library's addresses do, and is made from them with `from`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u32)]
pub enum Address {
    /// An IPv4 address.
    V4([u8; 4]),
    /// An IPv6 address.
    V6([u8; 16]),
}

impl Address {
    /// The IPv4 address whose octets spell `number` big-endian.
    #[must_use]
    pub const fn v4(number: u32) -> Self {
        Self::V4(number.to_be_bytes())
    }

    /// The IPv6 address whose octets spell `number` big-endian.
    #[must_use]
    pub const fn v6(number: u128) -> Self {
        Self::V6(number.to_be_bytes())
    }
}

impl From<Ipv4Addr> for Address {
    fn from(address: Ipv4Addr) -> Self {
        Self::V4(address.octets())
    }
}

impl From<Ipv6Addr> for Address {
    fn from(address: Ipv6Addr) -> Self {
        Self::V6(address.octets())
    }
}

impl From<IpAddr> for Address {
    fn from(address: IpAddr) -> Self {
        match address {
            IpAddr::V4(address) => Self::from(address),
            IpAddr::V6(address) => Self::from(address),
        }
    }
}

impl fmt::Display for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::V4(octets) => Ipv4Addr::from(octets).fmt(f),
            Self::V6(octets) => Ipv6Addr::from(octets).fmt(f),
        }
    }
}

/// An address and the length of its network prefix, `10.0.0.1/24`.
///
/// It names a host with its network, as an interface is given it, or the
/// network alone: every address whose first `length` bits are those of
/// `address` (RFC 4632 3.1, RFC 4291 2.3). The bits after them are kept, and
/// [`Self::contains`] does not read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Cidr {
    address: Address,
    length: u8,
}

impl Cidr {
    /// Every IPv4 address, `0.0.0.0/0`.
    pub const ANY_V4: Self = Self {
        address: Address::V4([0; 4]),
        length: 0,
    };

    /// Every IPv6 address, `::/0`.
    pub const ANY_V6: Self = Self {
        address: Address::V6([0; 16]),
        length: 0,
    };

    /// `address/length`.
    ///
    /// # Errors
    ///
    /// `PrefixTooLong` when `length` is over 32 for an IPv4 address, or over
    /// 128 for an IPv6 one.
    pub const fn new(address: Address, length: u8) -> Result<Self, PrefixTooLong> {
        let width = match address {
            Address::V4(_) => 32,
            Address::V6(_) => 128,
        };
        if length > width {
            return Err(PrefixTooLong);
        }
        Ok(Self { address, length })
    }

    /// The address, with the bits after the prefix.
    #[inline]
    #[must_use]
    pub const fn address(&self) -> Address {
        self.address
    }

    /// The length of the prefix in bits.
    #[inline]
    #[must_use]
    pub const fn length(&self) -> u8 {
        self.length
    }

    /// Whether `address` is in this network.
    #[must_use]
    pub const fn contains(&self, address: Address) -> bool {
        let equal_bits = match (self.address, address) {
            (Address::V4(own), Address::V4(other)) => {
                (u32::from_be_bytes(own) ^ u32::from_be_bytes(other)).leading_zeros()
            }
            (Address::V6(own), Address::V6(other)) => {
                (u128::from_be_bytes(own) ^ u128::from_be_bytes(other)).leading_zeros()
            }
            _ => return false,
        };
        equal_bits >= self.length as u32
    }
}

impl fmt::Display for Cidr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.address, self.length)
    }
}

/// [`Cidr::new`] refused a prefix longer than the address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixTooLong;

impl fmt::Display for PrefixTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("prefix length longer than the address")
    }
}

impl core::error::Error for PrefixTooLong {}
