//! The IP address and the address prefix: the two small types every part
//! that names a host or a network by IP address shares.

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

/// The addresses whose first `length` bits are those of `address`
/// (RFC 4632 3.1, RFC 4291 2.3). The bits after `length` are kept but never
/// read. A length of zero covers every address of its family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    address: Address,
    length: u8,
}

/// The number of bits of an address of this family.
const fn width(address: Address) -> u8 {
    match address {
        Address::V4(_) => 32,
        Address::V6(_) => 128,
    }
}

impl Prefix {
    /// The prefix, or `None` when `length` is longer than the address.
    #[must_use]
    pub const fn new(address: Address, length: u8) -> Option<Self> {
        if length > width(address) {
            return None;
        }
        Some(Self { address, length })
    }

    /// The address the prefix was made from.
    #[must_use]
    pub const fn address(&self) -> Address {
        self.address
    }

    /// The number of leading bits that count.
    #[must_use]
    pub const fn length(&self) -> u8 {
        self.length
    }
}
