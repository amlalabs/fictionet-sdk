//! Hardware addresses, and the numbers of the protocols inside an IP packet.
//!
//! IP addresses are [`fictionet_core::Address`], made from the standard
//! library's addresses with `from`.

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

/// The standard library's IPv4 address.
pub type Ipv4Address = core::net::Ipv4Addr;

/// The standard library's IPv6 address.
pub type Ipv6Address = core::net::Ipv6Addr;

/// Which protocol an IP packet carries, such as TCP or UDP.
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

/// The address of a network card, `02-00-00-00-00-01`.
///
/// A real card has its own. If you make one up, let the first byte be 2: such
/// addresses are free for everyone to use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct EthernetAddress(pub [u8; 6]);

impl EthernetAddress {
    /// Every machine on the cable.
    pub const BROADCAST: Self = Self([0xff; 6]);

    /// The six bytes of the address.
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

/// The hardware address of a network: the one of its card, or none.
///
/// It has to go with the device's [`Medium`](crate::phy::Medium).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HardwareAddress {
    /// For a device that carries bare IP packets, [`Medium::Ip`](crate::phy::Medium::Ip).
    Ip,
    /// For an Ethernet device, [`Medium::Ethernet`](crate::phy::Medium::Ethernet).
    Ethernet(EthernetAddress),
}

impl From<EthernetAddress> for HardwareAddress {
    fn from(address: EthernetAddress) -> Self {
        Self::Ethernet(address)
    }
}
