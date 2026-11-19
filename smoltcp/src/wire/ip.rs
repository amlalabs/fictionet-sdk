use core::convert::From;

use super::{Error, Result};

use crate::wire::{Ipv4Address, Ipv4AddressExt, Ipv4Packet, Ipv4Repr};

use crate::wire::{IPV6_HEADER_LEN, Ipv6Address, Ipv6AddressExt, Ipv6Packet, Ipv6Repr};

/// Internet protocol version.
#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub enum Version {
    Ipv4,

    Ipv6,
}

impl Version {
    /// Return the version of an IP packet stored in the provided buffer.
    ///
    /// Empty packets and unknown versions return `Err(Error)`.
    pub(crate) const fn of_packet(data: &[u8]) -> Result<Self> {
        let Some(&first) = data.first() else {
            return Err(Error);
        };
        match first >> 4 {
            4 => Ok(Self::Ipv4),

            6 => Ok(Self::Ipv6),
            _ => Err(Error),
        }
    }
}

enum_with_unknown! {
    /// IP datagram encapsulated protocol.
    pub enum Protocol(u8) {
        HopByHop  = 0x00,
        Icmp      = 0x01,
        Igmp      = 0x02,
        Tcp       = 0x06,
        Udp       = 0x11,
        Ipv6Route = 0x2b,
        Ipv6Frag  = 0x2c,
        IpSecEsp  = 0x32,
        IpSecAh   = 0x33,
        Icmpv6    = 0x3a,
        Ipv6NoNxt = 0x3b,
        Ipv6Opts  = 0x3c
    }
}

/// An internetworking address.
#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub enum Address {
    /// An IPv4 address.
    Ipv4(Ipv4Address),
    /// An IPv6 address.
    Ipv6(Ipv6Address),
}

impl Address {
    /// Return the protocol version.
    pub(crate) const fn version(&self) -> Version {
        match self {
            Self::Ipv4(_) => Version::Ipv4,
            Self::Ipv6(_) => Version::Ipv6,
        }
    }

    /// Query whether the address is a valid unicast address.
    pub(crate) fn is_unicast(&self) -> bool {
        match self {
            Self::Ipv4(addr) => addr.x_is_unicast(),
            Self::Ipv6(addr) => addr.x_is_unicast(),
        }
    }

    /// Query whether the address falls into the "unspecified" range.
    pub(crate) const fn is_unspecified(&self) -> bool {
        match self {
            Self::Ipv4(addr) => addr.is_unspecified(),
            Self::Ipv6(addr) => addr.is_unspecified(),
        }
    }
}

impl From<::core::net::IpAddr> for Address {
    fn from(x: ::core::net::IpAddr) -> Self {
        match x {
            ::core::net::IpAddr::V4(ipv4) => Self::Ipv4(ipv4),
            ::core::net::IpAddr::V6(ipv6) => Self::Ipv6(ipv6),
        }
    }
}

impl From<Address> for ::core::net::IpAddr {
    fn from(x: Address) -> Self {
        match x {
            Address::Ipv4(ipv4) => Self::V4(ipv4),
            Address::Ipv6(ipv6) => Self::V6(ipv6),
        }
    }
}

impl From<Ipv4Address> for Address {
    fn from(ipv4: Ipv4Address) -> Self {
        Self::Ipv4(ipv4)
    }
}

impl From<Ipv6Address> for Address {
    fn from(addr: Ipv6Address) -> Self {
        Self::Ipv6(addr)
    }
}

/// An internet endpoint address.
///
/// `Endpoint` always fully specifies both the address and the port.
///
/// See also [`ListenEndpoint`], which allows not specifying the address
/// in order to listen on a given port on any address.
#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub struct Endpoint {
    pub(crate) addr: Address,
    pub(crate) port: u16,
}

impl Endpoint {
    /// Create an endpoint address from given address and port.
    pub(crate) const fn new(addr: Address, port: u16) -> Self {
        Self { addr, port }
    }
}

impl From<::core::net::SocketAddr> for Endpoint {
    fn from(x: ::core::net::SocketAddr) -> Self {
        Self {
            addr: x.ip().into(),
            port: x.port(),
        }
    }
}

impl From<Endpoint> for ::core::net::SocketAddr {
    fn from(x: Endpoint) -> Self {
        Self::new(x.addr.into(), x.port)
    }
}

impl<T: Into<Address>> From<(T, u16)> for Endpoint {
    fn from((addr, port): (T, u16)) -> Self {
        Self {
            addr: addr.into(),
            port,
        }
    }
}

/// An internet endpoint address for listening.
///
/// In contrast with [`Endpoint`], `ListenEndpoint` allows not specifying the address,
/// in order to listen on a given port at all our addresses.
///
/// An endpoint can be constructed from a port, in which case the address is unspecified.
#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Default)]
pub struct ListenEndpoint {
    pub(crate) addr: Option<Address>,
    pub(crate) port: u16,
}

impl From<::core::net::SocketAddr> for ListenEndpoint {
    fn from(x: ::core::net::SocketAddr) -> Self {
        Self {
            addr: Some(x.ip().into()),
            port: x.port(),
        }
    }
}

impl From<u16> for ListenEndpoint {
    fn from(port: u16) -> Self {
        Self { addr: None, port }
    }
}

impl From<Endpoint> for ListenEndpoint {
    fn from(endpoint: Endpoint) -> Self {
        Self {
            addr: Some(endpoint.addr),
            port: endpoint.port,
        }
    }
}

impl<T: Into<Address>> From<(T, u16)> for ListenEndpoint {
    fn from((addr, port): (T, u16)) -> Self {
        Self {
            addr: Some(addr.into()),
            port,
        }
    }
}

/// An IP packet representation.
///
/// This enum abstracts the various versions of IP packets. It either contains an IPv4
/// or IPv6 concrete high-level representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Repr {
    /// An IPv4 header.
    Ipv4(Ipv4Repr),

    /// An IPv6 header.
    Ipv6(Ipv6Repr),
}

impl From<Ipv4Repr> for Repr {
    fn from(repr: Ipv4Repr) -> Self {
        Self::Ipv4(repr)
    }
}

impl From<Ipv6Repr> for Repr {
    fn from(repr: Ipv6Repr) -> Self {
        Self::Ipv6(repr)
    }
}

impl Repr {
    /// Validate a whole IP header before passing its TCP segment to a socket.
    ///
    /// # Errors
    ///
    /// Fails if the version is neither 4 nor 6, the header is too short or its
    /// lengths disagree with the buffer, or an IPv4 header is a fragment or has
    /// a bad checksum.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        match Version::of_packet(bytes)? {
            Version::Ipv4 => Ok(Ipv4Repr::parse(&Ipv4Packet::new_checked(bytes)?)?.into()),
            Version::Ipv6 => Ok(Ipv6Repr::parse(&Ipv6Packet::new_checked(bytes)?)?.into()),
        }
    }

    /// Create a new `IpRepr`, choosing the right IP version for the src/dst addrs.
    ///
    /// # Panics
    ///
    /// Panics if `src_addr` and `dst_addr` are different IP version.
    pub(crate) fn new(
        src_addr: Address,
        dst_addr: Address,
        next_header: Protocol,
        payload_len: usize,
        hop_limit: u8,
    ) -> Self {
        match (src_addr, dst_addr) {
            (Address::Ipv4(src_addr), Address::Ipv4(dst_addr)) => Self::Ipv4(Ipv4Repr {
                identification: 0,
                options: crate::wire::Ipv4OptionBytes::EMPTY,
                wire_dst: None,
                src_addr,
                dst_addr,
                next_header,
                payload_len,
                hop_limit,
            }),

            (Address::Ipv6(src_addr), Address::Ipv6(dst_addr)) => Self::Ipv6(Ipv6Repr {
                src_addr,
                dst_addr,
                next_header,
                payload_len,
                hop_limit,
            }),
            _ => panic!("IP version mismatch: src={src_addr:?} dst={dst_addr:?}"),
        }
    }

    /// Return the source address.
    #[must_use]
    pub const fn src_addr(&self) -> Address {
        match *self {
            Self::Ipv4(repr) => Address::Ipv4(repr.src_addr),
            Self::Ipv6(repr) => Address::Ipv6(repr.src_addr),
        }
    }

    /// Return the destination address.
    #[must_use]
    pub const fn dst_addr(&self) -> Address {
        match *self {
            Self::Ipv4(repr) => Address::Ipv4(repr.dst_addr),
            Self::Ipv6(repr) => Address::Ipv6(repr.dst_addr),
        }
    }

    /// Return the payload length.
    pub(crate) const fn payload_len(&self) -> usize {
        match *self {
            Self::Ipv4(repr) => repr.payload_len,
            Self::Ipv6(repr) => repr.payload_len,
        }
    }

    /// Set the payload length.
    pub(crate) const fn set_payload_len(&mut self, length: usize) {
        match self {
            Self::Ipv4(Ipv4Repr { payload_len, .. }) | Self::Ipv6(Ipv6Repr { payload_len, .. }) => {
                *payload_len = length;
            }
        }
    }

    /// Return the length of a header that will be emitted from this high-level representation.
    #[must_use]
    pub const fn header_len(&self) -> usize {
        match *self {
            Self::Ipv4(repr) => repr.buffer_len(),
            Self::Ipv6(_) => IPV6_HEADER_LEN,
        }
    }

    /// Emit this high-level representation into a buffer.
    pub fn emit<T: AsRef<[u8]> + AsMut<[u8]>>(&self, buffer: T) {
        match *self {
            Self::Ipv4(repr) => repr.emit(&mut Ipv4Packet::new_unchecked(buffer)),
            Self::Ipv6(repr) => repr.emit(&mut Ipv6Packet::new_unchecked(buffer)),
        }
    }

    /// Return the total length of a packet that will be emitted from this
    /// high-level representation.
    ///
    /// This is the same as `repr.buffer_len() + repr.payload_len()`.
    #[must_use]
    pub const fn buffer_len(&self) -> usize {
        self.header_len() + self.payload_len()
    }
}

pub mod checksum {
    use super::{Address, From, Ipv4Address, Ipv6Address, Protocol};

    const fn propagate_carries(word: u32) -> u16 {
        let sum = (word >> 16) + (word & 0xffff);
        ((sum >> 16) as u16) + ((sum & 0xffff) as u16)
    }

    /// Compute an RFC 1071 compliant checksum (without the final complement).
    pub fn data(data: &[u8]) -> u16 {
        // We calculate the sum in native-endian before converting to big-endian at the end
        // see RFC 1071 section 2.(B) for details
        let mut accum: u32 = 0;

        // Sum two words per iteration to reduce loop overhead.
        let (chunks, mut rem) = data.as_chunks::<4>();
        for chunk in chunks {
            let val_0 = u16::from_ne_bytes(chunk[..2].try_into().unwrap());
            let val_1 = u16::from_ne_bytes(chunk[2..4].try_into().unwrap());
            accum += u32::from(val_0);
            accum += u32::from(val_1);
        }

        // Handle 2 bytes of tail, if present.
        if rem.len() >= 2 {
            let val = u16::from_ne_bytes(rem[..2].try_into().unwrap());
            accum += u32::from(val);
            rem = &rem[2..];
        }

        // Add the last remaining odd byte, if any.
        if let Some(&value) = rem.first() {
            accum += u32::from(u16::from_ne_bytes([value, 0]));
        }

        let collapsed = propagate_carries(accum);
        u16::to_be(collapsed)
    }

    /// Combine several RFC 1071 compliant checksums.
    pub fn combine(checksums: &[u16]) -> u16 {
        let mut accum: u32 = 0;
        for &word in checksums {
            accum += u32::from(word);
        }
        propagate_carries(accum)
    }

    /// The checksum of a pseudo-header's segment length and protocol.
    ///
    /// IPv4 carries the length in 16 bits (RFC 9293 section 3.1) and IPv6
    /// in 32 (RFC 8200 section 8.1). Summing the 16-bit words of the whole
    /// length gives the same checksum as either field for every length it
    /// can hold.
    fn length_and_protocol(next_header: Protocol, length: usize) -> u16 {
        combine(&[data(&length.to_be_bytes()), data(&[0, next_header.into()])])
    }

    pub fn pseudo_header_v4(
        src_addr: Ipv4Address,
        dst_addr: Ipv4Address,
        next_header: Protocol,
        length: usize,
    ) -> u16 {
        combine(&[
            data(&src_addr.octets()),
            data(&dst_addr.octets()),
            length_and_protocol(next_header, length),
        ])
    }

    pub fn pseudo_header_v6(
        src_addr: &Ipv6Address,
        dst_addr: &Ipv6Address,
        next_header: Protocol,
        length: usize,
    ) -> u16 {
        combine(&[
            data(&src_addr.octets()),
            data(&dst_addr.octets()),
            length_and_protocol(next_header, length),
        ])
    }

    pub fn pseudo_header(
        src_addr: &Address,
        dst_addr: &Address,
        next_header: Protocol,
        length: usize,
    ) -> u16 {
        match (src_addr, dst_addr) {
            (Address::Ipv4(src_addr), Address::Ipv4(dst_addr)) => {
                pseudo_header_v4(*src_addr, *dst_addr, next_header, length)
            }

            (Address::Ipv6(src_addr), Address::Ipv6(dst_addr)) => {
                pseudo_header_v6(src_addr, dst_addr, next_header, length)
            }
            _ => unreachable!(),
        }
    }
}
