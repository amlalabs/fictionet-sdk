//! VXLAN and VXLAN-GPE: reading and writing the headers that carry one
//! network's frames inside UDP datagrams, with no I/O.
//!
//! `Packet` and `GpePacket` read and write complete datagrams through `Wire`,
//! leaving the inner frame as bytes. There is no stream decoder, tunnel
//! endpoint state, learning bridge, server layer, or live transport.
//!
//! VXLAN stretches a layer 2 network across a layer 3 one. A tunnel
//! endpoint (a VTEP: a hypervisor, a switch, a container host) takes an
//! Ethernet frame, puts an 8-byte VXLAN header in front of it, and sends
//! the result to another endpoint in a UDP datagram, usually to port 4789.
//! The header's main field is the VNI, a 24-bit number that says which
//! virtual network the frame belongs to, much as a VLAN tag does. Its I
//! flag says the VNI is valid. VXLAN-GPE (Generic Protocol Extension) uses
//! the same 8 bytes on port 4790, and adds a version, a next-protocol
//! field that says what the inner packet is (Ethernet, IPv4, IPv6 or NSH),
//! and flags for broadcast and multicast traffic (B) and OAM packets (O).
//! This module follows RFC 7348 (VXLAN) and draft-ietf-nvo3-vxlan-gpe-12.
//!
//! A VXLAN datagram is a [`Packet`], and a VXLAN-GPE datagram is a
//! [`GpePacket`]. Each keeps the header's fields and hands back the inner
//! frame or packet as bytes, for the world to read with another module or
//! by hand. The two headers look alike, so which one a datagram carries
//! is known from the UDP port it came to ([`PORT`] or [`GPE_PORT`]).
//! VXLAN-GPE shim headers (next-protocol values 0x80 to 0xFF) are not
//! read here. They stay at the front of the payload.
//!
//! Nothing here reads a socket. A world that plays a tunnel endpoint takes
//! each UDP datagram it receives, reads it with [`Packet::parse`] or
//! [`GpePacket::parse`], and sends the bytes of what it answers. Which
//! networks exist, and what is on them, is up to world code.
//!
//! Reserved bits are ignored on receipt and written as zero, as both
//! specifications say, so a packet read and written again may differ from
//! the bytes it came from only in those bits. Writers return an error,
//! rather than change the packet, when a field does not fit: a VNI wider
//! than 24 bits, a payload longer than [`MAX_PAYLOAD`], or the reserved
//! next-protocol value 0.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::vxlan::{GpePacket, Packet, next_protocol};
//!
//! // A datagram to port 4789: VNI 5001, then a 14-byte Ethernet header
//! // (broadcast destination, a source, EtherType ARP) and no body.
//! let mut datagram = vec![0x08, 0, 0, 0, 0x00, 0x13, 0x89, 0];
//! datagram.extend_from_slice(&[0xff; 6]);
//! datagram.extend_from_slice(&[0x02, 0, 0, 0, 0, 1, 0x08, 0x06]);
//! let packet = Packet::parse(&datagram).unwrap();
//! assert_eq!(packet.vni, 5001);
//! assert_eq!(packet.frame.len(), 14);
//! assert_eq!(packet.frame[12..], [0x08, 0x06]);
//! assert_eq!(packet.to_bytes().unwrap(), datagram);
//!
//! // The same network over VXLAN-GPE, carrying an IPv4 packet instead.
//! let gpe = GpePacket {
//!     vni: 5001,
//!     next_protocol: Some(next_protocol::IPV4),
//!     bum: false,
//!     oam: false,
//!     payload: vec![0x45, 0, 0, 20],
//! };
//! let bytes = gpe.to_bytes().unwrap();
//! assert_eq!(bytes[..8], [0x0c, 0, 0, 0x01, 0x00, 0x13, 0x89, 0]);
//! assert_eq!(GpePacket::parse(&bytes), Ok(gpe));
//! ```

use fictionet::stdlib::codec::Wire;

/// The UDP port VXLAN endpoints listen on (RFC 7348).
pub const PORT: u16 = 4789;
/// The UDP port VXLAN-GPE endpoints listen on.
pub const GPE_PORT: u16 = 4790;
/// The length of a VXLAN or VXLAN-GPE header, before the inner frame.
pub const HEADER_LEN: usize = 8;
/// The longest datagram a reader takes: the most a UDP datagram can
/// carry, 65535 bytes less its 8-byte header.
pub const MAX_DATAGRAM: usize = 65_527;
/// The longest inner frame or packet: the longest datagram less the
/// VXLAN header.
pub const MAX_PAYLOAD: usize = MAX_DATAGRAM - HEADER_LEN;
/// The largest VNI: the field is 24 bits wide.
pub const MAX_VNI: u32 = 0x00ff_ffff;
/// The only VXLAN-GPE version there is.
pub const GPE_VERSION: u8 = 0;

/// The flag bits in the header's first byte.
pub mod flags {
    /// The I flag: the VNI is valid. Both headers must have it.
    pub const I: u8 = 0x08;
    /// VXLAN-GPE only: the next-protocol field is there.
    pub const P: u8 = 0x04;
    /// VXLAN-GPE only: the packet is broadcast, unknown unicast or
    /// multicast traffic, copied to each endpoint by the sender.
    pub const B: u8 = 0x02;
    /// VXLAN-GPE only: the packet is an OAM (operations and
    /// maintenance) packet.
    pub const O: u8 = 0x01;
    /// VXLAN-GPE only: the two bits that hold the version.
    pub const VERSION: u8 = 0x30;
}

/// Values of the VXLAN-GPE next-protocol field. 0x00 is reserved, 0x7E
/// and 0x7F are for experiments, and 0x80 to 0xFF name shim headers that
/// sit in front of the inner packet. Readers keep any value but 0 as
/// given. With the P flag set, 0 names no protocol, so readers reject it
/// and writers refuse to write it.
pub mod next_protocol {
    /// An IPv4 packet.
    pub const IPV4: u8 = 0x01;
    /// An IPv6 packet.
    pub const IPV6: u8 = 0x02;
    /// An Ethernet frame.
    pub const ETHERNET: u8 = 0x03;
    /// A Network Service Header (RFC 8300), then what it carries.
    pub const NSH: u8 = 0x04;
}

/// One VXLAN datagram (RFC 7348): the network it is for and the Ethernet
/// frame it carries. The default is VNI 0 with an empty frame.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Packet {
    /// The VXLAN Network Identifier: which virtual network the frame
    /// belongs to. At most [`MAX_VNI`]: writers reject a wider value.
    pub vni: u32,
    /// The inner Ethernet frame, from its destination address on, with no
    /// frame check sequence. Readers do not look inside it.
    pub frame: Vec<u8>,
}

/// One VXLAN-GPE datagram: the network it is for, what it carries, its
/// flags and the inner packet. The default is VNI 0, an Ethernet payload
/// named with the P flag (next protocol [`next_protocol::ETHERNET`]), the
/// B and O flags clear and an empty payload. The draft also allows
/// Ethernet with the P flag clear (`next_protocol: None`), but Linux GPE
/// endpoints drop such packets, so the default sets the flag.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GpePacket {
    /// The VXLAN Network Identifier, as in [`Packet::vni`]. At most
    /// [`MAX_VNI`]: writers reject a wider value.
    pub vni: u32,
    /// What the payload is, one of the [`next_protocol`] values or another
    /// byte but the reserved 0, when the P flag is set. `None` when the P
    /// flag is clear, which means the payload is an Ethernet frame.
    pub next_protocol: Option<u8>,
    /// The B flag: broadcast, unknown unicast or multicast traffic.
    pub bum: bool,
    /// The O flag: an OAM packet.
    pub oam: bool,
    /// The inner packet or frame. Readers do not look inside it.
    pub payload: Vec<u8>,
}

impl Default for GpePacket {
    fn default() -> GpePacket {
        GpePacket {
            vni: 0,
            next_protocol: Some(next_protocol::ETHERNET),
            bum: false,
            oam: false,
            payload: Vec::new(),
        }
    }
}

/// Why a VXLAN or VXLAN-GPE packet cannot be read or written. A real
/// endpoint drops an unreadable datagram and sends nothing back.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The datagram was shorter than the 8-byte header. It holds how long
    /// it was.
    Truncated(usize),
    /// The datagram was longer than [`MAX_DATAGRAM`], so no UDP datagram
    /// could have carried it. It holds how long it was.
    TooLong(usize),
    /// The I flag was clear, so the header names no valid network.
    NoVni,
    /// VXLAN-GPE only: a version other than 0. It holds the version.
    Version(u8),
    /// VXLAN-GPE only: the P flag was clear but the next-protocol field
    /// was not zero. It holds the field.
    NextProtocolWithoutP(u8),
    /// VXLAN-GPE only: the P flag was set with the next-protocol field 0,
    /// a value the draft reserves, so the header names no protocol. The
    /// writer reports [`Error::Unwritable`] for `next_protocol: Some(0)`.
    ReservedNextProtocol,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::Truncated(n) => write!(
                f,
                "{n} bytes, shorter than the {HEADER_LEN}-byte VXLAN header"
            ),
            Error::TooLong(n) => write!(f, "{n} bytes, longer than a UDP datagram can carry"),
            Error::NoVni => write!(f, "I flag clear, so no valid VNI"),
            Error::Version(v) => write!(f, "VXLAN-GPE version {v}, not 0"),
            Error::NextProtocolWithoutP(p) => write!(f, "next protocol {p} with the P flag clear"),
            Error::ReservedNextProtocol => {
                write!(f, "next protocol 0, which is reserved, with the P flag set")
            }
        }
    }
}

impl GpePacket {
    /// What the payload is, with the P flag's absence read as Ethernet.
    pub fn protocol(&self) -> u8 {
        self.next_protocol.unwrap_or(next_protocol::ETHERNET)
    }
}

/// Checks a datagram's length and splits it into the flags byte, the VNI
/// and what follows the header.
fn split(b: &[u8]) -> Result<(u8, u32, &[u8]), Error> {
    if b.len() > MAX_DATAGRAM {
        return Err(Error::TooLong(b.len()));
    }
    let Some((header, rest)) = b.split_first_chunk::<HEADER_LEN>() else {
        return Err(Error::Truncated(b.len()));
    };
    let vni = u32::from_be_bytes([0, header[4], header[5], header[6]]);
    Ok((header[0], vni, rest))
}

/// Writes a header with the given flags byte, next-protocol field and
/// VNI, then the payload. Checks the VNI and the payload's length before
/// it appends to the destination.
fn write(first: u8, next: u8, vni: u32, payload: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
    if vni > MAX_VNI {
        return Err(Error::Unwritable);
    }
    if payload.len() > MAX_PAYLOAD {
        return Err(Error::Unwritable);
    }
    let v = vni.to_be_bytes();
    out.reserve(HEADER_LEN + payload.len());
    out.extend_from_slice(&[first, 0, 0, next, v[1], v[2], v[3], 0]);
    out.extend_from_slice(payload);
    Ok(())
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole VXLAN datagram, the UDP payload. Reserved bits are
    /// ignored, as RFC 7348 says.
    /// Refuses invalid headers and lengths. Reads the whole input.
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        let (first, vni, frame) = split(b)?;
        if first & flags::I == 0 {
            return Err(Error::NoVni);
        }
        Ok(Packet {
            vni,
            frame: frame.to_vec(),
        })
    }

    /// Appends the VXLAN header and Ethernet frame. Refuses VNIs wider than 24 bits
    /// and frames above [`MAX_PAYLOAD`]. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        write(flags::I, 0, self.vni, &self.frame, dst)
    }
}

impl Wire for GpePacket {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole VXLAN-GPE datagram, the UDP payload. Reserved bits
    /// are ignored, as the draft says.
    /// Refuses invalid headers and lengths. Reads the whole input.
    fn parse(b: &[u8]) -> Result<GpePacket, Error> {
        let (first, vni, payload) = split(b)?;
        let version = (first & flags::VERSION) >> 4;
        if version != GPE_VERSION {
            return Err(Error::Version(version));
        }
        if first & flags::I == 0 {
            return Err(Error::NoVni);
        }
        // split checked that b holds at least the header.
        let field = b[3];
        let next_protocol = if first & flags::P != 0 {
            if field == 0 {
                return Err(Error::ReservedNextProtocol);
            }
            Some(field)
        } else if field != 0 {
            return Err(Error::NextProtocolWithoutP(field));
        } else {
            None
        };
        Ok(GpePacket {
            vni,
            next_protocol,
            bum: first & flags::B != 0,
            oam: first & flags::O != 0,
            payload: payload.to_vec(),
        })
    }

    /// Appends the GPE header and payload. Refuses VNIs wider than 24 bits,
    /// payloads above [`MAX_PAYLOAD`] and next protocol Some(0).
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.next_protocol == Some(0) {
            return Err(Error::Unwritable);
        }
        let mut first = flags::I;
        if self.next_protocol.is_some() {
            first |= flags::P;
        }
        if self.bum {
            first |= flags::B;
        }
        if self.oam {
            first |= flags::O;
        }
        write(
            first,
            self.next_protocol.unwrap_or(0),
            self.vni,
            &self.payload,
            dst,
        )
    }
}

impl std::error::Error for Error {}

