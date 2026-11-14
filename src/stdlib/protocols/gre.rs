//! GRE: reading and writing Generic Routing Encapsulation headers, with no
//! I/O.
//!
//! `Packet` reads and writes complete GRE and PPTP GRE packets through `Wire`.
//! There is no protocol stream decoder, PPTP control session, tunnel server layer,
//! or live transport. The caller handles the inner payload.
//!
//! GRE carries one network's packets inside IP packets of another, as IP
//! protocol 47. Routers use it to build tunnels, and PPTP VPNs use it to
//! carry PPP frames. Every packet starts with a 4-byte header: flag bits,
//! a version and the EtherType of the payload. Flags then say which
//! optional fields follow. This module follows RFC 2784 (the header and
//! its checksum), RFC 2890 (the key and sequence number fields) and RFC
//! 2637, section 4.1 (the enhanced GRE header of PPTP, version 1, with its
//! call ID, payload length and acknowledgment number).
//!
//! Nothing here reads a socket. A world that plays a tunnel endpoint hands
//! the payload of each IP packet of protocol [`IP_PROTOCOL`] to
//! [`Packet::parse`], looks at the [`Header`], and does what it likes with
//! the inner payload. To send, it builds a [`Packet`] and writes the bytes
//! [`Wire::to_bytes`] returns. For pieces of one packet, use
//! [`Stream<Collect<Packet>>`](fictionet::stdlib::codec::Stream)
//! and a collection limit of [`MAX_PACKET`]. Call `end` at the packet boundary.
//!
//! A header with an unknown version, with the routing bits or the
//! top recursion bit set, or with a checksum that does not match is
//! refused. A PPTP header must also clear the C bit, all of the recursion
//! control and the flags bits 9 to 12, and carry the K bit. It carries a
//! sequence number exactly when it carries a payload. The bits RFC 2784
//! reserves for later use are ignored when read and written as zero, as
//! the RFC asks.
//! So is the reserved field after the checksum. Writers
//! compute the checksum and the PPTP payload length themselves, so bytes
//! they return always read back.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::gre::{protocol, Header, Packet, PlainHeader};
//!
//! let packet = Packet {
//!     header: Header::Gre(PlainHeader { protocol: protocol::IPV4, checksum: true, key: Some(7), sequence: None }),
//!     payload: vec![0x45, 0x00],
//! };
//! let bytes = packet.to_bytes().unwrap();
//! // The C and K bits, version 0, protocol 0x0800. Then the checksum and
//! // a reserved field of zero, the key, and the payload.
//! assert_eq!(bytes, [0xa0, 0x00, 0x08, 0x00, 0x12, 0xf8, 0, 0, 0, 0, 0, 7, 0x45, 0x00]);
//!
//! let back = Packet::parse(&bytes).unwrap();
//! assert_eq!(back, packet);
//! assert_eq!(back.header.key(), Some(7));
//! ```

use fictionet::stdlib::codec::{Wire, be16, be32};
use fictionet::stdlib::network::ip::checksum;

/// The IP protocol number that marks a GRE packet.
pub const IP_PROTOCOL: u8 = 47;
/// The length of the fixed header, before the optional fields.
pub const BASE_HEADER_LEN: usize = 4;
/// The length of each optional field: the checksum with its reserved
/// half, the key, the sequence number and the acknowledgment number.
pub const FIELD_LEN: usize = 4;
/// The length of the shortest PPTP header: the fixed part and the key,
/// which PPTP always carries.
pub const PPTP_BASE_HEADER_LEN: usize = BASE_HEADER_LEN + FIELD_LEN;
/// The longest header of either version: the fixed part and three
/// optional fields.
pub const MAX_HEADER_LEN: usize = BASE_HEADER_LEN + 3 * FIELD_LEN;
/// The longest packet this module reads or writes, header and payload
/// together: the most an IPv4 total length or an IPv6 payload length
/// field allows.
pub const MAX_PACKET: usize = 65535;
/// The version of plain GRE, from RFC 2784.
pub const VERSION_GRE: u8 = 0;
/// The version of the enhanced GRE header of PPTP, from RFC 2637.
pub const VERSION_PPTP: u8 = 1;

/// Protocol types: the EtherType of the payload.
pub mod protocol {
    /// The payload is an IPv4 packet.
    pub const IPV4: u16 = 0x0800;
    /// The payload is an IPv6 packet.
    pub const IPV6: u16 = 0x86dd;
    /// The payload is a whole Ethernet frame.
    pub const TRANSPARENT_ETHERNET_BRIDGING: u16 = 0x6558;
    /// The payload is a PPP frame. A PPTP header always carries this type.
    pub const PPP: u16 = 0x880b;
}

// The bits of the first 16-bit word of the header.
const CHECKSUM_BIT: u16 = 0x8000;
const ROUTING_BIT: u16 = 0x4000;
const KEY_BIT: u16 = 0x2000;
const SEQUENCE_BIT: u16 = 0x1000;
const STRICT_ROUTE_BIT: u16 = 0x0800;
const RECURSION_BITS: u16 = 0x0700;
const ACK_BIT: u16 = 0x0080;
const VERSION_BITS: u16 = 0x0007;
// RFC 2784: a receiver discards a packet with any of bits 1 to 5 set,
// other than the key and sequence bits of RFC 2890.
const GRE_MUST_BE_ZERO: u16 = ROUTING_BIT | STRICT_ROUTE_BIT | 0x0400;
// RFC 2637: C, R, s, the recursion control and the flags (bits 9 to 12)
// are always zero.
const PPTP_FLAGS_BITS: u16 = 0x0078;
const PPTP_MUST_BE_ZERO: u16 =
    CHECKSUM_BIT | ROUTING_BIT | STRICT_ROUTE_BIT | RECURSION_BITS | PPTP_FLAGS_BITS;

/// A plain GRE header, version 0. The flag bits are worked out from which
/// fields are present, so none of them is kept.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PlainHeader {
    /// The EtherType of the payload, such as [`protocol::IPV4`].
    pub protocol: u16,
    /// Whether the packet carries a checksum. Its value is not kept: a
    /// reader checks it, and a writer computes it over the header and the
    /// payload.
    pub checksum: bool,
    /// The key, if the K bit is set. It tells apart flows within one
    /// tunnel.
    pub key: Option<u32>,
    /// The sequence number, if the S bit is set.
    pub sequence: Option<u32>,
}

/// The enhanced GRE header of PPTP, version 1. The protocol type is always
/// [`protocol::PPP`] and the payload length is worked out from the
/// payload, so neither is kept.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PptpHeader {
    /// The peer's call ID for the session the packet belongs to. It sits
    /// in the low half of the key field.
    pub call_id: u16,
    /// The sequence number, if the S bit is set. A packet carries one
    /// exactly when it carries data: a reader refuses, and a writer will
    /// not write, a sequence number without a payload or a payload without
    /// one.
    pub sequence: Option<u32>,
    /// The highest sequence number received from the peer, if the A bit is
    /// set.
    pub ack: Option<u32>,
}

/// A GRE header of either version.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Header {
    /// Plain GRE, version 0.
    Gre(PlainHeader),
    /// PPTP's enhanced GRE, version 1.
    Pptp(PptpHeader),
}

impl Default for Header {
    fn default() -> Header {
        Header::Gre(PlainHeader::default())
    }
}

/// Why bytes are not a GRE packet, or why a packet cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes end before the header does, or, in PPTP, before the
    /// payload length says the payload does.
    Truncated,
    /// The version was neither 0 nor 1. A receiver drops such packets.
    Version(u8),
    /// Flag bits that must be zero were set: these are the ones. In
    /// version 0 they are the routing bits and the top recursion bit; in
    /// version 1 they are also the C bit, all of the recursion control and
    /// the flags bits 9 to 12.
    Reserved(u16),
    /// A version 1 header without the K bit. PPTP always carries a key.
    MissingKey,
    /// A version 1 header whose protocol type, given here, was not
    /// [`protocol::PPP`].
    PptpProtocol(u16),
    /// A version 1 header with a sequence number and no payload, or with a
    /// payload and no sequence number. RFC 2637 sets the S bit exactly
    /// when a payload is present.
    PptpSequence,
    /// The checksum did not match the header and the payload.
    Checksum,
    /// The packet is longer than [`MAX_PACKET`].
    TooLong,
    /// Bytes follow the declared PPTP payload.
    Trailing {
        /// Number of bytes after the payload.
        remaining: usize,
    },
}

fictionet::error_display!(Error, f, {
    Error::Trailing { remaining } => write!(f, "{remaining} bytes after the GRE packet"),
    Error::Truncated => f.write_str("bytes end inside the GRE packet"),
    Error::Version(v) => write!(f, "GRE version {v}, not 0 or 1"),
    Error::Reserved(bits) => write!(f, "GRE flag bits {bits:#06x} must be zero"),
    Error::MissingKey => f.write_str("PPTP GRE header without the K bit"),
    Error::PptpProtocol(p) => write!(f, "PPTP GRE protocol type {p:#06x}, not 0x880b"),
    Error::PptpSequence => {
        f.write_str("PPTP GRE sequence number without a payload, or payload without one")
    }
    Error::Checksum => f.write_str("GRE checksum does not match"),
    Error::TooLong => write!(f, "GRE packet longer than {MAX_PACKET} bytes"),
});

impl Header {
    /// The version the header is written with: [`VERSION_GRE`] or
    /// [`VERSION_PPTP`].
    pub fn version(&self) -> u8 {
        match self {
            Header::Gre(_) => VERSION_GRE,
            Header::Pptp(_) => VERSION_PPTP,
        }
    }

    /// The EtherType of the payload. For PPTP it is always
    /// [`protocol::PPP`].
    pub fn protocol(&self) -> u16 {
        match self {
            Header::Gre(h) => h.protocol,
            Header::Pptp(_) => protocol::PPP,
        }
    }

    /// The sequence number, if the header carries one.
    pub fn sequence(&self) -> Option<u32> {
        match self {
            Header::Gre(h) => h.sequence,
            Header::Pptp(h) => h.sequence,
        }
    }

    /// The key field, if the header carries one. For PPTP it holds the
    /// payload length in its high half, which a writer fills in, so this
    /// returns only the call ID.
    pub fn key(&self) -> Option<u32> {
        match self {
            Header::Gre(h) => h.key,
            Header::Pptp(h) => Some(u32::from(h.call_id)),
        }
    }

    /// How many bytes the header takes, from 4 to [`MAX_HEADER_LEN`].
    pub fn len(&self) -> usize {
        let fields = |flags: [bool; 3]| flags.iter().filter(|&&f| f).count() * FIELD_LEN;
        match self {
            Header::Gre(h) => {
                BASE_HEADER_LEN + fields([h.checksum, h.key.is_some(), h.sequence.is_some()])
            }
            Header::Pptp(h) => {
                PPTP_BASE_HEADER_LEN + fields([h.sequence.is_some(), h.ack.is_some(), false])
            }
        }
    }

    /// Whether the header takes no bytes. It never does, so this is always
    /// false.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Reads the header at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the header and how many bytes
    /// it took. It fails as soon as the bytes it has show a bad header, so
    /// a longer `b` never turns an error into success. It does not check
    /// the checksum, which needs the whole packet; [`Header::split`] does.
    pub fn parse_prefix(b: &[u8]) -> Result<Option<(Header, usize)>, Error> {
        if b.len() < 2 {
            return Ok(None);
        }
        let flags = be16(b, 0).ok_or(Error::Truncated)?;
        let version = (flags & VERSION_BITS) as u8;
        match version {
            VERSION_GRE => {
                let bad = flags & GRE_MUST_BE_ZERO;
                if bad != 0 {
                    return Err(Error::Reserved(bad));
                }
            }
            VERSION_PPTP => {
                let bad = flags & PPTP_MUST_BE_ZERO;
                if bad != 0 {
                    return Err(Error::Reserved(bad));
                }
                if flags & KEY_BIT == 0 {
                    return Err(Error::MissingKey);
                }
            }
            v => return Err(Error::Version(v)),
        }
        if b.len() < BASE_HEADER_LEN {
            return Ok(None);
        }
        let proto = be16(b, 2).ok_or(Error::Truncated)?;
        if version == VERSION_PPTP && proto != protocol::PPP {
            return Err(Error::PptpProtocol(proto));
        }
        let has = |bit: u16| flags & bit != 0;
        let header = if version == VERSION_GRE {
            Header::Gre(PlainHeader {
                protocol: proto,
                checksum: has(CHECKSUM_BIT),
                key: has(KEY_BIT).then_some(0),
                sequence: has(SEQUENCE_BIT).then_some(0),
            })
        } else {
            Header::Pptp(PptpHeader {
                call_id: 0,
                sequence: has(SEQUENCE_BIT).then_some(0),
                ack: has(ACK_BIT).then_some(0),
            })
        };
        let len = header.len();
        if b.len() < len {
            return Ok(None);
        }
        // Fill in the fields, in the order they appear.
        let mut at = BASE_HEADER_LEN;
        let mut next = || {
            let v = be32(b, at).ok_or(Error::Truncated)?;
            at += FIELD_LEN;
            Ok::<_, Error>(v)
        };
        let header = match header {
            Header::Gre(mut h) => {
                if h.checksum {
                    // The checksum is checked over the whole packet, and
                    // the reserved half is ignored.
                    next()?;
                }
                h.key = h.key.map(|_| next()).transpose()?;
                h.sequence = h.sequence.map(|_| next()).transpose()?;
                Header::Gre(h)
            }
            Header::Pptp(mut h) => {
                // The payload length is the high half of the key field.
                let has_payload = be16(b, BASE_HEADER_LEN).ok_or(Error::Truncated)? != 0;
                if h.sequence.is_some() != has_payload {
                    return Err(Error::PptpSequence);
                }
                h.call_id = next()? as u16;
                h.sequence = h.sequence.map(|_| next()).transpose()?;
                h.ack = h.ack.map(|_| next()).transpose()?;
                Header::Pptp(h)
            }
        };
        Ok(Some((header, len)))
    }

    /// Splits a whole packet into its header and its payload, borrowed
    /// from `b`. It checks the checksum if there is one. For PPTP the
    /// payload is as long as the header's payload length field says, and
    /// bytes after it are refused.
    pub fn split(b: &[u8]) -> Result<(Header, &[u8]), Error> {
        let (header, used) = Header::parse_prefix(b)?.ok_or(Error::Truncated)?;
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong);
        }
        match header {
            Header::Gre(h) => {
                if h.checksum && checksum(b) != 0 {
                    return Err(Error::Checksum);
                }
                Ok((header, &b[used..]))
            }
            Header::Pptp(_) => {
                let end = used
                    .checked_add(usize::from(
                        be16(b, BASE_HEADER_LEN).ok_or(Error::Truncated)?,
                    ))
                    .ok_or(Error::TooLong)?;
                let payload = b.get(used..end).ok_or(Error::Truncated)?;
                if end != b.len() {
                    return Err(Error::Trailing {
                        remaining: b.len() - end,
                    });
                }
                Ok((header, payload))
            }
        }
    }

    /// Appends the header's bytes to `out`, for a payload of
    /// `payload_len` bytes, with the checksum field zero. It fails with
    /// [`Error::TooLong`] if the header and the payload together would
    /// be longer than [`MAX_PACKET`], and with [`Error::PptpSequence`] if
    /// a PPTP header's sequence number does not match the payload; then
    /// `out` is left as it was.
    fn write(&self, payload_len: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let total = self.len().saturating_add(payload_len);
        if total > MAX_PACKET {
            return Err(Error::TooLong);
        }
        if let Header::Pptp(h) = self
            && h.sequence.is_some() != (payload_len > 0)
        {
            return Err(Error::PptpSequence);
        }
        let bit = |present: bool, bit: u16| if present { bit } else { 0 };
        match self {
            Header::Gre(h) => {
                let flags = bit(h.checksum, CHECKSUM_BIT)
                    | bit(h.key.is_some(), KEY_BIT)
                    | bit(h.sequence.is_some(), SEQUENCE_BIT)
                    | u16::from(VERSION_GRE);
                out.extend_from_slice(&flags.to_be_bytes());
                out.extend_from_slice(&h.protocol.to_be_bytes());
                if h.checksum {
                    out.extend_from_slice(&[0; FIELD_LEN]);
                }
                for v in [h.key, h.sequence].into_iter().flatten() {
                    out.extend_from_slice(&v.to_be_bytes());
                }
            }
            Header::Pptp(h) => {
                let flags = KEY_BIT
                    | bit(h.sequence.is_some(), SEQUENCE_BIT)
                    | bit(h.ack.is_some(), ACK_BIT)
                    | u16::from(VERSION_PPTP);
                // The header is at least 8 bytes, so the payload fits in 16 bits.
                let len = u16::try_from(payload_len).map_err(|_| Error::TooLong)?;
                out.extend_from_slice(&flags.to_be_bytes());
                out.extend_from_slice(&protocol::PPP.to_be_bytes());
                out.extend_from_slice(&len.to_be_bytes());
                out.extend_from_slice(&h.call_id.to_be_bytes());
                for v in [h.sequence, h.ack].into_iter().flatten() {
                    out.extend_from_slice(&v.to_be_bytes());
                }
            }
        }
        Ok(())
    }
}

/// One GRE packet: the header and the payload it carries.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Packet {
    /// The header.
    pub header: Header,
    /// The payload: the inner packet, or for PPTP a PPP frame. A PPTP
    /// packet that only acknowledges carries none.
    pub payload: Vec<u8>,
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet and copies its payload.
    /// Refuses invalid flags, lengths, checksums, and trailing PPTP bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let (header, payload) = Header::split(b)?;
        Ok(Packet {
            header,
            payload: payload.to_vec(),
        })
    }

    /// Appends a packet with its checksum and PPTP payload length. Refuses
    /// a packet above [`MAX_PACKET`] or a PPTP sequence number whose presence
    /// does not match the payload. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let start = out.len();
        out.reserve(
            self.header
                .len()
                .saturating_add(self.payload.len())
                .min(MAX_PACKET),
        );
        self.header.write(self.payload.len(), out)?;
        out.extend_from_slice(&self.payload);
        if let Header::Gre(PlainHeader { checksum: true, .. }) = self.header {
            let sum = checksum(&out[start..]);
            let at = start + BASE_HEADER_LEN;
            out[at..at + 2].copy_from_slice(&sum.to_be_bytes());
        }
        Ok(())
    }
}

